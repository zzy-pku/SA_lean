"""Process execution, Lake toolchain checks and local Lean module builds.

All CLI entry points use this layer. It has no dependency on analysis passes,
report formats, proof traversal or solver integrations.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
IDENT = re.compile(r"^[^\W\d]\w*(?:\.[^\W\d]\w*)*$", re.UNICODE)


def run(command: list[str], *, cwd: Path, env: dict[str, str], timeout: int | None):
    try:
        return subprocess.run(command, cwd=cwd, env=env, capture_output=True,
                              text=True, encoding="utf-8", errors="replace", timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError(f"timeout after {timeout}s: {command[0]}") from exc
    except OSError as exc:
        raise RuntimeError(f"cannot start {command[0]}: {exc}") from exc


def valid_name(value: str) -> str:
    if not IDENT.fullmatch(value):
        raise argparse.ArgumentTypeError("expected a simple fully qualified Lean name")
    return value


def save(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")


def checked(cmd, cwd, env, log, timeout):
    """Record diagnostics and return stdout only after a successful command."""
    try:
        result = run(cmd, cwd=cwd, env=env, timeout=timeout)
    except RuntimeError as exc:
        log.write_text(str(exc), encoding="utf-8")
        raise
    log.write_text(result.stdout + result.stderr, encoding="utf-8")
    if result.returncode:
        raise RuntimeError(f"Lean command failed, see {log}")
    return result.stdout


def source_build(lean, root, module, project, build, env, out, timeout):
    """Build the local import closure in order and verify source stability."""
    output = checked([lean, "--run", str(ROOT / "ProofImports.lean"), str(root), module],
                     project, env, out / "imports.log", timeout)
    order = json.loads(output)
    if (not isinstance(order, list) or not order or order[-1] != module
            or not all(isinstance(n, str) and IDENT.fullmatch(n) for n in order)
            or len(set(order)) != len(order)):
        raise ValueError("invalid import order or missing source module")
    sources = {}
    for name in order:
        if name.split(".")[0].casefold() == "smt_route":
            raise ValueError("reserved smt_route module name")
        path = root.joinpath(*name.split(".")).with_suffix(".lean").resolve()
        if not path.is_relative_to(root) or not path.is_file():
            raise ValueError(f"invalid source path for {name}")
        sources[name] = (path, hashlib.sha256(path.read_bytes()).hexdigest())
    records = []
    for i, (name, (path, digest)) in enumerate(sources.items()):
        target = build.joinpath(*name.split(".")).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        checked([lean, f"--root={root}", "-o", str(target), str(path)], project, env,
                out / f"build-{i:04d}.log", timeout)
        records.append({"module": name, "source": str(path), "sha256": digest,
                        "olean_sha256": hashlib.sha256(target.read_bytes()).hexdigest()})
    for path, digest in sources.values():
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"source changed during compilation: {path}")
    return records


def lake_environment(args, lean, project, env):
    """Apply the workspace toolchain to env and return the isolated Lake paths."""
    lake_env = None
    lake_vars = None
    lake_paths = []
    if args.lake:
        lake = str(Path(args.lake).resolve())
        lake_env = os.environ.copy()
        # Do not let inherited module paths shadow the workspace build.
        lake_env.pop("LEAN_PATH", None)
        lake_env.pop("LEAN_SRC_PATH", None)
        lake_info = run([lake, "env"], cwd=project, env=lake_env, timeout=args.timeout)
        if lake_info.returncode:
            raise RuntimeError("lake env failed; check the project and Lake executable")
        lake_vars = dict(line.split("=", 1) for line in lake_info.stdout.splitlines() if "=" in line)
        if not lake_vars.get("LEAN_PATH") or not lake_vars.get("LEAN_GITHASH"):
            raise RuntimeError("lake env did not provide LEAN_PATH and LEAN_GITHASH")
        git_hash = run([lean, "--githash"], cwd=project, env=lake_env, timeout=args.timeout)
        if git_hash.returncode or git_hash.stdout.strip() != lake_vars["LEAN_GITHASH"]:
            raise RuntimeError("--lean and Lake use different Lean toolchains")
        for key in ("LEAN_SYSROOT", "LEAN_SRC_PATH", "LEAN_AR", "LEAN_CC", "PATH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"):
            if key in lake_vars:
                env[key] = lake_vars[key]
        lake_paths = [path for path in lake_vars["LEAN_PATH"].split(os.pathsep) if path]
    return lake_env, lake_vars, lake_paths
