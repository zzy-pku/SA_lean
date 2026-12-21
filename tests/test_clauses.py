"""Check the standalone Lean abstract interpreter without SMT or Mathlib."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
LEAN = os.environ.get("SA_LEAN")

CASES = r"""
import smt_route.Clauses
namespace ClauseTests

-- CLEVER, 8348039a7ff7730a126d761e71d0439735eeb3e2, human_eval/problem_12.lean.
-- The local predicate is deliberately used through the original let/application.
def longest (implementation : List String → Option String) (strings : List String) :=
  let spec (result : Option String) :=
    (result = none ↔ strings.length = 0) ∨
    (∃ longest, result = some longest ∧ longest ∈ strings ∧
      ∀ s, s ∈ strings → s.length ≤ longest.length →
        ∃ i, i < strings.length ∧ strings[i]! = longest ∧
          ∀ j < i, strings[j]!.length < longest.length)
  ∃ result, implementation strings = result ∧ spec result

def distinct (xs : List String) (r : Option String) :=
  (r = none ∧ xs.length = 0) ∨ (∃ x, r = some x ∧ x ∈ xs)
def missingMem (xs : List String) (r : Option String) :=
  (r = none ↔ xs.length = 0) ∨ (∃ x, r = some x)
def unrelated (xs ys : List String) (r : Option String) :=
  (r = none ↔ xs.length = 0) ∨ (∃ x, r = some x ∧ x ∈ ys)
def negSome (r : Option Nat) := r = none ∨ r ≠ some 1
def notNone (r : Option Nat) := r = some 9 ∨ r ≠ none
def someControl (r : Option Nat) := r = some 1 ∨ r ≠ some 1
def lengthFromMember (xs : List Nat) (x : Nat) := x ∈ xs ∧ 0 < xs.length
def listFlag (xs : List Nat) (x : Nat) := xs.isEmpty → x ∈ xs → False
def someFlag (r : Option Nat) := r.isSome → r = none → False
def noneFlag (r : Option Nat) := r.isNone → r = some 1 → False
def compatibleFlags (r : Option Nat) := r.isSome → !r.isNone → False
def boundName (P : Nat → Prop) := (∃ x, P x) ∧ (∃ x, ¬ P x)

def orRight (p q : Prop) := p ∨ (q ∧ p)
def orLeft (p q : Prop) := (p ∧ q) ∨ p
def andLeft (p q : Prop) := (p ∨ q) ∧ p
def andRight (p q : Prop) := p ∧ (p ∨ q)
def both (p : Prop) := p ∨ p
def opaquePred (P Q : Nat → Prop) (n : Nat) := P n ∨ Q n
def implication (p q : Prop) := (p → q) ∨ ¬p
def impossible (n : Nat) := (n < 3 ∧ 5 ≤ n) → n = 42
def intGap (n : Int) := n > -2 → n < -1 → False
def intValid (n : Int) := n ≥ -2 → n < -1 → False
def impossibleNe (n : Nat) := n ≠ 4 → (4 ≤ n ∧ n ≤ 4) → True
def exhausted (n : Nat) := n ≤ 1 → n ≠ 0 → n ≠ 1 → False
def repeatedNe (n : Nat) := n ≤ 1 → n ≠ 0 → n ≠ 0 → False
def notAlways (n result : Nat) :=
  let spec (r : Nat) := 0 < n → 0 < r → r ∣ n → ∀ x, x ∣ n → x ≠ n → x ≤ r
  spec result
def localOnly (n : Nat) := n > 3 → (n > 2 ∧ n % 2 = 0)
def protectedByProof (n : Nat) (_ : n > 3) := n > 2 ∧ n % 2 = 0
def thenBranch (n : Int) := if n ≥ 5 then (if n < 3 then 100 else n) else 0
def elseBranch (n : Int) := if n ≥ 5 then n else (if n < 7 then n else 100)
def feasible (n : Int) := if n ≥ 5 then (if n ≤ 5 then 100 else n) else 0
def localBinder (n : Nat) := if h : n ≠ 0 then (if n = 0 then 3 else n / n) else 0
def boundCheck (n : Nat) := if n < 0 then 3 else n
def signedCheck (n : Int) := if n < 0 then 3 else n
def sharedBranch (n : Nat) :=
  let g := fun x : Nat => if x = 0 then 4 else 5
  g 0 + g n
def sharedClause (n : Nat) : Prop :=
  let g := fun x : Nat => x = 0 ∨ x = 1
  g 0 ∧ g n
def afterShared (n : Nat) :=
  (let g := fun x : Nat => if x = 0 then 4 else 5; g 0) + (if n < 0 then 3 else 4)
def beta := (fun x y : Nat => if x < y then 4 else 5) 0 1
example : sharedBranch 1 = 9 := by decide
example : sharedClause 1 := by simp [sharedClause]

-- Unknown instances cannot be interpreted as builtin relations or literals.
def customLe (n : Nat) := (@LE.le Nat ⟨fun a b => b ≤ a⟩ n 3 ∧ n ≤ 2) → False
def customNum (n : Nat) :=
  (@OfNat.ofNat Nat 3 ⟨0⟩ ≤ n ∧ n < 3) → False
def customMember (xs : List Nat) :=
  (@Membership.mem Nat (List Nat) ⟨fun _ _ => True⟩ xs 0 ∧ xs = []) → False

def wide (a b c d e f g h i j k l m n : Prop) :=
  (a ∨ b) ∧ (c ∨ d) ∧ (e ∨ f) ∧ (g ∨ h) ∧ (i ∨ j) ∧ (k ∨ l) ∧ (m ∨ n) → False

end ClauseTests
"""


@unittest.skipUnless(LEAN, "set SA_LEAN to run Lean integration tests")
class ClauseTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        names = [line.split()[1] for line in CASES.splitlines() if line.startswith("def ")]
        targets = ", ".join("``ClauseTests." + name for name in names)
        script = CASES + f"""
run_meta do
  for name in [{targets}] do
    IO.println ("CLAUSES " ++ (← SAClauses.analyze name).compress)
"""
        with tempfile.TemporaryDirectory(dir=ROOT / "smt_route") as tmp:
            build = Path(tmp)
            obj = build / "smt_route" / "Clauses.olean"
            obj.parent.mkdir()
            args = dict(cwd=ROOT, capture_output=True, encoding="utf-8", timeout=90)
            proc = subprocess.run([LEAN, "-o", str(obj), "smt_route/Clauses.lean"], **args)
            if proc.returncode:
                raise AssertionError(proc.stdout + proc.stderr)
            env = os.environ.copy()
            env["LEAN_PATH"] = str(build)
            proc = subprocess.run([LEAN, "--stdin"], env=env, input=script, **args)
            if proc.returncode or "PANIC" in proc.stdout + proc.stderr:
                raise AssertionError(proc.stdout + proc.stderr)
        rows = [json.loads(line[8:]) for line in proc.stdout.splitlines() if line.startswith("CLAUSES ")]
        cls.rows = {row["declaration"].split(".")[-1]: row for row in rows}
        if set(cls.rows) != set(names):
            raise AssertionError(proc.stdout)

    def single(self, name, kind, suffix):
        findings = self.rows[name]["findings"]
        self.assertEqual(len(findings), 1, name)
        hit = findings[0]
        self.assertEqual(hit["kind"], kind, name)
        self.assertTrue(hit["path"].endswith(suffix), hit["path"])
        self.assertEqual(hit["status"], "candidate")
        self.assertTrue(hit["expression"] and hit["reason"] and hit["evidence"])
        return hit

    def test_real_clause_and_shape_evidence(self):
        hit = self.single("longest", "redundant_or", ".right")
        self.assertIn("strings 为非空列表", hit["evidence"])
        self.assertIn("result 为 some", hit["evidence"])
        self.assertIn("∃ longest", hit["expression"])
        self.assertEqual(hit["assumptions"], [])
        self.assertIn("spec(result := result)", hit["instantiations"])
        self.single("notNone", "redundant_or", ".left")
        self.single("negSome", "redundant_or", ".left")
        self.single("lengthFromMember", "redundant_and", ".right")
        for name in ("listFlag", "someFlag", "noneFlag"):
            self.single(name, "vacuous_implication", ".conclusion.premise")

    def test_both_directions_are_checked_independently(self):
        for op in ("and", "or"):
            for side in ("left", "right"):
                self.single(op + side.capitalize(), "redundant_" + op, "." + side)
        self.single("implication", "redundant_or", ".right")
        both = self.rows["both"]["findings"]
        self.assertEqual([hit["path"].split(".")[-1] for hit in both], ["left", "right"])

    def test_expanded_uses_are_local(self):
        hit = self.single("sharedBranch", "dead_branch", ".else")
        clause = next(f for f in self.rows["sharedClause"]["findings"] if f["kind"] == "redundant_or")
        for f in (hit, clause):
            self.assertEqual(f["scope"], "expanded_use")
            self.assertIn("g(x := 0)", f["instantiations"])
            self.assertIn("不能据此修改共享定义", f["reason"])
            self.assertIn("局部展开 g(x := 0)", f["evidence"])
        left, right = self.rows["afterShared"]["findings"]
        self.assertEqual(left["scope"], "expanded_use")
        self.assertEqual(right["instantiations"], [])
        direct = self.single("beta", "dead_branch", ".else")
        self.assertEqual(direct["instantiations"], ["λ(x := 0, y := 1)"])

    def test_intervals_and_scope(self):
        self.single("impossible", "vacuous_implication", ".premise")
        self.single("exhausted", "vacuous_implication", ".conclusion.premise")
        for name in ("intGap", "impossibleNe"):
            hit = self.single(name, "vacuous_implication", ".conclusion.premise")
            self.assertEqual(len(hit["assumptions"]), 1)
        for name in ("localOnly", "protectedByProof"):
            hit = self.single(name, "redundant_and", ".left")
            self.assertEqual(hit["assumptions"], ["n > 3"])
        self.single("boundCheck", "dead_branch", ".then")
        self.single("localBinder", "dead_branch", ".then")
        for name, suffix in (("thenBranch", ".then.then"), ("elseBranch", ".else.else")):
            hit = self.single(name, "dead_branch", suffix)
            self.assertEqual(len(hit["assumptions"]), 1)
            self.assertEqual(hit["expression"], "100")

    def test_uncertainty_is_not_a_contradiction(self):
        for name in ("distinct", "missingMem", "unrelated", "someControl", "boundName",
                     "opaquePred", "intValid", "notAlways", "feasible", "signedCheck",
                     "customLe", "customNum", "customMember", "compatibleFlags", "repeatedNe", "wide"):
            self.assertEqual(self.rows[name]["findings"], [], name)
        self.assertGreater(self.rows["wide"]["stats"]["budget_hits"], 0)
        for row in self.rows.values():
            self.assertLessEqual(row["stats"]["max_states"], 32)
            self.assertEqual(row["stats"]["findings"], len(row["findings"]))
