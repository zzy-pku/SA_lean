import Lean

open Lean

-- Use the Lean header parser so comments, multi-line imports and module syntax
-- follow the toolchain. Only local modules are rebuilt in source mode.
private partial def visit (root : System.FilePath) (m : Name) (active : NameSet)
    (done : IO.Ref NameSet) (order : IO.Ref (Array String)) : IO Unit := do
  if (← done.get).contains m then return
  if active.contains m then throw <| IO.userError s!"cyclic source imports: {m}"
  let file := (root / m.toString.replace "." "/").withExtension "lean"
  if !(← file.pathExists) then return
  let (imports, _, errors) ← Elab.parseImports (← IO.FS.readFile file) (some file.toString)
  if errors.hasErrors then throw <| IO.userError s!"invalid module header: {m}"
  for dep in imports do visit root dep.module (active.insert m) done order
  done.modify (·.insert m)
  order.modify (·.push m.toString)

def main (args : List String) : IO Unit := do
  let [root, moduleName] := args | throw <| IO.userError "expected root and module name"
  let order ← IO.mkRef #[]
  visit root moduleName.toName {} (← IO.mkRef {}) order
  IO.println (toJson (← order.get)).compress
