import Lean

open Lean Elab Command

namespace SemanticAnalysis

syntax (name := discoverDefinitions) "#sa_discover " str ident : command

@[command_elab discoverDefinitions]
def elabDiscoverDefinitions : CommandElab := fun stx => do
  let some nonce := stx[1].isStrLit? | throwUnsupportedSyntax
  let moduleName := stx[2].getId
  let env ← getEnv
  let some index := env.getModuleIdx? moduleName
    | throwError "module not imported: {moduleName}"
  let some data := env.header.moduleData[index.toNat]?
    | throwError "missing module data: {moduleName}"
  let mut entries : Array Json := #[]
  for info in data.constants do
    if let .defnInfo val := info then
      let name := val.name
      let reason : Option String :=
        if isPrivateName name then some "private"
        else if name.isInternalDetail then some "internal_name"
        else if !Lean.Meta.allowCompletion env name then some "compiler_auxiliary"
        else none
      entries := entries.push <| Json.mkObj [
        ("declaration", toJson name.toString),
        ("definition_safe", toJson (val.safety == .safe)),
        ("excluded_reason", toJson reason)]
  let msg := Json.mkObj [("module", toJson moduleName.toString), ("definitions", toJson entries)]
  liftIO <| IO.println s!"SA_DISCOVERY_{nonce}:{msg.compress}"

end SemanticAnalysis
