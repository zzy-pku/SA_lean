import Blaster

open Lean Elab Command Term Meta Blaster.Optimize Blaster.Options Blaster.Smt

/-- Return the actual Lean-blaster result through a per-query machine marker.
    The normal human-readable diagnostics and SMT dump are retained. -/
elab "#sa_blaster" nonce:str timeout:num "[" term:term "]" : command => do
  let nonceText := nonce.getString
  let timeoutValue := timeout.getNat
  liftTermElabM do
    let e ← instantiateMVars (← withSynthesize (postpone := .partial) <| elabTerm term (some (mkSort levelZero)))
    if e.hasMVar then
      throwError "unresolved metavariables in re-elaborated analysis goal"
    -- The pinned translator erases class constraints. Two Inhabited
    -- dictionaries, for example, can collapse to the same SMT default.
    forallTelescope e fun args _ => do
      let mut seen : NameSet := {}
      for arg in args do
        let ty ← inferType arg
        if ← isProp ty then continue
        if let some cls ← isClass? ty then
          if seen.contains cls then
            throwError "unsupported: Lean-blaster erases distinct instances of {cls}"
          seen := seen.insert cls
    let options : BlasterOptions := { timeout := some timeoutValue, dumpSmtLib := true }
    let env := {(default : TranslateEnv) with optEnv.options.solverOptions := options}
    let ((res, _), _) ← withTheReader Core.Context (fun ctx => {ctx with maxHeartbeats := 0, maxRecDepth := 0}) do
      IO.setNumHeartbeats 0
      Translate.main e |>.run env
    let (status, counterexample) := match res with
      | .Valid => ("valid", ([] : List String))
      | .Falsified cex => ("falsified", cex)
      | .Undetermined => ("unknown", [])
    let payload := Json.mkObj [("status", toJson status), ("counterexample", toJson counterexample)]
    IO.println s!"SA_BACKEND_{nonceText}:{payload.compress}"
