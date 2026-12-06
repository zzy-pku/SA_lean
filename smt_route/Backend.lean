import Blaster

open Lean Elab Command Term Meta Blaster.Optimize Blaster.Options Blaster.Smt

/-- Return the actual Lean-blaster result through a per-query machine marker.
    The normal human-readable diagnostics and SMT dump are retained. -/
elab "#sa_blaster" nonce:str timeout:num "[" term:term "]" : command => do
  let nonceText := nonce.getString
  let timeoutValue := timeout.getNat
  liftTermElabM do
    let e ← instantiateMVars (← withSynthesize (postpone := .partial) <| elabTerm term none)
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
