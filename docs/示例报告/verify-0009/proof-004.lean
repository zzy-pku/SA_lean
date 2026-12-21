import Lean
import AuditDemo

set_option maxHeartbeats 400000 in
theorem saAuditChecked_6450c9c8d51c7997602a5262 : ∀ (mode amount noise sa_alternative : Int),
  AuditDemo.check mode amount noise ↔ AuditDemo.check mode amount sa_alternative := by
  intros
  first
  | rfl
  | (simp [AuditDemo.check] <;> omega)
  | (simp [AuditDemo.check] <;> omega)

run_meta do
  let ax ← Lean.collectAxioms ``saAuditChecked_6450c9c8d51c7997602a5262
  IO.println ("SA_AXIOMS_6450c9c8d51c7997602a5262:" ++ (Lean.toJson (ax.map Lean.Name.toString)).compress)
