import Lean
import AuditDemo

set_option maxHeartbeats 400000 in
theorem saAuditChecked_d81f27c317bf13cf700edbe2 : ∀ (a b c sa_alternative : Int), AuditDemo.bypass a b c ↔ AuditDemo.bypass a b sa_alternative := by
  intros
  first
  | rfl
  | (simp [AuditDemo.bypass] <;> omega)
  | (simp [AuditDemo.bypass, AuditDemo.check] <;> omega)

run_meta do
  let ax ← Lean.collectAxioms ``saAuditChecked_d81f27c317bf13cf700edbe2
  IO.println ("SA_AXIOMS_d81f27c317bf13cf700edbe2:" ++ (Lean.toJson (ax.map Lean.Name.toString)).compress)
