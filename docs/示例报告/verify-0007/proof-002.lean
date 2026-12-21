import Lean
import AuditDemo

set_option maxHeartbeats 400000 in
theorem saAuditChecked_d9ea2722c2b09c9964c1dea9 : ∀ (price fee sa_alternative : Int), AuditDemo.payable price fee = AuditDemo.payable price sa_alternative := by
  intros
  first
  | rfl
  | (simp [AuditDemo.payable] <;> omega)
  | (simp [AuditDemo.payable, AuditDemo.debit, AuditDemo.credit] <;> omega)

run_meta do
  let ax ← Lean.collectAxioms ``saAuditChecked_d9ea2722c2b09c9964c1dea9
  IO.println ("SA_AXIOMS_d9ea2722c2b09c9964c1dea9:" ++ (Lean.toJson (ax.map Lean.Name.toString)).compress)
