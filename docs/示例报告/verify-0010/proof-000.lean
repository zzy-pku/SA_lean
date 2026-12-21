import Lean
import AuditDemo

set_option maxHeartbeats 400000 in
theorem saAuditChecked_eed990c03a189cd1f68e8868 : ∀ (a b c : Int), AuditDemo.bypass a b c := by
  intros
  first
  | rfl
  | (simp [AuditDemo.bypass] <;> omega)
  | (simp [AuditDemo.bypass, AuditDemo.check] <;> omega)

run_meta do
  let ax ← Lean.collectAxioms ``saAuditChecked_eed990c03a189cd1f68e8868
  IO.println ("SA_AXIOMS_eed990c03a189cd1f68e8868:" ++ (Lean.toJson (ax.map Lean.Name.toString)).compress)
