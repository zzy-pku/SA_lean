import Lean
import AuditDemo

set_option maxHeartbeats 400000 in
theorem saAuditChecked_00d970309b6822c50c77b829 : ∀ (a b c sa_alternative : Int), AuditDemo.bypass a b c ↔ AuditDemo.bypass sa_alternative b c := by
  intros
  first
  | rfl
  | (simp [AuditDemo.bypass] <;> omega)
  | (simp [AuditDemo.bypass, AuditDemo.check] <;> omega)

run_meta do
  let ax ← Lean.collectAxioms ``saAuditChecked_00d970309b6822c50c77b829
  IO.println ("SA_AXIOMS_00d970309b6822c50c77b829:" ++ (Lean.toJson (ax.map Lean.Name.toString)).compress)
