import Lean
import AuditDemo

set_option maxHeartbeats 400000 in
theorem saAuditChecked_26efc1bbdf2b36f750390b79 : ∀ (a b c sa_alternative : Int), AuditDemo.bypass a b c ↔ AuditDemo.bypass a sa_alternative c := by
  intros
  first
  | rfl
  | (simp [AuditDemo.bypass] <;> omega)
  | (simp [AuditDemo.bypass, AuditDemo.check] <;> omega)

run_meta do
  let ax ← Lean.collectAxioms ``saAuditChecked_26efc1bbdf2b36f750390b79
  IO.println ("SA_AXIOMS_26efc1bbdf2b36f750390b79:" ++ (Lean.toJson (ax.map Lean.Name.toString)).compress)
