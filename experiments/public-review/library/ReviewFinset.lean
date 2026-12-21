import Mathlib.Data.Finset.Empty

/- The bounded existential syntax supplies a predicate on elements. Removing
   the neutral conjunct changes that form, even though the proposition would
   still be equivalent. -/
namespace PublicLibraryReview
variable {α : Type*}

theorem sameNonempty (s : Finset α) : (∃ x ∈ s, true) ↔ s.Nonempty := by
  constructor
  · rintro ⟨a, ha, _⟩
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, ha, rfl⟩

def finiteSearch (s : Finset α) : Decidable (∃ x ∈ s, true) := inferInstance

theorem sameDecision (s : Finset α) :
    @decide s.Nonempty Finset.decidableNonempty = true ↔ ∃ a, a ∈ s := by
  simp [Finset.Nonempty]

#print finiteSearch
#print axioms sameNonempty
#print axioms sameDecision
end PublicLibraryReview
