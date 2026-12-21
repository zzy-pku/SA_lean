import CleverRelations

/- Recheck a restricted subset. Every accepted candidate is still required
   to satisfy the original projected predicate. No added disjunctions.
   The C68 filter avoids accessing the first two entries of short lists.
   A witness on this subset remains a witness for the original relation. -/
namespace GuardChecks

def pluck (numbers candidate : List Nat) (_ : 2 ≤ candidate.length) : Prop :=
  C68.projected numbers candidate

def frequency (numbers : List Int) (candidate : Int)
    (_ : 0 < numbers.length ∧ numbers.all (fun n => 0 < n)) : Prop :=
  C69.projected numbers candidate

def flying (q : List Int) (w : Int) (candidate : Bool)
    (_ : 0 < q.length ∧ 0 < w) : Prop :=
  C72.projected q w candidate

def maximum (l : List Int) (candidate : Int) (_ : 0 < l.length) : Prop :=
  C35.projected l candidate

end GuardChecks
