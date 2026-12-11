import Lean

namespace FallbackCases

def sum (x y : Nat) : Nat := x + y
def applyAt (f : Nat → Nat) (n : Nat) : Nat := f n
def applyBinary (f : Nat → Nat → Nat) : Nat := f 0 1
def invoke (h : (Nat → Nat) → Nat) : Nat := h (fun x => x + 1)
def functionDifference (f : Nat → Nat) : Nat := f 1 - f 0
def higherDifference (h : (Nat → Nat) → Nat) : Nat := h (fun _ => 1) - h (fun _ => 0)
def intFunctionDifference (f : Int → Nat) : Nat := f 1 - f 0
def genericHigherDifference (h : (Int → Nat) → Nat) : Nat := h (fun _ => 1) - h (fun _ => 0)
def applyPredicate (p : Nat → Prop) : Prop := p 0
def stable (_x : Nat) : Nat := 7
def listLength (xs : List Nat) : Nat := xs.length
def arrayLength (xs : Array Nat) : Nat := xs.size
unsafe def unsafeId (x : Nat) : Nat := x
def predicate (x : Int) : Prop := x = 0
def indirectPredicate (x : Int) : Prop := predicate x ∨ x = 1
def existsPredicate (n : Nat) : Prop := ∃ x : Nat, x * x = n

opaque readIndex (n : Nat) (i : Fin (n + 1)) : Nat := i.val
opaque fixedIndex (n : Nat) (i : Fin (n + 1)) : Nat := 7
def indexedCall (n : Nat) : Nat := readIndex n ⟨n, Nat.lt_succ_self n⟩
def indexedStable (n : Nat) : Nat := fixedIndex n ⟨n, Nat.lt_succ_self n⟩
def indexedHigher (f : Nat → Nat) : Nat :=
  let n := f 0
  readIndex n ⟨n, Nat.lt_succ_self n⟩
def indexedHigherOrder (h : (Nat → Nat) → Nat) : Nat :=
  let n := h (fun x => x + 1)
  readIndex n ⟨n, Nat.lt_succ_self n⟩

inductive Traffic where
  | red | amber | green
  deriving Repr, DecidableEq

inductive Payload where
  | none
  | item (n : Nat)
  deriving Repr, DecidableEq

inductive Packet where
  | packet (value : Nat) (enabled : Bool)
  deriving Repr, DecidableEq

inductive RecursiveTree where
  | leaf (value : Nat)
  | node (left right : RecursiveTree)
  deriving Repr

inductive NoLeaf where
  | step (tail : NoLeaf)

inductive DependentPacket where
  | packet (size : Nat) (index : Fin (size + 1))
  deriving Repr

def indexedPacket (packet : Packet) : Nat :=
  let n := match packet with
    | .packet value enabled => if enabled then value + 1 else value
  readIndex n ⟨n, Nat.lt_succ_self n⟩

def indexedTree (tree : RecursiveTree) : Nat :=
  let n := match tree with
    | .leaf value => value
    | .node _ _ => 0
  readIndex n ⟨n, Nat.lt_succ_self n⟩

def indexedNodeOnly (tree : RecursiveTree) : Nat :=
  let n := match tree with
    | .leaf _ => 0
    | .node _ _ => 1
  readIndex n ⟨n, Nat.lt_succ_self n⟩

def indexedDeepNode (tree : RecursiveTree) : Nat :=
  let n := match tree with
    | .node (.node _ _) _ => 1
    | .node _ (.node _ _) => 1
    | _ => 0
  readIndex n ⟨n, Nat.lt_succ_self n⟩

def indexedTreeStable (tree : RecursiveTree) : Nat :=
  let n := match tree with
    | .leaf value => value
    | .node _ _ => 0
  fixedIndex n ⟨n, Nat.lt_succ_self n⟩

def indexedNoLeaf (tree : NoLeaf) : Nat :=
  match tree with
  | .step _ => readIndex 0 ⟨0, Nat.lt_succ_self 0⟩

def indexedDependentPacket (packet : DependentPacket) : Nat :=
  let n := match packet with
    | .packet _ index => index.val
  readIndex n ⟨n, Nat.lt_succ_self n⟩

abbrev AliasedTraffic := Traffic

def indexedTraffic (state : AliasedTraffic) : Nat :=
  let n := match state with
    | .red => 0
    | .amber => 1
    | .green => 2
  readIndex n ⟨n, Nat.lt_succ_self n⟩

def indexedTrafficList (states : List Traffic) : Nat :=
  let n := states.length
  readIndex n ⟨n, Nat.lt_succ_self n⟩

def indexedTrafficStable (state : Traffic) : Nat :=
  let n := match state with
    | .red => 0
    | .amber => 1
    | .green => 2
  fixedIndex n ⟨n, Nat.lt_succ_self n⟩

def indexedPayload (p : Payload) : Nat :=
  let n := match p with
    | .none => 0
    | .item n => n
  readIndex n ⟨n, Nat.lt_succ_self n⟩

abbrev AliasedOptionList := List (Option Nat)
def indexedList (xs : List Nat) : Nat :=
  let n := xs.length
  readIndex n ⟨n, Nat.lt_succ_self n⟩
def indexedOption (x : Option Nat) : Nat :=
  let n := x.getD 0
  readIndex n ⟨n, Nat.lt_succ_self n⟩
def indexedProduct (x : Nat × Bool) : Nat :=
  let n := x.1
  readIndex n ⟨n, Nat.lt_succ_self n⟩
def indexedAlias (xs : AliasedOptionList) : Nat :=
  let n := xs.length
  readIndex n ⟨n, Nat.lt_succ_self n⟩

end FallbackCases
