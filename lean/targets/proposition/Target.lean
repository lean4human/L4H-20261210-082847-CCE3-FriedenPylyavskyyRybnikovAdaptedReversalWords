import Mathlib

abbrev FriedenReversalTarget.Word (n : Nat) := List (Fin (n - 1))
abbrev FriedenReversalTarget.State (n : Nat) := Equiv.Perm (Fin n)
abbrev FriedenReversalTarget.Orientation (n : Nat) := Fin (n - 2) → Bool

def FriedenReversalTarget.left {n : Nat} (i : Fin (n - 1)) : Fin n := ⟨i.val, by omega⟩

def FriedenReversalTarget.right {n : Nat} (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, by omega⟩

def FriedenReversalTarget.step {n : Nat} (p : FriedenReversalTarget.State n) (i : Fin (n - 1)) : FriedenReversalTarget.State n :=
  (Equiv.swap (FriedenReversalTarget.left i) (FriedenReversalTarget.right i)).trans p

def FriedenReversalTarget.restrictFrom {n : Nat} (S : Finset (Fin n)) (p : FriedenReversalTarget.State n) : FriedenReversalTarget.Word n → List Nat
  | [] => []
  | i :: rest =>
      let tail := FriedenReversalTarget.restrictFrom S (FriedenReversalTarget.step p i) rest
      if p (FriedenReversalTarget.left i) ∈ S ∧ p (FriedenReversalTarget.right i) ∈ S then
        (((List.finRange n).take i.val).countP (fun j => decide (p j ∈ S)) + 1) :: tail
      else tail

def FriedenReversalTarget.restrict {n : Nat} (w : FriedenReversalTarget.Word n) (S : Finset (Fin n)) : List Nat :=
  FriedenReversalTarget.restrictFrom S (Equiv.refl _) w

def FriedenReversalTarget.forbidden : List (List Nat) :=
  [[1,2,3,2,1,2], [3,2,1,2,3,2], [2,1,2,3,2,1], [2,3,2,1,2,3]]

def FriedenReversalTarget.AvoidsX {n : Nat} (w : FriedenReversalTarget.Word n) : Prop :=
  ∀ S : Finset (Fin n), S.card = 4 → FriedenReversalTarget.restrict w S ∉ FriedenReversalTarget.forbidden

def FriedenReversalTarget.ReducedReversal {n : Nat} (w : FriedenReversalTarget.Word n) : Prop :=
  w.length = n * (n - 1) / 2 ∧ w.foldl FriedenReversalTarget.step (Equiv.refl _) = Fin.revPerm

def FriedenReversalTarget.edgeVisit {n : Nat} (e : Fin (n - 2)) (i : Fin (n - 1)) : Option Bool :=
  if i.val = e.val then some true
  else if i.val = e.val + 1 then some false
  else none

def FriedenReversalTarget.SourceAt {n : Nat} (o : FriedenReversalTarget.Orientation n) (i : Fin (n - 1)) : Prop :=
  ∀ (e : Fin (n - 2)) (tail : Bool), FriedenReversalTarget.edgeVisit e i = some tail → o e = tail

def FriedenReversalTarget.flip {n : Nat} (o : FriedenReversalTarget.Orientation n) (i : Fin (n - 1)) : FriedenReversalTarget.Orientation n :=
  fun e => if (FriedenReversalTarget.edgeVisit e i).isSome then !(o e) else o e

def FriedenReversalTarget.Legal {n : Nat} (o : FriedenReversalTarget.Orientation n) : FriedenReversalTarget.Word n → Prop
  | [] => True
  | i :: rest => FriedenReversalTarget.SourceAt o i ∧ FriedenReversalTarget.Legal (FriedenReversalTarget.flip o i) rest

def FriedenReversalTarget.Adapted {n : Nat} (w : FriedenReversalTarget.Word n) : Prop :=
  ∃ o : FriedenReversalTarget.Orientation n, FriedenReversalTarget.Legal o w

def wishpool_target_prop : Prop :=
  ∀ (n : Nat) (w : FriedenReversalTarget.Word n), FriedenReversalTarget.ReducedReversal w → (FriedenReversalTarget.AvoidsX w ↔ FriedenReversalTarget.Adapted w)
