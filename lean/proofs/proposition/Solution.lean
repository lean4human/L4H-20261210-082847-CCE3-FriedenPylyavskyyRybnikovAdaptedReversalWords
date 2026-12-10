-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S1.Words.Permutations.FriedenAdaptedWords

open D5.S1.Words.Permutations.Frieden

private theorem target_step_eq {n : Nat} (p : FriedenReversalTarget.State n)
    (i : Fin (n - 1)) : FriedenReversalTarget.step p i = step p i := rfl

private theorem target_restrictFrom_eq {n : Nat} (S : Finset (Fin n))
    (p : FriedenReversalTarget.State n) (w : FriedenReversalTarget.Word n) :
    FriedenReversalTarget.restrictFrom S p w = restrictFrom S p w := by
  induction w generalizing p with
  | nil => rfl
  | cons i rest ih =>
    simp only [FriedenReversalTarget.restrictFrom, restrictFrom, target_step_eq, ih] <;> rfl

private theorem target_avoidsX_iff {n : Nat} (w : FriedenReversalTarget.Word n) :
    FriedenReversalTarget.AvoidsX w ↔ AvoidsX w := by
  simp only [FriedenReversalTarget.AvoidsX, AvoidsX, FriedenReversalTarget.restrict,
    restrict, target_restrictFrom_eq] <;> rfl

private theorem target_flip_eq {n : Nat} (o : FriedenReversalTarget.Orientation n)
    (i : Fin (n - 1)) : FriedenReversalTarget.flip o i = flip o i := rfl

private theorem target_legal_iff {n : Nat} (o : FriedenReversalTarget.Orientation n)
    (w : FriedenReversalTarget.Word n) : FriedenReversalTarget.Legal o w ↔ Legal o w := by
  induction w generalizing o with
  | nil => rfl
  | cons i rest ih =>
    simp only [FriedenReversalTarget.Legal, Legal, target_flip_eq, ih] <;> rfl

private theorem target_adapted_iff {n : Nat} (w : FriedenReversalTarget.Word n) :
    FriedenReversalTarget.Adapted w ↔ Adapted w := by
  simp only [FriedenReversalTarget.Adapted, Adapted, target_legal_iff]

theorem wishpool_solution : wishpool_target_prop := by
  intro n w hw
  have hred : ReducedReversal w := hw
  have h : AvoidsX w ↔ Adapted w := conjecture410 n w hred
  exact (target_avoidsX_iff w).trans (h.trans (target_adapted_iff w).symm)
