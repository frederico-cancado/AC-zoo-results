import Init

/-!
# Distinct rotations of an integer word of weight one

This file transcribes the integer-weight step on page 2 of
*Nielsen–Schreier and the axiom of choice over ZF* (preprint v1, 1 December 2026).
The preprint is in the AC-zoo-results repository at commit `5de22fd`.
Here a word of weights is a list of integers. The proof uses prefix cancellation
rather than counting cycles via the gcd. It concludes that two cuts at distinct
positions give different weight words, provided the weights sum to one.

The free-group conjugacy theorem, the selection of the least rotation, and the
decoding into a choice function are separate steps.
-/

namespace ACZoo.NielsenSchreier

/-- Rotate left by cutting at the given position. -/
def rotateAt (weights : List Int) (position : Nat) : List Int :=
  weights.drop position ++ weights.take position

private theorem stripShorterPrefix {left right : List Int}
    (commute : left ++ right = right ++ left)
    (shorter : left.length ≤ right.length) :
    ∃ rest, right = left ++ rest ∧ left ++ rest = rest ++ left := by
  have equalPrefix := congrArg (List.take left.length) commute
  rw [List.take_append_of_le_length (Nat.le_refl left.length), List.take_length,
    List.take_append_of_le_length shorter] at equalPrefix
  have split : right = left ++ right.drop left.length := by
    simpa only [← equalPrefix] using (List.take_append_drop left.length right).symm
  refine ⟨right.drop left.length, split, List.append_cancel_left (as := left) ?_⟩
  -- Work with the two concatenations split at their common prefix.
  calc
    left ++ (left ++ right.drop left.length) = left ++ right :=
      congrArg (left ++ ·) split.symm
    _ = right ++ left := commute
    _ = (left ++ right.drop left.length) ++ left := congrArg (· ++ left) split
    _ = left ++ (right.drop left.length ++ left) := List.append_assoc _ _ _

private theorem positive_add_iff {a b : Int} (same : 0 < a ↔ 0 < b) :
    0 < a ↔ 0 < a + b := by
  constructor
  · intro positive
    have other := same.mp positive
    omega
  · intro positiveSum
    by_cases positive : 0 < a
    · exact positive
    · have other : ¬ 0 < b := fun hb => positive (same.mpr hb)
      omega

/-- Two nonempty commuting integer words have positive sums simultaneously. -/
private theorem samePositivity (left right : List Int)
    (leftNonempty : left ≠ []) (rightNonempty : right ≠ [])
    (commute : left ++ right = right ++ left) :
    0 < left.sum ↔ 0 < right.sum := by
  by_cases shorter : left.length ≤ right.length
  · obtain ⟨rest, split, restCommutes⟩ := stripShorterPrefix commute shorter
    by_cases empty : rest = []
    · simp only [empty, List.append_nil] at split
      rw [split]
    · have decrease : left.length + rest.length < left.length + right.length := by
        have pos := List.length_pos_iff.mpr leftNonempty
        rw [split, List.length_append]
        omega
      rw [split, List.sum_append]
      exact positive_add_iff (samePositivity left rest leftNonempty empty restCommutes)
  · obtain ⟨rest, split, restCommutes⟩ :=
      stripShorterPrefix commute.symm (by omega : right.length ≤ left.length)
    by_cases empty : rest = []
    · simp only [empty, List.append_nil] at split
      rw [split]
    · have decrease : right.length + rest.length < left.length + right.length := by
        have pos := List.length_pos_iff.mpr rightNonempty
        rw [split, List.length_append]
        omega
      rw [split, List.sum_append]
      exact (positive_add_iff (samePositivity right rest rightNonempty empty restCommutes)).symm
termination_by left.length + right.length

/-- A cut into two nonempty pieces of a word of weight one changes the weight word. -/
theorem sumOne_append_ne_swap {left right : List Int}
    (leftNonempty : left ≠ []) (rightNonempty : right ≠ [])
    (total : (left ++ right).sum = 1) :
    left ++ right ≠ right ++ left := by
  intro commute
  have same := samePositivity left right leftNonempty rightNonempty commute
  rw [List.sum_append] at total
  by_cases positive : 0 < left.sum
  · have other := same.mp positive
    omega
  · have other : ¬ 0 < right.sum := fun h => positive (same.mpr h)
    omega

private theorem rotateAt_length_append (left right : List Int) :
    rotateAt (left ++ right) left.length = right ++ left := by
  rw [rotateAt, List.drop_append_of_le_length (Nat.le_refl left.length),
    List.take_append_of_le_length (Nat.le_refl left.length),
    List.drop_eq_nil_of_le (Nat.le_refl left.length), List.take_length, List.nil_append]

private theorem rotateAt_ne_of_lt {weights : List Int} {i j : Nat}
    (ordered : i < j) (within : j < weights.length)
    (total : weights.sum = 1) :
    rotateAt weights i ≠ rotateAt weights j := by
  let before := weights.take i
  let between := (weights.drop i).take (j - i)
  let after := (weights.drop i).drop (j - i)
  have beforeLength : before.length = i := by
    simp [before, Nat.min_eq_left (by omega : i ≤ weights.length)]
  have withinTail : j - i ≤ (weights.drop i).length := by
    rw [List.length_drop]
    omega
  have betweenLength : between.length = j - i := by
    rw [show between = (weights.drop i).take (j - i) from rfl, List.length_take,
      Nat.min_eq_left withinTail]
  have prefixLength : (before ++ between).length = j := by
    rw [List.length_append, beforeLength, betweenLength]
    omega
  have afterLength : after.length = weights.length - j := by
    simp only [after, List.length_drop]
    omega
  have split : before ++ (between ++ after) = weights := by
    dsimp [before, between, after]
    rw [List.take_append_drop, List.take_append_drop]
  have firstRotation : rotateAt weights i = between ++ (after ++ before) := by
    calc
      rotateAt weights i = rotateAt (before ++ (between ++ after)) before.length := by
        rw [split, beforeLength]
      _ = (between ++ after) ++ before := rotateAt_length_append _ _
      _ = between ++ (after ++ before) := List.append_assoc _ _ _
  have secondRotation : rotateAt weights j = (after ++ before) ++ between := by
    calc
      rotateAt weights j = rotateAt ((before ++ between) ++ after) (before ++ between).length := by
        rw [List.append_assoc, split, prefixLength]
      _ = after ++ (before ++ between) := rotateAt_length_append _ _
      _ = (after ++ before) ++ between := (List.append_assoc _ _ _).symm
  have rotatedTotal : (between ++ (after ++ before)).sum = 1 := by
    rw [← split] at total
    simp only [List.sum_append] at total ⊢
    omega
  have betweenNonempty : between ≠ [] := by
    apply List.length_pos_iff.mp
    omega
  have outsideNonempty : after ++ before ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_append]
    omega
  rw [firstRotation, secondRotation]
  exact sumOne_append_ne_swap betweenNonempty outsideNonempty rotatedTotal

/-- In a finite integer word with sum one, different cuts yield different rotations. -/
theorem sumOne_rotationsDistinct {weights : List Int} (total : weights.sum = 1)
    {i j : Fin weights.length} (different : i ≠ j) :
    rotateAt weights i.val ≠ rotateAt weights j.val := by
  rcases Nat.lt_trichotomy i.val j.val with less | equal | greater
  · exact rotateAt_ne_of_lt less j.isLt total
  · exact (different (Fin.ext equal)).elim
  · exact (rotateAt_ne_of_lt greater i.isLt total).symm

#print axioms sumOne_append_ne_swap
#print axioms sumOne_rotationsDistinct

end ACZoo.NielsenSchreier
