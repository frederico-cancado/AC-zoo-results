import Init

/-!
# Distinct rotations of an integer word of weight one

This file transcribes the integer-weight step on page 2 of
*Nielsen–Schreier and the axiom of choice over ZF* (preprint v1, 1 December 2026).
The preprint is in the AC-zoo-results repository at commit `5de22fd`.
Here a word of weights is a list of integers. The proof uses prefix cancellation
rather than counting cycles via the gcd. It concludes that two cuts at distinct
positions give different weight words, provided the weights sum to one.

The second part characterizes the rotation with least weight tuple among the supplied
cyclically reduced representatives. The last part checks the list-level decoding of a
marker word once its reduced form is available.
-/

namespace ACZoo.NielsenSchreier

/-- Rotate left by cutting at the given position. -/
def rotateAt {α : Type u} (word : List α) (position : Nat) : List α :=
  word.drop position ++ word.take position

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

private theorem lexTrichotomy (left right : List Int) :
    left < right ∨ left = right ∨ right < left := by
  induction left generalizing right with
  | nil =>
      cases right with
      | nil => exact Or.inr (Or.inl rfl)
      | cons _ _ => exact Or.inl List.Lex.nil
  | cons a tail ih =>
      cases right with
      | nil => exact Or.inr (Or.inr List.Lex.nil)
      | cons b rest =>
          rcases Int.lt_trichotomy a b with less | equal | greater
          · exact Or.inl (List.Lex.rel less)
          · subst b
            rcases ih rest with less | equal | greater
            · exact Or.inl (List.Lex.cons less)
            · exact Or.inr (Or.inl (congrArg (a :: ·) equal))
            · exact Or.inr (Or.inr (List.Lex.cons greater))
          · exact Or.inr (Or.inr (List.Lex.rel greater))

private theorem exists_leastWeights {α : Type u} (weight : α → Int)
    (head : List α) (tail : List (List α)) :
    ∃ least ∈ head :: tail, ∀ candidate ∈ head :: tail,
      ¬ candidate.map weight < least.map weight := by
  induction tail generalizing head with
  | nil =>
      refine ⟨head, by simp, ?_⟩
      intro candidate member
      simp at member
      subst candidate
      exact List.lex_irrefl Int.lt_irrefl _
  | cons next rest ih =>
      obtain ⟨least, member, minimal⟩ := ih next
      by_cases earlier : head.map weight < least.map weight
      · refine ⟨head, by simp, ?_⟩
        intro candidate candidateMember
        rcases List.mem_cons.mp candidateMember with rfl | inTail
        · exact List.lex_irrefl Int.lt_irrefl _
        · exact fun smaller => minimal candidate inTail (List.lt_trans smaller earlier)
      · refine ⟨least, List.mem_cons_of_mem head member, ?_⟩
        intro candidate candidateMember
        rcases List.mem_cons.mp candidateMember with rfl | inTail
        · exact earlier
        · exact minimal candidate inTail

private theorem map_rotateAt {α : Type u} (weight : α → Int) (word : List α) (cut : Nat) :
    (rotateAt word cut).map weight = rotateAt (word.map weight) cut := by
  simp [rotateAt, List.map_drop, List.map_take]

/-- If the cyclically reduced representatives of a class are exactly the rotations of a
weight-one word, the least weight tuple characterizes exactly one representative. -/
theorem exists_unique_leastRotation {α : Type u} (weight : α → Int)
    (word : List α) (representative : List α → Prop) (total : (word.map weight).sum = 1)
    (isRotation : ∀ w, representative w ↔ ∃ cut < word.length, w = rotateAt word cut) :
    ∃ least : List α,
      (representative least ∧ ∀ w, representative w → ¬ w.map weight < least.map weight) ∧
      ∀ other : List α,
        (representative other ∧ ∀ w, representative w → ¬ w.map weight < other.map weight) →
        other = least := by
  let rotations := (List.range word.length).map (rotateAt word)
  have memRotations (w : List α) : w ∈ rotations ↔ representative w := by
    rw [isRotation]
    exact List.mem_map.trans ⟨fun ⟨cut, mem, eq⟩ => ⟨cut, List.mem_range.mp mem, eq.symm⟩,
      fun ⟨cut, bound, eq⟩ => ⟨cut, List.mem_range.mpr bound, eq.symm⟩⟩
  have wordNonempty : word ≠ [] := by
    rintro rfl
    simp at total
  have hasMember : rotateAt word 0 ∈ rotations :=
    (memRotations _).mpr ((isRotation _).mpr ⟨0, List.length_pos_iff.mpr wordNonempty, rfl⟩)
  obtain ⟨least, member, minimal⟩ : ∃ least ∈ rotations, ∀ w ∈ rotations,
      ¬ w.map weight < least.map weight := by
    cases shape : rotations with
    | nil => simp [shape] at hasMember
    | cons head tail => exact exists_leastWeights weight head tail
  have leastRep := (memRotations least).mp member
  refine ⟨least, ⟨leastRep, fun w h => minimal w ((memRotations w).mpr h)⟩, ?_⟩
  intro other ⟨otherRep, otherMinimal⟩
  have weightEq : other.map weight = least.map weight := by
    rcases lexTrichotomy (other.map weight) (least.map weight) with less | equal | greater
    · exact False.elim (minimal other ((memRotations other).mpr otherRep) less)
    · exact equal
    · exact False.elim (otherMinimal least leastRep greater)
  obtain ⟨i, ib, rfl⟩ := (isRotation other).mp otherRep
  obtain ⟨j, jb, rfl⟩ := (isRotation least).mp leastRep
  rw [map_rotateAt, map_rotateAt] at weightEq
  let i' : Fin (word.map weight).length := ⟨i, by simpa using ib⟩
  let j' : Fin (word.map weight).length := ⟨j, by simpa using jb⟩
  by_cases cutsEqual : i' = j'
  · exact congrArg (rotateAt word) (congrArg Fin.val cutsEqual)
  · exact False.elim (sumOne_rotationsDistinct total cutsEqual weightEq)

/-- The prefix before the middle letter of a reduced marker word. -/
def markerPrefix {α : Type u} (word : List α) : List α :=
  word.take (word.length / 2)

/-- The ambient spelling `v t v⁻¹` determines `v` without the original conjugator. -/
theorem markerPrefix_conjugate {α : Type u} (inverse : α → α) (marker : α)
    (initial : List α) :
    markerPrefix (initial ++ marker :: initial.reverse.map inverse) = initial := by
  have half : (initial ++ marker :: initial.reverse.map inverse).length / 2 = initial.length := by
    simp only [List.length_append, List.length_cons, List.length_map, List.length_reverse]
    omega
  rw [markerPrefix, half, List.take_append_length]

private theorem exists_blockLetter {α : Type u} (coordinate : α → Int) (inBlock : α → Bool)
    (zeroOutside : ∀ letter, inBlock letter = false → coordinate letter = 0)
    {letters : List α} (total : (letters.map coordinate).sum = 1) :
    ∃ letter ∈ letters, inBlock letter := by
  cases outcome : letters.find? inBlock with
  | some letter => exact ⟨letter, List.mem_of_find?_eq_some outcome, List.find?_some outcome⟩
  | none =>
      have allZero : ∀ letter ∈ letters, coordinate letter = 0 := by
        intro letter member
        simpa using zeroOutside letter (by simpa using List.find?_eq_none.mp outcome letter member)
      have sumZero (xs : List α) (h : ∀ letter ∈ xs, coordinate letter = 0) :
          (xs.map coordinate).sum = 0 := by
        induction xs with
        | nil => rfl
        | cons head tail ih =>
            rw [List.map_cons, List.sum_cons, h head (by simp),
              ih (fun letter member => h letter (List.mem_cons_of_mem head member)), Int.zero_add]
      have zero := sumZero letters allZero
      omega

/-- Coordinate one forces a letter from the block. The first such letter is uniquely
determined by the ambient marker word and has the required block tag. -/
theorem decode_marker_letter {α : Type u} (inverse : α → α) (marker : α)
    (coordinate : α → Int) (inBlock : α → Bool)
    (zeroOutside : ∀ letter, inBlock letter = false → coordinate letter = 0)
    {word initial : List α} (spelling : word = initial ++ marker :: initial.reverse.map inverse)
    (total : (initial.map coordinate).sum = 1) :
    ∃ letter, (markerPrefix word).find? inBlock = some letter ∧ inBlock letter ∧ letter ∈ initial := by
  rw [spelling, markerPrefix_conjugate]
  obtain ⟨letter, member, inTag⟩ := exists_blockLetter coordinate inBlock zeroOutside total
  cases outcome : initial.find? inBlock with
  | none => exact False.elim (List.find?_eq_none.mp outcome letter member inTag)
  | some first =>
      exact ⟨first, rfl, List.find?_some outcome, List.mem_of_find?_eq_some outcome⟩

/-- info: 'ACZoo.NielsenSchreier.sumOne_append_ne_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sumOne_append_ne_swap

/-- info: 'ACZoo.NielsenSchreier.sumOne_rotationsDistinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sumOne_rotationsDistinct

/-- info: 'ACZoo.NielsenSchreier.exists_unique_leastRotation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms exists_unique_leastRotation

/-- info: 'ACZoo.NielsenSchreier.markerPrefix_conjugate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms markerPrefix_conjugate

/-- info: 'ACZoo.NielsenSchreier.decode_marker_letter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decode_marker_letter

end ACZoo.NielsenSchreier
