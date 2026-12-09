import Init

/-!
# Free reduction and cyclically reduced conjugacy

The signed-word argument on page 2 of Frederico Cançado's *Nielsen–Schreier
and the axiom of choice over ZF* (preprint v1, 2026-12-01). The alphabet has a
letter inverse, represented for signed generators by flipping the sign.
-/

namespace ACZoo.NielsenSchreier.FreeWord

universe u

abbrev SignedLetter (Generator : Type u) := Generator × Bool

def SignedLetter.inverse {Generator : Type u} (letter : SignedLetter Generator) :
    SignedLetter Generator :=
  (letter.1, !letter.2)

theorem SignedLetter.inverse_inverse {Generator : Type u} (letter : SignedLetter Generator) :
    letter.inverse.inverse = letter := by
  obtain ⟨generator, sign⟩ := letter
  cases sign <;> rfl

theorem SignedLetter.inverse_ne_self {Generator : Type u} (letter : SignedLetter Generator) :
    letter.inverse ≠ letter := by
  obtain ⟨generator, sign⟩ := letter
  cases sign <;> simp [inverse]

variable {Letter : Type u} (inv : Letter → Letter)

/-- Inversion of a formal word reverses its letters and inverts each of them. -/
def inverseWord (word : List Letter) : List Letter := word.reverse.map inv

@[simp] theorem inverseWord_nil : inverseWord inv [] = [] := rfl

@[simp] theorem inverseWord_singleton (a : Letter) : inverseWord inv [a] = [inv a] := rfl

theorem inverseWord_append (left right : List Letter) :
    inverseWord inv (left ++ right) = inverseWord inv right ++ inverseWord inv left := by
  simp [inverseWord, List.reverse_append]

/-- No two consecutive letters cancel. -/
def Reduced : List Letter → Prop
  | a :: b :: rest => inv a ≠ b ∧ Reduced (b :: rest)
  | _ => True

theorem reduced_tail {a : Letter} {word : List Letter} (h : Reduced inv (a :: word)) :
    Reduced inv word := by
  cases word with
  | nil => trivial
  | cons b rest => exact h.2

/-- The single pair of letters where two lists are concatenated does not cancel. -/
def Apart (left right : List Letter) : Prop :=
  ∀ a b, left.getLast? = some a → right.head? = some b → inv a ≠ b

theorem reduced_append_iff (left right : List Letter) :
    Reduced inv (left ++ right) ↔ Reduced inv left ∧ Reduced inv right ∧ Apart inv left right := by
  induction left with
  | nil => simp [Reduced, Apart]
  | cons a left ih =>
    cases left with
    | nil =>
      cases right with
      | nil => simp [Reduced, Apart]
      | cons b right => simp [Reduced, Apart, and_comm]
    | cons b left =>
      have hApart : Apart inv (a :: b :: left) right ↔ Apart inv (b :: left) right := by
        simp [Apart]
      rw [hApart]
      change (inv a ≠ b ∧ Reduced inv ((b :: left) ++ right)) ↔
        (inv a ≠ b ∧ Reduced inv (b :: left)) ∧ Reduced inv right ∧ Apart inv (b :: left) right
      rw [ih, and_assoc]

theorem reduced_head_of_append {left right : List Letter} (h : Reduced inv (left ++ right)) :
    Reduced inv left := ((reduced_append_iff inv left right).mp h).1

theorem reduced_end_of_append {left right : List Letter} (h : Reduced inv (left ++ right)) :
    Reduced inv right := ((reduced_append_iff inv left right).mp h).2.1

theorem reduced_inverse (involutive : ∀ a, inv (inv a) = a) {word : List Letter}
    (h : Reduced inv word) : Reduced inv (inverseWord inv word) := by
  induction word with
  | nil => trivial
  | cons a word ih =>
    have hTail := ih (reduced_tail inv h)
    rw [show a :: word = [a] ++ word from rfl, inverseWord_append, inverseWord_singleton]
    refine (reduced_append_iff inv _ _).mpr ⟨hTail, trivial, ?_⟩
    cases word with
    | nil => simp [Apart]
    | cons b word =>
      intro x y hx hy hCancel
      have hx' : inv b = x := by
        simpa [inverseWord, List.getLast?_map] using hx
      have hy' : inv a = y := by simpa using hy
      rw [← hx', ← hy', involutive] at hCancel
      exact h.1 hCancel.symm

section Normalize

variable [DecidableEq Letter]

private def prependReducing (a : Letter) : List Letter → List Letter
  | [] => [a]
  | b :: tail => if inv a = b then tail else a :: b :: tail

/-- Right-to-left free reduction. The accumulator is always reduced. -/
def normalize (word : List Letter) : List Letter := word.foldr (prependReducing inv) []

@[simp] theorem normalize_nil : normalize inv [] = [] := rfl

private theorem normalize_cons (a : Letter) (word : List Letter) :
    normalize inv (a :: word) = prependReducing inv a (normalize inv word) := rfl

private theorem prepend_reduced {a : Letter} {word : List Letter} (h : Reduced inv word) :
    Reduced inv (prependReducing inv a word) := by
  cases word with
  | nil => trivial
  | cons b tail =>
    by_cases cancel : inv a = b
    · rw [prependReducing, ite_eq_left cancel]
      exact reduced_tail inv h
    · rw [prependReducing, ite_eq_right cancel]
      exact ⟨cancel, h⟩

theorem normalize_reduced (word : List Letter) : Reduced inv (normalize inv word) := by
  induction word with
  | nil => trivial
  | cons a word ih => exact prepend_reduced inv ih

theorem normalize_eq_of_reduced {word : List Letter} (h : Reduced inv word) :
    normalize inv word = word := by
  induction word with
  | nil => rfl
  | cons a word ih =>
    rw [normalize_cons, ih (reduced_tail inv h)]
    cases word with
    | nil => rfl
    | cons b word => exact ite_eq_right h.1

private theorem prepend_cancel (involutive : ∀ a, inv (inv a) = a)
    (a : Letter) {word : List Letter} (h : Reduced inv word) :
    prependReducing inv a (prependReducing inv (inv a) word) = word := by
  cases word with
  | nil => simp [prependReducing]
  | cons b word =>
    by_cases cancel : a = b
    · subst b
      rw [prependReducing, ite_eq_left (involutive a)]
      cases word with
      | nil => rfl
      | cons c word => exact ite_eq_right h.1
    · rw [prependReducing, ite_eq_right (fun hc => cancel ((involutive a).symm.trans hc))]
      simp [prependReducing]

private theorem normalize_prepend_congr {left right : List Letter}
    (h : normalize inv left = normalize inv right) (before : List Letter) :
    normalize inv (before ++ left) = normalize inv (before ++ right) := by
  induction before with
  | nil => exact h
  | cons a before ih => simp only [List.cons_append, normalize_cons, ih]

theorem normalize_delete (involutive : ∀ a, inv (inv a) = a)
    (before : List Letter) (a : Letter) (suffix : List Letter) :
    normalize inv (before ++ a :: inv a :: suffix) = normalize inv (before ++ suffix) := by
  apply normalize_prepend_congr inv _ before
  exact prepend_cancel inv involutive a (normalize_reduced inv suffix)

end Normalize

/-- Word equivalence generated by inserting or deleting adjacent inverse letters. -/
inductive Equivalent : List Letter → List Letter → Prop where
  | refl (word) : Equivalent word word
  | delete (before : List Letter) (a : Letter) (suffix : List Letter) :
      Equivalent (before ++ a :: inv a :: suffix) (before ++ suffix)
  | symm {left right} : Equivalent left right → Equivalent right left
  | trans {left mid right} : Equivalent left mid → Equivalent mid right → Equivalent left right

theorem equivalent_prepend {left right : List Letter} (h : Equivalent inv left right)
    (before : List Letter) : Equivalent inv (before ++ left) (before ++ right) := by
  induction h with
  | refl => exact .refl _
  | delete start a suffix =>
    simpa only [List.append_assoc] using Equivalent.delete (inv := inv) (before ++ start) a suffix
  | symm _ ih => exact .symm ih
  | trans _ _ ihLeft ihRight => exact .trans ihLeft ihRight

theorem equivalent_append {left right : List Letter} (h : Equivalent inv left right)
    (suffix : List Letter) : Equivalent inv (left ++ suffix) (right ++ suffix) := by
  induction h with
  | refl => exact .refl _
  | delete before a after =>
    simpa only [List.append_assoc, List.cons_append] using
      Equivalent.delete (inv := inv) before a (after ++ suffix)
  | symm _ ih => exact .symm ih
  | trans _ _ ihLeft ihRight => exact .trans ihLeft ihRight

theorem equivalent_inverse (involutive : ∀ a, inv (inv a) = a) {left right : List Letter}
    (h : Equivalent inv left right) : Equivalent inv (inverseWord inv left) (inverseWord inv right) := by
  induction h with
  | refl => exact .refl _
  | delete before a suffix =>
    rw [inverseWord_append, inverseWord_append,
      show a :: inv a :: suffix = [a, inv a] ++ suffix from rfl, inverseWord_append]
    have inversePair : inverseWord inv [a, inv a] = [a, inv a] := by
      simp [inverseWord, involutive]
    rw [inversePair, List.append_assoc]
    exact .delete _ _ _
  | symm _ ih => exact .symm ih
  | trans _ _ ihLeft ihRight => exact .trans ihLeft ihRight

theorem equivalent_normalize [DecidableEq Letter] (word : List Letter) :
    Equivalent inv word (normalize inv word) := by
  induction word with
  | nil => exact .refl _
  | cons a word ih =>
    have first : Equivalent inv (a :: word) (a :: normalize inv word) :=
      equivalent_prepend inv ih [a]
    rw [normalize_cons]
    refine .trans first ?_
    cases shape : normalize inv word with
    | nil => exact .refl _
    | cons b tail =>
      by_cases cancel : inv a = b
      · rw [← cancel, prependReducing, ite_eq_left rfl]
        exact .delete [] a tail
      · rw [prependReducing, ite_eq_right cancel]
        exact .refl _

theorem equivalent_iff_normalize_eq [DecidableEq Letter] (involutive : ∀ a, inv (inv a) = a)
    (left right : List Letter) : Equivalent inv left right ↔ normalize inv left = normalize inv right := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | delete before a suffix => exact normalize_delete inv involutive before a suffix
    | symm _ ih => exact ih.symm
    | trans _ _ ihLeft ihRight => exact ihLeft.trans ihRight
  · intro h
    exact .trans (equivalent_normalize inv left) (.symm (h ▸ equivalent_normalize inv right))

/-- The output of cutting the original word in two and swapping the parts. -/
def Rotation (original rotated : List Letter) : Prop :=
  ∃ before after, before ++ after = original ∧ after ++ before = rotated

theorem rotation_refl (word : List Letter) : Rotation word word :=
  ⟨[], word, rfl, List.append_nil word⟩

theorem rotation_symm {first second : List Letter} (h : Rotation first second) :
    Rotation second first := by
  obtain ⟨before, after, firstShape, secondShape⟩ := h
  exact ⟨after, before, secondShape, firstShape⟩

theorem rotation_trans {first second third : List Letter} (h12 : Rotation first second)
    (h23 : Rotation second third) : Rotation first third := by
  obtain ⟨before, after, hFirst, hSecond⟩ := h12
  obtain ⟨left, right, hSecond', hThird⟩ := h23
  rcases List.append_eq_append_iff.mp (hSecond.trans hSecond'.symm) with
    ⟨middle, hLeft, hBefore⟩ | ⟨middle, hAfter, hRight⟩
  · refine ⟨middle, right ++ after, ?_, ?_⟩
    · rw [← hFirst, hBefore, List.append_assoc]
    · rw [← hThird, hLeft, List.append_assoc]
  · refine ⟨before ++ left, middle, ?_, ?_⟩
    · rw [← hFirst, hAfter, List.append_assoc]
    · rw [← hThird, hRight, List.append_assoc]

theorem rotation_iff_cut {word rotated : List Letter} (nonempty : word ≠ []) :
    Rotation word rotated ↔ ∃ cut < word.length, rotated = word.drop cut ++ word.take cut := by
  constructor
  · rintro ⟨before, after, rfl, rfl⟩
    by_cases atEnd : after = []
    · subst after
      simp only [List.append_nil, List.nil_append] at nonempty ⊢
      exact ⟨0, List.length_pos_iff.mpr nonempty, by simp⟩
    · have pos := List.length_pos_iff.mpr atEnd
      refine ⟨before.length, by simp only [List.length_append]; omega, ?_⟩
      simp
  · rintro ⟨cut, _, rfl⟩
    exact ⟨word.take cut, word.drop cut, List.take_append_drop cut word, rfl⟩

/-- A cyclic word is reduced at every cut, including the cut at its closing edge. -/
def CyclicallyReduced (word : List Letter) : Prop :=
  ∀ rotated, Rotation word rotated → Reduced inv rotated

theorem cyclicallyReduced_reduced {word : List Letter} (h : CyclicallyReduced inv word) :
    Reduced inv word := h word (rotation_refl word)

theorem cyclicallyReduced_rotation {word rotated : List Letter} (h : CyclicallyReduced inv word)
    (rotate : Rotation word rotated) : CyclicallyReduced inv rotated :=
  fun third hThird => h third (rotation_trans rotate hThird)

/-- Equivalence with the ordinary endpoint condition for a cyclically reduced word. -/
theorem cyclicallyReduced_iff_reduced_apart (fixedFree : ∀ a, inv a ≠ a) (word : List Letter) :
    CyclicallyReduced inv word ↔ Reduced inv word ∧ Apart inv word word := by
  constructor
  · intro cyc
    refine ⟨cyclicallyReduced_reduced inv cyc, ?_⟩
    intro last first hLast hFirst
    obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp hFirst
    cases tail with
    | nil =>
      have eq : first = last := Option.some.inj hLast
      exact eq ▸ fixedFree first
    | cons b tail =>
      have rotated := cyc ((b :: tail) ++ [first]) ⟨[first], b :: tail, rfl, rfl⟩
      have close := ((reduced_append_iff inv _ _).mp rotated).2.2
      exact close last first (by simpa using hLast) rfl
  · rintro ⟨red, close⟩ rotated ⟨before, after, rfl, rfl⟩
    obtain ⟨hBefore, hAfter, _⟩ := (reduced_append_iff inv before after).mp red
    refine (reduced_append_iff inv after before).mpr ⟨hAfter, hBefore, ?_⟩
    intro a b hLast hFirst
    exact close a b (by simp [List.getLast?_append, hLast]) (by simp [List.head?_append, hFirst])

private theorem inverseWord_inverse (involutive : ∀ a, inv (inv a) = a) (word : List Letter) :
    inverseWord inv (inverseWord inv word) = word := by
  unfold inverseWord
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  simp [Function.comp_def, involutive]

theorem equivalent_append_inverse (word : List Letter) :
    Equivalent inv (word ++ inverseWord inv word) [] := by
  induction word with
  | nil => exact .refl _
  | cons a word ih =>
    rw [show a :: word = [a] ++ word from rfl, inverseWord_append, inverseWord_singleton,
      List.append_assoc [a] word _, ← List.append_assoc word _ _]
    have strip : Equivalent inv (word ++ inverseWord inv word ++ [inv a]) [inv a] :=
      equivalent_append inv ih [inv a]
    exact .trans (equivalent_prepend inv strip [a]) (.delete [] a [])

/-- The raw spelling of the formal conjugate of `word` by `conjugator`. -/
def conjugateSpelling (conjugator word : List Letter) : List Letter :=
  conjugator ++ word ++ inverseWord inv conjugator

/-- Conjugacy in the free-word presentation by adjacent inverse cancellation. -/
def Conjugate (word other : List Letter) : Prop :=
  ∃ conjugator, Equivalent inv (conjugateSpelling inv conjugator word) other

theorem conjugateSpelling_append (first second word : List Letter) :
    conjugateSpelling inv (first ++ second) word =
      conjugateSpelling inv first (conjugateSpelling inv second word) := by
  simp [conjugateSpelling, inverseWord_append, List.append_assoc]

theorem conjugateSpelling_congr {left right : List Letter}
    (h : Equivalent inv left right) (conjugator : List Letter) :
    Equivalent inv (conjugateSpelling inv conjugator left) (conjugateSpelling inv conjugator right) :=
  equivalent_append inv (equivalent_prepend inv h conjugator) (inverseWord inv conjugator)

theorem conjugate_trans {word mid other : List Letter} (first : Conjugate inv word mid)
    (second : Conjugate inv mid other) : Conjugate inv word other := by
  obtain ⟨p, hp⟩ := first
  obtain ⟨q, hq⟩ := second
  exact ⟨q ++ p, conjugateSpelling_append inv q p word ▸
    Equivalent.trans (conjugateSpelling_congr inv hp q) hq⟩

theorem conjugate_symm (involutive : ∀ a, inv (inv a) = a) {word other : List Letter}
    (h : Conjugate inv word other) : Conjugate inv other word := by
  obtain ⟨conjugator, ends⟩ := h
  refine ⟨inverseWord inv conjugator, .trans (.symm (conjugateSpelling_congr inv ends _)) ?_⟩
  rw [← conjugateSpelling_append]
  have cancel : Equivalent inv (inverseWord inv conjugator ++ conjugator) [] := by
    simpa only [inverseWord_inverse inv involutive] using
      equivalent_append_inverse inv (inverseWord inv conjugator)
  have hWord := equivalent_append inv cancel word
  have hInv := equivalent_inverse inv involutive cancel
  simpa only [conjugateSpelling, inverseWord_nil, List.nil_append, List.append_nil] using
    Equivalent.trans (equivalent_append inv hWord (inverseWord inv (inverseWord inv conjugator ++ conjugator)))
      (equivalent_prepend inv hInv word)

theorem conjugate_of_rotation (involutive : ∀ a, inv (inv a) = a) {word other : List Letter}
    (h : Rotation word other) : Conjugate inv word other := by
  obtain ⟨before, after, rfl, rfl⟩ := h
  refine ⟨inverseWord inv before, ?_⟩
  have cancel := equivalent_append_inverse inv (inverseWord inv before)
  rw [inverseWord_inverse inv involutive] at cancel
  simpa [conjugateSpelling, inverseWord_inverse inv involutive, List.append_assoc] using
    equivalent_append inv (equivalent_append inv cancel after) before

private theorem append_head_some {word : List Letter} (nonempty : word ≠ []) :
    ∃ first, word.head? = some first := by
  cases word with
  | nil => exact (nonempty rfl).elim
  | cons a tail => exact ⟨a, rfl⟩

private theorem append_last_some {word : List Letter} (nonempty : word ≠ []) :
    ∃ last, word.getLast? = some last := by
  have hReverse : word.reverse ≠ [] := fun h => nonempty (List.reverse_eq_nil_iff.mp h)
  simpa only [List.head?_reverse] using append_head_some hReverse

private theorem reduce_conjugate_left (a : Letter) (tail : List Letter) :
    Equivalent inv (conjugateSpelling inv [a] (inv a :: tail)) (tail ++ [inv a]) := by
  exact .delete [] a (tail ++ [inv a])

private theorem reduce_conjugate_right (a : Letter) (before : List Letter) :
    Equivalent inv (conjugateSpelling inv [a] (before ++ [a])) ([a] ++ before) := by
  simpa [conjugateSpelling, List.append_assoc] using
    Equivalent.delete (inv := inv) ([a] ++ before) a []

private theorem no_contact_not_cyclicallyReduced [DecidableEq Letter]
    (involutive : ∀ a, inv (inv a) = a) (fixedFree : ∀ a, inv a ≠ a)
    {conjugator word : List Letter} {a first last : Letter}
    (conjugatorReduced : Reduced inv conjugator) (wordReduced : Reduced inv word)
    (conjugatorLast : conjugator.getLast? = some a)
    (wordFirst : word.head? = some first) (wordLast : word.getLast? = some last)
    (notLeft : inv a ≠ first) (notRight : inv last ≠ inv a) {other : List Letter}
    (ends : Equivalent inv (conjugateSpelling inv conjugator word) other)
    (cyclicOther : CyclicallyReduced inv other) : False := by
  have inverseFirst : (inverseWord inv conjugator).head? = some (inv a) := by
    simp [inverseWord, List.head?_reverse, conjugatorLast]
  have leftReduced : Reduced inv (conjugator ++ word) := by
    refine (reduced_append_iff inv _ _).mpr ⟨conjugatorReduced, wordReduced, ?_⟩
    intro x y hx hy
    rw [conjugatorLast] at hx
    rw [wordFirst] at hy
    simpa [← Option.some.inj hx, ← Option.some.inj hy] using notLeft
  have fullReduced : Reduced inv (conjugateSpelling inv conjugator word) := by
    refine (reduced_append_iff inv _ _).mpr
      ⟨leftReduced, reduced_inverse inv involutive conjugatorReduced, ?_⟩
    intro x y hx hy
    rw [List.getLast?_append, wordLast] at hx
    rw [inverseFirst] at hy
    have hx' : last = x := Option.some.inj hx
    simpa [← hx', ← Option.some.inj hy] using notRight
  have otherShape := (equivalent_iff_normalize_eq inv involutive _ _).mp ends
  rw [normalize_eq_of_reduced inv fullReduced,
    normalize_eq_of_reduced inv (cyclicallyReduced_reduced inv cyclicOther)] at otherShape
  have conjugatorNonempty : conjugator ≠ [] := fun h => by simp [h] at conjugatorLast
  obtain ⟨x, hx⟩ := append_head_some conjugatorNonempty
  have inverseLast : (inverseWord inv conjugator).getLast? = some (inv x) := by
    simp [inverseWord, hx]
  have oHead : other.head? = some x := by
    simp [← otherShape, conjugateSpelling, List.head?_append, hx]
  have oLast : other.getLast? = some (inv x) := by
    simp [← otherShape, conjugateSpelling, List.getLast?_append, inverseLast]
  have close := ((cyclicallyReduced_iff_reduced_apart inv fixedFree other).mp cyclicOther).2
  exact close _ _ oLast oHead (involutive x)

private theorem rotation_of_reduced_conjugator [DecidableEq Letter]
    (involutive : ∀ a, inv (inv a) = a) (fixedFree : ∀ a, inv a ≠ a)
    (conjugator : List Letter) (conjugatorReduced : Reduced inv conjugator)
    {word other : List Letter} (nonempty : word ≠ [])
    (cyclicWord : CyclicallyReduced inv word) (cyclicOther : CyclicallyReduced inv other)
    (ends : Equivalent inv (conjugateSpelling inv conjugator word) other) : Rotation word other := by
  by_cases empty : conjugator = []
  · subst conjugator
    have same := (equivalent_iff_normalize_eq inv involutive _ _).mp ends
    have left : conjugateSpelling inv [] word = word := by simp [conjugateSpelling]
    rw [left, normalize_eq_of_reduced inv (cyclicallyReduced_reduced inv cyclicWord),
      normalize_eq_of_reduced inv (cyclicallyReduced_reduced inv cyclicOther)] at same
    exact same ▸ rotation_refl word
  · obtain ⟨a, hConjugatorLast⟩ := append_last_some empty
    obtain ⟨shorter, shape⟩ := List.getLast?_eq_some_iff.mp hConjugatorLast
    obtain ⟨first, hFirst⟩ := append_head_some nonempty
    obtain ⟨last, hLast⟩ := append_last_some nonempty
    have hShorter := reduced_head_of_append inv (shape ▸ conjugatorReduced)
    have expand : Equivalent inv (conjugateSpelling inv shorter (conjugateSpelling inv [a] word)) other := by
      rw [← conjugateSpelling_append, ← shape]
      exact ends
    have decrease : shorter.length < conjugator.length := by simp [shape]
    by_cases leftContact : inv a = first
    · obtain ⟨tail, cut⟩ := List.head?_eq_some_iff.mp hFirst
      have rotated : Rotation word (tail ++ [inv a]) := ⟨[inv a], tail, by simp [cut, leftContact], rfl⟩
      have cancel : Equivalent inv (conjugateSpelling inv [a] word) (tail ++ [inv a]) := by
        rw [cut, ← leftContact]
        exact reduce_conjugate_left inv a tail
      have hCyclic := cyclicallyReduced_rotation inv cyclicWord rotated
      have hEnds := Equivalent.trans (.symm (conjugateSpelling_congr inv cancel shorter)) expand
      exact rotation_trans rotated (rotation_of_reduced_conjugator involutive fixedFree shorter
        hShorter (by simp) hCyclic cyclicOther hEnds)
    · by_cases rightContact : inv last = inv a
      · have lastEq : last = a := by simpa [involutive] using congrArg inv rightContact
        obtain ⟨before, cut⟩ := List.getLast?_eq_some_iff.mp hLast
        have rotated : Rotation word ([a] ++ before) := ⟨before, [a], by simp [cut, lastEq], rfl⟩
        have cancel : Equivalent inv (conjugateSpelling inv [a] word) ([a] ++ before) := by
          rw [cut, lastEq]
          exact reduce_conjugate_right inv a before
        have hCyclic := cyclicallyReduced_rotation inv cyclicWord rotated
        have hEnds := Equivalent.trans (.symm (conjugateSpelling_congr inv cancel shorter)) expand
        exact rotation_trans rotated (rotation_of_reduced_conjugator involutive fixedFree shorter
          hShorter (by simp) hCyclic cyclicOther hEnds)
      · exact (no_contact_not_cyclicallyReduced inv involutive fixedFree conjugatorReduced
          (cyclicallyReduced_reduced inv cyclicWord) hConjugatorLast hFirst hLast
          leftContact rightContact ends cyclicOther).elim
termination_by conjugator.length

/-- Nonempty cyclically reduced representatives of a conjugacy class are exactly its rotations. -/
theorem conjugate_iff_rotation [DecidableEq Letter] (involutive : ∀ a, inv (inv a) = a)
    (fixedFree : ∀ a, inv a ≠ a) {word other : List Letter} (nonempty : word ≠ [])
    (cyclicWord : CyclicallyReduced inv word) (cyclicOther : CyclicallyReduced inv other) :
    Conjugate inv word other ↔ Rotation word other := by
  refine ⟨?_, conjugate_of_rotation inv involutive⟩
  rintro ⟨conjugator, ends⟩
  have normal := equivalent_normalize inv conjugator
  have equivalent : Equivalent inv (conjugateSpelling inv conjugator word)
      (conjugateSpelling inv (normalize inv conjugator) word) :=
    .trans (equivalent_append inv (equivalent_append inv normal word) (inverseWord inv conjugator))
      (equivalent_prepend inv (equivalent_inverse inv involutive normal) (normalize inv conjugator ++ word))
  exact rotation_of_reduced_conjugator inv involutive fixedFree (normalize inv conjugator)
    (normalize_reduced inv conjugator) nonempty cyclicWord cyclicOther (.trans (.symm equivalent) ends)

private theorem conjugate_peel (involutive : ∀ a, inv (inv a) = a)
    (a : Letter) (word : List Letter) : Conjugate inv (a :: (word ++ [inv a])) word := by
  refine ⟨[inv a], ?_⟩
  simp only [conjugateSpelling, inverseWord_singleton, involutive,
    List.cons_append, List.append_assoc]
  have removeStart := Equivalent.delete (inv := inv) [] (inv a) (word ++ [inv a, a])
  rw [involutive] at removeStart
  have removeEnd := Equivalent.delete (inv := inv) word (inv a) []
  rw [involutive, List.append_nil] at removeEnd
  exact .trans removeStart removeEnd

private theorem exists_cyclic_of_reduced [DecidableEq Letter] (involutive : ∀ a, inv (inv a) = a)
    (fixedFree : ∀ a, inv a ≠ a) (word : List Letter) (reducedWord : Reduced inv word) :
    ∃ cyclic, CyclicallyReduced inv cyclic ∧ Conjugate inv word cyclic := by
  cases word with
  | nil =>
    exact ⟨[], (cyclicallyReduced_iff_reduced_apart inv fixedFree []).mpr
      ⟨trivial, by simp [Apart]⟩, ⟨[], .refl _⟩⟩
  | cons a tail =>
    cases tail with
    | nil =>
      refine ⟨[a], (cyclicallyReduced_iff_reduced_apart inv fixedFree [a]).mpr ?_, ⟨[], .refl _⟩⟩
      simpa [Apart, Reduced] using fixedFree a
    | cons b tail =>
      obtain ⟨last, hLast⟩ := append_last_some (List.cons_ne_nil b tail)
      by_cases cancels : inv last = a
      · have bend : last = inv a := by simpa only [involutive] using congrArg inv cancels
        obtain ⟨shorter, hTail⟩ := List.getLast?_eq_some_iff.mp hLast
        rw [bend] at hTail
        have reducedTail := reduced_tail inv reducedWord
        rw [hTail] at reducedTail
        have decrease : shorter.length < (a :: b :: tail).length := by
          have len := congrArg List.length hTail
          simp only [List.length_cons, List.length_append] at len ⊢
          omega
        obtain ⟨cyclic, hCyclic, hConj⟩ := exists_cyclic_of_reduced involutive fixedFree shorter
          (reduced_head_of_append inv reducedTail)
        exact ⟨cyclic, hCyclic, conjugate_trans inv (hTail ▸ conjugate_peel inv involutive a shorter) hConj⟩
      · have apart : Apart inv (a :: b :: tail) (a :: b :: tail) := by
          intro x y hx hy
          have xx : last = x := Option.some.inj (hLast.symm.trans hx)
          have yy : a = y := Option.some.inj hy
          simpa [← xx, ← yy] using cancels
        exact ⟨a :: b :: tail, (cyclicallyReduced_iff_reduced_apart inv fixedFree _).mpr
          ⟨reducedWord, apart⟩, ⟨[], by simpa [conjugateSpelling] using
            (Equivalent.refl (inv := inv) (a :: b :: tail))⟩⟩
termination_by word.length

/-- Every word is conjugate to a cyclically reduced word. -/
theorem exists_cyclicallyReduced_conjugate [DecidableEq Letter]
    (involutive : ∀ a, inv (inv a) = a) (fixedFree : ∀ a, inv a ≠ a) (word : List Letter) :
    ∃ cyclic, CyclicallyReduced inv cyclic ∧ Conjugate inv word cyclic := by
  obtain ⟨cyclic, hCyclic, hConj⟩ := exists_cyclic_of_reduced inv involutive fixedFree (normalize inv word)
    (normalize_reduced inv word)
  have reduction : Conjugate inv word (normalize inv word) :=
    ⟨[], by simpa [conjugateSpelling] using equivalent_normalize inv word⟩
  exact ⟨cyclic, hCyclic, conjugate_trans inv reduction hConj⟩

end ACZoo.NielsenSchreier.FreeWord
