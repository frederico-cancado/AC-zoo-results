import NielsenSchreierSelection

/-!
# Reduced forms of ambient marker conjugates

The decoding step on page 1 of the Nielsen–Schreier preprint removes terminal
signed marker letters from the conjugator. With an integer coordinate that
vanishes on the marker and outside one block, the prefix of the resulting
reduced word identifies a unique first letter in that block.
-/

namespace ACZoo.NielsenSchreier.FreeWord

universe u

variable {Letter : Type u} (inv : Letter → Letter) (marker : Letter)

private theorem is_reduced_marker (involutive : ∀ a, inv (inv a) = a)
    {word : List Letter} (red : Reduced inv word)
    (apart : ∀ a, word.getLast? = some a → a ≠ marker ∧ a ≠ inv marker) :
    Reduced inv (conjugateSpelling inv word [marker]) := by
  have firstContact : Apart inv word [marker] := by
    intro a b ha hb hCancel
    have hb' : marker = b := Option.some.inj hb
    exact (apart a ha).2 (by simpa [← hb', involutive] using congrArg inv hCancel)
  have firstReduced := (reduced_append_iff inv word [marker]).mpr ⟨red, trivial, firstContact⟩
  refine (reduced_append_iff inv _ _).mpr
    ⟨firstReduced, reduced_inverse inv involutive red, ?_⟩
  intro a b ha hb hCancel
  have ha' : marker = a := Option.some.inj (by simpa [List.getLast?_append] using ha)
  have hb' : word.getLast?.map inv = some b := by
    simpa [inverseWord, List.head?_reverse] using hb
  cases hLast : word.getLast? with
  | none => simp [hLast] at hb'
  | some last =>
    have hInv : inv last = b := Option.some.inj (by simpa only [hLast, Option.map_some] using hb')
    have hEq : inv marker = inv last := ha' ▸ hInv ▸ hCancel
    exact (apart last hLast).1 (by simpa [involutive] using (congrArg inv hEq).symm)

private theorem marker_letter_cancels (involutive : ∀ a, inv (inv a) = a) {a : Letter}
    (h : a = marker ∨ a = inv marker) :
    Equivalent inv (conjugateSpelling inv [a] [marker]) [marker] := by
  rcases h with h | h
  · rw [h]
    exact .delete [marker] marker []
  · rw [h, conjugateSpelling, inverseWord_singleton, involutive]
    have main := Equivalent.delete (inv := inv) [] (inv marker) [marker]
    rw [involutive] at main
    exact main

variable [DecidableEq Letter]

private theorem marker_normal_form_reduced (involutive : ∀ a, inv (inv a) = a)
    (coordinate : Letter → Int) (negates : ∀ a, coordinate (inv a) = -coordinate a)
    (markerZero : coordinate marker = 0) (word : List Letter) (red : Reduced inv word) :
    ∃ initial : List Letter,
      normalize inv (conjugateSpelling inv word [marker]) = initial ++ marker :: inverseWord inv initial ∧
      (initial.map coordinate).sum = (word.map coordinate).sum := by
  cases hLast : word.getLast? with
  | none =>
    have noLetter := List.getLast?_eq_none_iff.mp hLast
    subst word
    exact ⟨[], normalize_eq_of_reduced inv (word := [marker]) trivial, rfl⟩
  | some a =>
    by_cases markerEnd : a = marker ∨ a = inv marker
    · obtain ⟨shorter, shape⟩ := List.getLast?_eq_some_iff.mp hLast
      have hShorter := reduced_head_of_append inv (shape ▸ red)
      have decrease : shorter.length < word.length := by simp [shape]
      obtain ⟨initial, hNormal, hWeight⟩ := marker_normal_form_reduced involutive
        coordinate negates markerZero shorter hShorter
      have eqNormal : normalize inv (conjugateSpelling inv word [marker]) =
          normalize inv (conjugateSpelling inv shorter [marker]) := by
        apply (equivalent_iff_normalize_eq inv involutive _ _).mp
        rw [shape, conjugateSpelling_append]
        exact conjugateSpelling_congr inv (marker_letter_cancels inv marker involutive markerEnd) shorter
      have coordinateZero : coordinate a = 0 := by
        rcases markerEnd with h | h
        · exact h ▸ markerZero
        · rw [h, negates, markerZero, Int.neg_zero]
      refine ⟨initial, eqNormal.trans hNormal, ?_⟩
      rw [shape, List.map_append, List.sum_append, hWeight]
      simp [coordinateZero]
    · have apart : ∀ x, word.getLast? = some x → x ≠ marker ∧ x ≠ inv marker := by
        intro x hx
        have eq : a = x := Option.some.inj (hLast.symm.trans hx)
        subst x
        exact ⟨fun h => markerEnd (.inl h), fun h => markerEnd (.inr h)⟩
      refine ⟨word, ?_, rfl⟩
      rw [normalize_eq_of_reduced inv (is_reduced_marker inv marker involutive red apart)]
      simp only [conjugateSpelling, List.append_assoc, List.cons_append, List.nil_append]
termination_by word.length

/-- Stripping terminal markers gives the literal reduced conjugate of a shorter prefix.
The prefix has the same integer coordinate as the original conjugator. -/
theorem marker_normal_form (involutive : ∀ a, inv (inv a) = a)
    (coordinate : Letter → Int) (negates : ∀ a, coordinate (inv a) = -coordinate a)
    (markerZero : coordinate marker = 0) (word : List Letter) :
    ∃ initial : List Letter,
      normalize inv (conjugateSpelling inv word [marker]) = initial ++ marker :: inverseWord inv initial ∧
      (initial.map coordinate).sum = (word.map coordinate).sum := by
  let normal := normalize inv word
  have hEquivalent : Equivalent inv word normal := equivalent_normalize inv word
  have hFull : Equivalent inv (conjugateSpelling inv word [marker]) (conjugateSpelling inv normal [marker]) :=
    .trans (equivalent_append inv (equivalent_append inv hEquivalent [marker]) (inverseWord inv word))
      (equivalent_prepend inv (equivalent_inverse inv involutive hEquivalent) (normal ++ [marker]))
  have normSame := (equivalent_iff_normalize_eq inv involutive _ _).mp hFull
  have weightSame := equivalent_preserves_weight inv coordinate negates hEquivalent
  obtain ⟨initial, hNormal, hWeight⟩ := marker_normal_form_reduced inv marker involutive
    coordinate negates markerZero normal (normalize_reduced inv word)
  exact ⟨initial, normSame.trans hNormal, hWeight.trans weightSame.symm⟩

/-- A weight-one coordinate identifies the first signed block letter in the recovered prefix. -/
theorem marker_decodes_block_letter (involutive : ∀ a, inv (inv a) = a)
    (coordinate : Letter → Int) (negates : ∀ a, coordinate (inv a) = -coordinate a)
    (markerZero : coordinate marker = 0) (inBlock : Letter → Bool)
    (zeroOutside : ∀ letter, inBlock letter = false → coordinate letter = 0)
    (word : List Letter) (one : (word.map coordinate).sum = 1) :
    ∃ letter, (markerPrefix (normalize inv (conjugateSpelling inv word [marker]))).find? inBlock =
      some letter ∧ inBlock letter := by
  obtain ⟨initial, hNormal, hWeight⟩ := marker_normal_form inv marker involutive
    coordinate negates markerZero word
  obtain ⟨letter, eq, tagged, _⟩ := decode_marker_letter inv marker coordinate inBlock zeroOutside
    (word := normalize inv (conjugateSpelling inv word [marker])) (initial := initial)
    hNormal (hWeight.trans one)
  exact ⟨letter, eq, tagged⟩

end ACZoo.NielsenSchreier.FreeWord
