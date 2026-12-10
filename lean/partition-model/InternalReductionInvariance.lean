import InternalReducedWords

/-!
# Inverse-pair cancellation on internal word codes

On a reduced word, the two cancellation transitions for a letter and its
inverse restore the starting word. The word-fold computation law therefore
identifies the reduction of a word with that of its extension by an
inverse pair.
-/

namespace OAI.PartitionConsistency.InternalReductionInvariance

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices
open InternalWordCodes InternalWordOperations InternalWordReduction InternalReducedWords

variable {M : Type*} (E : M → M → Prop)

theorem no_cancel_of_reduced_append {w alphabet words inverse before letter after : M}
    (hAfter : WordReduced E w alphabet inverse after)
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2)) :
    ¬ ∃ earlier, CancelAt E words alphabet inverse before letter earlier := by
  rintro ⟨earlier, _, last, _, hEarlier, hInverse⟩
  obtain ⟨n, f, k, g, beforePair, next, afterPair, _, edges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp hAppend
  obtain ⟨i, older, n', f', _, prev, beforePair', _, prevEdges⟩ :=
    (realize_wordAppend E ![earlier, last, before] 0 1 2).mp hEarlier
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E beforePair beforePair'
  obtain ⟨k', g', _, afterPair', _, adj⟩ := hAfter
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E afterPair afterPair'
  have hi := (prev i).mpr (.inr rfl)
  have hLast := (prevEdges i last).mpr (.inr ⟨rfl, rfl⟩)
  exact adj i n last letter ((next i).mpr (.inl hi)) ((next n).mpr (.inr rfl)) prev
    ((edges i last).mpr (.inl ⟨hi, hLast⟩)) ((edges n letter).mpr (.inr ⟨rfl, rfl⟩)) hInverse

/-- Processing a letter and its inverse restores any reduced stack. -/
theorem cancellationStep_inverse_pair (model : Models E ZF)
    {w alphabet words inverse before a b middle after : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ x y, EdgeSpec E inverse x y → EdgeSpec E inverse y x)
    (ha : E a alphabet) (hb : E b alphabet) (hab : EdgeSpec E inverse a b)
    (hReduced : WordReduced E w alphabet inverse before)
    (hFirst : CancellationStep E words alphabet inverse before a middle)
    (hSecond : CancellationStep E words alphabet inverse middle b after) : after = before := by
  have hBefore := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords before).mpr
    (wordReduced_code E hReduced)
  obtain ⟨hMiddle, step⟩ := hFirst
  obtain ⟨result, _, unique⟩ := existsUnique_cancellationStep (inverse := inverse)
    E model hOmega hWords hMiddle hb
  have returns : CancellationStep E words alphabet inverse middle b before := by
    rcases step with ⟨_, last, _, hAppend, hInv⟩ | ⟨_, hAppend⟩
    · have total := ((realize_functionOn E ![inverse, alphabet] 0 1).mp
        ((realize_mapsTo E ![inverse, alphabet, alphabet] 0 1 2).mp hMap).1).2
      obtain ⟨c, _, hUnique⟩ := total a ha
      have eq : last = b := (hUnique last (hSymm last a hInv)).trans (hUnique b hab).symm
      subst last
      exact ⟨hBefore, .inr ⟨no_cancel_of_reduced_append E hReduced hAppend, hAppend⟩⟩
    · exact ⟨hBefore, .inl ⟨hBefore, a, ha, hAppend, hab⟩⟩
  exact (unique after hSecond).trans (unique before returns).symm

/-- An appended inverse pair leaves the whole-word reduction unchanged. -/
theorem wordReduction_delete_terminal_inverse_pair (model : Models E ZF)
    {w alphabet words inverse before a b middle after x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l)
    (ha : E a alphabet) (hb : E b alphabet) (hab : EdgeSpec E inverse a b)
    (hBefore : E before words) (hMiddle : E middle words)
    (firstAppend : Realize E ![before, a, middle] (wordAppend 0 1 2))
    (secondAppend : Realize E ![middle, b, after] (wordAppend 0 1 2))
    (hX : WordReduction E w alphabet words inverse before x)
    (hY : WordReduction E w alphabet words inverse after y) : y = x := by
  obtain ⟨z, ⟨_, hz⟩, _⟩ := existsUnique_wordReduction (inverse := inverse) E model hOmega hWords hMiddle
  have middleReduction :=
    (realize_wordReduction E ![w, alphabet, words, inverse, middle, z] 0 1 2 3 4 5).mp hz
  have step₁ := wordReduction_append_step E model hOmega hWords firstAppend hX middleReduction
  have step₂ := wordReduction_append_step E model hOmega hWords secondAppend middleReduction hY
  exact cancellationStep_inverse_pair E model hOmega hWords hMap hSymm ha hb hab
    (wordReduction_output_reduced E model hOmega hWords hBefore hX) step₁ step₂

#print axioms wordReduction_delete_terminal_inverse_pair

end OAI.PartitionConsistency.InternalReductionInvariance
