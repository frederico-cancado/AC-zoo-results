import InternalMarkerSuffixDecomposition
import InternalWordGenerators

/-! Appending a marker to a word without terminal marker letters. -/

namespace OAI.PartitionConsistency.InternalMarkerNoncancellation

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordFold InternalWordReduction InternalWordMonoid
  InternalReducedWords InternalWordGenerators

variable {M : Type*} (E : M → M → Prop)

/-- A reduced word which is empty or whose last letter is not a negative
marker stays reduced when the positive marker is appended. -/
theorem append_marker_to_stripped_prefix_reduced (model : Models E ZF)
    {w alphabet words inverse positive negative initial : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (symmetric : ∀ a b, EdgeSpec E inverse a b → EdgeSpec E inverse b a)
    (positiveIn : E positive alphabet) (opposite : EdgeSpec E inverse positive negative)
    (initialIn : E initial words) (initialReduced : WordReduced E w alphabet inverse initial)
    (lastShape : EmptyWord E w alphabet initial ∨ ∃ before letter,
      E before words ∧ E letter alphabet ∧ Realize E ![before, letter, initial] (wordAppend 0 1 2) ∧
        letter ≠ positive ∧ letter ≠ negative) :
    ∃ middle, E middle words ∧ Realize E ![initial, positive, middle] (wordAppend 0 1 2) ∧
      WordReduced E w alphabet inverse middle := by
  obtain ⟨middle, middleIn, appended⟩ := exists_append_in_wordSet E model omegaSpec wordsSpec initialIn positiveIn
  refine ⟨middle, middleIn, appended, ?_⟩
  apply wordReduced_append_of_no_cancel E model omegaSpec wordsSpec initialReduced middleIn appended
  rintro ⟨before, beforeIn, last, _, lastAppend, inverseEdge⟩
  have inverseOn := ((realize_mapsTo E ![inverse, alphabet, alphabet] 0 1 2).mp inverseMap).1
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![inverse, alphabet] 0 1).mp inverseOn).2 positive positiveIn
  have lastEq : last = negative := (unique last (symmetric last positive inverseEdge)).trans
    (unique negative opposite).symm
  rcases lastShape with empty | ⟨prior, final, priorIn, _, finalAppend, _, finalNe⟩
  · exact no_append_to_emptyWord E empty lastAppend
  · have beforeCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec before).mp beforeIn
    have priorCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec prior).mp priorIn
    have sameLast := (last_append_unique E model beforeCode priorCode lastAppend finalAppend).2
    exact finalNe (sameLast.symm.trans lastEq)

end OAI.PartitionConsistency.InternalMarkerNoncancellation
