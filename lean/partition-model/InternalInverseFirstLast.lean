import InternalWordFirstLast
import InternalInverseWords
import InternalConcatenationPositions

/-! The first letter of an inverse word reflects the source's last letter. -/

namespace OAI.PartitionConsistency.InternalInverseFirstLast

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordMonoid InternalWordReduction
  InternalWordConcatenation InternalConcatenationPositions InternalWordFirstLast InternalInverseWords

variable {M : Type*} (E : M → M → Prop)

/-- A word code has at most one first letter. -/
theorem firstLetter_unique {w alphabet zeroIndex code a b : M}
    (wordSpec : Realize E ![w, alphabet, code] (wordCode 0 1 2))
    (firstA : firstLetter E zeroIndex code a) (firstB : firstLetter E zeroIndex code b) : a = b := by
  obtain ⟨length, _, graph, maps, pair⟩ := (realize_wordCode E ![w, alphabet, code] 0 1 2).mp wordSpec
  obtain ⟨lengthA, graphA, pairA, inA, edgeA⟩ := firstA
  obtain ⟨lengthB, graphB, pairB, _, edgeB⟩ := firstB
  obtain ⟨sameLengthA, sameGraphA⟩ := orderedPair_injective E pairA pair
  obtain ⟨sameLengthB, sameGraphB⟩ := orderedPair_injective E pairB pair
  subst lengthA
  subst graphA
  subst lengthB
  subst graphB
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graph, length] 0 1).mp
    ((realize_mapsTo E ![graph, length, alphabet] 0 1 2).mp maps).1).2 zeroIndex inA
  exact (unique a edgeA).trans (unique b edgeB).symm

/-- An empty word has no first letter. -/
theorem emptyWord_has_no_first {w alphabet zeroIndex code letter : M}
    (empty : EmptyWord E w alphabet code) : ¬ firstLetter E zeroIndex code letter := by
  obtain ⟨length, _, _, emptyLength, pair, _⟩ := empty
  rintro ⟨otherLength, _, otherPair, inOther, _⟩
  have same := (orderedPair_injective E otherPair pair).1
  exact emptyLength zeroIndex (same ▸ inOther)

/-- Reversing an appended word puts the inverse of its last letter first. -/
theorem inverse_append_firstLetter (model : Models E ZF)
    {w alphabet words inverse zeroCode zeroIndex product op before letter after beforeInverse afterInverse : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (empty : EmptyWord E w alphabet zeroCode) (emptyIndex : EmptySpec E zeroIndex)
    (step : InvertingGraph E w alphabet words inverse zeroCode product op)
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (beforeFold : WordFold E w alphabet op words zeroCode before beforeInverse)
    (afterFold : WordFold E w alphabet op words zeroCode after afterInverse) :
    ∃ opposite, EdgeSpec E inverse letter opposite ∧ firstLetter E zeroIndex afterInverse opposite := by
  have zeroWords := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec zeroCode).mpr
    (emptyWord_is_wordCode E empty)
  obtain ⟨opposite, singleton, inverseEdge, singletonAppend, concatenation⟩ :=
    wordInverse_append_value E model omegaSpec zeroWords step append beforeFold afterFold
  obtain ⟨singletonLength, singletonGraph, singletonPair, zeroIn, singletonEdge⟩ :=
    firstLetter_append_empty E model emptyIndex empty singletonAppend
  obtain ⟨length, graph, resultPair, zeroInResult, resultEdge⟩ :=
    wordConcatenation_preserves_left_position E model omegaSpec wordsSpec (wordFold_mem E beforeFold)
      singletonPair zeroIn singletonEdge concatenation
  exact ⟨opposite, inverseEdge, length, graph, resultPair, zeroInResult, resultEdge⟩

/-- For an involutive inverse graph, cancellation of inverse letters reflects
back to cancellation of the original adjacent letters. -/
theorem inverse_cancellation_reflects {alphabet inverse a inverseA b inverseB : M}
    (inverseOn : Realize E ![inverse, alphabet] (functionOn 0 1))
    (symmetric : ∀ x y, EdgeSpec E inverse x y → EdgeSpec E inverse y x)
    (inverseAIn : E inverseA alphabet) (aEdge : EdgeSpec E inverse a inverseA)
    (bEdge : EdgeSpec E inverse b inverseB) (cancel : EdgeSpec E inverse inverseA inverseB) :
    EdgeSpec E inverse b a := by
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![inverse, alphabet] 0 1).mp inverseOn).2 inverseA inverseAIn
  have same : inverseB = a := (unique inverseB cancel).trans (unique a (symmetric a inverseA aEdge)).symm
  exact same ▸ bEdge

end OAI.PartitionConsistency.InternalInverseFirstLast
