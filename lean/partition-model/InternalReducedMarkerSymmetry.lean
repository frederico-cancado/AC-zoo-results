import InternalReducedConcatenation
import InternalInverseReducedWords

/-! Reducedness of a symmetric marker spelling after stripping its last marker. -/

namespace OAI.PartitionConsistency.InternalReducedMarkerSymmetry

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws
  InternalWordReduction InternalWordMonoid InternalWordConcatenation InternalReducedWords
  InternalWordFirstLast InternalInverseWords InternalInverseFirstLast InternalInverseReducedWords
  InternalReducedConcatenation

variable {M : Type*} (E : M → M → Prop)

/-- A reduced stripped prefix, its positive marker, and the inverse prefix
form a reduced symmetric spelling. -/
theorem stripped_symmetricWord_reduced (model : Models E ZF)
    {w alphabet words inverse zero zeroIndex positive negative product op initial middle rawInverse raw : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (symmetric : ∀ x y, EdgeSpec E inverse x y → EdgeSpec E inverse y x)
    (empty : EmptyWord E w alphabet zero) (emptyIndex : EmptySpec E zeroIndex)
    (step : InvertingGraph E w alphabet words inverse zero product op)
    (positiveIn : E positive alphabet) (opposite : EdgeSpec E inverse positive negative)
    (initialIn : E initial words) (initialReduced : WordReduced E w alphabet inverse initial)
    (middleAppend : Realize E ![initial, positive, middle] (wordAppend 0 1 2))
    (middleReduced : WordReduced E w alphabet inverse middle)
    (lastShape : EmptyWord E w alphabet initial ∨ ∃ before letter,
      E before words ∧ E letter alphabet ∧ Realize E ![before, letter, initial] (wordAppend 0 1 2) ∧
        letter ≠ positive ∧ letter ≠ negative)
    (inverseFold : WordFold E w alphabet op words zero initial rawInverse)
    (concat : WordConcatenation E w alphabet words middle rawInverse raw) :
    WordReduced E w alphabet inverse raw := by
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have middleIn := append_mem_wordSet E model omegaSpec wordsSpec initialIn positiveIn middleAppend
  have inverseIn := wordFold_mem E inverseFold
  have inverseReduced := inverseWord_preserves_reduced E model omegaSpec wordsSpec inverseMap symmetric empty step
    initialIn initialReduced inverseFold
  apply concatenate_reduced_of_boundary E model omegaSpec wordsSpec emptyIndex middleIn middleReduced
    inverseIn inverseReduced ?_ concat
  intro earlier last first earlierIn lastAppend firstIn cancel
  have lastEq := (last_append_unique E model ((codes earlier).mp earlierIn) ((codes initial).mp initialIn)
    lastAppend middleAppend).2
  subst last
  rcases lastShape with initialEmpty | ⟨before, letter, beforeIn, _, beforeAppend, notPositive, _⟩
  · obtain ⟨length, graph, _, lengthEmpty, pair, _⟩ := initialEmpty
    have same := wordFold_empty_value E lengthEmpty pair inverseFold
    change rawInverse = zero at same
    subst rawInverse
    exact (emptyWord_has_no_first E empty) firstIn
  · have zeroIn := (codes zero).mpr (emptyWord_is_wordCode E empty)
    obtain ⟨beforeInverse, ⟨_, beforeInverseRaw⟩, _⟩ :=
      existsUnique_wordFold E model omegaSpec step.1 step.2.1 zeroIn ((codes before).mp beforeIn)
    have beforeFold := (realize_wordFold E _ 0 1 2 3 4 5 6).mp beforeInverseRaw
    obtain ⟨inverseLast, inverseLastEdge, inverseFirst⟩ := inverse_append_firstLetter E model omegaSpec wordsSpec
      empty emptyIndex step beforeAppend beforeFold inverseFold
    have sameFirst := firstLetter_unique E ((codes rawInverse).mp inverseIn) firstIn inverseFirst
    subst first
    have inverseInfo := (realize_mapsTo E ![inverse, alphabet, alphabet] 0 1 2).mp inverseMap
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![inverse, alphabet] 0 1).mp inverseInfo.1).2 positive positiveIn
    have sameInverse : inverseLast = negative := (unique inverseLast cancel).trans (unique negative opposite).symm
    subst inverseLast
    obtain ⟨_, _, uniqueNeg⟩ := ((realize_functionOn E ![inverse, alphabet] 0 1).mp inverseInfo.1).2 negative
      (inverseInfo.2 positive negative positiveIn opposite)
    have letterEq : letter = positive := (uniqueNeg letter (symmetric letter negative inverseLastEdge)).trans
      (uniqueNeg positive (symmetric positive negative opposite)).symm
    exact notPositive letterEq

end OAI.PartitionConsistency.InternalReducedMarkerSymmetry
