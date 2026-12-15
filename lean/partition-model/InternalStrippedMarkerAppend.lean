import InternalStrippedMarkerPrefix
import InternalMarkerNoncancellation

/-! A stripped conjugator followed by the central marker remains reduced. -/

namespace OAI.PartitionConsistency.InternalStrippedMarkerAppend

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordReduction
  InternalWordMonoid InternalWordConcatenation InternalReducedWords InternalReducedProduct InternalGroupTable
  InternalGroupConjugation InternalEvaluationHomomorphism InternalMarkerOnlyWords
  InternalStrippedMarkerPrefix InternalMarkerNoncancellation

variable {M : Type*} (E : M → M → Prop)

/-- Strip terminal marker letters from a reduced conjugator, preserving its
coordinate and conjugate; appending the central positive marker is reduced. -/
theorem exists_strippedPrefix_with_reducedMarkerAppend (model : Models E ZF)
    {w alphabet words inverse reduced sourceSquare sourceOp sourceOne positive negative marker
      target targetSquare targetOp targetOne hom code : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (symmetric : ∀ x y, EdgeSpec E inverse x y → EdgeSpec E inverse y x)
    (empty : EmptyWord E w alphabet sourceOne)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (sourceGroup : GroupTable E reduced sourceSquare sourceOp sourceOne)
    (sourceProduct : ∀ a b c, StepValue E sourceOp a b c → ReducedProduct E w alphabet words inverse a b c)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homSpec : GroupHomomorphism E reduced target sourceOp targetOp sourceOne targetOne hom)
    (markerIn : E marker reduced) (positiveIn : E positive alphabet) (negativeIn : E negative alphabet)
    (opposite : EdgeSpec E inverse positive negative)
    (positiveAppend : Realize E ![sourceOne, positive, marker] (wordAppend 0 1 2))
    (markerIdentity : EdgeSpec E hom marker targetOne)
    (codeIn : E code reduced) :
    ∃ initial suffix middle, E initial reduced ∧ E suffix words ∧ E middle words ∧
      Realize E (Fin.snoc ![positive, negative] suffix) markerOnly ∧
      WordConcatenation E w alphabet words initial suffix code ∧
      Realize E ![initial, positive, middle] (wordAppend 0 1 2) ∧ WordReduced E w alphabet inverse middle ∧
      (EmptyWord E w alphabet initial ∨ ∃ before letter,
        E before words ∧ E letter alphabet ∧ Realize E ![before, letter, initial] (wordAppend 0 1 2) ∧
          letter ≠ positive ∧ letter ≠ negative) ∧
      (∀ q, E q reduced → (Conjugates E reduced sourceOp sourceOne marker code q ↔
        Conjugates E reduced sourceOp sourceOne marker initial q)) ∧
      ∀ value, EdgeSpec E hom code value ↔ EdgeSpec E hom initial value := by
  obtain ⟨initial, suffix, initialIn, suffixWords, suffixOnly, concat, lastShape, conjugateEq, valueEq⟩ :=
    exists_strippedMarkerPrefix E model omegaSpec wordsSpec inverseMap symmetric empty reducedMembers sourceGroup
      sourceProduct targetGroup homSpec markerIn positiveIn negativeIn opposite positiveAppend markerIdentity codeIn
  have initialReduced := (reducedMembers initial).mp initialIn
  have initialWords := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec initial).mpr
    (wordReduced_code E initialReduced)
  obtain ⟨middle, middleWords, middleAppend, middleReduced⟩ :=
    append_marker_to_stripped_prefix_reduced E model omegaSpec wordsSpec inverseMap symmetric positiveIn opposite
      initialWords initialReduced lastShape
  exact ⟨initial, suffix, middle, initialIn, suffixWords, middleWords, suffixOnly, concat, middleAppend,
    middleReduced, lastShape, conjugateEq, valueEq⟩

end OAI.PartitionConsistency.InternalStrippedMarkerAppend
