import InternalMarkerSuffixStripping
import InternalMarkerSuffixDecomposition

/-! Canonical-form preprocessing by stripping a finite signed-marker suffix. -/

namespace OAI.PartitionConsistency.InternalStrippedMarkerPrefix

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordReduction
  InternalWordMonoid InternalWordConcatenation InternalReducedWords InternalReducedProduct InternalGroupTable
  InternalGroupConjugation InternalEvaluationHomomorphism InternalMarkerOnlyWords
  InternalMarkerSuffixStripping InternalMarkerSuffixDecomposition

variable {M : Type*} (E : M → M → Prop)

/-- Every reduced conjugator has a prefix with no trailing signed marker
and the same marker conjugate and all the same values under a homomorphism
that kills the marker. -/
theorem exists_strippedMarkerPrefix (model : Models E ZF)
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
    ∃ initial suffix, E initial reduced ∧ E suffix words ∧
      Realize E (Fin.snoc ![positive, negative] suffix) markerOnly ∧
      WordConcatenation E w alphabet words initial suffix code ∧
      (EmptyWord E w alphabet initial ∨ ∃ before letter,
        E before words ∧ E letter alphabet ∧ Realize E ![before, letter, initial] (wordAppend 0 1 2) ∧
          letter ≠ positive ∧ letter ≠ negative) ∧
      (∀ q, E q reduced → (Conjugates E reduced sourceOp sourceOne marker code q ↔
        Conjugates E reduced sourceOp sourceOne marker initial q)) ∧
      ∀ value, EdgeSpec E hom code value ↔ EdgeSpec E hom initial value := by
  have codeWords := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec code).mpr
    (wordReduced_code E ((reducedMembers code).mp codeIn))
  obtain ⟨initial, suffix, _, suffixWords, initialReduced, suffixOnly, concat, lastShape⟩ :=
    reducedWord_has_markerSuffix E model omegaSpec wordsSpec empty codeWords ((reducedMembers code).mp codeIn)
  have initialIn := (reducedMembers initial).mpr initialReduced
  have preserved := strip_markerOnly_suffix E model omegaSpec wordsSpec inverseMap symmetric empty reducedMembers
    sourceGroup sourceProduct targetGroup homSpec markerIn positiveIn negativeIn opposite positiveAppend markerIdentity
    suffixWords initialIn codeIn suffixOnly concat
  exact ⟨initial, suffix, initialIn, suffixWords, suffixOnly, concat, lastShape, preserved.1, preserved.2⟩

end OAI.PartitionConsistency.InternalStrippedMarkerPrefix
