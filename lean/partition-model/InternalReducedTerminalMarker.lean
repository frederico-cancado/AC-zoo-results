import InternalReducedAppendProduct
import InternalStripKernelConjugator
import InternalSignedLetterValues

/-! Stripping terminal signed marker letters from reduced conjugators. -/

namespace OAI.PartitionConsistency.InternalReducedTerminalMarker

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordFold InternalWordReduction InternalWordMonoid
  InternalReducedWords InternalReducedProduct InternalGroupTable InternalGroupConjugation
  InternalEvaluationHomomorphism InternalSignedLetterValues InternalWordGenerators InternalFreeUniversalProperty InternalReducedAppendProduct InternalStripKernelConjugator

variable {M : Type*} (E : M → M → Prop)

/-- Appending a marker or inverse-marker singleton to a reduced conjugator,
when the result is reduced, preserves its marker conjugate and its image under
any homomorphism sending the marker to the identity. -/
theorem reduced_append_markerFactor_preserves (model : Models E ZF)
    {w alphabet words inverse reduced sourceSquare sourceOp sourceOne before letter factor after marker
      target targetSquare targetOp targetOne hom : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (empty : EmptyWord E w alphabet sourceOne)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (sourceGroup : GroupTable E reduced sourceSquare sourceOp sourceOne)
    (sourceProduct : ∀ a b c, StepValue E sourceOp a b c → ReducedProduct E w alphabet words inverse a b c)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homSpec : GroupHomomorphism E reduced target sourceOp targetOp sourceOne targetOne hom)
    (beforeIn : E before reduced) (afterIn : E after reduced) (markerIn : E marker reduced)
    (letterIn : E letter alphabet)
    (singletonAppend : Realize E ![sourceOne, letter, factor] (wordAppend 0 1 2))
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (factorShape : factor = marker ∨ StepValue E sourceOp factor marker sourceOne)
    (markerIdentity : EdgeSpec E hom marker targetOne) :
    (∀ q, E q reduced → (Conjugates E reduced sourceOp sourceOne marker after q ↔
      Conjugates E reduced sourceOp sourceOne marker before q)) ∧
    ∀ value, EdgeSpec E hom after value ↔ EdgeSpec E hom before value := by
  have factorReduced := singletonWord_reduced (inverse := inverse) E model omegaSpec wordsSpec empty letterIn singletonAppend
  have factorIn := (reducedMembers factor).mpr factorReduced
  have product := reducedAppend_is_groupProduct E model omegaSpec wordsSpec empty reducedMembers sourceGroup
    sourceProduct beforeIn letterIn singletonAppend append afterIn
  have factorData : EdgeSpec E hom factor targetOne ∧ Conjugates E reduced sourceOp sourceOne marker factor marker := by
    rcases factorShape with same | inverseStep
    · subst factor
      exact ⟨markerIdentity, marker_stabilizes_self E model sourceGroup markerIn⟩
    · obtain ⟨inverseMarker, inverseIn, markerInverse, _, inverseIdentity, inverseStabilizes⟩ :=
        exists_inverseMarker_stabilizer E model sourceGroup targetGroup homSpec markerIn markerIdentity
      have same := groupInverse_unique E sourceGroup markerIn factorIn inverseIn inverseStep markerInverse
      subst factor
      exact ⟨inverseIdentity, inverseStabilizes⟩
  exact strip_kernel_stabilizer E model sourceGroup targetGroup homSpec markerIn beforeIn factorIn afterIn
    factorData.1 factorData.2 product

/-- The singleton word of a positive marker letter is the marker; the
singleton word of the opposite letter is its inverse in the reduced group. -/
theorem signedMarkerSingleton_is_marker_or_inverse (model : Models E ZF)
    {w alphabet words inverse reduced sourceSquare sourceOp sourceOne positive negative marker factor letter : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (symmetric : ∀ x y, EdgeSpec E inverse x y → EdgeSpec E inverse y x)
    (empty : EmptyWord E w alphabet sourceOne)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (group : GroupTable E reduced sourceSquare sourceOp sourceOne)
    (sourceProduct : ∀ a b c, StepValue E sourceOp a b c → ReducedProduct E w alphabet words inverse a b c)
    (positiveIn : E positive alphabet) (negativeIn : E negative alphabet)
    (opposite : EdgeSpec E inverse positive negative)
    (positiveAppend : Realize E ![sourceOne, positive, marker] (wordAppend 0 1 2))
    (factorAppend : Realize E ![sourceOne, letter, factor] (wordAppend 0 1 2))
    (letterShape : letter = positive ∨ letter = negative) :
    factor = marker ∨ StepValue E sourceOp factor marker sourceOne := by
  rcases letterShape with same | same
  · subst letter
    obtain ⟨_, _, unique⟩ := existsUnique_wordAppend E model omegaSpec (emptyWord_is_wordCode E empty) positiveIn
    exact .inl ((unique factor factorAppend).trans (unique marker positiveAppend).symm)
  · subst letter
    have productEdge (a b c : M) (aIn : E a reduced) (bIn : E b reduced)
        (product : ReducedProduct E w alphabet words inverse a b c) : StepValue E sourceOp a b c := by
      obtain ⟨raw, concat, reduction⟩ := product
      have rawIn := wordConcatenation_mem E concat
      have cReduced := wordReduction_output_reduced E model omegaSpec wordsSpec rawIn reduction
      exact reducedProduct_is_groupProduct E model omegaSpec wordsSpec reducedMembers group sourceProduct
        aIn bIn ((reducedMembers c).mpr cReduced) ⟨raw, concat, reduction⟩
    exact .inr (singleton_opposites_mul_zero E model omegaSpec wordsSpec inverseMap symmetric empty reducedMembers
      productEdge negativeIn positiveIn (symmetric positive negative opposite) factorAppend positiveAppend)

/-- A terminal positive or negative marker letter may be stripped from a
reduced conjugator, preserving its block coordinate and marker conjugate. -/
theorem reduced_append_signedMarker_preserves (model : Models E ZF)
    {w alphabet words inverse reduced sourceSquare sourceOp sourceOne before after positive negative
      marker factor letter target targetSquare targetOp targetOne hom : M}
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
    (beforeIn : E before reduced) (afterIn : E after reduced) (markerIn : E marker reduced)
    (positiveIn : E positive alphabet) (negativeIn : E negative alphabet)
    (opposite : EdgeSpec E inverse positive negative)
    (positiveAppend : Realize E ![sourceOne, positive, marker] (wordAppend 0 1 2))
    (factorAppend : Realize E ![sourceOne, letter, factor] (wordAppend 0 1 2))
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (letterShape : letter = positive ∨ letter = negative) (markerIdentity : EdgeSpec E hom marker targetOne) :
    (∀ q, E q reduced → (Conjugates E reduced sourceOp sourceOne marker after q ↔
      Conjugates E reduced sourceOp sourceOne marker before q)) ∧
    ∀ value, EdgeSpec E hom after value ↔ EdgeSpec E hom before value := by
  have letterIn : E letter alphabet := letterShape.elim (fun h => h.symm ▸ positiveIn) (fun h => h.symm ▸ negativeIn)
  have shape := signedMarkerSingleton_is_marker_or_inverse E model omegaSpec wordsSpec inverseMap symmetric empty
    reducedMembers sourceGroup sourceProduct positiveIn negativeIn opposite positiveAppend factorAppend letterShape
  exact reduced_append_markerFactor_preserves E model omegaSpec wordsSpec empty reducedMembers sourceGroup sourceProduct
    targetGroup homSpec beforeIn afterIn markerIn letterIn factorAppend append shape markerIdentity

end OAI.PartitionConsistency.InternalReducedTerminalMarker
