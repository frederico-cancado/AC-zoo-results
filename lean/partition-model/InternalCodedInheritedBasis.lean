import InternalSubspaceWordFold
import InternalCodedReplacementFamily
import InternalFixedFieldBasis

/-! Coded bases for inherited subspaces of pointwise finite-support spaces. -/

namespace OAI.PartitionConsistency.InternalCodedInheritedBasis

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalLinearSpan
open InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalIndependentSubsets InternalCodedSections
open InternalSubspaceCosets InternalSubspaceWordFold InternalCodedReplacementFamily InternalFixedFieldBasis

variable {M : Type*} (E : M → M → Prop)

/-- Under the fixed-field basis hypothesis, every inherited subspace of a
pointwise finite-support space on an ordinal-powerset-coded domain has a
basis that is itself ordinal-powerset coded. -/
theorem pointwiseFiniteSubspace_has_codedBasis (model : Models E ZF)
    {w domain scalars scalarSquare scalarAdd scalarMul scalarZero one vectors vectorSquare vectorAdd zeroVector
      actionProduct action small smallSquare smallAdd smallProduct smallAction smallAlphabet smallEvalProduct smallEval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (codedDomain : CodedByOrdinalPowerset E domain)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (pointwise : PointwiseSpec E domain scalars vectors scalarAdd vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors scalarMul action)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = scalarZero)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action small)
    (smallSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one small smallSquare smallAdd zeroVector smallProduct smallAction)
    (addForward : ∀ x y z, StepValue E smallAdd x y z → StepValue E vectorAdd x y z)
    (addBack : ∀ x y z, E x small → E y small → StepValue E vectorAdd x y z → StepValue E smallAdd x y z)
    (actionForward : ∀ a x y, StepValue E smallAction a x y → StepValue E action a x y)
    (actionBack : ∀ a x y, E a scalars → E x small → StepValue E action a x y → StepValue E smallAction a x y)
    (smallSetup : CombinationSetup E scalars small smallAdd smallAction smallAlphabet smallEvalProduct smallEval) :
    ∃ basis, BasisSpec E w scalars small basis scalarZero zeroVector smallAlphabet smallEval ∧
      CodedByOrdinalPowerset E basis := by
  have vectorCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨alphabet, evalProduct, eval, setup⟩ := exists_combinationSetup E model space.productCart space.actionMap
    vectorCart space.additiveGroup.2.2.1
  obtain ⟨original, originalBasis⟩ := bases small smallSquare smallAdd zeroVector smallProduct smallAction
    smallAlphabet smallEvalProduct smallEval w omegaSpec smallSpace smallSetup
  have originalIndependent : Independent E w scalars vectors original scalarZero zeroVector alphabet eval := by
    refine ⟨fun v hv => sub.subset v (originalBasis.1 v hv), ?_⟩
    intro code coefficients comb fold i a edge
    have transfer := combinationFold_ambient_iff_inherited E model (code := code) (coefficients := coefficients) (result := zeroVector) omegaSpec sub setup smallSetup
      addForward addBack actionForward actionBack originalBasis.1
    have smallData := transfer.mp ⟨comb, fold⟩
    exact originalBasis.2.2 code coefficients smallData.1 smallData.2 i a edge
  have originalSpans (v : M) (hv : E v small) : Spanned E w scalars vectors original zeroVector alphabet eval v := by
    obtain ⟨code, coefficients, comb, fold⟩ := originalBasis.2.1 v hv
    have transfer := combinationFold_ambient_iff_inherited E model (code := code) (coefficients := coefficients) (result := v) omegaSpec sub setup smallSetup
      addForward addBack actionForward actionBack originalBasis.1
    obtain ⟨ambientComb, ambientFold⟩ := transfer.mpr ⟨comb, fold⟩
    exact ⟨code, coefficients, ambientComb, ambientFold⟩
  obtain ⟨basis, basisCoded, basisIndependent, basisSub, basisSpans⟩ :=
    finiteSubspace_has_coded_ambientBasis E model omegaSpec field space finite actionSpec pointwise setup zeroValues
      codedDomain sub originalIndependent originalBasis.1 originalSpans
  refine ⟨basis, ⟨basisSub, ?_, ?_⟩, basisCoded⟩
  · intro v hv
    obtain ⟨code, coefficients, comb, fold⟩ := basisSpans v hv
    have transfer := combinationFold_ambient_iff_inherited E model (code := code) (coefficients := coefficients) (result := v) omegaSpec sub setup smallSetup
      addForward addBack actionForward actionBack basisSub
    obtain ⟨smallComb, smallFold⟩ := transfer.mp ⟨comb, fold⟩
    exact ⟨code, coefficients, smallComb, smallFold⟩
  · intro code coefficients comb fold i a edge
    have transfer := combinationFold_ambient_iff_inherited E model (code := code) (coefficients := coefficients) (result := zeroVector) omegaSpec sub setup smallSetup
      addForward addBack actionForward actionBack basisSub
    obtain ⟨ambientComb, ambientFold⟩ := transfer.mpr ⟨comb, fold⟩
    exact basisIndependent.2 code coefficients ambientComb ambientFold i a edge

#print axioms pointwiseFiniteSubspace_has_codedBasis

end OAI.PartitionConsistency.InternalCodedInheritedBasis
