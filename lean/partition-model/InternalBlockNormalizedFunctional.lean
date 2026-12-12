import InternalIndependentFunctionalExtension
import InternalBlockIndependence

/-! A normalized functional for disjoint block indicators. -/

namespace OAI.PartitionConsistency.InternalBlockNormalizedFunctional

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalLinearBasis InternalFields InternalFunctionVectorSpace
open InternalPointwiseLaws InternalScalarActionLaws InternalBlockIndicators InternalBlockIndependence
open InternalIndependentSubsets InternalIndependentFunctionalExtension InternalFixedFieldBasis InternalAdditiveFunctional

variable {M : Type*} (E : M → M → Prop)

/-- A supplied injective family of disjoint nonempty block indicators admits
an ambient normalized functional under the fixed-field basis hypothesis. -/
theorem block_indicators_have_normalized_functional (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector
      actionProduct action alphabet vectorProduct vectorEval indicators : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : BasesForField E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (indicatorInj : Realize E ![indicators, indices, vectors] (injection 0 1 2))
    (indicatorEdges : ∀ i vector, EdgeSpec E indicators i vector ↔ E i indices ∧
      ∃ block, EdgeSpec E blocks i block ∧ IndicatorSpec E domain zero one block vector)
    (blockSub : ∀ i block, E i indices → EdgeSpec E blocks i block → ∀ c, E c block → E c domain)
    (blockNonempty : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ c, E c block)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices → EdgeSpec E blocks i bi →
      EdgeSpec E blocks j bj → E c bi → E c bj → i = j) :
    ∃ hom, AdditiveFunctional E vectors scalars vectorAdd add hom ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E mul scalar value result) ∧
      ∀ i block indicator, E i indices → EdgeSpec E blocks i block →
        IndicatorSpec E domain zero one block indicator → EdgeSpec E hom indicator one := by
  have injInfo := (realize_injection E ![indicators, indices, vectors] 0 1 2).mp indicatorInj
  have mapInfo := (realize_mapsTo E ![indicators, indices, vectors] 0 1 2).mp injInfo.1
  obtain ⟨image, imageSpec⟩ := exists_image E model mapInfo.1 (fun _ h => h)
  have independent : Independent E w scalars vectors image zero zeroVector alphabet vectorEval := by
    refine ⟨?_, ?_⟩
    · intro vector hv
      obtain ⟨i, hi, edge⟩ := (imageSpec vector).mp hv
      exact mapInfo.2 i vector hi edge
    · intro code coeff comb fold i c edge
      exact block_indicators_independent E model omegaSpec field full space.productCart space.actionMap addSpec actionSpec
        setup space.additiveGroup.1 zeroValues blocksGraph indicatorInj
        (fun a vector edge => ((indicatorEdges a vector).mp edge).2) blockSub blockNonempty disjoint imageSpec comb fold i c edge
  obtain ⟨hom, functional, scale, normalized⟩ :=
    independent_has_normalized_functional_of_bases E model omegaSpec field bases space setup independent
  refine ⟨hom, functional, scale, ?_⟩
  intro i block indicator hi hb hs
  have edge := (indicatorEdges i indicator).mpr ⟨hi, block, hb, hs⟩
  exact normalized indicator ((imageSpec indicator).mpr ⟨i, hi, edge⟩)

/-- Finite nonempty disjoint blocks have an ambient normalized functional. -/
theorem finite_blocks_have_normalized_functional (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector
      actionProduct action alphabet vectorProduct vectorEval finiteVectors : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : BasesForField E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (finiteSpace : ∀ f, E f finiteVectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ InternalFunctionSpaces.SupportSpec E domain zero f support)
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blockSub : ∀ i block, E i indices → EdgeSpec E blocks i block → ∀ c, E c block → E c domain)
    (blockFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockNonempty : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ c, E c block)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices → EdgeSpec E blocks i bi →
      EdgeSpec E blocks j bj → E c bi → E c bj → i = j) :
    ∃ hom, AdditiveFunctional E vectors scalars vectorAdd add hom ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E mul scalar value result) ∧
      ∀ i block indicator, E i indices → EdgeSpec E blocks i block →
        IndicatorSpec E domain zero one block indicator → EdgeSpec E hom indicator one := by
  obtain ⟨indicators, inj, indicatorEdges⟩ := exists_blockIndicatorInjection E model
    field.scalarLaws.addGroup.1 field.scalarLaws.oneIn field.distinct.symm blocksGraph blockSub blockFinite blockNonempty disjoint finiteSpace
  have info := (realize_injection E ![indicators, indices, finiteVectors] 0 1 2).mp inj
  have map := (realize_mapsTo E ![indicators, indices, finiteVectors] 0 1 2).mp info.1
  have ambientInj : Realize E ![indicators, indices, vectors] (injection 0 1 2) :=
    (realize_injection E ![indicators, indices, vectors] 0 1 2).mpr
      ⟨(realize_mapsTo E ![indicators, indices, vectors] 0 1 2).mpr
        ⟨map.1, fun i vector hi edge => (full vector).mpr ((finiteSpace vector).mp (map.2 i vector hi edge)).1⟩, info.2⟩
  exact block_indicators_have_normalized_functional E model omegaSpec field bases space setup full addSpec actionSpec
    zeroValues blocksGraph ambientInj indicatorEdges blockSub blockNonempty disjoint

#print axioms finite_blocks_have_normalized_functional
#print axioms block_indicators_have_normalized_functional

end OAI.PartitionConsistency.InternalBlockNormalizedFunctional
