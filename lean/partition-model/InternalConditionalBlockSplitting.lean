import InternalCoordinateBlockFold
import InternalWeightedBlockIndicators

/-! Assemble the checked pieces of the block splitting argument, retaining
the two outstanding premises: the scalar functional and fold invariance. -/

namespace OAI.PartitionConsistency.InternalConditionalBlockSplitting

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFields InternalPointwiseLaws
open InternalEnumerationReordering InternalFiniteIndexedFold InternalBlockIndicators InternalWeightedBlockMap
open InternalWeightedBlockIndicators InternalCoordinateBlockFold InternalAdditiveFunctional

variable {M : Type*} (E : M → M → Prop)

/-- Given an additive functional taking every block indicator to one, and
invariance of scalar folds under reordering, construct normalized weights,
an internal weighted output map, and the indicator family. The map sends
each indicator to its coordinate vector. Linearity is not assumed or proved. -/
theorem exists_conditionalBlockGeneratorMap (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector
      units hom inputs outputs : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars scalarSquare add mul zero one)
    (vectorGroup : GroupTable E vectors vectorSquare vectorAdd zeroVector)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (inputSpace : ∀ f, E f inputs ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (outputSpace : ∀ f, E f outputs ↔ Realize E ![f, indices, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E indices zero f support)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (blocksNonempty : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ c, E c block)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (unitsMap : Realize E ![units, domain, vectors] (mapsTo 0 1 2))
    (unitValues : ∀ c unit, EdgeSpec E units c unit → ∀ target a,
      EdgeSpec E unit target a ↔ E target domain ∧
        ((target = c ∧ a = one) ∨ (target ≠ c ∧ a = zero)))
    (functional : AdditiveFunctional E vectors scalars vectorAdd add hom)
    (indicatorOne : ∀ i block indicator, E i indices → EdgeSpec E blocks i block →
      IndicatorSpec E domain zero one block indicator → EdgeSpec E hom indicator one)
    (invariant : ∀ x y a b, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x a → WordFold E w scalars add scalars zero y b → a = b) :
    ∃ weights indicators map,
      Realize E ![weights, domain, scalars] (mapsTo 0 1 2) ∧
      Realize E ![indicators, indices, inputs] (injection 0 1 2) ∧
      Realize E ![map, inputs, outputs] (mapsTo 0 1 2) ∧
      (∀ i indicator, EdgeSpec E indicators i indicator ↔ E i indices ∧ ∃ block,
        EdgeSpec E blocks i block ∧ IndicatorSpec E domain zero one block indicator) ∧
      (∀ source result, EdgeSpec E map source result ↔ E source inputs ∧
        WeightedOutput E w scalars add zero domain indices blocks weights mul source result) ∧
      ∀ i indicator result, EdgeSpec E indicators i indicator → EdgeSpec E map indicator result →
        ∀ j a, EdgeSpec E result j a ↔ E j indices ∧ ((j = i ∧ a = one) ∨ (j ≠ i ∧ a = zero)) := by
  obtain ⟨weights, weightsMap, _, normalized⟩ := exists_globalWeights_with_normalizedBlocks E model omegaSpec
    field.scalarLaws.addGroup field.scalarLaws.oneIn vectorGroup full pointwise blocksFinite blocksSubset unitsMap
    unitValues functional indicatorOne
  obtain ⟨indicators, indicatorInj, indicatorEdges⟩ := exists_blockIndicatorInjection E model
    field.scalarLaws.addGroup.1 field.scalarLaws.oneIn (Ne.symm field.distinct) blocksGraph
    (fun i block hi edge c hc => blocksSubset i block c hi edge hc) blocksFinite blocksNonempty disjoint inputSpace
  obtain ⟨map, mapSpec, mapEdges⟩ := exists_weightedBlockMap_of_reordering E model omegaSpec field weightsMap
    inputSpace outputSpace blocksGraph blocksFinite blocksSubset disjoint invariant
  refine ⟨weights, indicators, map, weightsMap, indicatorInj, mapSpec, indicatorEdges, mapEdges, ?_⟩
  intro i indicator result indEdge mapEdge
  obtain ⟨hi, block, blockEdge, indicatorSpec⟩ := (indicatorEdges i indicator).mp indEdge
  have output := ((mapEdges indicator result).mp mapEdge).2
  obtain ⟨restriction, restrictionGraph, restrictionEdges, normFold⟩ := normalized i block hi blockEdge
  exact weightedIndicator_is_coordinate E model omegaSpec field weightsMap indicatorSpec output blocksGraph hi blockEdge
    (fun c hc => blocksSubset i block c hi blockEdge hc) disjoint restrictionGraph restrictionEdges normFold invariant

#print axioms exists_conditionalBlockGeneratorMap

end OAI.PartitionConsistency.InternalConditionalBlockSplitting
