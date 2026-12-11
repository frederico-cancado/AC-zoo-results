import InternalCoordinateBlockFold
import InternalBlockExpansionLinearity
import InternalBlockRetraction

/-! A conditional internal linear splitting from a supplied functional. -/

namespace OAI.PartitionConsistency.InternalConditionalLinearSplitting

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFields InternalPointwiseLaws
open InternalScalarActionLaws InternalEnumerationReordering InternalBlockIndicators
open InternalCoordinateBlockFold InternalAdditiveFunctional InternalWeightedBlockMap
open InternalWeightedBlockAdditivity InternalBlockExpansion InternalBlockExpansionLinearity InternalBlockRetraction

variable {M : Type*} (E : M → M → Prop)

/-- An additive functional taking block indicators to one yields two linear
internal maps whose composite is the identity, assuming scalar fold
invariance under finite word reordering. -/
theorem exists_conditionalLinearSplitting (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector
      units hom big small bigSquare smallSquare bigAdd smallAdd bigZero smallZero
      bigProduct smallProduct bigAction smallAction : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars scalarSquare add mul zero one)
    (vectorGroup : GroupTable E vectors vectorSquare vectorAdd zeroVector)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (bigSpace : ∀ f, E f big ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (smallSpace : ∀ f, E f small ↔ Realize E ![f, indices, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E indices zero f support)
    (bigGroup : GroupTable E big bigSquare bigAdd bigZero)
    (smallGroup : GroupTable E small smallSquare smallAdd smallZero)
    (bigAddSpec : PointwiseSpec E domain scalars big add bigAdd)
    (smallAddSpec : PointwiseSpec E indices scalars small add smallAdd)
    (bigActionSpec : ActionSpec E domain scalars big mul bigAction)
    (smallActionSpec : ActionSpec E indices scalars small mul smallAction)
    (bigCart : Realize E ![bigProduct, scalars, big] (cartesian 0 1 2))
    (smallCart : Realize E ![smallProduct, scalars, small] (cartesian 0 1 2))
    (bigActionMap : Realize E ![bigAction, bigProduct, big] (mapsTo 0 1 2))
    (smallActionMap : Realize E ![smallAction, smallProduct, small] (mapsTo 0 1 2))
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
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
    ∃ expand retract,
      LinearBetween E scalars small big smallAdd bigAdd smallAction bigAction expand ∧
      LinearBetween E scalars big small bigAdd smallAdd bigAction smallAction retract ∧
      ∀ source expanded result, E source small → EdgeSpec E expand source expanded →
        EdgeSpec E retract expanded result → result = source := by
  obtain ⟨weights, weightsMap, _, normalized⟩ := exists_globalWeights_with_normalizedBlocks E model omegaSpec
    field.scalarLaws.addGroup field.scalarLaws.oneIn vectorGroup full pointwise blocksFinite blocksSubset unitsMap
    unitValues functional indicatorOne
  obtain ⟨expand, expandMap, expandEdges⟩ := exists_blockExpansionMap E model field.scalarLaws.addGroup.1
    blocksGraph blocksFinite disjoint smallSpace bigSpace
  obtain ⟨retract, retractMap, retractEdges⟩ := exists_weightedBlockMap_of_reordering E model omegaSpec field weightsMap
    bigSpace smallSpace blocksGraph blocksFinite blocksSubset disjoint invariant
  have expandLinear := blockExpansionMap_is_linear E model field smallGroup bigGroup smallAddSpec bigAddSpec
    smallActionSpec bigActionSpec smallCart bigCart smallActionMap bigActionMap expandMap
    (fun source result edge => ((expandEdges source result).mp edge).2)
  have retractLinear := weightedBlockMap_is_linear E model omegaSpec field weightsMap bigGroup smallGroup bigAddSpec smallAddSpec
    bigActionSpec smallActionSpec bigCart smallCart bigActionMap smallActionMap blocksGraph retractMap
    (fun source result edge => ((retractEdges source result).mp edge).2) invariant
  refine ⟨expand, retract, expandLinear, retractLinear, ?_⟩
  exact blockMaps_compose_identity E model omegaSpec field weightsMap
    (fun f hf => ((smallSpace f).mp hf).1) (fun f hf => ((bigSpace f).mp hf).1)
    expandMap (fun source result edge => ((expandEdges source result).mp edge).2)
    (fun source result edge => ((retractEdges source result).mp edge).2) blocksGraph blocksSubset normalized invariant

#print axioms exists_conditionalLinearSplitting

end OAI.PartitionConsistency.InternalConditionalLinearSplitting
