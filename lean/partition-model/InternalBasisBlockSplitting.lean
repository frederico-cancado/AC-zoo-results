import InternalConditionalLinearSplitting
import InternalBlockNormalizedFunctional

/-! Linear splitting from the fixed-field basis hypothesis. -/

namespace OAI.PartitionConsistency.InternalBasisBlockSplitting

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFields InternalPointwiseLaws
open InternalScalarActionLaws InternalLinearBasis InternalFunctionVectorSpace InternalBlockIndicators
open InternalConditionalLinearSplitting InternalBlockNormalizedFunctional InternalBlockRetraction InternalWeightedBlockAdditivity

variable {M : Type*} (E : M → M → Prop)

theorem exists_linearSplitting_of_bases (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector
      units vectorProduct vectorAction alphabet evalProduct eval big small bigSquare smallSquare bigAdd smallAdd bigZero smallZero
      bigProduct smallProduct bigAction smallAction : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : InternalFixedFieldBasis.BasesForField E scalars scalarSquare add mul zero one)
    (vectorSpace : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector vectorProduct vectorAction)
    (setup : CombinationSetup E scalars vectors vectorAdd vectorAction alphabet evalProduct eval)
    (vectorActionSpec : ActionSpec E domain scalars vectors mul vectorAction)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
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
    (blocksNonempty : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ c, E c block)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (unitsMap : Realize E ![units, domain, vectors] (mapsTo 0 1 2))
    (unitValues : ∀ c unit, EdgeSpec E units c unit → ∀ target a,
      EdgeSpec E unit target a ↔ E target domain ∧
        ((target = c ∧ a = one) ∨ (target ≠ c ∧ a = zero)))
    : ∃ expand retract,
      LinearBetween E scalars small big smallAdd bigAdd smallAction bigAction expand ∧
      LinearBetween E scalars big small bigAdd smallAdd bigAction smallAction retract ∧
      ∀ source expanded result, E source small → EdgeSpec E expand source expanded →
        EdgeSpec E retract expanded result → result = source := by
  obtain ⟨hom, functional, _, indicatorOne⟩ := finite_blocks_have_normalized_functional E model omegaSpec field bases
    vectorSpace setup full bigSpace pointwise vectorActionSpec zeroValues blocksGraph (fun i b hi hb c hc => blocksSubset i b c hi hb hc) blocksFinite blocksNonempty disjoint
  exact exists_conditionalLinearSplitting E model omegaSpec field vectorSpace.additiveGroup full pointwise bigSpace smallSpace
    bigGroup smallGroup bigAddSpec smallAddSpec bigActionSpec smallActionSpec bigCart smallCart bigActionMap smallActionMap
    blocksGraph blocksFinite blocksSubset disjoint unitsMap unitValues functional indicatorOne

#print axioms exists_linearSplitting_of_bases

end OAI.PartitionConsistency.InternalBasisBlockSplitting
