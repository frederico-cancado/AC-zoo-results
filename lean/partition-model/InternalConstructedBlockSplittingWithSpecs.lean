import InternalFunctionVectorSpaceSpecs
import InternalBasisBlockSplitting
import InternalCoordinateFamily

/-! Constructed block splitting under fixed-field bases. -/

namespace OAI.PartitionConsistency.InternalConstructedBlockSplittingWithSpecs

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFields InternalPointwiseLaws
open InternalScalarActionLaws InternalLinearBasis InternalFunctionVectorSpace InternalFunctionVectorSpaceSpecs
open InternalCoordinateFamily InternalBasisBlockSplitting InternalWeightedBlockAdditivity
open InternalFixedFieldBasis

variable {M : Type*} (E : M → M → Prop)

/-- Construct both finite-support vector spaces and the linear retraction
for a supplied family of disjoint nonempty finite blocks. -/
theorem exists_constructedBlockSplitting_withSpecs (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add mul zero one : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : BasesForField E scalars scalarSquare add mul zero one)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksNonempty : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ c, E c block)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j) :
    ∃ big bigSquare bigAdd bigZero bigProduct bigAction small smallSquare smallAdd smallZero smallProduct smallAction expand retract,
      VectorSpaceTable E scalars add mul zero one big bigSquare bigAdd bigZero bigProduct bigAction ∧
      VectorSpaceTable E scalars add mul zero one small smallSquare smallAdd smallZero smallProduct smallAction ∧
      (∀ f, E f big ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) ∧
      (∀ f, E f small ↔ Realize E ![f, indices, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E indices zero f support) ∧
      PointwiseSpec E domain scalars big add bigAdd ∧
      ActionSpec E domain scalars big mul bigAction ∧
      PointwiseSpec E indices scalars small add smallAdd ∧
      ActionSpec E indices scalars small mul smallAction ∧
      LinearBetween E scalars small big smallAdd bigAdd smallAction bigAction expand ∧
      LinearBetween E scalars big small bigAdd smallAdd bigAction smallAction retract ∧
      ∀ source expanded result, E source small → EdgeSpec E expand source expanded →
        EdgeSpec E retract expanded result → result = source := by
  obtain ⟨vectors, vectorSquare, vectorAdd, zeroVector, vectorProduct, vectorAction,
    vectorSpace, full, zeroValues, pointwise, vectorActionSpec⟩ :=
    exists_productVectorSpaceWithZeroSpec E model (domain := domain) field.scalarLaws
  obtain ⟨big, bigSquare, bigAdd, bigZero, bigProduct, bigAction, bigSpaceLaws, bigSpace, _, bigAddSpec, bigActionSpec⟩ :=
    exists_finiteSupportVectorSpaceWithSpecs E model (domain := domain) field.scalarLaws
  obtain ⟨small, smallSquare, smallAdd, smallZero, smallProduct, smallAction, smallSpaceLaws, smallSpace, _, smallAddSpec, smallActionSpec⟩ :=
    exists_finiteSupportVectorSpaceWithSpecs E model (domain := indices) field.scalarLaws
  have vectorCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E _ 0 1 2).mpr ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp vectorSpace.additiveGroup.2.1)
  obtain ⟨alphabet, evalProduct, eval, setup⟩ := exists_combinationSetup E model vectorSpace.productCart vectorSpace.actionMap
    vectorCart vectorSpace.additiveGroup.2.2.1
  obtain ⟨units, unitInj, unitEdges⟩ := exists_coordinateUnitFamily E model field.scalarLaws.addGroup.1
    field.scalarLaws.oneIn field.distinct.symm full
  have unitsMap := ((realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj).1
  have unitValues (c unit : M) (edge : EdgeSpec E units c unit) (target a : M) :
      EdgeSpec E unit target a ↔ E target domain ∧ ((target = c ∧ a = one) ∨ (target ≠ c ∧ a = zero)) :=
    ((unitEdges c unit).mp edge).2.2 target a
  obtain ⟨expand, retract, expandLinear, retractLinear, composite⟩ :=
    exists_linearSplitting_of_bases E model omegaSpec field bases vectorSpace setup vectorActionSpec zeroValues full pointwise
      bigSpace smallSpace bigSpaceLaws.additiveGroup smallSpaceLaws.additiveGroup bigAddSpec smallAddSpec
      bigActionSpec smallActionSpec bigSpaceLaws.productCart smallSpaceLaws.productCart bigSpaceLaws.actionMap smallSpaceLaws.actionMap
      blocksGraph blocksFinite blocksNonempty blocksSubset disjoint unitsMap unitValues
  exact ⟨big, bigSquare, bigAdd, bigZero, bigProduct, bigAction, small, smallSquare, smallAdd, smallZero, smallProduct, smallAction,
    expand, retract, bigSpaceLaws, smallSpaceLaws, bigSpace, smallSpace, bigAddSpec, bigActionSpec, smallAddSpec, smallActionSpec,
    expandLinear, retractLinear, composite⟩

#print axioms exists_constructedBlockSplitting_withSpecs

end OAI.PartitionConsistency.InternalConstructedBlockSplittingWithSpecs
