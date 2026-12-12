import InternalProjectedLabelFibers
import InternalBasisLinearProjection
import InternalProjectedEigenCompression
import InternalCanonicalBasisProjection

/-! Project indexed vectors onto the union of earlier finite blocks. -/

namespace OAI.PartitionConsistency.InternalPastBlockProjections

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalProjectionLinearity InternalBasisLinearProjection InternalIndependentSubsets
open InternalProjectedLabelFibers InternalProjectedEigenCompression
open InternalCanonicalBasisProjection

variable {M : Type*} (E : M → M → Prop)

/-- Construct the union of the earlier blocks, its linear basis projection,
and the projected indexed family. Every projected support is covered by the
blocks. -/
theorem exists_pastBlockProjectedFamily (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (originalMap : Realize E ![original, theta, vectors] (mapsTo 0 1 2)) :
    ∃ selected finiteSpace coefficientMap projection projected family,
      (∀ b, E b selected ↔ ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block) ∧
      (∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) ∧
      Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2) ∧
      (∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g) ∧
      LinearMapSpec E scalars vectors add action projection ∧
      (∀ vector result originalGraph masked, EdgeSpec E projection vector result →
        EdgeSpec E coefficientMap vector originalGraph → EdgeSpec E coefficientMap result masked →
        ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
          ((E b selected ∧ EdgeSpec E originalGraph b a) ∨ (¬ E b selected ∧ a = scalarZero))) ∧
      Realize E ![projected, theta, vectors] (mapsTo 0 1 2) ∧
      (∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
        EdgeSpec E original i u ∧ EdgeSpec E projection u v) ∧
      (∀ v, E v family ↔ ∃ i, E i theta ∧ EdgeSpec E projected i v) ∧
      ∀ i v graph support b, E i theta → EdgeSpec E projected i v →
        EdgeSpec E coefficientMap v graph → SupportSpec E basis scalarZero graph support → E b support →
        ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block := by
  obtain ⟨range, rangeSpec⟩ := exists_image E model blocksOn (fun _ h => h)
  obtain ⟨selected, unionSpec⟩ := exists_union E model range
  have selectedSpec (b : M) : E b selected ↔ ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block := by
    rw [unionSpec b]
    constructor
    · rintro ⟨block, hb, member⟩
      obtain ⟨j, hj, edge⟩ := (rangeSpec block).mp hb
      exact ⟨j, block, hj, edge, member⟩
    · rintro ⟨j, block, hj, edge, member⟩
      exact ⟨block, (rangeSpec block).mpr ⟨j, hj, edge⟩, member⟩
  obtain ⟨finiteSpace, coefficientMap, projection, finiteSpec, coeffInj, coeffSpec, linear, law, _⟩ :=
    exists_basisLinearProjection E model omegaSpec field space setup basisSpec (selected := selected)
  have coeffMap := ((realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffInj).1
  obtain ⟨projected, projectedMap, projectedSpec⟩ := exists_composition E model originalMap linear.1
  have projectedOn := ((realize_mapsTo E ![projected, theta, vectors] 0 1 2).mp projectedMap).1
  obtain ⟨family, familySpec⟩ := exists_image E model projectedOn (fun _ h => h)
  refine ⟨selected, finiteSpace, coefficientMap, projection, projected, family, selectedSpec, finiteSpec,
    coeffMap, coeffSpec, linear, law, projectedMap, projectedSpec, familySpec, ?_⟩
  intro i v graph support b hi projEdge graphEdge supportSpec bSupport
  obtain ⟨_, originalVector, originalEdge, projectionEdge⟩ := (projectedSpec i v).mp projEdge
  have originalInfo := (realize_mapsTo E ![original, theta, vectors] 0 1 2).mp originalMap
  have originalIn := originalInfo.2 i originalVector hi originalEdge
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  obtain ⟨originalGraph, originalGraphEdge, _⟩ :=
    ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 originalVector originalIn
  obtain ⟨bBasis, scalar, scalarEdge, scalarNonzero⟩ := (supportSpec b).mp bSupport
  have masked := (law originalVector v originalGraph graph projectionEdge originalGraphEdge graphEdge b scalar).mp scalarEdge
  have selectedB : E b selected := by
    rcases masked.2 with ⟨selectedB, _⟩ | ⟨_, zeroEq⟩
    · exact selectedB
    · exact (scalarNonzero zeroEq).elim
  exact (selectedSpec b).mp selectedB

/-- With the displayed ordinal nonembedding, the actual coordinate-projected
family cannot be both injectively indexed and independent. -/
theorem exists_dependent_pastBlockProjection (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (disjoint : ∀ i j bi bj c, E i previous → E j previous →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (originalMap : Realize E ![original, theta, vectors] (mapsTo 0 1 2))
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (obstruction : ∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) :
    ∃ selected projection projected family,
      (∀ b, E b selected ↔ ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block) ∧
      LinearMapSpec E scalars vectors add action projection ∧
      (∃ coefficientMap, Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
        (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
          VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
        Realize E ![basis, scalarZero, selected, vectors, coefficientMap, projection] coordinateProjection) ∧
      (∀ vector graph support b, VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph →
        SupportSpec E basis scalarZero graph support → EdgeSpec E projection vector zero → E b selected → ¬ E b support) ∧
      Realize E ![projected, theta, vectors] (mapsTo 0 1 2) ∧
      (∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
        EdgeSpec E original i u ∧ EdgeSpec E projection u v) ∧
      (∀ v, E v family ↔ ∃ i, E i theta ∧ EdgeSpec E projected i v) ∧
      ¬ (Realize E ![projected, theta, vectors] (injection 0 1 2) ∧
        Independent E w scalars vectors family scalarZero zero alphabet eval) := by
  obtain ⟨selected, finiteSpace, coefficientMap, projection, projected, family, selectedSpec, finiteSpec,
    coeffMap, coeffSpec, linear, law, projectedMap, projectedSpec, familySpec, covered⟩ :=
    exists_pastBlockProjectedFamily E model omegaSpec field space setup basisSpec blocksOn originalMap
  have notIndependent := no_indexed_independence_of_labelRank_obstruction E model omegaSpec field space setup
    basisSpec finiteSpec coeffMap coeffSpec blocksOn blockFinite blockSub familySpec disjoint covered ordinalTheta obstruction
  have kernelAvoids (vector graph support b : M)
      (graphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
      (supportSpec : SupportSpec E basis scalarZero graph support) (kernel : EdgeSpec E projection vector zero)
      (bSelected : E b selected) : ¬ E b support := by
    intro bIn
    obtain ⟨code, combGraph, fold⟩ := graphSpec
    have vectorIn := InternalZeroWordFold.wordFold_result_mem E fold
    have graphEdge := (coeffSpec vector graph).mpr ⟨vectorIn, code, combGraph, fold⟩
    have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
    obtain ⟨zeroGraph, zeroEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2
      zero space.additiveGroup.1
    have zeroGraphSpec := ((coeffSpec zero zeroGraph).mp zeroEdge).2
    obtain ⟨bBasis, a, aEdge, aNonzero⟩ := (supportSpec b).mp bIn
    have zeroCoefficient := (law vector zero graph zeroGraph kernel graphEdge zeroEdge b a).mpr
      ⟨bBasis, .inl ⟨bSelected, aEdge⟩⟩
    exact aNonzero (zeroVector_coefficient_zero E model omegaSpec field space setup basisSpec zeroGraphSpec zeroCoefficient)
  have coeffOn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap).1
  have projectionFormula := (realize_coordinateProjection E basis scalarZero selected vectors coefficientMap projection).mpr ⟨linear.1, law⟩
  exact ⟨selected, projection, projected, family, selectedSpec, linear, ⟨coefficientMap, coeffOn, coeffSpec, projectionFormula⟩,
    kernelAvoids, projectedMap, projectedSpec, familySpec, notIndependent⟩

#print axioms exists_dependent_pastBlockProjection

#print axioms exists_pastBlockProjectedFamily

end OAI.PartitionConsistency.InternalPastBlockProjections
