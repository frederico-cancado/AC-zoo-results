module

public import ACZoo.Part01
public import ACZoo.Part03
public import ACZoo.Part04
public import ACZoo.Part05
public import ACZoo.Part10
public import ACZoo.Part16

@[expose] public section

/- InternalCanonicalBasisProjection · Frederico Cançado, CC BY 4.0. -/
section

/-! First-order uniqueness of basis-coordinate projections. -/

namespace OAI.PartitionConsistency.InternalCanonicalBasisProjection

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalBasisLinearProjection
open InternalWordInduction InternalWordOperations
open InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- A vector-space map with the expected mask on basis coefficient graphs. -/
def CoordinateProjection (basis scalarZero selected vectors coefficientMap projection : M) : Prop :=
  Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
  ∀ vector result original masked, EdgeSpec E projection vector result →
    EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap result masked →
    ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
      ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero))

def coordinateProjection : Formula 6 :=
  (mapsTo 5 3 3).conj (.all (.all (.all (.all
    (((edge 5 6 7).conj ((edge 4 6 8).conj (edge 4 7 9))).imp
      (.all (.all ((edge 9 10 11).iff
        ((Formula.mem 10 0).conj (((Formula.mem 10 2).conj (edge 8 10 11)).disj
          ((Formula.mem 10 2).neg.conj (Formula.equal 11 1))))))))))))

theorem realize_coordinateProjection (basis scalarZero selected vectors coefficientMap projection : M) :
    Realize E ![basis, scalarZero, selected, vectors, coefficientMap, projection] coordinateProjection ↔
      CoordinateProjection E basis scalarZero selected vectors coefficientMap projection := by
  simp [coordinateProjection, CoordinateProjection, Realize, realize_mapsTo, realize_edge, and_imp, iff_def]

/-- The coordinate law makes the projection unique whenever the coefficient
map is injective. -/
theorem coordinateProjection_unique (model : Models E ZF)
    {basis scalars scalarZero selected vectors finiteSpace coefficientMap first second : M}
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (finiteMaps : ∀ g, E g finiteSpace → Realize E ![g, basis, scalars] (mapsTo 0 1 2))
    (firstSpec : CoordinateProjection E basis scalarZero selected vectors coefficientMap first)
    (secondSpec : CoordinateProjection E basis scalarZero selected vectors coefficientMap second) : first = second := by
  have coeffInfo := (realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffInj
  have coeffMap := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffInfo.1
  have firstMap := (realize_mapsTo E ![first, vectors, vectors] 0 1 2).mp firstSpec.1
  have secondMap := (realize_mapsTo E ![second, vectors, vectors] 0 1 2).mp secondSpec.1
  have sameValue (vector result other : M) (firstEdge : EdgeSpec E first vector result)
      (secondEdge : EdgeSpec E second vector other) : result = other := by
    have vectorIn := edge_mem_domain E firstMap.1 firstEdge
    have resultIn := firstMap.2 vector result vectorIn firstEdge
    have otherIn := secondMap.2 vector other vectorIn secondEdge
    obtain ⟨original, originalEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffMap.1).2 vector vectorIn
    obtain ⟨masked, maskedEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffMap.1).2 result resultIn
    obtain ⟨otherMasked, otherMaskedEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffMap.1).2 other otherIn
    have maskedIn := coeffMap.2 result masked resultIn maskedEdge
    have otherMaskedIn := coeffMap.2 other otherMasked otherIn otherMaskedEdge
    have maskedOn := ((realize_mapsTo E ![masked, basis, scalars] 0 1 2).mp (finiteMaps masked maskedIn)).1
    have otherMaskedOn := ((realize_mapsTo E ![otherMasked, basis, scalars] 0 1 2).mp (finiteMaps otherMasked otherMaskedIn)).1
    have sameGraph : masked = otherMasked := functionGraph_ext E model maskedOn otherMaskedOn fun b a =>
      (firstSpec.2 vector result original masked firstEdge originalEdge maskedEdge b a).trans
        (secondSpec.2 vector other original otherMasked secondEdge originalEdge otherMaskedEdge b a).symm
    subst otherMasked
    exact coeffInfo.2 result other masked resultIn otherIn maskedEdge otherMaskedEdge
  apply functionGraph_ext E model firstMap.1 secondMap.1
  intro vector result
  constructor
  · intro firstEdge
    have vectorIn := edge_mem_domain E firstMap.1 firstEdge
    obtain ⟨other, secondEdge, _⟩ := ((realize_functionOn E ![second, vectors] 0 1).mp secondMap.1).2 vector vectorIn
    exact (sameValue vector result other firstEdge secondEdge).symm ▸ secondEdge
  · intro secondEdge
    have vectorIn := edge_mem_domain E secondMap.1 secondEdge
    obtain ⟨other, firstEdge, _⟩ := ((realize_functionOn E ![first, vectors] 0 1).mp firstMap.1).2 vector vectorIn
    exact (sameValue vector other result firstEdge secondEdge) ▸ firstEdge

/-- One fixed coefficient graph determines one first-order projection for
every internal selected set. -/
theorem existsUnique_coordinateProjection (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support)
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (selected : M) :
    ∃! projection, Realize E ![basis, scalarZero, selected, vectors, coefficientMap, projection] coordinateProjection := by
  obtain ⟨otherFinite, otherCoeff, projection, _, otherInj, otherSpec, linear, law, _⟩ :=
    exists_basisLinearProjection E model omegaSpec field space setup basisSpec (selected := selected)
  have coeffOn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp
    ((realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffInj).1).1
  have otherOn := ((realize_mapsTo E ![otherCoeff, vectors, otherFinite] 0 1 2).mp
    ((realize_injection E ![otherCoeff, vectors, otherFinite] 0 1 2).mp otherInj).1).1
  have same : otherCoeff = coefficientMap := functionGraph_ext E model otherOn coeffOn fun v g =>
    (otherSpec v g).trans (coeffSpec v g).symm
  subst otherCoeff
  have spec : CoordinateProjection E basis scalarZero selected vectors coefficientMap projection := ⟨linear.1, law⟩
  refine ⟨projection, (realize_coordinateProjection E _ _ _ _ _ _).mpr spec, ?_⟩
  intro other otherFormula
  exact coordinateProjection_unique E model coeffInj (fun g hg => ((finiteSpec g).mp hg).1)
    ((realize_coordinateProjection E _ _ _ _ _ _).mp otherFormula) spec




/-- The union of the blocks in a history, as a first-order relation. -/
def pastBlockUnion : Formula 3 := .all ((Formula.mem 3 2).iff
  (.ex (.ex ((Formula.mem 4 0).conj ((edge 1 4 5).conj (Formula.mem 3 5))))))

theorem realize_pastBlockUnion (previous blocks selected : M) :
    Realize E ![previous, blocks, selected] pastBlockUnion ↔
      ∀ b, E b selected ↔ ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block := by
  simp [pastBlockUnion, Realize, realize_edge, iff_def]

/-- The graph of the original indexed family followed by a projection. -/
def projectedFamily : Formula 5 := (mapsTo 4 2 3).conj (.all (.all
  ((edge 4 5 6).iff ((Formula.mem 5 2).conj (.ex ((edge 0 5 7).conj (edge 1 7 6)))))))

theorem realize_projectedFamily (original projection theta vectors projected : M) :
    Realize E ![original, projection, theta, vectors, projected] projectedFamily ↔
      Realize E ![projected, theta, vectors] (mapsTo 0 1 2) ∧
      ∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
        EdgeSpec E original i u ∧ EdgeSpec E projection u v := by
  simp [projectedFamily, Realize, realize_mapsTo, realize_edge, iff_def]

/-- The history union, its coordinate projection, and the projected family
are jointly determined by their first-order descriptions. -/
theorem exists_unique_pastProjectionData (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap theta previous blocks original : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support)
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (originalMap : Realize E ![original, theta, vectors] (mapsTo 0 1 2)) :
    ∃ selected projection projected,
      Realize E ![previous, blocks, selected] pastBlockUnion ∧
      Realize E ![basis, scalarZero, selected, vectors, coefficientMap, projection] coordinateProjection ∧
      Realize E ![original, projection, theta, vectors, projected] projectedFamily ∧
      ∀ otherSelected otherProjection otherProjected,
        Realize E ![previous, blocks, otherSelected] pastBlockUnion →
        Realize E ![basis, scalarZero, otherSelected, vectors, coefficientMap, otherProjection] coordinateProjection →
        Realize E ![original, otherProjection, theta, vectors, otherProjected] projectedFamily →
        otherSelected = selected ∧ otherProjection = projection ∧ otherProjected = projected := by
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
  obtain ⟨projection, projectionFormula, projectionUnique⟩ :=
    existsUnique_coordinateProjection E model omegaSpec field space setup basisSpec finiteSpec coeffInj coeffSpec selected
  have projectionSpec := (realize_coordinateProjection E _ _ _ _ _ _).mp projectionFormula
  obtain ⟨projected, projectedMap, projectedEdges⟩ := exists_composition E model originalMap projectionSpec.1
  have projectedFormula := (realize_projectedFamily E original projection theta vectors projected).mpr ⟨projectedMap, projectedEdges⟩
  refine ⟨selected, projection, projected, (realize_pastBlockUnion E previous blocks selected).mpr selectedSpec,
    projectionFormula, projectedFormula, ?_⟩
  intro otherSelected otherProjection otherProjected otherSelectedFormula otherProjectionFormula otherProjectedFormula
  have selectedEq : otherSelected = selected := model_extensionality E model fun b =>
    ((realize_pastBlockUnion E previous blocks otherSelected).mp otherSelectedFormula b).trans (selectedSpec b).symm
  subst otherSelected
  have projectionEq := projectionUnique otherProjection otherProjectionFormula
  subst otherProjection
  obtain ⟨otherMap, otherEdges⟩ := (realize_projectedFamily E original projection theta vectors otherProjected).mp otherProjectedFormula
  have otherOn := ((realize_mapsTo E ![otherProjected, theta, vectors] 0 1 2).mp otherMap).1
  have projectedOn := ((realize_mapsTo E ![projected, theta, vectors] 0 1 2).mp projectedMap).1
  have projectedEq : otherProjected = projected := functionGraph_ext E model otherOn projectedOn fun i v =>
    (otherEdges i v).trans (projectedEdges i v).symm
  exact ⟨rfl, rfl, projectedEq⟩



end OAI.PartitionConsistency.InternalCanonicalBasisProjection

end

/- InternalPastBlockProjections · Frederico Cançado, CC BY 4.0. -/
section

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





end OAI.PartitionConsistency.InternalPastBlockProjections

end

/- InternalHomogeneousNormalForm · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The ordinal normal form under the homogeneous-generator hypotheses

The copied indices have the order they inherit from the presentation ordinal.
The well-orderable remainder inherits the order of the lexicographic product
into which it injects. Internal order types provide the two ordinal parameters.
-/

namespace OAI.PartitionConsistency.InternalHomogeneousNormalForm

open Formula SetLanguage InternalSlices InternalNormalFormParts
open InternalOrderTypes InternalCardinalNormalForm InternalFinitePreimages

variable {M : Type*} (E : M → M → Prop)

theorem exists_cardinalForm (model : Models E ZF) {A l r : M}
    (hChoice : Realize E Fin.elim0 ACwo)
    (hProducts : Realize E ![A] ordinalProductImages)
    (hImages : Realize E ![A] homogeneousImages) (tags : l ≠ r) (X : M) :
    ∃ alpha beta, Realize E ![alpha] (ordinal 0) ∧ Realize E ![beta] (ordinal 0) ∧
      CardinalForm E A l r X alpha beta := by
  classical
  by_cases nonempty : ∃ x, E x X
  · obtain ⟨eta, hEta, C, hC, f, onto⟩ := (realize_ordinalProductImages E A).mp hProducts X nonempty
    obtain ⟨J, Y, W, P, Q, bound, first, second, sub, cover, disjoint, prod, hFirst, iFirst, hBound, hQ, inj⟩ :=
      exists_normalFormParts E model hChoice hEta hImages hC onto
    obtain ⟨alpha, g, hAlpha, iG, sG⟩ := exists_ordinalEnumeration_of_subset E model hEta sub
    obtain ⟨beta, h, hBeta, iH, sH⟩ := exists_ordinalEnumeration_of_productInjection E model hEta hBound hQ inj
    exact ⟨alpha, beta, hAlpha, hBeta,
      cardinalForm_of_parts E model tags cover disjoint prod iFirst hFirst iG sG iH sH⟩
  · have empty : InternalAntichains.EmptySpec E X := fun x hx => nonempty ⟨x, hx⟩
    have hX := empty_is_ordinal E model empty
    exact ⟨X, X, hX, hX, cardinalForm_empty E model empty⟩

end OAI.PartitionConsistency.InternalHomogeneousNormalForm

end

/- InternalGeneratorMinimum · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The least non-well-orderable cardinal under the generator hypotheses

The October 7 report observes that each non-well-orderable set admits an
injection from the homogeneous generator. The copied part of its presentation
must have a slice, since the other part embeds in a product of two ordinals.
-/

namespace OAI.PartitionConsistency.InternalGeneratorMinimum

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalCardinalMinima InternalCardinalNormalForm InternalLeastCodes InternalNormalFormParts
open InternalOrdinalOrder InternalOrdinalBounds InternalPowersetWellOrdering

variable {M : Type*} (E : M → M → Prop)

/-- The copy of the first factor at a specified second coordinate is internal. -/
private theorem injects_into_slice (model : Models E ZF) {prod a b i : M}
    (hProd : Realize E ![prod, a, b] (cartesian 0 1 2)) (hi : E i b) :
    Injects E a prod := by
  let pairAt : Formula 3 := orderedPair 2 1 0
  have meaning (x y : M) :
      Realize E (Fin.snoc (Fin.snoc ![i] x) y) pairAt ↔ OrderedPairSpec E y x i :=
    realize_orderedPair E _ 2 1 0
  have unique (x : M) (_ : E x a) : ∃! y, Realize E (Fin.snoc (Fin.snoc ![i] x) y) pairAt := by
    obtain ⟨y, hy⟩ := orderedPair_exists E model x i
    exact ⟨y, (meaning x y).mpr hy, fun z hz => orderedPair_unique E model ((meaning x z).mp hz) hy⟩
  obtain ⟨f, graph, edges⟩ := exists_functionGraph E model pairAt ![i] a unique
  have pair (x y : M) (h : EdgeSpec E f x y) : OrderedPairSpec E y x i :=
    (meaning x y).mp (((edges x y).mp ((realize_edge E ![f, x, y] 0 1 2).mpr h)).2)
  refine ⟨f, (realize_injection E ![f, a, prod] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · exact (realize_mapsTo E ![f, a, prod] 0 1 2).mpr ⟨graph, fun x y hx h =>
      ((realize_cartesian E ![prod, a, b] 0 1 2).mp hProd y).mpr ⟨x, i, hx, hi, pair x y h⟩⟩
  · exact fun x z y _ _ hx hz => (orderedPair_injective E (pair x y hx) (pair z y hz)).1

/-- The homogeneous generator embeds in every non-well-orderable set. -/
theorem generator_injects_of_not_wellorderable (model : Models E ZF) {a x : M}
    (ordinalChoice : Realize E Fin.elim0 ACwo)
    (products : Realize E ![a] ordinalProductImages)
    (homogeneous : Realize E ![a] homogeneousImages)
    (notWO : ¬ Realize E ![x] (wellorderable 0)) : Injects E a x := by
  classical
  have nonempty : ∃ y, E y x := by
    by_contra none
    have ord := InternalFinitePreimages.empty_is_ordinal E model (x := x) (fun y hy => none ⟨y, hy⟩)
    exact notWO ((InternalEmbeddingOrdinals.realize_wellorderable E ![x] 0).mpr
      ⟨x, ord, injects_refl E model x⟩)
  obtain ⟨eta, etaOrd, prod, hProd, f, onto⟩ := (realize_ordinalProductImages E a).mp products x nonempty
  obtain ⟨j, copied, other, p, q, bound, b, g, _, cover, _, hp, bs, bi, boundOrd, hq, gi⟩ :=
    exists_normalFormParts E model ordinalChoice etaOrd homogeneous hProd onto
  have otherWO := wellorderable_of_injects E model ⟨g, gi⟩ (wellorderable_ordinalProduct E model etaOrd boundOrd hq)
  have someIndex : ∃ i, E i j := by
    by_contra none
    have emptyProduct (t : M) (ht : E t p) : False := by
      obtain ⟨_, i, _, hi, _⟩ := ((realize_cartesian E ![p, a, j] 0 1 2).mp hp t).mp ht
      exact none ⟨i, hi⟩
    have noCopy (y : M) (hy : E y copied) : False := by
      obtain ⟨pair, hPair, _⟩ := ((realize_surjection E ![b, p, copied] 0 1 2).mp bs).2 y hy
      exact emptyProduct pair hPair
    have subset (y : M) (hy : E y x) : E y other :=
      ((cover y).mp hy).elim (fun hc => (noCopy y hc).elim) id
    exact notWO (wellorderable_of_injects E model (exists_inclusion_injection E model subset) otherWO)
  obtain ⟨i, hi⟩ := someIndex
  exact injects_trans E model (injects_into_slice E model hp hi)
    (injects_trans E model ⟨b, bi⟩ (exists_inclusion_injection E model (fun y hy => (cover y).mpr (.inl hy))))

def reversedPair : Formula 2 :=
  .ex (.ex ((orderedPair 0 2 3).conj (orderedPair 1 3 2)))

private theorem realize_reversedPair (p q : M) :
    Realize E ![p, q] reversedPair ↔ ∃ x y, OrderedPairSpec E p x y ∧ OrderedPairSpec E q y x := by
  simp only [reversedPair, Realize, realize_orderedPair]
  rfl

private theorem wellorderable_of_swapped_product (model : Models E ZF) {a b p q : M}
    (left : Realize E ![p, a, b] (cartesian 0 1 2)) (right : Realize E ![q, b, a] (cartesian 0 1 2))
    (qWO : Realize E ![q] (wellorderable 0)) : Realize E ![p] (wellorderable 0) := by
  refine wellorderable_of_separating_codes E model qWO reversedPair ?_ ?_
  · intro point hPoint
    obtain ⟨x, y, hx, hy, pair⟩ := ((realize_cartesian E ![p, a, b] 0 1 2).mp left point).mp hPoint
    obtain ⟨code, reversed⟩ := orderedPair_exists E model y x
    exact ⟨code, ((realize_cartesian E ![q, b, a] 0 1 2).mp right code).mpr ⟨y, x, hy, hx, reversed⟩,
      (realize_reversedPair E point code).mpr ⟨x, y, pair, reversed⟩⟩
  · intro point other code _ _ hPoint hOther
    obtain ⟨x, y, pair, reversed⟩ := (realize_reversedPair E point code).mp hPoint
    obtain ⟨z, w, pair', reversed'⟩ := (realize_reversedPair E other code).mp hOther
    obtain ⟨eqY, eqX⟩ := orderedPair_injective E reversed reversed'
    subst z
    subst w
    exact orderedPair_unique E model pair pair'

def leastPreimage : Formula 3 :=
  (edge 0 2 1).conj (.all ((Formula.mem 3 2).imp (edge 0 3 1).neg))

private theorem realize_leastPreimage (f y i : M) :
    Realize E (Fin.snoc ![f, y] i) leastPreimage ↔
      EdgeSpec E f i y ∧ ∀ j, E j i → ¬ EdgeSpec E f j y := by
  simp only [leastPreimage, Realize, realize_edge]
  rfl

/-- A surjective image of an internal ordinal is well-orderable in ZF.
Replacement collects the least preimage of each point. -/
theorem wellorderable_of_ordinal_surjection (model : Models E ZF) {o x f : M}
    (ord : Realize E ![o] (ordinal 0)) (onto : Realize E ![f, o, x] (surjection 0 1 2)) :
    Realize E ![x] (wellorderable 0) := by
  let preimage : Formula 3 := edge 0 2 1
  let values := (realize_surjection E ![f, o, x] 0 1 2).mp onto
  have fGraph := (realize_functionOn E ![f, o] 0 1).mp
    ((realize_mapsTo E ![f, o, x] 0 1 2).mp values.1).1
  let boundedLeast : Formula 4 := (Formula.mem 3 1).conj (rename ![0, 2, 3] leastPreimage)
  have meaning (y i : M) : Realize E (Fin.snoc (Fin.snoc ![f, o] y) i) boundedLeast ↔
      E i o ∧ EdgeSpec E f i y ∧ ∀ j, E j i → ¬ EdgeSpec E f j y := by
    have env : Fin.snoc (Fin.snoc ![f, o] y) i ∘ ![0, 2, 3] = Fin.snoc ![f, y] i := by
      funext k
      fin_cases k <;> rfl
    simp only [boundedLeast, Realize, realize_rename, env, realize_leastPreimage]
    rfl
  have unique (y : M) (hy : E y x) :
      ∃! i, Realize E (Fin.snoc (Fin.snoc ![f, o] y) i) boundedLeast := by
    obtain ⟨i, hi, edgeI⟩ := values.2 y hy
    have reads (j : M) : Realize E (Fin.snoc ![f, y] j) preimage ↔ EdgeSpec E f j y :=
      realize_edge E _ 0 2 1
    obtain ⟨j, ⟨ordJ, edgeJ, minimum⟩, only⟩ := existsUnique_leastOrdinal E model preimage ![f, y]
      ⟨i, ordinal_of_mem E model ord hi, (reads i).mpr edgeI⟩
    have jIn : E j o := by
      rcases ordinal_trichotomy E model ordJ (ordinal_of_mem E model ord hi) with same | before | after
      · exact same ▸ hi
      · exact ordinal_transitive E ord hi before
      · exact (minimum i (ordinal_of_mem E model ord hi) ((reads i).mpr edgeI) after).elim
    refine ⟨j, (meaning y j).mpr ⟨jIn, (reads j).mp edgeJ, fun k hk he =>
      minimum k (ordinal_of_mem E model ordJ hk) ((reads k).mpr he) hk⟩, ?_⟩
    intro k hk
    obtain ⟨inO, hEdge, least⟩ := (meaning y k).mp hk
    exact only k ⟨ordinal_of_mem E model ord inO, (reads k).mpr hEdge,
      fun m _ h => fun hm => least m hm ((reads m).mp h)⟩
  obtain ⟨g, graph, edges⟩ := exists_functionGraph E model boundedLeast ![f, o] x unique
  have spec (y i : M) (h : EdgeSpec E g y i) :
      E i o ∧ EdgeSpec E f i y ∧ ∀ j, E j i → ¬ EdgeSpec E f j y :=
    (meaning y i).mp (((edges y i).mp ((realize_edge E ![g, y, i] 0 1 2).mpr h)).2)
  refine (InternalEmbeddingOrdinals.realize_wellorderable E ![x] 0).mpr ⟨o, ord, g,
    (realize_injection E ![g, x, o] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · exact (realize_mapsTo E ![g, x, o] 0 1 2).mpr ⟨graph, fun y i _ h => (spec y i h).1⟩
  · intro y z i _ _ hy hz
    obtain ⟨_, _, single⟩ := fGraph.2 i (spec y i hy).1
    exact (single y (spec y i hy).2.1).trans (single z (spec z i hz).2.1).symm

/-- In the absence of Choice, an ordinal-product generator is itself
non-well-orderable. Together with the injection theorem this shows it has
the least non-well-orderable cardinal. -/
theorem generator_not_wellorderable_of_not_AC (model : Models E ZF) {a : M}
    (products : Realize E ![a] ordinalProductImages) (notAC : ¬ Realize E Fin.elim0 AC) :
    ¬ Realize E ![a] (wellorderable 0) := by
  classical
  intro aWO
  apply notAC
  apply realize_AC_of_all_sets_wellorderable E model
  intro x
  by_cases has : ∃ y, E y x
  · obtain ⟨eta, etaOrd, prod, hProd, f, onto⟩ := (realize_ordinalProductImages E a).mp products x has
    obtain ⟨swap, hSwap⟩ := InternalSetOperations.exists_cartesian E model eta a
    have prodWO := wellorderable_of_swapped_product E model hProd hSwap
      (wellorderable_product_with_ordinal E model etaOrd aWO hSwap)
    obtain ⟨o, g, ord, gi, gs⟩ := exists_ordinalBijection_of_wellorderable E model prodWO
    obtain ⟨rev, _, rs, _⟩ := exists_inverse_bijection E model gi gs
    obtain ⟨_, hs⟩ := exists_composition_surjection E model rs onto
    exact wellorderable_of_ordinal_surjection E model ord hs
  · have ord := InternalFinitePreimages.empty_is_ordinal E model (x := x) (fun y hy => has ⟨y, hy⟩)
    exact (InternalEmbeddingOrdinals.realize_wellorderable E ![x] 0).mpr ⟨x, ord, injects_refl E model x⟩

def leastGeneratorCardinal : Sentence :=
  (ACwo.conj AC.neg).imp (.all ((ordinalProductImages.conj homogeneousImages).imp
    ((wellorderable 0).neg.conj (.all ((wellorderable 1).neg.imp (embeds 0 1))))))

theorem realize_leastGeneratorCardinal (model : Models E ZF) :
    Realize E Fin.elim0 leastGeneratorCardinal := by
  intro hypothesis a generator
  have aEnv : Fin.snoc (Fin.elim0 : Fin 0 → M) a = ![a] := by
    funext i
    fin_cases i
    rfl
  have products : Realize E ![a] ordinalProductImages := aEnv ▸ generator.1
  have homogeneous : Realize E ![a] homogeneousImages := aEnv ▸ generator.2
  refine ⟨?_, ?_⟩
  · rw [aEnv]
    exact generator_not_wellorderable_of_not_AC E model products hypothesis.2
  · intro x xNotWO
    let env : Fin 2 → M := Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) a) x
    apply (realize_embeds E env 0 1).mpr
    apply generator_injects_of_not_wellorderable E model hypothesis.1 products homogeneous
    exact fun wo => xNotWO ((InternalEmbeddingOrdinals.realize_wellorderable E env 1).mpr
      ((InternalEmbeddingOrdinals.realize_wellorderable E ![x] 0).mp wo))

/-- The report's least-cardinal assertion follows from the homogeneous
generator assumptions and the original model's choice hypotheses. -/
theorem derives_leastGeneratorCardinal :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 leastGeneratorCardinal) := by
  classical
  let T : Theory := insert leastGeneratorCardinal.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model leastGeneratorCardinal.neg (Set.mem_insert _ _) (realize_leastGeneratorCardinal member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalGeneratorMinimum

end

/- InternalHartogsInitial · Frederico Cançado, CC BY 4.0. -/
section

/-! Initiality and infinitude of the finite-subset Hartogs bound. -/

namespace OAI.PartitionConsistency.InternalHartogsInitial

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalFiniteOrdinalTypes InternalOmegaBounds
open InternalOrdinalBounds InternalOrdinalOrder InternalHartogs InternalOwnerHartogs
open InternalCardinalMinima

variable {M : Type*} (E : M → M → Prop)

/-- The Hartogs ordinal does not inject into its defining set. -/
theorem hartogs_not_injects (model : Models E ZF) {target theta : M}
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1)) : ¬ Injects E theta target := by
  have spec := (realize_hartogsFor E ![target, theta] 0 1).mp hartogs
  intro injection
  exact mem_irrefl E model theta ((spec.2 theta).mpr ⟨spec.1, injection⟩)

/-- The Hartogs ordinal is initial: it cannot inject into a smaller ordinal. -/
theorem hartogs_initial (model : Models E ZF) {target theta below : M}
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1)) (belowTheta : E below theta) :
    ¬ Injects E theta below := by
  have spec := (realize_hartogsFor E ![target, theta] 0 1).mp hartogs
  intro injection
  exact hartogs_not_injects E model hartogs (injects_trans E model injection ((spec.2 below).mp belowTheta).2)

/-- Any set embedding into an ordinal below a Hartogs ordinal is too small
to admit an injection from that Hartogs ordinal. -/
theorem hartogs_not_injects_of_bound (model : Models E ZF) {target theta small bound : M}
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1)) (boundBelow : E bound theta)
    (smallIntoBound : Injects E small bound) : ¬ Injects E theta small := by
  intro injection
  exact hartogs_initial E model hartogs boundBelow (injects_trans E model injection smallIntoBound)

/-- Fixing a member of the left factor embeds the right factor in a product. -/
theorem injects_right_factor (model : Models E ZF) {left right product point : M}
    (cart : Realize E ![product, left, right] (cartesian 0 1 2)) (pointIn : E point left) :
    Injects E right product := by
  let pairAt : Formula 3 := orderedPair 2 0 1
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc ![point] x) y) pairAt ↔ OrderedPairSpec E y point x :=
    realize_orderedPair E _ 2 0 1
  have unique (x : M) (_ : E x right) : ∃! y, Realize E (Fin.snoc (Fin.snoc ![point] x) y) pairAt := by
    obtain ⟨y, hy⟩ := orderedPair_exists E model point x
    exact ⟨y, (meaning x y).mpr hy, fun z hz => orderedPair_unique E model ((meaning x z).mp hz) hy⟩
  obtain ⟨f, graph, edges⟩ := exists_functionGraph E model pairAt ![point] right unique
  have pair (x y : M) (h : EdgeSpec E f x y) : OrderedPairSpec E y point x :=
    (meaning x y).mp (((edges x y).mp ((realize_edge E ![f, x, y] 0 1 2).mpr h)).2)
  refine ⟨f, (realize_injection E ![f, right, product] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · exact (realize_mapsTo E ![f, right, product] 0 1 2).mpr ⟨graph, fun x y hx h =>
      ((realize_cartesian E ![product, left, right] 0 1 2).mp cart y).mpr ⟨point, x, pointIn, hx, pair x y h⟩⟩
  · exact fun x z y _ _ hx hz => (orderedPair_injective E (pair x y hx) (pair z y hz)).2

/-- The manuscript's finite-subset Hartogs ordinal contains omega, even when
the character set is empty. -/
theorem omega_mem_finiteSubsetHartogs (model : Models E ZF)
    {characters finiteSets w target theta : M}
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, finiteSets, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1)) : E w theta := by
  obtain ⟨empty, emptyRealize⟩ := model emptySet IsZFAxiom.emptySet
  have emptySpec := (realize_empty E ![empty] 0).mp emptyRealize
  have emptyIn : E empty finiteSets := (finiteSpec empty).mpr
    ⟨fun b hb => (emptySpec b hb).elim, empty_is_finite E model emptySpec⟩
  have omegaIntoTarget := injects_right_factor E model product emptyIn
  exact ((realize_hartogsFor E ![target, theta] 0 1).mp hartogs).2 w |>.mpr
    ⟨omega_is_ordinal E model hw, omegaIntoTarget⟩

/-- The same Hartogs ordinal is not internally finite, and contains every
internally finite ordinal. -/
theorem finite_ordinals_below_finiteSubsetHartogs (model : Models E ZF)
    {characters finiteSets w target theta : M}
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, finiteSets, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1)) :
    ¬ Realize E ![theta] finiteFormula ∧
    ∀ o, Realize E ![o] (ordinal 0) → Realize E ![o] finiteFormula → E o theta := by
  have wIn := omega_mem_finiteSubsetHartogs E model finiteSpec hw product hartogs
  have thetaOrd := ((realize_hartogsFor E ![target, theta] 0 1).mp hartogs).1
  constructor
  · intro finite
    have thetaInW := finiteOrdinal_mem_omega E model hw thetaOrd finite
    exact mem_irrefl E model w (ordinal_transitive E (omega_is_ordinal E model hw) thetaInW wIn)
  · intro o ord finite
    exact ordinal_transitive E thetaOrd wIn (finiteOrdinal_mem_omega E model hw ord finite)

/-- The finite-subset Hartogs ordinal cannot inject into any internally
countable target. This gives the recursion obstruction once its label-rank
target is shown to embed into omega. -/
theorem finiteSubsetHartogs_not_injects_countable (model : Models E ZF)
    {characters finiteSets w target theta small : M}
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, finiteSets, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (smallCountable : Injects E small w) : ¬ Injects E theta small :=
  hartogs_not_injects_of_bound E model hartogs
    (omega_mem_finiteSubsetHartogs E model finiteSpec hw product hartogs) smallCountable

/-- Second coordinate of a Kuratowski pair. -/
def secondCoordinate : Formula 2 := .ex (orderedPair 0 2 1)

private theorem realize_secondCoordinate (pair second : M) :
    Realize E ![pair, second] secondCoordinate ↔ ∃ first, OrderedPairSpec E pair first second := by
  simp [secondCoordinate, Realize, realize_orderedPair]

/-- A product with at most one left coordinate injects into its right factor. -/
theorem product_injects_right_of_subsingleton (model : Models E ZF) {left right product : M}
    (cart : Realize E ![product, left, right] (cartesian 0 1 2))
    (subsingleton : ∀ a b, E a left → E b left → a = b) : Injects E product right := by
  have env (pair second : M) : Fin.snoc (Fin.snoc Fin.elim0 pair) second = ![pair, second] := by
    funext i; fin_cases i <;> rfl
  have total (pair : M) (hp : E pair product) : ∃! second,
      Realize E (Fin.snoc (Fin.snoc Fin.elim0 pair) second) secondCoordinate := by
    simp only [env]
    obtain ⟨first, second, _, _, pairSpec⟩ := ((realize_cartesian E ![product, left, right] 0 1 2).mp cart pair).mp hp
    refine ⟨second, (realize_secondCoordinate E pair second).mpr ⟨first, pairSpec⟩, ?_⟩
    intro other otherSpec
    obtain ⟨otherFirst, otherPair⟩ := (realize_secondCoordinate E pair other).mp otherSpec
    exact (orderedPair_injective E otherPair pairSpec).2
  obtain ⟨f, on, edgeSpec⟩ := exists_functionGraph E model secondCoordinate Fin.elim0 product total
  have spec (pair second : M) : EdgeSpec E f pair second ↔ E pair product ∧
      ∃ first, OrderedPairSpec E pair first second := by
    exact (realize_edge E ![f, pair, second] 0 1 2).symm.trans
      ((edgeSpec pair second).trans (and_congr_right fun _ => (env pair second) ▸ realize_secondCoordinate E pair second))
  have cartSpec := (realize_cartesian E ![product, left, right] 0 1 2).mp cart
  refine ⟨f, (realize_injection E ![f, product, right] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · refine (realize_mapsTo E ![f, product, right] 0 1 2).mpr ⟨on, ?_⟩
    intro pair second hp edge
    obtain ⟨_, first, pairSpec⟩ := (spec pair second).mp edge
    obtain ⟨a, b, _, hb, pairSpec'⟩ := cartSpec pair |>.mp hp
    have equal := (orderedPair_injective E pairSpec pairSpec').2
    exact equal.symm ▸ hb
  · intro p q second hp hq ep eq
    obtain ⟨_, a, pPair⟩ := (spec p second).mp ep
    obtain ⟨_, b, qPair⟩ := (spec q second).mp eq
    obtain ⟨a', _, ha, _, pa⟩ := cartSpec p |>.mp hp
    obtain ⟨b', _, hb, _, qb⟩ := cartSpec q |>.mp hq
    have sameA := (orderedPair_injective E pPair pa).1
    have sameB := (orderedPair_injective E qPair qb).1
    have ab : a = b := sameA.trans ((subsingleton a' b' ha hb).trans sameB.symm)
    exact orderedPair_unique E model pPair (ab.symm ▸ qPair)

/-- The ordinal nonembedding required by the proposal recursion holds at
the empty initial stage. -/
theorem emptyStage_nonembedding (model : Models E ZF)
    {characters characterFinite w target theta previous : M}
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (previousEmpty : EmptySpec E previous) :
    ∀ finiteSets stageTarget,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![stageTarget, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, stageTarget] (injection 0 1 2) := by
  intro finiteSets stageTarget finiteSpec stageProduct
  have subsingleton (a b : M) (ha : E a finiteSets) (hb : E b finiteSets) : a = b := by
    apply model_extensionality E model
    intro x
    have noA (hx : E x a) : False := previousEmpty x (((finiteSpec a).mp ha).1 x hx)
    have noB (hx : E x b) : False := previousEmpty x (((finiteSpec b).mp hb).1 x hx)
    exact ⟨fun hx => (noA hx).elim, fun hx => (noB hx).elim⟩
  have countable := product_injects_right_of_subsingleton E model stageProduct subsingleton
  exact finiteSubsetHartogs_not_injects_countable E model characterFiniteSpec hw product hartogs countable









end OAI.PartitionConsistency.InternalHartogsInitial

end

/- InternalFinitePastDependence · Frederico Cançado, CC BY 4.0. -/
section

/-! Dependence of past-block projections at finite stages. -/

namespace OAI.PartitionConsistency.InternalFinitePastDependence

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteFamilyUnion InternalFiniteIndependentSpan InternalBasisSpanSupport
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalIndependentSubsets InternalLinearSpan InternalProjectedLabelFibers InternalPastBlockProjections
open InternalHartogsInitial InternalHartogs InternalFiniteSets InternalProjectionLinearity
open InternalCanonicalBasisProjection InternalProjectedEigenCompression

variable {M : Type*} (E : M → M → Prop)

/-- Every member of the model's omega is internally finite. -/
theorem omega_member_is_finite (model : Models E ZF) {w n : M}
    (omegaSpec : Realize E ![w] (omega 0)) (nIn : E n w) : Realize E ![n] finiteFormula := by
  let identity : Formula 2 := Formula.equal 0 1
  have total (x : M) (_ : E x n) : ∃! y, Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) identity :=
    ⟨x, rfl, fun y h => h.symm⟩
  obtain ⟨f, on, edges⟩ := exists_functionGraph E model identity Fin.elim0 n total
  have edgeSpec (x y : M) : EdgeSpec E f x y ↔ E x n ∧ x = y :=
    (realize_edge E ![f, x, y] 0 1 2).symm.trans (edges x y)
  have maps : Realize E ![f, n, n] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![f, n, n] 0 1 2).mpr ⟨on, fun x y hx edge => ((edgeSpec x y).mp edge).2 ▸ hx⟩
  have inj : Realize E ![f, n, n] (injection 0 1 2) := by
    refine (realize_injection E ![f, n, n] 0 1 2).mpr ⟨maps, ?_⟩
    intro x y z _ _ hx hy
    exact ((edgeSpec x z).mp hx).2.trans ((edgeSpec y z).mp hy).2.symm
  have surj : Realize E ![f, n, n] (surjection 0 1 2) :=
    (realize_surjection E ![f, n, n] 0 1 2).mpr
      ⟨maps, fun x hx => ⟨x, hx, (edgeSpec x x).mpr ⟨hx, rfl⟩⟩⟩
  exact (realize_finiteFormula E n).mpr ⟨w, omegaSpec, n, nIn, f, inj, surj⟩

/-- For a finite history, the selected coordinates form a finite-dimensional
space, so an infinite ordinal-indexed family of projections is dependent. -/
theorem exists_finitePast_dependentProjection (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (previousFinite : Realize E ![previous] finiteFormula)
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (originalMap : Realize E ![original, theta, vectors] (mapsTo 0 1 2))
    (thetaInfinite : ¬ Realize E ![theta] finiteFormula) :
    ∃ selected projection projected family,
      (∀ b, E b selected ↔ ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block) ∧
      Realize E ![selected] finiteFormula ∧
      (∀ b, E b selected → E b basis) ∧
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
  have selectedFinite := finite_union_of_finite_family E model previousFinite blocksOn blockFinite selectedSpec
  have selectedSub (b : M) (hb : E b selected) : E b basis := by
    obtain ⟨j, block, hj, edge, member⟩ := (selectedSpec b).mp hb
    exact blockSub j block b hj edge member
  have dependent : ¬ (Realize E ![projected, theta, vectors] (injection 0 1 2) ∧
      Independent E w scalars vectors family scalarZero zero alphabet eval) := by
    rintro ⟨projectedInj, independent⟩
    have projectedInfo := (realize_injection E ![projected, theta, vectors] 0 1 2).mp projectedInj
    have projectedInfoMap := (realize_mapsTo E ![projected, theta, vectors] 0 1 2).mp projectedInfo.1
    have projectedIntoFamily : Realize E ![projected, theta, family] (injection 0 1 2) := by
      refine (realize_injection E ![projected, theta, family] 0 1 2).mpr ⟨?_, projectedInfo.2⟩
      exact (realize_mapsTo E ![projected, theta, family] 0 1 2).mpr
        ⟨projectedInfoMap.1, fun i v hi edge => (familySpec v).mpr ⟨i, hi, edge⟩⟩
    obtain ⟨supports, supportsOn, supportsFinite, supportData⟩ :=
      exists_indexedBasisSupports E model finiteSpec coeffMap projectedMap
    have span (v : M) (hv : E v family) : Spanned E w scalars vectors selected zero alphabet eval v := by
      obtain ⟨i, hi, projectedEdge⟩ := (familySpec v).mp hv
      obtain ⟨support, supportEdge, _⟩ := ((realize_functionOn E ![supports, theta] 0 1).mp supportsOn).2 i hi
      obtain ⟨graph, graphEdge, supportSpec, supportFinite⟩ := supportData i v support projectedEdge supportEdge
      have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
      have graphIn := coeffInfo.2 v graph ((coeffSpec v graph).mp graphEdge).1 graphEdge
      have graphMap := ((finiteSpec graph).mp graphIn).1
      have supportSub (b : M) (hb : E b support) : E b selected := by
        obtain ⟨j, block, hj, blockEdge, member⟩ := covered i v graph support b hi projectedEdge graphEdge supportSpec hb
        exact (selectedSpec b).mpr ⟨j, block, hj, blockEdge, member⟩
      exact basisSupported_spanned E model omegaSpec field space setup basisSpec.1
        ((coeffSpec v graph).mp graphEdge).2 graphMap supportFinite supportSpec supportSub
    have finiteTheta := indexed_independent_in_finite_basisSpan_finite E model omegaSpec field space setup basisSpec finiteSpec
      coeffMap coeffSpec selectedFinite selectedSub independent span projectedIntoFamily
    exact thetaInfinite finiteTheta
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
  exact ⟨selected, projection, projected, family, selectedSpec, selectedFinite, selectedSub, linear,
    ⟨coefficientMap, coeffOn, coeffSpec, projectionFormula⟩, kernelAvoids, projectedMap, projectedSpec, familySpec, dependent⟩

/-- In the manuscript's Hartogs setup, finite past blocks always give a
dependent projection family. -/
theorem finitePast_dependence_at_finiteSubsetHartogs (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original characters characterFinite target : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (previousFinite : Realize E ![previous] finiteFormula)
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (originalMap : Realize E ![original, theta, vectors] (mapsTo 0 1 2))
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (product : Realize E ![target, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1)) :
    ∃ selected projection projected family,
      (∀ b, E b selected ↔ ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block) ∧
      Realize E ![selected] finiteFormula ∧ (∀ b, E b selected → E b basis) ∧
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
  have thetaInfinite := (finite_ordinals_below_finiteSubsetHartogs E model characterFiniteSpec omegaSpec product hartogs).1
  exact exists_finitePast_dependentProjection E model omegaSpec field space setup basisSpec blocksOn previousFinite
    blockFinite blockSub originalMap thetaInfinite

theorem omegaStage_dependence_at_finiteSubsetHartogs (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original characters characterFinite target : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (previousIn : E previous w)
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (originalMap : Realize E ![original, theta, vectors] (mapsTo 0 1 2))
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (product : Realize E ![target, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1)) :
    ∃ selected projection projected family,
      (∀ b, E b selected ↔ ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block) ∧
      Realize E ![selected] finiteFormula ∧ (∀ b, E b selected → E b basis) ∧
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
  exact finitePast_dependence_at_finiteSubsetHartogs E model omegaSpec field space setup basisSpec blocksOn
    (omega_member_is_finite E model omegaSpec previousIn) blockFinite blockSub originalMap characterFiniteSpec product hartogs

theorem exists_dependentPast_of_either (model : Models E ZF)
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
    (obstruction : (∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) ∨
      (Realize E ![previous] finiteFormula ∧ ¬ Realize E ![theta] finiteFormula)) :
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
  rcases obstruction with nonembedding | ⟨previousFinite, thetaInfinite⟩
  · exact exists_dependent_pastBlockProjection E model omegaSpec field space setup basisSpec blocksOn blockFinite
      blockSub disjoint originalMap ordinalTheta nonembedding
  · obtain ⟨selected, projection, projected, family, selectedSpec, _, _, linear, coeffWitness, kernelAvoids,
      projectedMap, projectedSpec, familySpec, dependent⟩ :=
      exists_finitePast_dependentProjection E model omegaSpec field space setup basisSpec blocksOn previousFinite
        blockFinite blockSub originalMap thetaInfinite
    exact ⟨selected, projection, projected, family, selectedSpec, linear, coeffWitness, kernelAvoids,
      projectedMap, projectedSpec, familySpec, dependent⟩









end OAI.PartitionConsistency.InternalFinitePastDependence

end

/- InternalFixedLengthWords · Frederico Cançado, CC BY 4.0. -/
section

/-! Slices of finite words by their internally finite lengths. -/

namespace OAI.PartitionConsistency.InternalFixedLengthWords

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalWordCodes InternalWordOperations InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

def wordHasLength {n : ℕ} (code len : Fin n) : Formula n :=
  rename ![code, len] (.ex (orderedPair 0 1 2) : Formula 2)

theorem realize_wordHasLength {n : ℕ} (env : Fin n → M) (code len : Fin n) :
    Realize E env (wordHasLength code len) ↔ ∃ graph, OrderedPairSpec E (env code) (env len) graph := by
  simp [wordHasLength, Realize, realize_orderedPair, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

/-- Separation forms the set of words of a given length. -/
theorem exists_fixedLengthWords (model : Models E ZF) {w alphabet words len : M}
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (lenIn : E len w) :
    ∃ slice, ∀ code, E code slice ↔ ∃ graph,
      OrderedPairSpec E code len graph ∧ Realize E ![graph, len, alphabet] (mapsTo 0 1 2) := by
  obtain ⟨slice, spec⟩ := (realize_separation E (wordHasLength 1 0)).mp
    (model _ (IsZFAxiom.separation (wordHasLength 1 0))) ![len] words
  have wordMeaning := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  refine ⟨slice, fun code => ?_⟩
  have member : E code slice ↔ E code words ∧ ∃ graph, OrderedPairSpec E code len graph :=
    (spec code).trans (and_congr_right fun _ => realize_wordHasLength E (Fin.snoc ![len] code) 1 0)
  rw [member]
  constructor
  · rintro ⟨inWords, graph, pair⟩
    obtain ⟨n, _, other, maps, pair'⟩ := (realize_wordCode E ![w, alphabet, code] 0 1 2).mp ((wordMeaning code).mp inWords)
    obtain ⟨sameLen, sameGraph⟩ := orderedPair_injective E pair' pair
    subst n
    subst other
    exact ⟨graph, pair, maps⟩
  · rintro ⟨graph, pair, maps⟩
    exact ⟨(wordMeaning code).mpr ((realize_wordCode E ![w, alphabet, code] 0 1 2).mpr
      ⟨len, lenIn, graph, maps, pair⟩), graph, pair⟩

/-- Appending to words of the same length is injective in both the pre
and final letter. -/
theorem wordAppend_injective_at_length (model : Models E ZF)
    {alphabet len first second letter otherLetter output graphFirst graphSecond : M}
    (firstPair : OrderedPairSpec E first len graphFirst)
    (secondPair : OrderedPairSpec E second len graphSecond)
    (firstMap : Realize E ![graphFirst, len, alphabet] (mapsTo 0 1 2))
    (secondMap : Realize E ![graphSecond, len, alphabet] (mapsTo 0 1 2))
    (firstAppend : Realize E ![first, letter, output] (wordAppend 0 1 2))
    (secondAppend : Realize E ![second, otherLetter, output] (wordAppend 0 1 2)) :
    first = second ∧ letter = otherLetter := by
  obtain ⟨n, f, next, outGraph, oldPair, nextSpec, outPair, outOn, edges⟩ :=
    (realize_wordAppend E ![first, letter, output] 0 1 2).mp firstAppend
  obtain ⟨m, g, next', outGraph', oldPair', nextSpec', outPair', outOn', edges'⟩ :=
    (realize_wordAppend E ![second, otherLetter, output] 0 1 2).mp secondAppend
  obtain ⟨eqN, eqF⟩ := orderedPair_injective E oldPair firstPair
  obtain ⟨eqM, eqG⟩ := orderedPair_injective E oldPair' secondPair
  subst n
  subst f
  subst m
  subst g
  have eqNext := successor_unique E model nextSpec' nextSpec
  subst next'
  have eqOut := (orderedPair_injective E outPair' outPair).2
  subst outGraph'
  have oldEdges (i x : M) (hi : E i len) : EdgeSpec E graphFirst i x ↔ EdgeSpec E graphSecond i x := by
    have neq : i ≠ len := fun same => mem_irrefl E model len (same ▸ hi)
    have comp := (edges i x).symm.trans (edges' i x)
    simpa [hi, neq] using comp
  have firstOn := ((realize_mapsTo E ![graphFirst, len, alphabet] 0 1 2).mp firstMap).1
  have secondOn := ((realize_mapsTo E ![graphSecond, len, alphabet] 0 1 2).mp secondMap).1
  have sameGraph : graphFirst = graphSecond := functionGraph_ext E model firstOn secondOn (by
    intro i x
    by_cases hi : E i len
    · exact oldEdges i x hi
    · constructor <;> intro edge
      · exact (hi (edge_mem_domain E firstOn edge)).elim
      · exact (hi (edge_mem_domain E secondOn edge)).elim)
  have letterEdge : EdgeSpec E outGraph len letter := (edges len letter).mpr (.inr ⟨rfl, rfl⟩)
  have letterEq : letter = otherLetter := by
    rcases (edges' len letter).mp letterEdge with ⟨bad, _⟩ | ⟨_, same⟩
    · exact (mem_irrefl E model len bad).elim
    · exact same
  exact ⟨orderedPair_unique E model (sameGraph ▸ firstPair) secondPair, letterEq⟩

def appendPairValue : Formula 2 :=
  .ex (.ex ((orderedPair 0 2 3).conj (wordAppend 2 3 1)))

private theorem realize_appendPairValue (pair output : M) :
    Realize E (Fin.snoc (Fin.snoc Fin.elim0 pair) output) appendPairValue ↔
      ∃ pre letter, OrderedPairSpec E pair pre letter ∧ Realize E ![pre, letter, output] (wordAppend 0 1 2) := by
  simp [appendPairValue, Realize, realize_orderedPair, realize_wordAppend, Fin.snoc, Fin.castLT, Fin.castPred]

/-- Appending a final letter is a bijection from a fixed-length word slice
times the alphabet to the successor-length word slice. -/
theorem exists_appendSliceBijection (model : Models E ZF)
    {w alphabet len next oldSlice nextSlice product : M}
    (omegaSpec : Realize E ![w] (omega 0)) (lenIn : E len w)
    (successor : SuccessorSpec E next len)
    (oldSpec : ∀ code, E code oldSlice ↔ ∃ graph,
      OrderedPairSpec E code len graph ∧ Realize E ![graph, len, alphabet] (mapsTo 0 1 2))
    (nextSpec : ∀ code, E code nextSlice ↔ ∃ graph,
      OrderedPairSpec E code next graph ∧ Realize E ![graph, next, alphabet] (mapsTo 0 1 2))
    (productSpec : Realize E ![product, oldSlice, alphabet] (cartesian 0 1 2)) :
    ∃ appendGraph, Realize E ![appendGraph, product, nextSlice] (injection 0 1 2) ∧
      Realize E ![appendGraph, product, nextSlice] (surjection 0 1 2) ∧
      ∀ pair output, EdgeSpec E appendGraph pair output ↔ E pair product ∧ ∃ pre letter,
        OrderedPairSpec E pair pre letter ∧ Realize E ![pre, letter, output] (wordAppend 0 1 2) := by
  have cart := (realize_cartesian E ![product, oldSlice, alphabet] 0 1 2).mp productSpec
  have preWord (pre : M) (h : E pre oldSlice) : Realize E ![w, alphabet, pre] (wordCode 0 1 2) := by
    obtain ⟨graph, pair, maps⟩ := (oldSpec pre).mp h
    exact (realize_wordCode E ![w, alphabet, pre] 0 1 2).mpr ⟨len, lenIn, graph, maps, pair⟩
  have total (pair : M) (pairIn : E pair product) : ∃! output,
      Realize E (Fin.snoc (Fin.snoc Fin.elim0 pair) output) appendPairValue := by
    obtain ⟨pre, letter, preIn, letterIn, pairSpec⟩ := (cart pair).mp pairIn
    obtain ⟨output, appended, unique⟩ := existsUnique_wordAppend E model omegaSpec (preWord pre preIn) letterIn
    refine ⟨output, (realize_appendPairValue E pair output).mpr ⟨pre, letter, pairSpec, appended⟩, ?_⟩
    intro other h
    obtain ⟨pre', letter', pairSpec', appended'⟩ := (realize_appendPairValue E pair other).mp h
    obtain ⟨samePrefix, sameLetter⟩ := orderedPair_injective E pairSpec' pairSpec
    subst pre'
    subst letter'
    exact unique other appended'
  obtain ⟨appendGraph, on, raw⟩ := exists_functionGraph E model appendPairValue Fin.elim0 product total
  have edges (pair output : M) : EdgeSpec E appendGraph pair output ↔ E pair product ∧ ∃ pre letter,
      OrderedPairSpec E pair pre letter ∧ Realize E ![pre, letter, output] (wordAppend 0 1 2) :=
    (realize_edge E ![appendGraph, pair, output] 0 1 2).symm.trans
      ((raw pair output).trans (and_congr_right fun _ => realize_appendPairValue E pair output))
  have maps : Realize E ![appendGraph, product, nextSlice] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![appendGraph, product, nextSlice] 0 1 2).mpr ⟨on, ?_⟩
    intro pair output pairIn edge
    obtain ⟨_, pre, letter, pairSpec, appended⟩ := (edges pair output).mp edge
    obtain ⟨pre', letter', preIn, letterIn, pairSpec'⟩ := (cart pair).mp pairIn
    obtain ⟨samePrefix, sameLetter⟩ := orderedPair_injective E pairSpec' pairSpec
    subst pre'
    subst letter'
    obtain ⟨n, f, k, g, out, oldPair, hn, oldMap, nextK, hk, outPair, outMap, _, edgeSpec⟩ :=
      append_wordCode E model omegaSpec (preWord pre preIn) letterIn
    obtain ⟨_, _, unique⟩ := existsUnique_wordAppend E model omegaSpec (preWord pre preIn) letterIn
    have outAppend : Realize E ![pre, letter, out] (wordAppend 0 1 2) :=
      (realize_wordAppend E ![pre, letter, out] 0 1 2).mpr
        ⟨n, f, k, g, oldPair, nextK, outPair,
          ((realize_mapsTo E ![g, k, alphabet] 0 1 2).mp outMap).1, edgeSpec⟩
    have sameOut := (unique output appended).trans (unique out outAppend).symm
    subst output
    obtain ⟨preGraph, prePair, _⟩ := (oldSpec pre).mp preIn
    obtain ⟨sameN, _⟩ := orderedPair_injective E oldPair prePair
    subst n
    have sameK := successor_unique E model nextK successor
    subst k
    exact (nextSpec out).mpr ⟨g, outPair, outMap⟩
  have injective : Realize E ![appendGraph, product, nextSlice] (injection 0 1 2) := by
    apply (realize_injection E ![appendGraph, product, nextSlice] 0 1 2).mpr
    refine ⟨maps, ?_⟩
    intro pair other output pairIn otherIn edge otherEdge
    obtain ⟨_, pre, letter, pairSpec, appended⟩ := (edges pair output).mp edge
    obtain ⟨_, pre', letter', pairSpec', appended'⟩ := (edges other output).mp otherEdge
    obtain ⟨u, v, hu, hv, pairShape⟩ := (cart pair).mp pairIn
    obtain ⟨eqU, eqV⟩ := orderedPair_injective E pairShape pairSpec
    subst u
    subst v
    obtain ⟨u', v', hu', hv', otherShape⟩ := (cart other).mp otherIn
    obtain ⟨eqU', eqV'⟩ := orderedPair_injective E otherShape pairSpec'
    subst u'
    subst v'
    obtain ⟨graph, graphPair, graphMap⟩ := (oldSpec pre).mp hu
    obtain ⟨graph', graphPair', graphMap'⟩ := (oldSpec pre').mp hu'
    obtain ⟨samePrefix, sameLetter⟩ := wordAppend_injective_at_length E model
      graphPair graphPair' graphMap graphMap' appended appended'
    subst pre'
    subst letter'
    exact orderedPair_unique E model pairSpec pairSpec'
  have surjective : Realize E ![appendGraph, product, nextSlice] (surjection 0 1 2) := by
    apply (realize_surjection E ![appendGraph, product, nextSlice] 0 1 2).mpr
    refine ⟨maps, ?_⟩
    intro output outputIn
    obtain ⟨graph, graphPair, graphMap⟩ := (nextSpec output).mp outputIn
    obtain ⟨pre, preGraph, letter, prePair, preMap, letterIn, appended⟩ :=
      decompose_successor_word E model successor graphPair graphMap
    have preIn := (oldSpec pre).mpr ⟨preGraph, prePair, preMap⟩
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model pre letter
    have pairIn := (cart pair).mpr ⟨pre, letter, preIn, letterIn, pairSpec⟩
    exact ⟨pair, pairIn, (edges pair output).mpr ⟨pairIn, pre, letter, pairSpec, appended⟩⟩
  exact ⟨appendGraph, injective, surjective, edges⟩





end OAI.PartitionConsistency.InternalFixedLengthWords

end

/- InternalWellOrderedProducts · Frederico Cançado, CC BY 4.0. -/
section

/-! Lexicographic products of internal well-orders. -/

namespace OAI.PartitionConsistency.InternalWellOrderedProducts

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOrdinalBounds InternalSetOperations InternalWellOrderCodes InternalFiniteLinearOrder
open InternalLexicographicOrder

variable {M : Type*} (E : M → M → Prop)

def PairLex (relA relB p q : M) : Prop :=
  ∃ a b c d, OrderedPairSpec E p a b ∧ OrderedPairSpec E q c d ∧
    (EdgeSpec E relA a c ∨ (a = c ∧ EdgeSpec E relB b d))

def pairLex {n : ℕ} (relA relB p q : Fin n) : Formula n :=
  rename ![relA, relB, p, q] (.ex (.ex (.ex (.ex ((orderedPair 2 4 5).conj
    ((orderedPair 3 6 7).conj ((edge 0 4 6).disj
      ((Formula.equal 4 6).conj (edge 1 5 7)))))))) : Formula 4)

theorem realize_pairLex {n : ℕ} (v : Fin n → M) (relA relB p q : Fin n) :
    Realize E v (pairLex relA relB p q) ↔ PairLex E (v relA) (v relB) (v p) (v q) := by
  simp [pairLex, PairLex, Realize, realize_orderedPair, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

theorem exists_pairLexMinimum (model : Models E ZF) {a b c s relA relB : M}
    (hA : WellOrderCode E a relA) (hB : WellOrderCode E b relB)
    (hC : Realize E ![c, a, b] (cartesian 0 1 2))
    (hSub : ∀ w, E w s → E w c) (inhabited : ∃ w, E w s) :
    ∃ m, E m s ∧ ∀ w, E w s → ¬ PairLex E relA relB w m := by
  let first : Formula 2 := .ex (appears 0 1 2)
  have firstMeaning (x : M) : Realize E (Fin.snoc ![s] x) first ↔ ∃ y, Appears E s x y := by
    simp [first, Realize, realize_appears]
  obtain ⟨project, hProject⟩ := (SetLanguage.realize_separation E first).mp
    (model _ (IsZFAxiom.separation first)) ![s] a
  have pr (x : M) : E x project ↔ E x a ∧ ∃ y, Appears E s x y :=
    (hProject x).trans (and_congr_right fun _ => firstMeaning x)
  have cart := (realize_cartesian E ![c, a, b] 0 1 2).mp hC
  have coords {p x y : M} (hp : E p s) (pair : OrderedPairSpec E p x y) : E x a ∧ E y b := by
    obtain ⟨u, v, hU, hV, pair'⟩ := (cart p).mp (hSub p hp)
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' pair
    exact ⟨hU, hV⟩
  obtain ⟨w, hw⟩ := inhabited
  obtain ⟨x, y, hx, _, hPair⟩ := (cart w).mp (hSub w hw)
  obtain ⟨i, hi, minI⟩ := hA.minimum project
    (fun u hu => ((pr u).mp hu).1) ⟨x, (pr x).mpr ⟨hx, y, w, hw, hPair⟩⟩
  let second : Formula 3 := appears 0 1 2
  obtain ⟨fiber, hFiber⟩ := (SetLanguage.realize_separation E second).mp
    (model _ (IsZFAxiom.separation second)) ![s, i] b
  have fb (j : M) : E j fiber ↔ E j b ∧ Appears E s i j :=
    (hFiber j).trans (and_congr_right fun _ => realize_appears E (Fin.snoc ![s, i] j) 0 1 2)
  obtain ⟨j, w', hw', p'⟩ := ((pr i).mp hi).2
  obtain ⟨k, hk, minK⟩ := hB.minimum fiber
    (fun v hv => ((fb v).mp hv).1) ⟨j, (fb j).mpr ⟨(coords hw' p').2, w', hw', p'⟩⟩
  obtain ⟨m, hm, pair⟩ := ((fb k).mp hk).2
  refine ⟨m, hm, ?_⟩
  intro p hp before
  obtain ⟨u, v, i', k', pairP, pairM, order⟩ := before
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairM pair
  rcases order with lt | ⟨eq, lt⟩
  · exact minI u ((pr u).mpr ⟨(coords hp pairP).1, v, p, hp, pairP⟩) lt
  · subst u
    exact minK v ((fb v).mpr ⟨(coords hp pairP).2, p, hp, pairP⟩) lt

/-- The definable lexicographic comparison is a strict linear order on the
Cartesian product of two internal well-orders. -/
theorem pairLex_linear (model : Models E ZF) {a b c relA relB : M}
    (hA : WellOrderCode E a relA) (hB : WellOrderCode E b relB)
    (hC : Realize E ![c, a, b] (cartesian 0 1 2)) :
    (∀ p, E p c → ¬ PairLex E relA relB p p) ∧
    (∀ p q r, E p c → E q c → E r c → PairLex E relA relB p q → PairLex E relA relB q r → PairLex E relA relB p r) ∧
    (∀ p q, E p c → E q c → p = q ∨ PairLex E relA relB p q ∨ PairLex E relA relB q p) := by
  have lA : LinearOn E relA a := ⟨hA.irrefl, hA.trans, hA.total⟩
  have lB : LinearOn E relB b := ⟨hB.irrefl, hB.trans, hB.total⟩
  have cart := (realize_cartesian E ![c, a, b] 0 1 2).mp hC
  have coords {p x y : M} (hp : E p c) (pair : OrderedPairSpec E p x y) : E x a ∧ E y b := by
    obtain ⟨u, v, hu, hv, pair'⟩ := (cart p).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' pair
    exact ⟨hu, hv⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp before
    obtain ⟨x, y, x', y', pair, pair', lt⟩ := before
    obtain ⟨eqX, eqY⟩ := orderedPair_injective E pair' pair
    subst x'
    subst y'
    obtain ⟨hx, hy⟩ := coords hp pair
    exact lt.elim (lA.1 x hx) (fun h => lB.1 y hy h.2)
  · intro p q r hp hq hr lpq lqr
    obtain ⟨x, y, u, v, pairP, pairQ, first⟩ := lpq
    obtain ⟨u', v', z, w, pairQ', pairR, second⟩ := lqr
    obtain ⟨eqU, eqV⟩ := orderedPair_injective E pairQ' pairQ
    subst u'
    subst v'
    obtain ⟨hx, hy⟩ := coords hp pairP
    obtain ⟨hu, hv⟩ := coords hq pairQ
    obtain ⟨hz, hw⟩ := coords hr pairR
    refine ⟨x, y, z, w, pairP, pairR, ?_⟩
    rcases first with hxu | ⟨exu, hyv⟩
    · rcases second with huz | ⟨euz, _⟩
      · exact .inl (lA.2.1 x u z hx hu hz hxu huz)
      · exact .inl (euz ▸ hxu)
    · rcases second with huz | ⟨euz, hvw⟩
      · exact .inl (exu.symm ▸ huz)
      · exact .inr ⟨exu.trans euz, lB.2.1 y v w hy hv hw hyv hvw⟩
  · intro p q hp hq
    obtain ⟨x, y, hx, hy, pairP⟩ := (cart p).mp hp
    obtain ⟨u, v, hu, hv, pairQ⟩ := (cart q).mp hq
    rcases lA.2.2 x u hx hu with eq | lt | gt
    · rcases lB.2.2 y v hy hv with eq' | lt | gt
      · subst u
        subst v
        exact .inl (orderedPair_unique E model pairP pairQ)
      · exact .inr (.inl ⟨x, y, u, v, pairP, pairQ, .inr ⟨eq, lt⟩⟩)
      · exact .inr (.inr ⟨u, v, x, y, pairQ, pairP, .inr ⟨eq.symm, gt⟩⟩)
    · exact .inr (.inl ⟨x, y, u, v, pairP, pairQ, .inl lt⟩)
    · exact .inr (.inr ⟨u, v, x, y, pairQ, pairP, .inl gt⟩)


def pairLexMember : Formula 3 :=
  .ex (.ex ((orderedPair 2 3 4).conj (pairLex 0 1 3 4)))

private theorem realize_pairLexMember (relA relB pair : M) :
    Realize E (Fin.snoc ![relA, relB] pair) pairLexMember ↔
      ∃ x y, OrderedPairSpec E pair x y ∧ PairLex E relA relB x y := by
  simp [pairLexMember, Realize, realize_orderedPair, realize_pairLex]

/-- The lexicographic product of two internal well-orders is an internal
well-order, with its comparison represented by a set. -/
theorem exists_lexProductWellOrder (model : Models E ZF) {a b product relA relB : M}
    (orderA : WellOrderCode E a relA) (orderB : WellOrderCode E b relB)
    (cart : Realize E ![product, a, b] (cartesian 0 1 2)) :
    ∃ rel, WellOrderCode E product rel ∧ ∀ x y, E x product → E y product →
      (EdgeSpec E rel x y ↔ PairLex E relA relB x y) := by
  obtain ⟨square, squareSpec⟩ := exists_cartesian E model product product
  obtain ⟨rel, spec⟩ := (realize_separation E pairLexMember).mp
    (model _ (IsZFAxiom.separation pairLexMember)) ![relA, relB] square
  have member (p : M) : E p rel ↔ E p square ∧
      ∃ x y, OrderedPairSpec E p x y ∧ PairLex E relA relB x y :=
    (spec p).trans (and_congr_right fun _ => realize_pairLexMember E relA relB p)
  have edges (x y : M) (hx : E x product) (hy : E y product) :
      EdgeSpec E rel x y ↔ PairLex E relA relB x y := by
    constructor
    · rintro ⟨p, hp, pair⟩
      obtain ⟨_, u, v, otherPair, lex⟩ := (member p).mp hp
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E otherPair pair
      exact lex
    · intro lex
      obtain ⟨p, pair⟩ := orderedPair_exists E model x y
      exact ⟨p, (member p).mpr ⟨((realize_cartesian E ![square, product, product] 0 1 2).mp squareSpec p).mpr
        ⟨x, y, hx, hy, pair⟩, x, y, pair, lex⟩, pair⟩
  obtain ⟨irrefl, trans, total⟩ := pairLex_linear E model orderA orderB cart
  refine ⟨rel, ⟨?_, ?_, ?_, ?_⟩, edges⟩
  · intro x hx before
    exact irrefl x hx ((edges x x hx hx).mp before)
  · intro x y z hx hy hz xy yz
    exact (edges x z hx hz).mpr (trans x y z hx hy hz ((edges x y hx hy).mp xy) ((edges y z hy hz).mp yz))
  · intro x y hx hy
    rcases total x y hx hy with eq | before | after
    · exact .inl eq
    · exact .inr (.inl ((edges x y hx hy).mpr before))
    · exact .inr (.inr ((edges y x hy hx).mpr after))
  · intro subset sub inhabited
    obtain ⟨least, leastIn, minimal⟩ := exists_pairLexMinimum E model orderA orderB cart sub inhabited
    exact ⟨least, leastIn, fun other otherIn before => minimal other otherIn
      ((edges other least (sub other otherIn) (sub least leastIn)).mp before)⟩





end OAI.PartitionConsistency.InternalWellOrderedProducts

end

/- InternalWellOrderFromEmbedding · Frederico Cançado, CC BY 4.0. -/
section

/-! Convert the internal embedding definition of well-orderability to an order graph. -/

namespace OAI.PartitionConsistency.InternalWellOrderFromEmbedding

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWellOrderCodes InternalLeastCodes InternalEmbeddingOrdinals InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def transportedOrder : Formula 2 :=
  .ex (.ex (.ex (.ex ((orderedPair 1 2 3).conj
    ((edge 0 2 4).conj ((edge 0 3 5).conj (Formula.mem 4 5)))))))

private theorem realize_transportedOrder (g pair : M) :
    Realize E (Fin.snoc ![g] pair) transportedOrder ↔
      ∃ x y a b, OrderedPairSpec E pair x y ∧ EdgeSpec E g x a ∧ EdgeSpec E g y b ∧ E a b := by
  simp [transportedOrder, Realize, realize_orderedPair, realize_edge]

/-- Every internally well-orderable set carries an internal well-order graph. -/
theorem exists_wellOrder_of_wellorderable (model : Models E ZF) {domain : M}
    (ordered : Realize E ![domain] (wellorderable 0)) : ∃ rel, WellOrderCode E domain rel := by
  obtain ⟨o, g, ordinalO, injective, surjective⟩ := exists_ordinalBijection_of_wellorderable E model ordered
  obtain ⟨square, squareSpec⟩ := exists_cartesian E model domain domain
  obtain ⟨rel, spec⟩ := (realize_separation E transportedOrder).mp
    (model _ (IsZFAxiom.separation transportedOrder)) ![g] square
  have members (p : M) : E p rel ↔ E p square ∧
      ∃ x y a b, OrderedPairSpec E p x y ∧ EdgeSpec E g x a ∧ EdgeSpec E g y b ∧ E a b :=
    (spec p).trans (and_congr_right fun _ => realize_transportedOrder E g p)
  have squarePairs := (realize_cartesian E ![square, domain, domain] 0 1 2).mp squareSpec
  have gm := (realize_mapsTo E ![g, domain, o] 0 1 2).mp
    ((realize_surjection E ![g, domain, o] 0 1 2).mp surjective).1
  have values := (realize_functionOn E ![g, domain] 0 1).mp gm.1
  have presentation : OrdinalPresentation E domain rel o g := by
    refine ⟨ordinalO, injective, surjective, ?_⟩
    intro a b u v ha hb hu hv
    constructor
    · rintro ⟨p, hp, pair⟩
      obtain ⟨_, a', b', u', v', pair', hu', hv', uv⟩ := (members p).mp hp
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair pair'
      obtain ⟨_, _, aUnique⟩ := values.2 a ha
      obtain ⟨_, _, bUnique⟩ := values.2 b hb
      have aEq := (aUnique u' hu').trans (aUnique u hu).symm
      have bEq := (bUnique v' hv').trans (bUnique v hv).symm
      exact aEq ▸ bEq ▸ uv
    · intro uv
      obtain ⟨p, pair⟩ := orderedPair_exists E model a b
      exact ⟨p, (members p).mpr ⟨(squarePairs p).mpr ⟨a, b, ha, hb, pair⟩,
        a, b, u, v, pair, hu, hv, uv⟩, pair⟩
  exact ⟨rel, wellOrder_of_ordinalPresentation E model presentation⟩



end OAI.PartitionConsistency.InternalWellOrderFromEmbedding

end

/- InternalFixedWordsWellorderable · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite fixed-length word spaces are well-orderable in internal ZF. -/

namespace OAI.PartitionConsistency.InternalFixedWordsWellorderable

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalWordCodes InternalFixedLengthWords InternalWellOrderCodes InternalWellOrderedProducts
open InternalWellOrderFromEmbedding InternalEmbeddingOrdinals InternalLeastCodes InternalSetOperations InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

def lengthSlice {n : ℕ} (alphabet len slice : Fin n) : Formula n :=
  rename ![alphabet, len, slice] (.all ((Formula.mem 3 2).iff
    (.ex ((orderedPair 3 1 4).conj (mapsTo 4 1 0)))) : Formula 3)

theorem realize_lengthSlice {n : ℕ} (env : Fin n → M) (alphabet len slice : Fin n) :
    Realize E env (lengthSlice alphabet len slice) ↔ ∀ code, E code (env slice) ↔ ∃ graph,
      OrderedPairSpec E code (env len) graph ∧ Realize E ![graph, env len, env alphabet] (mapsTo 0 1 2) := by
  simp [lengthSlice, Realize, realize_orderedPair, realize_mapsTo, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

def fixedWordsWellorderable : Formula 2 :=
  .ex ((lengthSlice 0 1 2).conj (wellorderable 2))

theorem realize_fixedWordsWellorderable (alphabet len : M) :
    Realize E (Fin.snoc ![alphabet] len) fixedWordsWellorderable ↔ ∃ slice,
      (∀ code, E code slice ↔ ∃ graph, OrderedPairSpec E code len graph ∧
        Realize E ![graph, len, alphabet] (mapsTo 0 1 2)) ∧ Realize E ![slice] (wellorderable 0) := by
  simp [fixedWordsWellorderable, Realize, realize_lengthSlice, realize_wellorderable]

/-- Every internal finite length has a well-orderable space of words over a
well-orderable alphabet, including nonstandard finite lengths. This does not
by itself choose the slice orders uniformly over all lengths. -/
theorem fixedLengthWords_wellorderable (model : Models E ZF)
    {w alphabet : M} (omegaSpec : Realize E ![w] (omega 0))
    (alphabetWO : Realize E ![alphabet] (wellorderable 0)) :
    ∀ len, E len w → ∃ slice,
      (∀ code, E code slice ↔ ∃ graph, OrderedPairSpec E code len graph ∧
        Realize E ![graph, len, alphabet] (mapsTo 0 1 2)) ∧ Realize E ![slice] (wellorderable 0) := by
  obtain ⟨words, wordMeaning⟩ := exists_wordCodes E model w alphabet
  have wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2) :=
    (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mpr wordMeaning
  have induction := omega_induction E model omegaSpec fixedWordsWellorderable ![alphabet] (by
    intro zero zeroIn emptyZero
    obtain ⟨slice, sliceSpec⟩ := exists_fixedLengthWords E model wordsSpec zeroIn
    obtain ⟨emptyRel, emptyRealize⟩ := model emptySet IsZFAxiom.emptySet
    have emptyRelSpec := (realize_empty E ![emptyRel] 0).mp emptyRealize
    have atMostOne (x y : M) (hx : E x slice) (hy : E y slice) : x = y := by
      obtain ⟨f, pairF, mapF⟩ := (sliceSpec x).mp hx
      obtain ⟨g, pairG, mapG⟩ := (sliceSpec y).mp hy
      have fOn := ((realize_mapsTo E ![f, zero, alphabet] 0 1 2).mp mapF).1
      have gOn := ((realize_mapsTo E ![g, zero, alphabet] 0 1 2).mp mapG).1
      have fEmpty (p : M) : ¬ E p f := by
        intro hp
        obtain ⟨i, hi, _, _⟩ := ((realize_functionOn E ![f, zero] 0 1).mp fOn).1 p hp
        exact emptyZero i hi
      have gEmpty (p : M) : ¬ E p g := by
        intro hp
        obtain ⟨i, hi, _, _⟩ := ((realize_functionOn E ![g, zero] 0 1).mp gOn).1 p hp
        exact emptyZero i hi
      have same := model_extensionality E model fun p => ⟨fun h => (fEmpty p h).elim, fun h => (gEmpty p h).elim⟩
      subst g
      exact orderedPair_unique E model pairF pairG
    have order : WellOrderCode E slice emptyRel := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x _ edge
        obtain ⟨p, hp, _⟩ := edge
        exact emptyRelSpec p hp
      · intro x y z hx hy hz edge _
        obtain ⟨p, hp, _⟩ := edge
        exact (emptyRelSpec p hp).elim
      · intro x y hx hy
        exact .inl (atMostOne x y hx hy)
      · intro set sub inhabited
        obtain ⟨x, hx⟩ := inhabited
        refine ⟨x, hx, ?_⟩
        intro y hy edge
        obtain ⟨p, hp, _⟩ := edge
        exact emptyRelSpec p hp
    obtain ⟨o, f, presentation⟩ := exists_ordinalPresentation E model order
    have sliceWO : Realize E ![slice] (wellorderable 0) :=
      (realize_wellorderable E ![slice] 0).mpr ⟨o, presentation.ordinal, f, presentation.injection⟩
    exact (realize_fixedWordsWellorderable E alphabet zero).mpr ⟨slice, sliceSpec, sliceWO⟩) (by
    intro n next hn hnext successor ih
    obtain ⟨oldSlice, oldSpec, oldWO⟩ := (realize_fixedWordsWellorderable E alphabet n).mp ih
    obtain ⟨nextSlice, nextSpec⟩ := exists_fixedLengthWords E model wordsSpec hnext
    obtain ⟨oldOrder, oldOrderSpec⟩ := exists_wellOrder_of_wellorderable E model oldWO
    obtain ⟨alphabetOrder, alphabetOrderSpec⟩ := exists_wellOrder_of_wellorderable E model alphabetWO
    obtain ⟨product, productSpec⟩ := exists_cartesian E model oldSlice alphabet
    obtain ⟨productOrder, productOrderSpec, _⟩ :=
      exists_lexProductWellOrder E model oldOrderSpec alphabetOrderSpec productSpec
    obtain ⟨o, f, presentation⟩ := exists_ordinalPresentation E model productOrderSpec
    have productWO : Realize E ![product] (wellorderable 0) :=
      (realize_wellorderable E ![product] 0).mpr ⟨o, presentation.ordinal, f, presentation.injection⟩
    obtain ⟨appendGraph, appendInj, appendSurj, _⟩ :=
      exists_appendSliceBijection E model omegaSpec hn successor oldSpec nextSpec productSpec
    obtain ⟨inverse, inverseInj, _, _⟩ := exists_inverse_bijection E model appendInj appendSurj
    have nextWO := wellorderable_of_injects E model ⟨inverse, inverseInj⟩ productWO
    exact (realize_fixedWordsWellorderable E alphabet next).mpr ⟨nextSlice, nextSpec, nextWO⟩)
  intro len lenIn
  exact (realize_fixedWordsWellorderable E alphabet len).mp (induction len lenIn)



end OAI.PartitionConsistency.InternalFixedWordsWellorderable

end

/- InternalWordLexSuccessor · Frederico Cançado, CC BY 4.0. -/
section

/-! The first-difference comparison under finite word append. -/

namespace OAI.PartitionConsistency.InternalWordLexSuccessor

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalWordOperations InternalWordInduction InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

def GraphLex (rel len f g : M) : Prop :=
  ∃ i x y, E i len ∧ EdgeSpec E f i x ∧ EdgeSpec E g i y ∧ EdgeSpec E rel x y ∧
    ∀ j, E j i → ∀ a b, EdgeSpec E f j a → EdgeSpec E g j b → a = b

def graphLex {n : ℕ} (rel len f g : Fin n) : Formula n :=
  let earlier : Formula 7 := .all ((Formula.mem 7 4).imp (.all (.all ((edge 2 7 8).imp
    ((edge 3 7 9).imp (Formula.equal 8 9))))))
  let body : Formula 7 := (Formula.mem 4 1).conj ((edge 2 4 5).conj
    ((edge 3 4 6).conj ((edge 0 5 6).conj earlier)))
  rename ![rel, len, f, g] (.ex (.ex (.ex body)) : Formula 4)

theorem realize_graphLex {n : ℕ} (env : Fin n → M) (rel len f g : Fin n) :
    Realize E env (graphLex rel len f g) ↔ GraphLex E (env rel) (env len) (env f) (env g) := by
  simp [graphLex, GraphLex, Realize, realize_edge, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

/-- Lexicographic comparison after append is comparison of the prefixes, or
comparison of the last letters when the prefixes coincide. -/
theorem graphLex_append (model : Models E ZF)
    {rel len next f g firstLetter secondLetter outF outG : M}
    (ordinal : Realize E ![len] (ordinal 0)) (successor : SuccessorSpec E next len)
    (fOn : Realize E ![f, len] (functionOn 0 1)) (gOn : Realize E ![g, len] (functionOn 0 1))
    (fEdges : ∀ i x, EdgeSpec E outF i x ↔ (E i len ∧ EdgeSpec E f i x) ∨ (i = len ∧ x = firstLetter))
    (gEdges : ∀ i x, EdgeSpec E outG i x ↔ (E i len ∧ EdgeSpec E g i x) ∨ (i = len ∧ x = secondLetter)) :
    GraphLex E rel next outF outG ↔ GraphLex E rel len f g ∨ (f = g ∧ EdgeSpec E rel firstLetter secondLetter) := by
  have neqLen (i : M) (hi : E i len) : i ≠ len := fun equal => mem_irrefl E model len (equal ▸ hi)
  have fOld (i x : M) (hi : E i len) : EdgeSpec E outF i x ↔ EdgeSpec E f i x := by
    rw [fEdges i x]
    simp [hi, neqLen i hi]
  have gOld (i x : M) (hi : E i len) : EdgeSpec E outG i x ↔ EdgeSpec E g i x := by
    rw [gEdges i x]
    simp [hi, neqLen i hi]
  have fLast (x : M) : EdgeSpec E outF len x ↔ x = firstLetter := by
    rw [fEdges len x]
    simp [mem_irrefl E model len]
  have gLast (x : M) : EdgeSpec E outG len x ↔ x = secondLetter := by
    rw [gEdges len x]
    simp [mem_irrefl E model len]
  constructor
  · rintro ⟨i, x, y, hi, fx, gy, less, earlier⟩
    rcases (successor i).mp hi with old | last
    · refine .inl ⟨i, x, y, old, (fOld i x old).mp fx, (gOld i y old).mp gy, less, ?_⟩
      intro j hj a b fa gb
      have jOld := ordinal_transitive E ordinal old hj
      exact earlier j hj a b ((fOld j a jOld).mpr fa) ((gOld j b jOld).mpr gb)
    · subst i
      have sameGraph : f = g := functionGraph_ext E model fOn gOn (by
        intro j a
        constructor
        · intro fa
          have hj := edge_mem_domain E fOn fa
          obtain ⟨b, gb, _⟩ := ((realize_functionOn E ![g, len] 0 1).mp gOn).2 j hj
          have eq := earlier j hj a b ((fOld j a hj).mpr fa) ((gOld j b hj).mpr gb)
          exact eq.symm ▸ gb
        · intro gb
          have hj := edge_mem_domain E gOn gb
          obtain ⟨a', fa, _⟩ := ((realize_functionOn E ![f, len] 0 1).mp fOn).2 j hj
          have eq := earlier j hj a' a ((fOld j a' hj).mpr fa) ((gOld j a hj).mpr gb)
          exact eq ▸ fa)
      have xEq := (fLast x).mp fx
      have yEq := (gLast y).mp gy
      exact .inr ⟨sameGraph, xEq ▸ yEq ▸ less⟩
  · intro h
    rcases h with ⟨i, x, y, hi, fx, gy, less, earlier⟩ | ⟨sameGraph, less⟩
    · refine ⟨i, x, y, (successor i).mpr (.inl hi), (fOld i x hi).mpr fx,
        (gOld i y hi).mpr gy, less, ?_⟩
      intro j hj a b fa gb
      have jOld := ordinal_transitive E ordinal hi hj
      exact earlier j hj a b ((fOld j a jOld).mp fa) ((gOld j b jOld).mp gb)
    · refine ⟨len, firstLetter, secondLetter, (successor len).mpr (.inr rfl),
        (fLast firstLetter).mpr rfl, (gLast secondLetter).mpr rfl, less, ?_⟩
      intro j hj a b fa gb
      have fa' := (fOld j a hj).mp fa
      have gb' := (gOld j b hj).mp gb
      have gAsF : EdgeSpec E f j b := sameGraph.symm ▸ gb'
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![f, len] 0 1).mp fOn).2 j hj
      exact (unique a fa').trans (unique b gAsF).symm

/-- First-difference comparison on two word codes of the same length. -/
def WordLex (rel left right : M) : Prop :=
  ∃ len f g, OrderedPairSpec E left len f ∧ OrderedPairSpec E right len g ∧ GraphLex E rel len f g

def wordLex {n : ℕ} (rel left right : Fin n) : Formula n :=
  rename ![rel, left, right] (.ex (.ex (.ex ((orderedPair 1 3 4).conj
    ((orderedPair 2 3 5).conj (graphLex 0 3 4 5))))) : Formula 3)

theorem realize_wordLex {n : ℕ} (env : Fin n → M) (rel left right : Fin n) :
    Realize E env (wordLex rel left right) ↔ WordLex E (env rel) (env left) (env right) := by
  simp [wordLex, WordLex, Realize, realize_orderedPair, realize_graphLex, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred]

/-- Appending letters transforms the first-difference comparison into the
lexicographic product of the preceding word order and the letter order. -/
theorem wordLex_append (model : Models E ZF)
    {rel alphabet len next first second firstLetter secondLetter outFirst outSecond f g : M}
    (ordinal : Realize E ![len] (ordinal 0)) (successor : SuccessorSpec E next len)
    (firstPair : OrderedPairSpec E first len f) (secondPair : OrderedPairSpec E second len g)
    (firstMap : Realize E ![f, len, alphabet] (mapsTo 0 1 2))
    (secondMap : Realize E ![g, len, alphabet] (mapsTo 0 1 2))
    (firstAppend : Realize E ![first, firstLetter, outFirst] (wordAppend 0 1 2))
    (secondAppend : Realize E ![second, secondLetter, outSecond] (wordAppend 0 1 2)) :
    WordLex E rel outFirst outSecond ↔ WordLex E rel first second ∨
      (first = second ∧ EdgeSpec E rel firstLetter secondLetter) := by
  obtain ⟨n, oldF, k, outF, pairF, succF, outPairF, outOnF, edgesF⟩ :=
    (realize_wordAppend E ![first, firstLetter, outFirst] 0 1 2).mp firstAppend
  obtain ⟨m, oldG, l, outG, pairG, succG, outPairG, outOnG, edgesG⟩ :=
    (realize_wordAppend E ![second, secondLetter, outSecond] 0 1 2).mp secondAppend
  obtain ⟨sameN, sameF⟩ := orderedPair_injective E pairF firstPair
  obtain ⟨sameM, sameG⟩ := orderedPair_injective E pairG secondPair
  subst n
  subst oldF
  subst m
  subst oldG
  have sameK := successor_unique E model succF successor
  have sameL := successor_unique E model succG successor
  subst k
  subst l
  have prefixComparison : WordLex E rel first second ↔ GraphLex E rel len f g := by
    constructor
    · rintro ⟨i, u, v, pairU, pairV, compare⟩
      obtain ⟨sameI, sameU⟩ := orderedPair_injective E pairU firstPair
      subst i
      subst u
      have sameV := (orderedPair_injective E pairV secondPair).2
      subst v
      exact compare
    · intro compare
      exact ⟨len, f, g, firstPair, secondPair, compare⟩
  have outputComparison : WordLex E rel outFirst outSecond ↔ GraphLex E rel next outF outG := by
    constructor
    · rintro ⟨i, u, v, pairU, pairV, compare⟩
      obtain ⟨sameI, sameU⟩ := orderedPair_injective E pairU outPairF
      subst i
      subst u
      have sameV := (orderedPair_injective E pairV outPairG).2
      subst v
      exact compare
    · intro compare
      exact ⟨next, outF, outG, outPairF, outPairG, compare⟩
  have prefixesEqual : f = g ↔ first = second := by
    constructor
    · intro same
      subst g
      exact orderedPair_unique E model firstPair secondPair
    · intro same
      subst second
      exact (orderedPair_injective E firstPair secondPair).2
  rw [outputComparison, prefixComparison]
  rw [graphLex_append E model ordinal successor
    ((realize_mapsTo E ![f, len, alphabet] 0 1 2).mp firstMap).1
    ((realize_mapsTo E ![g, len, alphabet] 0 1 2).mp secondMap).1 edgesF edgesG]
  exact or_congr Iff.rfl (and_congr prefixesEqual Iff.rfl)






end OAI.PartitionConsistency.InternalWordLexSuccessor

end

/- InternalWordLexRelation · Frederico Cançado, CC BY 4.0. -/
section

/-! An internal graph for first-difference comparison of word codes. -/

namespace OAI.PartitionConsistency.InternalWordLexRelation

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordLexSuccessor

variable {M : Type*} (E : M → M → Prop)

def wordLexMember : Formula 2 :=
  .ex (.ex ((orderedPair 1 2 3).conj (wordLex 0 2 3)))

private theorem realize_wordLexMember (letterOrder pair : M) :
    Realize E (Fin.snoc ![letterOrder] pair) wordLexMember ↔
      ∃ left right, OrderedPairSpec E pair left right ∧ WordLex E letterOrder left right := by
  simp [wordLexMember, Realize, realize_orderedPair, realize_wordLex]

/-- Form one comparison graph for all word codes, independently of length. -/
theorem exists_wordLexRelation (model : Models E ZF) (letterOrder words : M) :
    ∃ rel, ∀ left right, E left words → E right words →
      (EdgeSpec E rel left right ↔ WordLex E letterOrder left right) := by
  obtain ⟨square, squareSpec⟩ := exists_cartesian E model words words
  obtain ⟨rel, spec⟩ := (realize_separation E wordLexMember).mp
    (model _ (IsZFAxiom.separation wordLexMember)) ![letterOrder] square
  have member (p : M) : E p rel ↔ E p square ∧
      ∃ left right, OrderedPairSpec E p left right ∧ WordLex E letterOrder left right :=
    (spec p).trans (and_congr_right fun _ => realize_wordLexMember E letterOrder p)
  refine ⟨rel, ?_⟩
  intro left right leftIn rightIn
  constructor
  · rintro ⟨p, hp, pair⟩
    obtain ⟨_, u, v, otherPair, compare⟩ := (member p).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E otherPair pair
    exact compare
  · intro compare
    obtain ⟨p, pair⟩ := orderedPair_exists E model left right
    exact ⟨p, (member p).mpr ⟨((realize_cartesian E ![square, words, words] 0 1 2).mp squareSpec p).mpr
      ⟨left, right, leftIn, rightIn, pair⟩, left, right, pair, compare⟩, pair⟩



end OAI.PartitionConsistency.InternalWordLexRelation

end

/- InternalWellOrderTransport · Frederico Cançado, CC BY 4.0. -/
section

/-! Transport an internal well-order through a bijection. -/

namespace OAI.PartitionConsistency.InternalWellOrderTransport

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWellOrderCodes

variable {M : Type*} (E : M → M → Prop)

/-- An order-preserving internal bijection transports a well-order to its
codomain, without invoking a choice principle in the model. -/
theorem wellOrder_of_bijection (model : Models E ZF)
    {source target sourceRel targetRel f : M}
    (sourceOrder : WellOrderCode E source sourceRel)
    (inject : Realize E ![f, source, target] (injection 0 1 2))
    (surject : Realize E ![f, source, target] (surjection 0 1 2))
    (preserves : ∀ x y u v, E x source → E y source → EdgeSpec E f x u → EdgeSpec E f y v →
      (EdgeSpec E targetRel u v ↔ EdgeSpec E sourceRel x y)) :
    WellOrderCode E target targetRel := by
  obtain ⟨inverse, inverseInj, _, inverseEdges⟩ := exists_inverse_bijection E model inject surject
  have invMap := (realize_mapsTo E ![inverse, target, source] 0 1 2).mp
    ((realize_injection E ![inverse, target, source] 0 1 2).mp inverseInj).1
  have values := ((realize_functionOn E ![inverse, target] 0 1).mp invMap.1).2
  have back (u x : M) (edge : EdgeSpec E inverse u x) : E x source ∧ EdgeSpec E f x u :=
    ⟨((inverseEdges u x).mp edge).2.1, ((inverseEdges u x).mp edge).2.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu before
    obtain ⟨x, ux, _⟩ := values u hu
    have ⟨hx, xu⟩ := back u x ux
    exact sourceOrder.irrefl x hx ((preserves x x u u hx hx xu xu).mp before)
  · intro u v t hu hv ht uv vt
    obtain ⟨x, ux, _⟩ := values u hu
    obtain ⟨y, vy, _⟩ := values v hv
    obtain ⟨z, tz, _⟩ := values t ht
    have ⟨hx, xu⟩ := back u x ux
    have ⟨hy, yv⟩ := back v y vy
    have ⟨hz, zt⟩ := back t z tz
    exact (preserves x z u t hx hz xu zt).mpr (sourceOrder.trans x y z hx hy hz
      ((preserves x y u v hx hy xu yv).mp uv) ((preserves y z v t hy hz yv zt).mp vt))
  · intro u v hu hv
    obtain ⟨x, ux, _⟩ := values u hu
    obtain ⟨y, vy, _⟩ := values v hv
    have ⟨hx, xu⟩ := back u x ux
    have ⟨hy, yv⟩ := back v y vy
    rcases sourceOrder.total x y hx hy with eq | before | after
    · subst y
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![f, source] 0 1).mp
        ((realize_mapsTo E ![f, source, target] 0 1 2).mp
          ((realize_injection E ![f, source, target] 0 1 2).mp inject).1).1).2 x hx
      exact .inl ((unique u xu).trans (unique v yv).symm)
    · exact .inr (.inl ((preserves x y u v hx hy xu yv).mpr before))
    · exact .inr (.inr ((preserves y x v u hy hx yv xu).mpr after))
  · intro subset sub inhabited
    obtain ⟨image, imageSpec⟩ := exists_image E model invMap.1 sub
    have imageSub (x : M) (hx : E x image) : E x source := by
      obtain ⟨u, hu, ux⟩ := (imageSpec x).mp hx
      exact (back u x ux).1
    obtain ⟨u, hu⟩ := inhabited
    obtain ⟨x, ux, _⟩ := values u (sub u hu)
    have imageHas : ∃ x, E x image := ⟨x, (imageSpec x).mpr ⟨u, hu, ux⟩⟩
    obtain ⟨least, leastIn, minimum⟩ := sourceOrder.minimum image imageSub imageHas
    obtain ⟨winner, winnerIn, winnerBack⟩ := (imageSpec least).mp leastIn
    have ⟨leastSource, leastForward⟩ := back winner least winnerBack
    refine ⟨winner, winnerIn, ?_⟩
    intro other otherIn before
    obtain ⟨y, otherBack, _⟩ := values other (sub other otherIn)
    have ⟨ySource, yForward⟩ := back other y otherBack
    exact minimum y ((imageSpec y).mpr ⟨other, otherIn, otherBack⟩)
      ((preserves y least other winner ySource leastSource yForward leastForward).mp before)



end OAI.PartitionConsistency.InternalWellOrderTransport

end

/- InternalFixedWordsLexOrder · Frederico Cançado, CC BY 4.0. -/
section

/-! One first-difference relation well-orders every fixed finite word slice. -/

namespace OAI.PartitionConsistency.InternalFixedWordsLexOrder

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalWordCodes InternalWordOperations InternalFixedLengthWords
open InternalFixedWordsWellorderable InternalWordLexSuccessor InternalWordLexRelation InternalWellOrderCodes
open InternalWellOrderedProducts InternalWellOrderTransport InternalOmegaInduction InternalSetOperations InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)

def fixedWordsLexOrder : Formula 3 :=
  .ex ((lengthSlice 0 2 3).conj (wellOrderCode 3 1))

theorem realize_fixedWordsLexOrder (alphabet rel len : M) :
    Realize E (Fin.snoc ![alphabet, rel] len) fixedWordsLexOrder ↔ ∃ slice,
      (∀ code, E code slice ↔ ∃ graph, OrderedPairSpec E code len graph ∧
        Realize E ![graph, len, alphabet] (mapsTo 0 1 2)) ∧ WellOrderCode E slice rel := by
  simp [fixedWordsLexOrder, Realize, realize_lengthSlice, realize_wellOrderCode]

/-- The same first-difference relation well-orders each internal finite-length
slice of the word space over an internal well-ordered alphabet. -/
theorem exists_uniformFixedWordsLexOrder (model : Models E ZF)
    {w alphabet words letterOrder : M}
    (omegaSpec : Realize E ![w] (omega 0)) (letterWO : WellOrderCode E alphabet letterOrder)
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    ∃ rel, (∀ left right, E left words → E right words →
      (EdgeSpec E rel left right ↔ WordLex E letterOrder left right)) ∧
      ∀ len, E len w → ∃ slice,
        (∀ code, E code slice ↔ ∃ graph, OrderedPairSpec E code len graph ∧
          Realize E ![graph, len, alphabet] (mapsTo 0 1 2)) ∧ WellOrderCode E slice rel := by
  obtain ⟨rel, relSpec⟩ := exists_wordLexRelation E model letterOrder words
  have wordsMeaning := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have sliceWord (len slice code : M) (lenIn : E len w)
      (sliceSpec : ∀ c, E c slice ↔ ∃ graph, OrderedPairSpec E c len graph ∧
        Realize E ![graph, len, alphabet] (mapsTo 0 1 2)) (codeIn : E code slice) : E code words := by
    obtain ⟨graph, pair, maps⟩ := (sliceSpec code).mp codeIn
    exact (wordsMeaning code).mpr ((realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨len, lenIn, graph, maps, pair⟩)
  have induction := omega_induction E model omegaSpec fixedWordsLexOrder ![alphabet, rel] (by
    intro zero zeroIn emptyZero
    obtain ⟨slice, sliceSpec⟩ := exists_fixedLengthWords E model wordsSpec zeroIn
    have atMostOne (x y : M) (hx : E x slice) (hy : E y slice) : x = y := by
      obtain ⟨f, pairF, mapF⟩ := (sliceSpec x).mp hx
      obtain ⟨g, pairG, mapG⟩ := (sliceSpec y).mp hy
      have fOn := ((realize_mapsTo E ![f, zero, alphabet] 0 1 2).mp mapF).1
      have gOn := ((realize_mapsTo E ![g, zero, alphabet] 0 1 2).mp mapG).1
      have fEmpty (p : M) : ¬ E p f := by
        intro hp
        obtain ⟨i, hi, _, _⟩ := ((realize_functionOn E ![f, zero] 0 1).mp fOn).1 p hp
        exact emptyZero i hi
      have gEmpty (p : M) : ¬ E p g := by
        intro hp
        obtain ⟨i, hi, _, _⟩ := ((realize_functionOn E ![g, zero] 0 1).mp gOn).1 p hp
        exact emptyZero i hi
      have same := model_extensionality E model fun p => ⟨fun h => (fEmpty p h).elim, fun h => (gEmpty p h).elim⟩
      subst g
      exact orderedPair_unique E model pairF pairG
    have noLex (x y : M) (hx : E x slice) (hy : E y slice) : ¬ EdgeSpec E rel x y := by
      intro edge
      have compare := (relSpec x y (sliceWord zero slice x zeroIn sliceSpec hx)
        (sliceWord zero slice y zeroIn sliceSpec hy)).mp edge
      obtain ⟨n, f, g, pairF, pairG, i, a, b, hi, _⟩ := compare
      obtain ⟨realF, realPair, _⟩ := (sliceSpec x).mp hx
      have same := (orderedPair_injective E pairF realPair).1
      subst n
      exact emptyZero i hi
    have order : WellOrderCode E slice rel := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro x hx before
        exact noLex x x hx hx before
      · intro x y z hx hy hz before _
        exact (noLex x y hx hy before).elim
      · intro x y hx hy
        exact .inl (atMostOne x y hx hy)
      · intro set sub inhabited
        obtain ⟨x, hx⟩ := inhabited
        exact ⟨x, hx, fun y hy edge => noLex y x (sub y hy) (sub x hx) edge⟩
    exact (realize_fixedWordsLexOrder E alphabet rel zero).mpr ⟨slice, sliceSpec, order⟩) (by
    intro n next hn hnext successor ih
    obtain ⟨oldSlice, oldSpec, oldOrder⟩ := (realize_fixedWordsLexOrder E alphabet rel n).mp ih
    obtain ⟨nextSlice, nextSpec⟩ := exists_fixedLengthWords E model wordsSpec hnext
    obtain ⟨product, productSpec⟩ := exists_cartesian E model oldSlice alphabet
    obtain ⟨productRel, productOrder, productLex⟩ := exists_lexProductWellOrder E model oldOrder letterWO productSpec
    obtain ⟨appendGraph, appendInj, appendSurj, appendEdges⟩ :=
      exists_appendSliceBijection E model omegaSpec hn successor oldSpec nextSpec productSpec
    have cart := (realize_cartesian E ![product, oldSlice, alphabet] 0 1 2).mp productSpec
    have ordinalN := ordinal_of_mem E model (InternalOmegaBounds.omega_is_ordinal E model omegaSpec) hn
    have preserves (p q u v : M) (hp : E p product) (hq : E q product)
        (pu : EdgeSpec E appendGraph p u) (qv : EdgeSpec E appendGraph q v) :
        EdgeSpec E rel u v ↔ EdgeSpec E productRel p q := by
      obtain ⟨_, left, a, pairP, appendU⟩ := (appendEdges p u).mp pu
      obtain ⟨_, right, b, pairQ, appendV⟩ := (appendEdges q v).mp qv
      obtain ⟨left', a', leftIn, aIn, pairP'⟩ := (cart p).mp hp
      obtain ⟨right', b', rightIn, bIn, pairQ'⟩ := (cart q).mp hq
      obtain ⟨sameL, sameA⟩ := orderedPair_injective E pairP' pairP
      obtain ⟨sameR, sameB⟩ := orderedPair_injective E pairQ' pairQ
      subst left'
      subst a'
      subst right'
      subst b'
      obtain ⟨f, pairF, mapF⟩ := (oldSpec left).mp leftIn
      obtain ⟨g, pairG, mapG⟩ := (oldSpec right).mp rightIn
      have appendMap := (realize_mapsTo E ![appendGraph, product, nextSlice] 0 1 2).mp
        ((realize_injection E ![appendGraph, product, nextSlice] 0 1 2).mp appendInj).1
      have uIn := appendMap.2 p u hp pu
      have vIn := appendMap.2 q v hq qv
      have oldCompare := relSpec left right (sliceWord n oldSlice left hn oldSpec leftIn)
        (sliceWord n oldSlice right hn oldSpec rightIn)
      rw [relSpec u v (sliceWord next nextSlice u hnext nextSpec uIn)
        (sliceWord next nextSlice v hnext nextSpec vIn),
        wordLex_append E model ordinalN successor pairF pairG mapF mapG appendU appendV,
        productLex p q hp hq]
      constructor
      · intro compare
        refine ⟨left, a, right, b, pairP, pairQ, ?_⟩
        exact compare.elim (fun h => .inl (oldCompare.mpr h)) .inr
      · rintro ⟨left', a', right', b', pp, pq, compare⟩
        obtain ⟨eqL, eqA⟩ := orderedPair_injective E pp pairP
        obtain ⟨eqR, eqB⟩ := orderedPair_injective E pq pairQ
        subst left'
        subst a'
        subst right'
        subst b'
        exact compare.elim (fun h => .inl (oldCompare.mp h)) .inr
    have nextOrder := wellOrder_of_bijection E model productOrder appendInj appendSurj preserves
    exact (realize_fixedWordsLexOrder E alphabet rel next).mpr ⟨nextSlice, nextSpec, nextOrder⟩)
  exact ⟨rel, relSpec, fun len lenIn => (realize_fixedWordsLexOrder E alphabet rel len).mp (induction len lenIn)⟩




end OAI.PartitionConsistency.InternalFixedWordsLexOrder

end

/- InternalFiniteStagePriority · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Priority from ordinal stages with finite fibers

An internal stage map into an ordinal and a strict linear tie-breaker produce
an internal well-order when every stage fiber is finite. This supplies the
order-theoretic step in the fixed-field priority construction; obtaining the
finite stages from compressed eigenvectors remains separate.
-/

namespace OAI.PartitionConsistency.InternalFiniteStagePriority

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets
open InternalFiniteRanges InternalFiniteLinearOrder InternalWellOrderCodes

variable {M : Type*} (E : M → M → Prop)

def orderedStagePair : Formula 3 :=
  .ex (.ex (.ex (.ex ((orderedPair 2 3 4).conj
    ((edge 0 3 5).conj ((edge 0 4 6).conj
      ((Formula.mem 5 6).disj ((Formula.equal 5 6).conj (edge 1 3 4)))))))))

private theorem realize_orderedStagePair (stages tie pair : M) :
    Realize E (Fin.snoc ![stages, tie] pair) orderedStagePair ↔
      ∃ x y a b, OrderedPairSpec E pair x y ∧ EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
  simp [orderedStagePair, Realize, realize_orderedPair, realize_edge]

def isStage : Formula 3 := edge 0 2 1

/-- Lexicographic comparison by ordinal stage and finite linear tie-breaker
is an internal well-order. -/
theorem exists_wellOrder_of_finiteStageFibers (model : Models E ZF)
    {eligible ordinalStages stages tie : M}
    (ordinal : Realize E ![ordinalStages] (ordinal 0))
    (stageMap : Realize E ![stages, eligible, ordinalStages] (mapsTo 0 1 2))
    (tieOrder : LinearOn E tie eligible)
    (finiteFibers : ∀ a, E a ordinalStages → ∃ fiber, Realize E ![fiber] finiteFormula ∧
      ∀ x, E x fiber ↔ E x eligible ∧ EdgeSpec E stages x a) :
    ∃ priority, WellOrderCode E eligible priority ∧
      ∀ x y, E x eligible → E y eligible →
        (EdgeSpec E priority x y ↔ ∃ a b, EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
          (E a b ∨ (a = b ∧ EdgeSpec E tie x y))) := by
  have sm := (realize_mapsTo E ![stages, eligible, ordinalStages] 0 1 2).mp stageMap
  have values := ((realize_functionOn E ![stages, eligible] 0 1).mp sm.1).2
  obtain ⟨square, hs⟩ := exists_cartesian E model eligible eligible
  have squareSpec := (realize_cartesian E ![square, eligible, eligible] 0 1 2).mp hs
  obtain ⟨priority, hp⟩ := (realize_separation E orderedStagePair).mp
    (model _ (IsZFAxiom.separation orderedStagePair)) ![stages, tie] square
  have pairSpec (p : M) : E p priority ↔ E p square ∧
      ∃ x y a b, OrderedPairSpec E p x y ∧ EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) :=
    (hp p).trans (and_congr_right fun _ => realize_orderedStagePair E stages tie p)
  have rel (x y : M) (hx : E x eligible) (hy : E y eligible) :
      EdgeSpec E priority x y ↔ ∃ a b, EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
    constructor
    · rintro ⟨p, hp, pair⟩
      obtain ⟨_, u, v, a, b, pair', ea, eb, order⟩ := (pairSpec p).mp hp
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair pair'
      exact ⟨a, b, ea, eb, order⟩
    · rintro ⟨a, b, ea, eb, order⟩
      obtain ⟨p, pair⟩ := orderedPair_exists E model x y
      exact ⟨p, (pairSpec p).mpr ⟨(squareSpec p).mpr ⟨x, y, hx, hy, pair⟩,
        x, y, a, b, pair, ea, eb, order⟩, pair⟩
  have compare (x y a b : M) (hx : E x eligible) (hy : E y eligible)
      (xa : EdgeSpec E stages x a) (yb : EdgeSpec E stages y b) :
      EdgeSpec E priority x y ↔ E a b ∨ (a = b ∧ EdgeSpec E tie x y) := by
    rw [rel x y hx hy]
    constructor
    · rintro ⟨a', b', xa', yb', order⟩
      obtain ⟨_, _, ux⟩ := values x hx
      obtain ⟨_, _, uy⟩ := values y hy
      have ea := (ux a' xa').trans (ux a xa).symm
      have eb := (uy b' yb').trans (uy b yb).symm
      exact ea ▸ eb ▸ order
    · exact fun h => ⟨a, b, xa, yb, h⟩
  refine ⟨priority, ⟨?_, ?_, ?_, ?_⟩, rel⟩
  · intro x hx before
    obtain ⟨a, xa, _⟩ := values x hx
    rcases (compare x x a a hx hx xa xa).mp before with h | ⟨_, h⟩
    · exact mem_irrefl E model a h
    · exact tieOrder.1 x hx h
  · intro x y z hx hy hz xy yz
    obtain ⟨a, xa, _⟩ := values x hx
    obtain ⟨b, yb, _⟩ := values y hy
    obtain ⟨c, zc, _⟩ := values z hz
    have ab := (compare x y a b hx hy xa yb).mp xy
    have bc := (compare y z b c hy hz yb zc).mp yz
    apply (compare x z a c hx hz xa zc).mpr
    rcases ab with ab | ⟨rfl, ab⟩ <;> rcases bc with bc | ⟨rfl, bc⟩
    · exact .inl (ordinal_transitive E (ordinal_of_mem E model ordinal (sm.2 z c hz zc)) bc ab)
    · exact .inl ab
    · exact .inl bc
    · exact .inr ⟨rfl, tieOrder.2.1 x y z hx hy hz ab bc⟩
  · intro x y hx hy
    obtain ⟨a, xa, _⟩ := values x hx
    obtain ⟨b, yb, _⟩ := values y hy
    have ordA := ordinal_of_mem E model ordinal (sm.2 x a hx xa)
    have ordB := ordinal_of_mem E model ordinal (sm.2 y b hy yb)
    rcases ordinal_trichotomy E model ordA ordB with same | before | after
    · rcases tieOrder.2.2 x y hx hy with eq | lt | gt
      · exact .inl eq
      · exact .inr (.inl ((compare x y a b hx hy xa yb).mpr (.inr ⟨same, lt⟩)))
      · exact .inr (.inr ((compare y x b a hy hx yb xa).mpr (.inr ⟨same.symm, gt⟩)))
    · exact .inr (.inl ((compare x y a b hx hy xa yb).mpr (.inl before)))
    · exact .inr (.inr ((compare y x b a hy hx yb xa).mpr (.inl after)))
  · intro set sub inhabited
    obtain ⟨image, himage⟩ := exists_image E model sm.1 sub
    have imageSub (a : M) (ha : E a image) : E a ordinalStages := by
      obtain ⟨x, hx, edge⟩ := (himage a).mp ha
      exact sm.2 x a (sub x hx) edge
    obtain ⟨x, hx⟩ := inhabited
    obtain ⟨a, xa, _⟩ := values x (sub x hx)
    have imageHas : ∃ a, E a image := ⟨a, (himage a).mpr ⟨x, hx, xa⟩⟩
    obtain ⟨first, firstIn, minimal⟩ :=
      (realize_membershipWellFounded E ![ordinalStages] 0).mp ordinal.2.2 image imageSub imageHas
    obtain ⟨fiber, finite, fiberSpec⟩ := finiteFibers first (imageSub first firstIn)
    obtain ⟨slice, hslice⟩ := (realize_separation E isStage).mp
      (model _ (IsZFAxiom.separation isStage)) ![stages, first] set
    have sliceSpec (x : M) : E x slice ↔ E x set ∧ EdgeSpec E stages x first := by
      simpa [isStage, realize_edge] using hslice x
    have sliceSub (x : M) (hx : E x slice) : E x eligible := sub x ((sliceSpec x).mp hx).1
    have sliceFinite : Realize E ![slice] finiteFormula := finite_of_subset E model finite (fun x hx =>
      (fiberSpec x).mpr ⟨sliceSub x hx, ((sliceSpec x).mp hx).2⟩)
    obtain ⟨u, hu, stageU⟩ := (himage first).mp firstIn
    have sliceHas : ∃ x, E x slice := ⟨u, (sliceSpec u).mpr ⟨hu, stageU⟩⟩
    obtain ⟨winner, ⟨winnerIn, least⟩, _⟩ := finite_set_has_unique_least E model sliceFinite sliceSub tieOrder sliceHas
    have ⟨winnerSet, winnerStage⟩ := (sliceSpec winner).mp winnerIn
    refine ⟨winner, winnerSet, ?_⟩
    intro other otherIn earlier
    obtain ⟨b, otherStage, _⟩ := values other (sub other otherIn)
    rcases (compare other winner b first (sub other otherIn) (sub winner winnerSet) otherStage winnerStage).mp earlier with before | ⟨eq, tieBefore⟩
    · exact minimal b ((himage b).mpr ⟨other, otherIn, otherStage⟩) before
    · have otherSlice := (sliceSpec other).mpr ⟨otherIn, eq ▸ otherStage⟩
      rcases least other otherSlice with same | tieAfter
      · exact tieOrder.1 other (sub other otherIn) (same.symm ▸ tieBefore)
      · exact tieOrder.1 other (sub other otherIn)
          (tieOrder.2.1 other winner other (sub other otherIn) (sub winner winnerSet) (sub other otherIn) tieBefore tieAfter)

def stageContains : Formula 4 :=
  (Formula.mem 3 1).conj (.ex ((edge 0 3 4).conj (Formula.mem 2 4)))

private theorem realize_stageContains (family theta x i : M) :
    Realize E (Fin.snoc (Fin.snoc ![family, theta] x) i) stageContains ↔
      E i theta ∧ ∃ stage, EdgeSpec E family i stage ∧ E x stage := by
  simp [stageContains, Realize, realize_edge]

def firstStage : Formula 4 := stageContains.conj
  (.all ((Formula.mem 4 3).imp (rename ![0, 1, 2, 4] stageContains).neg))

theorem realize_firstStage (family theta x i : M) :
    Realize E (Fin.snoc (Fin.snoc ![family, theta] x) i) firstStage ↔
      (E i theta ∧ ∃ stage, EdgeSpec E family i stage ∧ E x stage) ∧
        ∀ j, E j i → ¬ (E j theta ∧ ∃ stage, EdgeSpec E family j stage ∧ E x stage) := by
  have env (j : M) : Fin.snoc (Fin.snoc (Fin.snoc ![family, theta] x) i) j ∘ ![0, 1, 2, 4] =
      Fin.snoc (Fin.snoc ![family, theta] x) j := by
    funext k; fin_cases k <;> rfl
  simp only [firstStage, Realize, realize_rename, env, realize_stageContains]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

/-- Replacement collects the first successful ordinal stage for every
eligible character, from a supplied finite-stage family. -/
theorem exists_firstStageGraph (model : Models E ZF) {eligible theta family : M}
    (ordinal : Realize E ![theta] (ordinal 0))
    (stages : Realize E ![family, theta] (functionOn 0 1))
    (stageFinite : ∀ i stage, E i theta → EdgeSpec E family i stage → Realize E ![stage] finiteFormula)
    (covered : ∀ x, E x eligible → ∃ i stage, E i theta ∧ EdgeSpec E family i stage ∧ E x stage) :
    ∃ first, Realize E ![first, eligible, theta] (mapsTo 0 1 2) ∧
      (∀ x i, EdgeSpec E first x i ↔ E x eligible ∧
        Realize E (Fin.snoc (Fin.snoc ![family, theta] x) i) firstStage) ∧
      ∀ i, E i theta → ∃ fiber, Realize E ![fiber] finiteFormula ∧
        ∀ x, E x fiber ↔ E x eligible ∧ EdgeSpec E first x i := by
  have total (x : M) (hx : E x eligible) : ∃! i,
      Realize E (Fin.snoc (Fin.snoc ![family, theta] x) i) firstStage := by
    obtain ⟨i, stage, hi, edge, member⟩ := covered x hx
    let env : Fin 3 → M := Fin.snoc ![family, theta] x
    have witness : ∃ i, Realize E ![i] (SetLanguage.ordinal 0) ∧ Realize E (Fin.snoc env i) stageContains :=
      ⟨i, ordinal_of_mem E model ordinal hi, (realize_stageContains E family theta x i).mpr ⟨hi, stage, edge, member⟩⟩
    obtain ⟨m, ⟨ordM, candidate, minimal⟩, unique⟩ :=
      existsUnique_leastOrdinal E model stageContains env witness
    have hFirst : Realize E (Fin.snoc (Fin.snoc ![family, theta] x) m) firstStage := by
      apply (realize_firstStage E family theta x m).mpr
      refine ⟨(realize_stageContains E family theta x m).mp candidate, ?_⟩
      intro j before candidateJ
      exact minimal j (ordinal_of_mem E model ordM before)
        ((realize_stageContains E family theta x j).mpr candidateJ) before
    refine ⟨m, hFirst, ?_⟩
    intro other hOther
    obtain ⟨candidateO, prior⟩ := (realize_firstStage E family theta x other).mp hOther
    apply unique other
    refine ⟨ordinal_of_mem E model ordinal candidateO.1,
      (realize_stageContains E family theta x other).mpr candidateO, ?_⟩
    intro j _ candidateJ before
    exact prior j before ((realize_stageContains E family theta x j).mp candidateJ)
  obtain ⟨first, graph, edges⟩ := exists_functionGraph E model firstStage ![family, theta] eligible total
  have firstSpec (x i : M) : EdgeSpec E first x i ↔ E x eligible ∧
      Realize E (Fin.snoc (Fin.snoc ![family, theta] x) i) firstStage := by
    simpa using (realize_edge E ![first, x, i] 0 1 2).symm.trans (edges x i)
  have maps : Realize E ![first, eligible, theta] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![first, eligible, theta] 0 1 2).mpr ⟨graph, ?_⟩
    intro x i _ edge
    exact ((realize_firstStage E family theta x i).mp ((firstSpec x i).mp edge).2).1.1
  refine ⟨first, maps, firstSpec, ?_⟩
  intro i hi
  obtain ⟨stage, stageEdge, stageUnique⟩ := ((realize_functionOn E ![family, theta] 0 1).mp stages).2 i hi
  obtain ⟨fiber, hf⟩ := (realize_separation E isStage).mp
    (model _ (IsZFAxiom.separation isStage)) ![first, i] eligible
  have fiberSpec (x : M) : E x fiber ↔ E x eligible ∧ EdgeSpec E first x i := by
    simpa [isStage, realize_edge] using hf x
  refine ⟨fiber, finite_of_subset E model (stageFinite i stage hi stageEdge) ?_, fiberSpec⟩
  intro x hx
  obtain ⟨_, firstEdge⟩ := (fiberSpec x).mp hx
  obtain ⟨⟨_, otherStage, otherEdge, member⟩, _⟩ :=
    (realize_firstStage E family theta x i).mp ((firstSpec x i).mp firstEdge).2
  have eq := (stageUnique otherStage otherEdge).trans (stageUnique stage stageEdge).symm
  exact eq ▸ member

/-- Finite stages and a linear tie-breaker induce an internal well-order of
the covered eligible characters, ordered by their first successful stage. -/
theorem exists_priority_of_finiteStages (model : Models E ZF) {eligible theta family tie : M}
    (ordinal : Realize E ![theta] (ordinal 0))
    (stages : Realize E ![family, theta] (functionOn 0 1))
    (stageFinite : ∀ i stage, E i theta → EdgeSpec E family i stage → Realize E ![stage] finiteFormula)
    (covered : ∀ x, E x eligible → ∃ i stage, E i theta ∧ EdgeSpec E family i stage ∧ E x stage)
    (tieOrder : LinearOn E tie eligible) :
    ∃ first priority, Realize E ![first, eligible, theta] (mapsTo 0 1 2) ∧
      WellOrderCode E eligible priority ∧
      (∀ x i, EdgeSpec E first x i ↔ E x eligible ∧
        Realize E (Fin.snoc (Fin.snoc ![family, theta] x) i) firstStage) ∧
      ∀ x y, E x eligible → E y eligible →
        (EdgeSpec E priority x y ↔ ∃ a b, EdgeSpec E first x a ∧ EdgeSpec E first y b ∧
          (E a b ∨ (a = b ∧ EdgeSpec E tie x y))) := by
  obtain ⟨first, maps, firstSpec, finiteFibers⟩ := exists_firstStageGraph E model ordinal stages stageFinite covered
  obtain ⟨priority, order, spec⟩ := exists_wellOrder_of_finiteStageFibers E model ordinal maps tieOrder finiteFibers
  exact ⟨first, priority, maps, order, firstSpec, spec⟩

end OAI.PartitionConsistency.InternalFiniteStagePriority

end

/- InternalWellOrderedStageFibers · Frederico Cançado, CC BY 4.0. -/
section

/-! Well-ordering ordinal-indexed families with well-ordered fibers. -/

namespace OAI.PartitionConsistency.InternalWellOrderedStageFibers

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets
open InternalFiniteRanges InternalFiniteLinearOrder InternalWellOrderCodes

variable {M : Type*} (E : M → M → Prop)

def orderedStagePair : Formula 3 :=
  .ex (.ex (.ex (.ex ((orderedPair 2 3 4).conj
    ((edge 0 3 5).conj ((edge 0 4 6).conj
      ((Formula.mem 5 6).disj ((Formula.equal 5 6).conj (edge 1 3 4)))))))))

private theorem realize_orderedStagePair (stages tie pair : M) :
    Realize E (Fin.snoc ![stages, tie] pair) orderedStagePair ↔
      ∃ x y a b, OrderedPairSpec E pair x y ∧ EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
  simp [orderedStagePair, Realize, realize_orderedPair, realize_edge]

def isStage : Formula 3 := edge 0 2 1

/-- Lexicographic comparison by ordinal stage and a well-order on each
stage fiber is an internal well-order. -/
theorem exists_wellOrder_of_wellOrderedStageFibers (model : Models E ZF)
    {eligible ordinalStages stages tie : M}
    (ordinal : Realize E ![ordinalStages] (ordinal 0))
    (stageMap : Realize E ![stages, eligible, ordinalStages] (mapsTo 0 1 2))
    (fiberOrders : ∀ a, E a ordinalStages → ∃ fiber,
      (∀ x, E x fiber ↔ E x eligible ∧ EdgeSpec E stages x a) ∧ WellOrderCode E fiber tie) :
    ∃ priority, WellOrderCode E eligible priority ∧
      ∀ x y, E x eligible → E y eligible →
        (EdgeSpec E priority x y ↔ ∃ a b, EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
          (E a b ∨ (a = b ∧ EdgeSpec E tie x y))) := by
  have sm := (realize_mapsTo E ![stages, eligible, ordinalStages] 0 1 2).mp stageMap
  have values := ((realize_functionOn E ![stages, eligible] 0 1).mp sm.1).2
  obtain ⟨square, hs⟩ := exists_cartesian E model eligible eligible
  have squareSpec := (realize_cartesian E ![square, eligible, eligible] 0 1 2).mp hs
  obtain ⟨priority, hp⟩ := (realize_separation E orderedStagePair).mp
    (model _ (IsZFAxiom.separation orderedStagePair)) ![stages, tie] square
  have pairSpec (p : M) : E p priority ↔ E p square ∧
      ∃ x y a b, OrderedPairSpec E p x y ∧ EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) :=
    (hp p).trans (and_congr_right fun _ => realize_orderedStagePair E stages tie p)
  have rel (x y : M) (hx : E x eligible) (hy : E y eligible) :
      EdgeSpec E priority x y ↔ ∃ a b, EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
    constructor
    · rintro ⟨p, hp, pair⟩
      obtain ⟨_, u, v, a, b, pair', ea, eb, order⟩ := (pairSpec p).mp hp
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair pair'
      exact ⟨a, b, ea, eb, order⟩
    · rintro ⟨a, b, ea, eb, order⟩
      obtain ⟨p, pair⟩ := orderedPair_exists E model x y
      exact ⟨p, (pairSpec p).mpr ⟨(squareSpec p).mpr ⟨x, y, hx, hy, pair⟩,
        x, y, a, b, pair, ea, eb, order⟩, pair⟩
  have compare (x y a b : M) (hx : E x eligible) (hy : E y eligible)
      (xa : EdgeSpec E stages x a) (yb : EdgeSpec E stages y b) :
      EdgeSpec E priority x y ↔ E a b ∨ (a = b ∧ EdgeSpec E tie x y) := by
    rw [rel x y hx hy]
    constructor
    · rintro ⟨a', b', xa', yb', order⟩
      obtain ⟨_, _, ux⟩ := values x hx
      obtain ⟨_, _, uy⟩ := values y hy
      have ea := (ux a' xa').trans (ux a xa).symm
      have eb := (uy b' yb').trans (uy b yb).symm
      exact ea ▸ eb ▸ order
    · exact fun h => ⟨a, b, xa, yb, h⟩
  refine ⟨priority, ⟨?_, ?_, ?_, ?_⟩, rel⟩
  · intro x hx before
    obtain ⟨a, xa, _⟩ := values x hx
    rcases (compare x x a a hx hx xa xa).mp before with h | ⟨_, h⟩
    · exact mem_irrefl E model a h
    · obtain ⟨fiber, fiberSpec, fiberOrder⟩ := fiberOrders a (sm.2 x a hx xa)
      exact fiberOrder.irrefl x ((fiberSpec x).mpr ⟨hx, xa⟩) h
  · intro x y z hx hy hz xy yz
    obtain ⟨a, xa, _⟩ := values x hx
    obtain ⟨b, yb, _⟩ := values y hy
    obtain ⟨c, zc, _⟩ := values z hz
    have ab := (compare x y a b hx hy xa yb).mp xy
    have bc := (compare y z b c hy hz yb zc).mp yz
    apply (compare x z a c hx hz xa zc).mpr
    rcases ab with ab | ⟨rfl, ab⟩ <;> rcases bc with bc | ⟨rfl, bc⟩
    · exact .inl (ordinal_transitive E (ordinal_of_mem E model ordinal (sm.2 z c hz zc)) bc ab)
    · exact .inl ab
    · exact .inl bc
    · obtain ⟨fiber, fiberSpec, fiberOrder⟩ := fiberOrders a (sm.2 x a hx xa)
      exact .inr ⟨rfl, fiberOrder.trans x y z ((fiberSpec x).mpr ⟨hx, xa⟩)
        ((fiberSpec y).mpr ⟨hy, yb⟩) ((fiberSpec z).mpr ⟨hz, zc⟩) ab bc⟩
  · intro x y hx hy
    obtain ⟨a, xa, _⟩ := values x hx
    obtain ⟨b, yb, _⟩ := values y hy
    have ordA := ordinal_of_mem E model ordinal (sm.2 x a hx xa)
    have ordB := ordinal_of_mem E model ordinal (sm.2 y b hy yb)
    rcases ordinal_trichotomy E model ordA ordB with same | before | after
    · obtain ⟨fiber, fiberSpec, fiberOrder⟩ := fiberOrders a (sm.2 x a hx xa)
      rcases fiberOrder.total x y ((fiberSpec x).mpr ⟨hx, xa⟩)
        ((fiberSpec y).mpr ⟨hy, same ▸ yb⟩) with eq | lt | gt
      · exact .inl eq
      · exact .inr (.inl ((compare x y a b hx hy xa yb).mpr (.inr ⟨same, lt⟩)))
      · exact .inr (.inr ((compare y x b a hy hx yb xa).mpr (.inr ⟨same.symm, gt⟩)))
    · exact .inr (.inl ((compare x y a b hx hy xa yb).mpr (.inl before)))
    · exact .inr (.inr ((compare y x b a hy hx yb xa).mpr (.inl after)))
  · intro set sub inhabited
    obtain ⟨image, himage⟩ := exists_image E model sm.1 sub
    have imageSub (a : M) (ha : E a image) : E a ordinalStages := by
      obtain ⟨x, hx, edge⟩ := (himage a).mp ha
      exact sm.2 x a (sub x hx) edge
    obtain ⟨x, hx⟩ := inhabited
    obtain ⟨a, xa, _⟩ := values x (sub x hx)
    have imageHas : ∃ a, E a image := ⟨a, (himage a).mpr ⟨x, hx, xa⟩⟩
    obtain ⟨first, firstIn, minimal⟩ :=
      (realize_membershipWellFounded E ![ordinalStages] 0).mp ordinal.2.2 image imageSub imageHas
    obtain ⟨fiber, fiberSpec, fiberOrder⟩ := fiberOrders first (imageSub first firstIn)
    obtain ⟨slice, hslice⟩ := (realize_separation E isStage).mp
      (model _ (IsZFAxiom.separation isStage)) ![stages, first] set
    have sliceSpec (x : M) : E x slice ↔ E x set ∧ EdgeSpec E stages x first := by
      simpa [isStage, realize_edge] using hslice x
    have sliceSub (x : M) (hx : E x slice) : E x fiber := by
      obtain ⟨hxSet, hxStage⟩ := (sliceSpec x).mp hx
      exact (fiberSpec x).mpr ⟨sub x hxSet, hxStage⟩
    obtain ⟨u, hu, stageU⟩ := (himage first).mp firstIn
    have sliceHas : ∃ x, E x slice := ⟨u, (sliceSpec u).mpr ⟨hu, stageU⟩⟩
    obtain ⟨winner, winnerIn, least⟩ := fiberOrder.minimum slice sliceSub sliceHas
    have ⟨winnerSet, winnerStage⟩ := (sliceSpec winner).mp winnerIn
    refine ⟨winner, winnerSet, ?_⟩
    intro other otherIn earlier
    obtain ⟨b, otherStage, _⟩ := values other (sub other otherIn)
    rcases (compare other winner b first (sub other otherIn) (sub winner winnerSet) otherStage winnerStage).mp earlier with before | ⟨eq, tieBefore⟩
    · exact minimal b ((himage b).mpr ⟨other, otherIn, otherStage⟩) before
    · have otherSlice := (sliceSpec other).mpr ⟨otherIn, eq ▸ otherStage⟩
      exact least other otherSlice tieBefore



end OAI.PartitionConsistency.InternalWellOrderedStageFibers

end

/- InternalFiniteWordsWellorderable · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite words over a well-orderable alphabet are well-orderable in ZF. -/

namespace OAI.PartitionConsistency.InternalFiniteWordsWellorderable

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalFixedLengthWords InternalFixedWordsLexOrder InternalWellOrderCodes
open InternalWellOrderedStageFibers InternalWellOrderFromEmbedding InternalEmbeddingOrdinals InternalOmegaBounds

set_option maxHeartbeats 150000

variable {M : Type*} (E : M → M → Prop)

/-- There is a single internal function assigning each finite word its length. -/
theorem exists_wordLengthGraph (model : Models E ZF)
    {w alphabet words : M} (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    ∃ lengths, Realize E ![lengths, words, w] (mapsTo 0 1 2) ∧
      ∀ code len, EdgeSpec E lengths code len ↔ E code words ∧ ∃ graph, OrderedPairSpec E code len graph := by
  have meaning := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have lenMeaning (code len : M) :
      Realize E (Fin.snoc (Fin.snoc Fin.elim0 code) len) (wordHasLength 0 1) ↔
        ∃ graph, OrderedPairSpec E code len graph := by
    have env : Fin.snoc (Fin.snoc Fin.elim0 code) len = ![code, len] := by
      funext i; fin_cases i <;> rfl
    rw [env]
    exact realize_wordHasLength E ![code, len] 0 1
  have total (code : M) (codeIn : E code words) : ∃! len,
      Realize E (Fin.snoc (Fin.snoc Fin.elim0 code) len) (wordHasLength 0 1) := by
    obtain ⟨len, lenIn, graph, maps, pair⟩ := (realize_wordCode E ![w, alphabet, code] 0 1 2).mp ((meaning code).mp codeIn)
    refine ⟨len, (lenMeaning code len).mpr ⟨graph, pair⟩, ?_⟩
    intro other h
    obtain ⟨otherGraph, otherPair⟩ := (lenMeaning code other).mp h
    exact (orderedPair_injective E otherPair pair).1
  obtain ⟨lengths, on, raw⟩ := exists_functionGraph E model (wordHasLength 0 1) Fin.elim0 words total
  have edges (code len : M) : EdgeSpec E lengths code len ↔ E code words ∧ ∃ graph, OrderedPairSpec E code len graph :=
    (realize_edge E ![lengths, code, len] 0 1 2).symm.trans
      ((raw code len).trans (and_congr_right fun _ => lenMeaning code len))
  have maps : Realize E ![lengths, words, w] (mapsTo 0 1 2) := by
    apply (realize_mapsTo E ![lengths, words, w] 0 1 2).mpr
    refine ⟨on, ?_⟩
    intro code len codeIn edge
    obtain ⟨_, graph, pair⟩ := (edges code len).mp edge
    obtain ⟨n, nIn, other, maps, otherPair⟩ := (realize_wordCode E ![w, alphabet, code] 0 1 2).mp ((meaning code).mp codeIn)
    have same := (orderedPair_injective E otherPair pair).1
    exact same ▸ nIn
  exact ⟨lengths, maps, edges⟩

/-- In every model of ZF, the set of finite words over a well-orderable
alphabet is well-orderable. The construction is uniform in the model's omega. -/
theorem finiteWords_wellorderable (model : Models E ZF)
    {w alphabet words : M} (omegaSpec : Realize E ![w] (omega 0))
    (alphabetWO : Realize E ![alphabet] (wellorderable 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    Realize E ![words] (wellorderable 0) := by
  obtain ⟨letterOrder, letterWO⟩ := exists_wellOrder_of_wellorderable E model alphabetWO
  obtain ⟨lex, lexEdges, sliceOrders⟩ := exists_uniformFixedWordsLexOrder E model omegaSpec letterWO wordsSpec
  obtain ⟨lengths, maps, lengthEdges⟩ := exists_wordLengthGraph E model wordsSpec
  have wordMeaning := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have fibers (len : M) (lenIn : E len w) : ∃ slice,
      (∀ code, E code slice ↔ E code words ∧ EdgeSpec E lengths code len) ∧ WellOrderCode E slice lex := by
    obtain ⟨slice, sliceSpec, sliceOrder⟩ := sliceOrders len lenIn
    refine ⟨slice, ?_, sliceOrder⟩
    intro code
    constructor
    · intro inSlice
      obtain ⟨graph, pair, graphMap⟩ := (sliceSpec code).mp inSlice
      have inWords := (wordMeaning code).mpr ((realize_wordCode E ![w, alphabet, code] 0 1 2).mpr
        ⟨len, lenIn, graph, graphMap, pair⟩)
      exact ⟨inWords, (lengthEdges code len).mpr ⟨inWords, graph, pair⟩⟩
    · rintro ⟨inWords, lengthEdge⟩
      obtain ⟨_, graph, pair⟩ := (lengthEdges code len).mp lengthEdge
      obtain ⟨n, nIn, other, otherMap, otherPair⟩ :=
        (realize_wordCode E ![w, alphabet, code] 0 1 2).mp ((wordMeaning code).mp inWords)
      obtain ⟨sameN, sameGraph⟩ := orderedPair_injective E otherPair pair
      subst n
      subst other
      exact (sliceSpec code).mpr ⟨graph, pair, otherMap⟩
  obtain ⟨order, orderSpec, _⟩ := exists_wellOrder_of_wellOrderedStageFibers E model
    (omega_is_ordinal E model omegaSpec) maps fibers
  obtain ⟨ordinal, embedding, presentation⟩ := exists_ordinalPresentation E model orderSpec
  exact (realize_wellorderable E ![words] 0).mpr ⟨ordinal, presentation.ordinal, embedding, presentation.injection⟩




end OAI.PartitionConsistency.InternalFiniteWordsWellorderable

end
