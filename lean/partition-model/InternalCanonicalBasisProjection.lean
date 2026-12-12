import InternalBasisLinearProjection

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

#print axioms existsUnique_coordinateProjection
#print axioms coordinateProjection_unique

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

#print axioms exists_unique_pastProjectionData

end OAI.PartitionConsistency.InternalCanonicalBasisProjection
