import InternalPastBlockProjections
import InternalHartogsInitial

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

#print axioms exists_dependentPast_of_either

#print axioms omegaStage_dependence_at_finiteSubsetHartogs

#print axioms omega_member_is_finite
#print axioms finitePast_dependence_at_finiteSubsetHartogs
#print axioms exists_finitePast_dependentProjection

end OAI.PartitionConsistency.InternalFinitePastDependence
