import InternalSupportBlockLabels
import InternalFiniteIndependentSpan
import InternalFiniteFamilyUnion
import InternalBasisSpanSupport
import InternalSupportLabelRanks
import InternalVectorSupports

/-! Finite label fibers of independent projected vectors. -/

namespace OAI.PartitionConsistency.InternalProjectedLabelFibers

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteFamilyUnion InternalFiniteIndependentSpan InternalBasisSpanSupport
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalIndependentSubsets InternalLinearSpan InternalSupportLabelRanks InternalVectorSupports

variable {M : Type*} (E : M → M → Prop)

/-- Compose an indexed vector family with its basis coefficient map and
construct the finite support graph uniformly on the index set. -/
theorem exists_indexedBasisSupports (model : Models E ZF)
    {scalars scalarZero vectors basis finiteSpace coefficientMap theta projected : M}
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (projectedMap : Realize E ![projected, theta, vectors] (mapsTo 0 1 2)) :
    ∃ supports, Realize E ![supports, theta] (functionOn 0 1) ∧
      (∀ i support, EdgeSpec E supports i support → Realize E ![support] finiteFormula) ∧
      ∀ i v support, EdgeSpec E projected i v → EdgeSpec E supports i support →
        ∃ graph, EdgeSpec E coefficientMap v graph ∧ SupportSpec E basis scalarZero graph support ∧
          Realize E ![support] finiteFormula := by
  obtain ⟨graphs, graphsMap, graphEdges⟩ := exists_composition E model projectedMap coeffMap
  have graphsOn := ((realize_mapsTo E ![graphs, theta, finiteSpace] 0 1 2).mp graphsMap).1
  obtain ⟨supports, supportsOn, supportsSpec⟩ :=
    exists_vectorSupportGraph E model (domain := basis) (zero := scalarZero) graphsOn
  have projOn := ((realize_mapsTo E ![projected, theta, vectors] 0 1 2).mp projectedMap).1
  have graphValues := (realize_mapsTo E ![graphs, theta, finiteSpace] 0 1 2).mp graphsMap
  have data (i v support : M) (pv : EdgeSpec E projected i v) (is : EdgeSpec E supports i support) :
      ∃ graph, EdgeSpec E coefficientMap v graph ∧ SupportSpec E basis scalarZero graph support ∧
        Realize E ![support] finiteFormula := by
    obtain ⟨iTheta, graph, ig, supportSpec⟩ := (supportsSpec i support).mp is
    obtain ⟨_, other, po, og⟩ := (graphEdges i graph).mp ig
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![projected, theta] 0 1).mp projOn).2 i iTheta
    have same := (unique other po).trans (unique v pv).symm
    subst other
    have graphIn := graphValues.2 i graph iTheta ig
    obtain ⟨_, canonical, finite, canonicalSpec⟩ := (finiteSpec graph).mp graphIn
    have equal : support = canonical := model_extensionality E model fun b => (supportSpec b).trans (canonicalSpec b).symm
    exact ⟨graph, og, supportSpec, equal.symm ▸ finite⟩
  refine ⟨supports, supportsOn, ?_, data⟩
  intro i support is
  have iTheta := ((supportsSpec i support).mp is).1
  obtain ⟨v, pv, _⟩ := ((realize_functionOn E ![projected, theta] 0 1).mp projOn).2 i iTheta
  obtain ⟨_, _, _, finite⟩ := data i v support pv is
  exact finite

#print axioms exists_indexedBasisSupports

private def fiberMember : Formula 3 := edge 0 2 1

/-- Each label fiber of an independent indexed family is finite when each
support is covered by finite disjoint blocks and the label records the blocks
meeting that support. The family can consist of basis-coordinate projections. -/
theorem projected_labelFiber_finite (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap theta previous blocks supports labels
      finiteSets projected family label : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (supportsOn : Realize E ![supports, theta] (functionOn 0 1))
    (labelSpec : ∀ i a, EdgeSpec E labels i a ↔ E i theta ∧
      ∃ support, EdgeSpec E supports i support ∧ ∀ j, E j a ↔ E j previous ∧
        ∃ block c, EdgeSpec E blocks j block ∧ E c block ∧ E c support)
    (finiteSetSpec : ∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula)
    (labelIn : E label finiteSets)
    (projectedInj : Realize E ![projected, theta, vectors] (injection 0 1 2))
    (familySpec : ∀ v, E v family ↔ ∃ i, E i theta ∧ EdgeSpec E projected i v)
    (independent : Independent E w scalars vectors family scalarZero zero alphabet eval)
    (supportData : ∀ i v support, EdgeSpec E projected i v → EdgeSpec E supports i support →
      ∃ graph, EdgeSpec E coefficientMap v graph ∧ SupportSpec E basis scalarZero graph support ∧
        Realize E ![support] finiteFormula)
    (supportCovered : ∀ i support c, E i theta → EdgeSpec E supports i support → E c support →
      ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E c block) :
    ∃ fiber, Realize E ![fiber] finiteFormula ∧
      ∀ i, E i fiber ↔ E i theta ∧ EdgeSpec E labels i label := by
  have labelData := (finiteSetSpec label).mp labelIn
  obtain ⟨restrictedBlocks, restrictedOn, restrictedSpec⟩ := exists_graphRestriction E model blocksOn labelData.1
  obtain ⟨blockRange, rangeSpec⟩ := exists_image E model restrictedOn (fun _ h => h)
  obtain ⟨selected, unionSpec⟩ := exists_union E model blockRange
  have selectedSpec (b : M) : E b selected ↔ ∃ j block, E j label ∧ EdgeSpec E blocks j block ∧ E b block := by
    rw [unionSpec b]
    constructor
    · rintro ⟨block, hb, member⟩
      obtain ⟨j, hj, edge⟩ := (rangeSpec block).mp hb
      exact ⟨j, block, hj, ((restrictedSpec j block).mp edge).2, member⟩
    · rintro ⟨j, block, hj, edge, member⟩
      exact ⟨block, (rangeSpec block).mpr ⟨j, hj, (restrictedSpec j block).mpr ⟨hj, edge⟩⟩, member⟩
  have selectedFinite : Realize E ![selected] finiteFormula := by
    apply finite_union_of_finite_family E model labelData.2 restrictedOn
    · intro i block hi edge
      exact blockFinite i block (labelData.1 i hi) ((restrictedSpec i block).mp edge).2
    · intro b
      rw [selectedSpec b]
      constructor
      · rintro ⟨i, block, hi, edge, hb⟩
        exact ⟨i, block, hi, (restrictedSpec i block).mpr ⟨hi, edge⟩, hb⟩
      · rintro ⟨i, block, hi, edge, hb⟩
        exact ⟨i, block, hi, ((restrictedSpec i block).mp edge).2, hb⟩
  have selectedSub (b : M) (hb : E b selected) : E b basis := by
    obtain ⟨j, block, hj, edge, member⟩ := (selectedSpec b).mp hb
    exact blockSub j block b (labelData.1 j hj) edge member
  obtain ⟨fiber, fiberRaw⟩ := (realize_separation E fiberMember).mp
    (model _ (IsZFAxiom.separation fiberMember)) ![labels, label] theta
  have fiberSpec (i : M) : E i fiber ↔ E i theta ∧ EdgeSpec E labels i label := by
    simpa [fiberMember, realize_edge] using fiberRaw i
  have fiberSub (i : M) (hi : E i fiber) : E i theta := ((fiberSpec i).mp hi).1
  have projInfo := (realize_injection E ![projected, theta, vectors] 0 1 2).mp projectedInj
  have projMap := (realize_mapsTo E ![projected, theta, vectors] 0 1 2).mp projInfo.1
  obtain ⟨restricted, restrictedGraph, restrictedEdges⟩ := exists_graphRestriction E model projMap.1 fiberSub
  obtain ⟨image, imageSpec⟩ := exists_image E model restrictedGraph (fun _ h => h)
  have imageSub (v : M) (hv : E v image) : E v family := by
    obtain ⟨i, hi, edge⟩ := (imageSpec v).mp hv
    exact (familySpec v).mpr ⟨i, fiberSub i hi, ((restrictedEdges i v).mp edge).2⟩
  have restrictedMap : Realize E ![restricted, fiber, image] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, fiber, image] 0 1 2).mpr
      ⟨restrictedGraph, fun i v hi edge => (imageSpec v).mpr ⟨i, hi, edge⟩⟩
  have restrictedInj : Realize E ![restricted, fiber, image] (injection 0 1 2) := by
    refine (realize_injection E ![restricted, fiber, image] 0 1 2).mpr ⟨restrictedMap, ?_⟩
    intro i j v hi hj ei ej
    exact projInfo.2 i j v (fiberSub i hi) (fiberSub j hj) ((restrictedEdges i v).mp ei).2 ((restrictedEdges j v).mp ej).2
  have imageSpan (v : M) (hv : E v image) : Spanned E w scalars vectors selected zero alphabet eval v := by
    obtain ⟨i, hi, redge⟩ := (imageSpec v).mp hv
    have iTheta := fiberSub i hi
    have edge := ((restrictedEdges i v).mp redge).2
    obtain ⟨support, supportEdge, _⟩ := ((realize_functionOn E ![supports, theta] 0 1).mp supportsOn).2 i iTheta
    obtain ⟨graph, graphEdge, supportSpec, supportFinite⟩ := supportData i v support edge supportEdge
    have graphInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
    have graphIn := graphInfo.2 v graph ((coeffSpec v graph).mp graphEdge).1 graphEdge
    have graphMap := ((finiteSpec graph).mp graphIn).1
    have labelEdge := ((fiberSpec i).mp hi).2
    obtain ⟨_, labelSupport, labelSupportEdge, meets⟩ := (labelSpec i label).mp labelEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![supports, theta] 0 1).mp supportsOn).2 i iTheta
    have same := (unique labelSupport labelSupportEdge).trans (unique support supportEdge).symm
    subst labelSupport
    have supportSub (b : M) (hb : E b support) : E b selected := by
      obtain ⟨j, block, hj, blockEdge, inBlock⟩ := supportCovered i support b iTheta supportEdge hb
      have inLabel := (meets j).mpr ⟨hj, block, b, blockEdge, inBlock, hb⟩
      exact (selectedSpec b).mpr ⟨j, block, inLabel, blockEdge, inBlock⟩
    exact basisSupported_spanned E model omegaSpec field space setup basisSpec.1
      ((coeffSpec v graph).mp graphEdge).2 graphMap supportFinite supportSpec supportSub
  have imageIndependent := independent_subset E independent imageSub
  have finite := indexed_independent_in_finite_basisSpan_finite E model omegaSpec field space setup basisSpec finiteSpec
    coeffMap coeffSpec selectedFinite selectedSub imageIndependent imageSpan restrictedInj
  exact ⟨fiber, finite, fiberSpec⟩

theorem independent_projectedFamily_injects_into_labels (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap theta previous blocks supports labels
      finiteSets projected family target : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (supportsOn : Realize E ![supports, theta] (functionOn 0 1))
    (labelSpec : ∀ i a, EdgeSpec E labels i a ↔ E i theta ∧
      ∃ support, EdgeSpec E supports i support ∧ ∀ j, E j a ↔ E j previous ∧
        ∃ block c, EdgeSpec E blocks j block ∧ E c block ∧ E c support)
    (finiteSetSpec : ∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula)
    (projectedInj : Realize E ![projected, theta, vectors] (injection 0 1 2))
    (familySpec : ∀ v, E v family ↔ ∃ i, E i theta ∧ EdgeSpec E projected i v)
    (independent : Independent E w scalars vectors family scalarZero zero alphabet eval)
    (supportData : ∀ i v support, EdgeSpec E projected i v → EdgeSpec E supports i support →
      ∃ graph, EdgeSpec E coefficientMap v graph ∧ SupportSpec E basis scalarZero graph support ∧
        Realize E ![support] finiteFormula)
    (supportCovered : ∀ i support c, E i theta → EdgeSpec E supports i support → E c support →
      ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E c block)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (labelMap : Realize E ![labels, theta, finiteSets] (mapsTo 0 1 2))
    (productSpec : Realize E ![target, finiteSets, w] (cartesian 0 1 2)) :
    ∃ f, Realize E ![f, theta, target] (injection 0 1 2) := by
  apply exists_finiteFiberInjection E model omegaSpec ordinalTheta labelMap productSpec
  intro label labelIn
  exact projected_labelFiber_finite E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    blocksOn blockFinite blockSub supportsOn labelSpec finiteSetSpec labelIn projectedInj familySpec independent
    supportData supportCovered

#print axioms independent_projectedFamily_injects_into_labels

theorem independent_projectedFamily_has_labelRankInjection (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap theta previous blocks projected family : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (projectedInj : Realize E ![projected, theta, vectors] (injection 0 1 2))
    (familySpec : ∀ v, E v family ↔ ∃ i, E i theta ∧ EdgeSpec E projected i v)
    (independent : Independent E w scalars vectors family scalarZero zero alphabet eval)
    (disjoint : ∀ i j bi bj c, E i previous → E j previous →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (covered : ∀ i v graph support b, E i theta → EdgeSpec E projected i v →
      EdgeSpec E coefficientMap v graph → SupportSpec E basis scalarZero graph support → E b support →
      ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block)
    (ordinalTheta : Realize E ![theta] (ordinal 0)) :
    ∃ finiteSets labels target f,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) ∧
      Realize E ![labels, theta, finiteSets] (mapsTo 0 1 2) ∧
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) ∧
      Realize E ![f, theta, target] (injection 0 1 2) := by
  have projectedMap := ((realize_injection E ![projected, theta, vectors] 0 1 2).mp projectedInj).1
  obtain ⟨supports, supportsOn, supportsFinite, supportData⟩ :=
    exists_indexedBasisSupports E model finiteSpec coeffMap projectedMap
  obtain ⟨finiteSets, labels, finiteSetSpec, labelMap, labelSpec⟩ :=
    InternalSupportBlockLabels.exists_supportBlockLabels E model supportsOn supportsFinite disjoint
  obtain ⟨target, productSpec⟩ := exists_cartesian E model finiteSets w
  have supportCovered (i support c : M) (hi : E i theta) (edge : EdgeSpec E supports i support)
      (hc : E c support) : ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E c block := by
    obtain ⟨v, pv, _⟩ := ((realize_functionOn E ![projected, theta] 0 1).mp
      ((realize_mapsTo E ![projected, theta, vectors] 0 1 2).mp projectedMap).1).2 i hi
    obtain ⟨graph, vg, spec, _⟩ := supportData i v support pv edge
    exact covered i v graph support c hi pv vg spec hc
  obtain ⟨f, inj⟩ := independent_projectedFamily_injects_into_labels E model omegaSpec field space setup
    basisSpec finiteSpec coeffMap coeffSpec blocksOn blockFinite blockSub supportsOn labelSpec finiteSetSpec
    projectedInj familySpec independent supportData supportCovered ordinalTheta labelMap productSpec
  exact ⟨finiteSets, labels, target, f, finiteSetSpec, labelMap, productSpec, inj⟩

#print axioms independent_projectedFamily_has_labelRankInjection

theorem no_indexed_independence_of_labelRank_obstruction (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap theta previous blocks projected family : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (familySpec : ∀ v, E v family ↔ ∃ i, E i theta ∧ EdgeSpec E projected i v)
    (disjoint : ∀ i j bi bj c, E i previous → E j previous →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (covered : ∀ i v graph support b, E i theta → EdgeSpec E projected i v →
      EdgeSpec E coefficientMap v graph → SupportSpec E basis scalarZero graph support → E b support →
      ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (obstruction : ∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) :
    ¬ (Realize E ![projected, theta, vectors] (injection 0 1 2) ∧
      Independent E w scalars vectors family scalarZero zero alphabet eval) := by
  rintro ⟨projectedInj, independent⟩
  obtain ⟨finiteSets, _, target, f, finiteSetSpec, _, productSpec, inj⟩ :=
    independent_projectedFamily_has_labelRankInjection E model omegaSpec field space setup basisSpec finiteSpec
      coeffMap coeffSpec blocksOn blockFinite blockSub projectedInj familySpec independent disjoint covered ordinalTheta
  exact obstruction finiteSets target finiteSetSpec productSpec ⟨f, inj⟩

#print axioms no_indexed_independence_of_labelRank_obstruction

#print axioms projected_labelFiber_finite

end OAI.PartitionConsistency.InternalProjectedLabelFibers
