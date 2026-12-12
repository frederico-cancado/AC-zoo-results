import InternalIndependentImageKernel
import InternalBasisSupportMap
import InternalFreshEligibleBlocks

/-! A normalized fresh eigenvector from a minimally dependent past projection. -/

namespace OAI.PartitionConsistency.InternalNormalizedProposalStep

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalWordFold InternalWordInduction InternalZeroWordFold InternalLinearBasis
open InternalFunctionVectorSpace InternalFunctionSpaces InternalBasisCoordinates InternalBasisCoefficientGraph
open InternalCombinationCodeUnique InternalIndependentSubsets InternalLinearSpan InternalProjectionLinearity
open InternalIndependentImageKernel InternalMinimalDependentDeletion InternalLeastDependentSubset
open InternalOrdinalRecursion InternalLinearKernelDependence InternalBasisSupportMap
open InternalSourceBlockEligibility InternalPointReachabilitySystem InternalPowerSets InternalCompressedCharacters InternalFiniteGraphReachability

variable {M : Type*} (E : M → M → Prop)

/-- A vector with pivot coefficient one over an independent family is nonzero. -/
theorem normalizedVector_nonzero
    {w scalars scalarZero one vectors zero generating alphabet eval vector graph pivot : M}
    (distinct : scalarZero ≠ one)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (graphSpec : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph)
    (oneEdge : EdgeSpec E graph pivot one) : vector ≠ zero := by
  intro equal
  obtain ⟨code, graphCombination, fold⟩ := graphSpec
  obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩ := graphCombination
  have combination : Combination E w scalars generating alphabet code coefficients :=
    ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩
  have zeroFold : WordFold E w alphabet eval vectors zero code zero := equal ▸ fold
  rcases ((assignment.2 pivot one).mp oneEdge).2 with ⟨i, _, coefficientEdge⟩ | ⟨_, zeroEq⟩
  · exact distinct (independent.2 code coefficients combination zeroFold i one coefficientEdge).symm
  · exact distinct zeroEq.symm

theorem exists_unique_normalized_freshEigenvector (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original fullGenerating indices family character : M}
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
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (fullSpec : ∀ v, E v fullGenerating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (fullIndependent : Independent E w scalars vectors fullGenerating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (obstruction : ∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (eigenGenerators : ∀ i op b, E i indices → EdgeSpec E family i op → E b fullGenerating →
      (E i character → EdgeSpec E op b b) ∧ (¬ E i character → EdgeSpec E op b zero)) :
    ∃ selected projection projected chosen point generating pivot vector graph support,
      (∀ b, E b selected ↔ ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block) ∧
      LinearMapSpec E scalars vectors add action projection ∧
      (∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
        EdgeSpec E original i u ∧ EdgeSpec E projection u v) ∧
      (∀ i, E i chosen → E i theta) ∧ Realize E ![chosen] finiteFormula ∧
      IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected chosen ∧
      Realize E (Fin.snoc ![chosen] point) firstIndex ∧
      (∀ v, E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v) ∧ EdgeSpec E original point pivot ∧
      Realize E (Fin.snoc ![w, scalars, vectors, generating, scalarZero, zero, one,
        alphabet, eval, projection, pivot] vector) normalizedKernel ∧
      (∀ other, Realize E (Fin.snoc ![w, scalars, vectors, generating, scalarZero, zero, one,
        alphabet, eval, projection, pivot] other) normalizedKernel → other = vector) ∧
      vector ≠ zero ∧ VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph ∧
      SupportSpec E basis scalarZero graph support ∧ Realize E ![support] finiteFormula ∧ (∃ b, E b support) ∧
      (∀ j old b, E j previous → EdgeSpec E blocks j old → E b old → ¬ E b support) ∧
      ∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op vector output →
        (E i character → output = vector) ∧ (¬ E i character → output = zero) := by
  have originalMap := ((realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj).1
  obtain ⟨selected, projection, projected, chosen, point, reduced, restricted, image,
    selectedSpec, linear, kernelAvoids, projectedMap, projectedSpec, chosenSub, chosenFinite,
    chosenDependent, pointFirst, reducedSpec, history, imageSpec, restrictedInj, imageIndependent⟩ :=
    exists_minimal_pastBlockDependence E model omegaSpec field space setup basisSpec blocksOn blockFinite blockSub
      disjoint originalMap ordinalTheta obstruction
  have pointIn := ((realize_firstIndex E chosen point).mp pointFirst).1
  have originalInfo := (realize_mapsTo E ![original, theta, vectors] 0 1 2).mp originalMap
  obtain ⟨generating, generatingSpec⟩ := exists_image E model originalInfo.1 chosenSub
  have generatingSub (v : M) (hv : E v generating) : E v fullGenerating := by
    obtain ⟨i, hi, edge⟩ := (generatingSpec v).mp hv
    exact (fullSpec v).mpr ⟨i, chosenSub i hi, edge⟩
  have independent := independent_subset E fullIndependent generatingSub
  obtain ⟨pivot, pivotEdge, _⟩ := ((realize_functionOn E ![original, theta] 0 1).mp originalInfo.1).2
    point (chosenSub point pointIn)
  have restrictedInfo := (realize_injection E ![restricted, reduced, vectors] 0 1 2).mp restrictedInj
  have restrictedOn := ((realize_mapsTo E ![restricted, reduced, vectors] 0 1 2).mp restrictedInfo.1).1
  have restrictedImageMap : Realize E ![restricted, reduced, image] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, reduced, image] 0 1 2).mpr
      ⟨restrictedOn, fun i v hi edge => (imageSpec v).mpr ⟨i, hi, edge⟩⟩
  have restrictedImageInj : Realize E ![restricted, reduced, image] (injection 0 1 2) :=
    (realize_injection E ![restricted, reduced, image] 0 1 2).mpr ⟨restrictedImageMap, restrictedInfo.2⟩
  obtain ⟨vector, normalized, unique⟩ := existsUnique_normalizedKernelFormula E model omegaSpec field space setup
    chosenSub pointIn reducedSpec originalInj generatingSpec independent linear projectedSpec history restrictedImageInj
    imageIndependent chosenDependent pivotEdge
  obtain ⟨span, kernel, normalizedGraph, normalizedGraphSpec, oneEdge⟩ :=
    (realize_normalizedKernel E w scalars vectors generating scalarZero zero one alphabet eval projection pivot vector).mp normalized
  have nonzero := normalizedVector_nonzero E field.distinct independent normalizedGraphSpec oneEdge
  have vectorIn : E vector vectors := by
    obtain ⟨_, _, _, fold⟩ := span
    exact wordFold_result_mem E fold
  obtain ⟨coefficientMap, supports, coeffOn, supportsOn, coeffSpec, supportsSpec, supportsFinite, supportsNonempty⟩ :=
    exists_basisSupportMap E model omegaSpec field space setup basisSpec
  obtain ⟨graph, graphEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffOn).2 vector vectorIn
  obtain ⟨support, supportEdge, _⟩ := ((realize_functionOn E ![supports, vectors] 0 1).mp supportsOn).2 vector vectorIn
  have basisGraphSpec := ((coeffSpec vector graph).mp graphEdge).2
  obtain ⟨_, otherGraph, otherEdge, supportSpec⟩ := (supportsSpec vector support).mp supportEdge
  obtain ⟨_, _, graphUnique⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffOn).2 vector vectorIn
  have sameGraph := (graphUnique otherGraph otherEdge).trans (graphUnique graph graphEdge).symm
  subst otherGraph
  have supportFinite := supportsFinite vector support supportEdge
  have supportNonempty := supportsNonempty vector support supportEdge nonzero
  have avoids (j old b : M) (hj : E j previous) (oldEdge : EdgeSpec E blocks j old) (bOld : E b old) : ¬ E b support :=
    kernelAvoids vector graph support b basisGraphSpec supportSpec kernel ((selectedSpec b).mpr ⟨j, old, hj, oldEdge, bOld⟩)
  have eigen := bitEigen_on_span E model omegaSpec field space setup familyLinear
    (fun i op b hi hop hb => eigenGenerators i op b hi hop (generatingSub b hb)) span
  exact ⟨selected, projection, projected, chosen, point, generating, pivot, vector, graph, support, selectedSpec,
    linear, projectedSpec, chosenSub, chosenFinite, chosenDependent, pointFirst, generatingSpec, pivotEdge,
    normalized, unique, nonzero, basisGraphSpec, supportSpec, supportFinite, supportNonempty, avoids, eigen⟩

theorem exists_normalized_freshEligibleBlock (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original fullGenerating indices family character
      finiteSpace coefficientMap supports pairSpace transitions characters subsets characterGraph powers stages eligibles : M}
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
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (fullSpec : ∀ v, E v fullGenerating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (fullIndependent : Independent E w scalars vectors fullGenerating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (obstruction : ∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (eigenGenerators : ∀ i op b, E i indices → EdgeSpec E family i op → E b fullGenerating →
      (E i character → EdgeSpec E op b b) ∧ (¬ E i character → EdgeSpec E op b zero))
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ s, Realize E ![s] finiteFormula ∧ SupportSpec E basis scalarZero g s)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (supportsOn : Realize E ![supports, vectors] (functionOn 0 1))
    (supportsSpec : ∀ vector s, EdgeSpec E supports vector s ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph s)
    (pairCart : Realize E ![pairSpace, indices, basis] (cartesian 0 1 2))
    (transitionSpec : ∀ pair s, EdgeSpec E transitions pair s ↔ E pair pairSpace ∧ ∃ i b op vector,
      OrderedPairSpec E pair i b ∧ EdgeSpec E family i op ∧ EdgeSpec E op b vector ∧ EdgeSpec E supports vector s)
    (system : PointReachabilitySystem E w indices basis transitions)
    (subsetsSpec : ∀ d, E d subsets ↔ (∀ b, E b d → E b basis) ∧ Realize E ![d] finiteFormula)
    (characterOn : Realize E ![characterGraph, subsets] (functionOn 0 1))
    (characterSpec : ∀ d result, EdgeSpec E characterGraph d result ↔ E d subsets ∧ ∀ c,
      E c result ↔ E c characters ∧ CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d c)
    (powersOn : Realize E ![powers, system.pointInputs] (functionOn 0 1))
    (powersSpec : ∀ pair p, EdgeSpec E powers pair p ↔ E pair system.pointInputs ∧ ∃ reached,
      EdgeSpec E system.pointReach pair reached ∧ PowerSetSpec E reached p)
    (stagesOn : Realize E ![stages, system.pointInputs] (functionOn 0 1))
    (stagesSpec : ∀ pair stage, EdgeSpec E stages pair stage ↔ E pair system.pointInputs ∧ ∃ p,
      EdgeSpec E powers pair p ∧ ∀ c, E c stage ↔
        ∃ d values, E d p ∧ EdgeSpec E characterGraph d values ∧ E c values)
    (eligibleOn : Realize E ![eligibles, basis] (functionOn 0 1))
    (eligibleSpec : ∀ point eligible, EdgeSpec E eligibles point eligible ↔ E point basis ∧ ∀ c,
      E c eligible ↔ E c characters ∧ ∃ parameter pair stage,
        E parameter system.wordFamilies ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧ E c stage)
    (characterIn : E character characters) :
    ∃ selected projection chosen point generating pivot vector graph support edges block,
      (∀ b, E b selected ↔ ∃ j old, E j previous ∧ EdgeSpec E blocks j old ∧ E b old) ∧
      LinearMapSpec E scalars vectors add action projection ∧
      (∀ i, E i chosen → E i theta) ∧ Realize E ![chosen] finiteFormula ∧
      Realize E (Fin.snoc ![chosen] point) firstIndex ∧
      (∀ v, E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v) ∧ EdgeSpec E original point pivot ∧
      Realize E (Fin.snoc ![w, scalars, vectors, generating, scalarZero, zero, one,
        alphabet, eval, projection, pivot] vector) normalizedKernel ∧
      (∀ other, Realize E (Fin.snoc ![w, scalars, vectors, generating, scalarZero, zero, one,
        alphabet, eval, projection, pivot] other) normalizedKernel → other = vector) ∧
      vector ≠ zero ∧ VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph ∧
      SupportSpec E basis scalarZero graph support ∧
      (∀ x y, EdgeSpec E edges x y ↔ E x support ∧ E y support ∧
        ∃ label input out, E label indices ∧ OrderedPairSpec E input label x ∧
          EdgeSpec E transitions input out ∧ E y out) ∧
      Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
      (∀ b, E b block ↔ SourceVertex E support edges b) ∧
      (∀ b, E b block → E b support) ∧
      (∀ j old b, E j previous → EdgeSpec E blocks j old → E b old → ¬ E b block) ∧
      ∀ b, E b block → ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible := by
  obtain ⟨selected, projection, projected, chosen, point, generating, pivot, vector, graph, support, selectedSpec,
    linear, projectedSpec, chosenSub, chosenFinite, chosenDependent, pointFirst, generatingSpec, pivotEdge,
    normalized, unique, nonzero, graphSpec, supportSpec, supportFinite, supportNonempty, avoids, eigen⟩ :=
    exists_unique_normalized_freshEigenvector E model omegaSpec field space setup basisSpec blocksOn blockFinite blockSub
      disjoint originalInj fullSpec fullIndependent ordinalTheta obstruction familyLinear eigenGenerators
  have vectorIn : E vector vectors := by
    have normalizedMeaning := (realize_normalizedKernel E w scalars vectors generating scalarZero zero one alphabet eval
      projection pivot vector).mp normalized
    obtain ⟨code, coefficients, combination, fold⟩ := normalizedMeaning.1
    exact wordFold_result_mem E fold
  have graphEdge := (coeffSpec vector graph).mpr ⟨vectorIn, graphSpec⟩
  obtain ⟨edges, block, edgeSpec, finite, nonempty, blockSpec, blockSupport, eligible⟩ :=
    exists_eligible_sourceCharacterBlock E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
      familyLinear vectorIn graphEdge supportSpec nonzero eigen supportsOn supportsSpec pairCart transitionSpec system
      subsetsSpec characterOn characterSpec powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec characterIn
  refine ⟨selected, projection, chosen, point, generating, pivot, vector, graph, support, edges, block,
    selectedSpec, linear, chosenSub, chosenFinite, pointFirst, generatingSpec, pivotEdge, normalized, unique, nonzero, graphSpec, supportSpec,
    edgeSpec, finite, nonempty, blockSpec, blockSupport, ?_, eligible⟩
  intro j old b hj oldEdge bOld bBlock
  exact avoids j old b hj oldEdge bOld (blockSupport b bBlock)

#print axioms exists_normalized_freshEligibleBlock

#print axioms exists_unique_normalized_freshEigenvector

#print axioms normalizedVector_nonzero

end OAI.PartitionConsistency.InternalNormalizedProposalStep
