import InternalFixedOrderMinimal
import InternalUniformSourceBlocks

/-! Uniqueness of the normalized proposal after selecting its index set. -/

namespace OAI.PartitionConsistency.InternalProposalTailUnique

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalZeroWordFold InternalWordOperations
open InternalMinimalDependentDeletion InternalIndependentImageKernel InternalUniformSourceBlocks
open InternalFiniteGraphReachability
open InternalCanonicalBasisProjection InternalFirstDependentFormula InternalLeastDependentSubset
open InternalFixedOrderMinimal InternalWellOrderCodes
open InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalProjectionLinearity
open InternalSortedFiniteSubsets InternalPointReachabilitySystem InternalCompressedCharacters InternalPowerSets

variable {M : Type*} (E : M → M → Prop)

/-- Once the selected indices and projection are fixed, the first index,
normalized vector, its support and its source block agree across witnesses. -/
theorem normalizedProposalTail_unique (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta original projection chosen
      coefficientMap indices transitions point generating pivot vector graph support edges block
      otherPoint otherGenerating otherPivot otherVector otherGraph otherSupport otherEdges otherBlock : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (chosenSub : ∀ i, E i chosen → E i theta)
    (originalOn : Realize E ![original, theta] (functionOn 0 1))
    (coeffOn : Realize E ![coefficientMap, vectors] (functionOn 0 1))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (pointFirst : Realize E (Fin.snoc ![chosen] point) firstIndex)
    (otherPointFirst : Realize E (Fin.snoc ![chosen] otherPoint) firstIndex)
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v)
    (otherGeneratingSpec : ∀ v, E v otherGenerating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v)
    (pivotEdge : EdgeSpec E original point pivot) (otherPivotEdge : EdgeSpec E original otherPoint otherPivot)
    (normalizedUnique : ∀ other, Realize E (Fin.snoc ![w, scalars, vectors, generating, scalarZero, zero, one,
      alphabet, eval, projection, pivot] other) normalizedKernel → other = vector)
    (otherNormalized : Realize E (Fin.snoc ![w, scalars, vectors, otherGenerating, scalarZero, zero, one,
      alphabet, eval, projection, otherPivot] otherVector) normalizedKernel)
    (graphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (otherGraphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval otherVector otherGraph)
    (supportSpec : SupportSpec E basis scalarZero graph support)
    (otherSupportSpec : SupportSpec E basis scalarZero otherGraph otherSupport)
    (edgeSpec : ∀ x y, EdgeSpec E edges x y ↔ E x support ∧ E y support ∧
      ∃ label input out, E label indices ∧ OrderedPairSpec E input label x ∧
        EdgeSpec E transitions input out ∧ E y out)
    (otherEdgeSpec : ∀ x y, EdgeSpec E otherEdges x y ↔ E x otherSupport ∧ E y otherSupport ∧
      ∃ label input out, E label indices ∧ OrderedPairSpec E input label x ∧
        EdgeSpec E transitions input out ∧ E y out)
    (blockSpec : ∀ b, E b block ↔ SourceVertex E support edges b)
    (otherBlockSpec : ∀ b, E b otherBlock ↔ SourceVertex E otherSupport otherEdges b) :
    otherPoint = point ∧ otherGenerating = generating ∧ otherPivot = pivot ∧
      otherVector = vector ∧ otherGraph = graph ∧ otherSupport = support ∧ otherBlock = block := by
  have pointIn := ((realize_firstIndex E chosen point).mp pointFirst).1
  obtain ⟨_, _, uniquePoint⟩ := existsUnique_firstIndex E model ordinalTheta chosenSub ⟨point, pointIn⟩
  have samePoint := (uniquePoint otherPoint otherPointFirst).trans (uniquePoint point pointFirst).symm
  subst otherPoint
  have sameGenerating : otherGenerating = generating := model_extensionality E model fun v =>
    (otherGeneratingSpec v).trans (generatingSpec v).symm
  subst otherGenerating
  obtain ⟨_, _, uniquePivot⟩ := ((realize_functionOn E ![original, theta] 0 1).mp originalOn).2 point (chosenSub point pointIn)
  have samePivot := (uniquePivot otherPivot otherPivotEdge).trans (uniquePivot pivot pivotEdge).symm
  subst otherPivot
  have sameVector := normalizedUnique otherVector otherNormalized
  subst otherVector
  have vectorIn : E vector vectors := by
    obtain ⟨_, _, fold⟩ := graphSpec
    exact wordFold_result_mem E fold
  have graphEdge := (coeffSpec vector graph).mpr ⟨vectorIn, graphSpec⟩
  have otherGraphEdge := (coeffSpec vector otherGraph).mpr ⟨vectorIn, otherGraphSpec⟩
  obtain ⟨_, _, uniqueGraph⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffOn).2 vector vectorIn
  have sameGraph := (uniqueGraph otherGraph otherGraphEdge).trans (uniqueGraph graph graphEdge).symm
  subst otherGraph
  have sameSupport : otherSupport = support := model_extensionality E model fun b =>
    (otherSupportSpec b).trans (supportSpec b).symm
  subst otherSupport
  have sameEdges (x y : M) : EdgeSpec E otherEdges x y ↔ EdgeSpec E edges x y :=
    (otherEdgeSpec x y).trans (edgeSpec x y).symm
  have sameBlock : otherBlock = block := model_extensionality E model fun b =>
    (otherBlockSpec b).trans ((sourceVertex_iff_of_edges E sameEdges).trans (blockSpec b).symm)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, sameBlock⟩

/-- The semantic proposal data whose unique output is needed at each stage. -/
def ProposalWitness (w scalars vectors basis scalarZero zero one alphabet eval theta original
    coefficientMap previous blocks finiteSets priority fallback indices transitions block : M) : Prop :=
  ∃ selected projection projected chosen point generating pivot vector graph support edges,
    Realize E ![previous, blocks, selected] pastBlockUnion ∧
    Realize E ![basis, scalarZero, selected, vectors, coefficientMap, projection] coordinateProjection ∧
    Realize E ![original, projection, theta, vectors, projected] projectedFamily ∧
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] finiteSets) priority) fallback) chosen)
      (firstOrDefault indexedDependent) ∧
    (∀ i, E i chosen → E i theta) ∧ Realize E (Fin.snoc ![chosen] point) firstIndex ∧
    (∀ v, E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v) ∧ EdgeSpec E original point pivot ∧
    Realize E (Fin.snoc ![w, scalars, vectors, generating, scalarZero, zero, one,
      alphabet, eval, projection, pivot] vector) normalizedKernel ∧
    (∀ other, Realize E (Fin.snoc ![w, scalars, vectors, generating, scalarZero, zero, one,
      alphabet, eval, projection, pivot] other) normalizedKernel → other = vector) ∧
    VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph ∧
    SupportSpec E basis scalarZero graph support ∧
    (∀ x y, EdgeSpec E edges x y ↔ E x support ∧ E y support ∧
      ∃ label input out, E label indices ∧ OrderedPairSpec E input label x ∧
        EdgeSpec E transitions input out ∧ E y out) ∧
    ∀ b, E b block ↔ SourceVertex E support edges b

/-- Any two proposals satisfying the stage specification have the same block. -/
theorem proposalWitness_block_unique (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta original coefficientMap
      previous blocks finiteSets priority fallback indices transitions finiteSpace first second : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (originalOn : Realize E ![original, theta] (functionOn 0 1))
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (finiteMaps : ∀ g, E g finiteSpace → Realize E ![g, basis, scalars] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (order : WellOrderCode E finiteSets priority)
    (firstWitness : ProposalWitness E w scalars vectors basis scalarZero zero one alphabet eval theta original
      coefficientMap previous blocks finiteSets priority fallback indices transitions first)
    (secondWitness : ProposalWitness E w scalars vectors basis scalarZero zero one alphabet eval theta original
      coefficientMap previous blocks finiteSets priority fallback indices transitions second) : second = first := by
  obtain ⟨selected, projection, projected, chosen, point, generating, pivot, vector, graph, support, edges,
    unionSpec, projectionSpec, familySpec, chosenSpec, chosenSub, pointSpec, generatingSpec, pivotSpec,
    normalized, normalizedUnique, graphSpec, supportSpec, edgeSpec, blockSpec⟩ := firstWitness
  obtain ⟨s, p, q, c, i, g, k, v, h, t, es,
    u2, p2, q2, c2, sub2, i2, g2, k2, v2, unique2, h2, t2, es2, block2⟩ := secondWitness
  obtain ⟨sameS, sameP, sameQ, sameC⟩ := pastProjection_and_choice_unique E model coeffInj finiteMaps order
    unionSpec projectionSpec familySpec chosenSpec u2 p2 q2 c2
  subst s
  subst p
  subst q
  subst c
  have coeffOn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp
    ((realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffInj).1).1
  exact (normalizedProposalTail_unique E model ordinalTheta chosenSub originalOn coeffOn coeffSpec
    pointSpec i2 generatingSpec g2 pivotSpec k2 normalizedUnique v2 graphSpec h2 supportSpec t2 edgeSpec es2 blockSpec block2).2.2.2.2.2.2

theorem existsUnique_fixedOrder_eligibleProposal (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original fullGenerating indices family character
      finiteSpace coefficientMap supports pairSpace transitions characters subsets characterGraph powers stages eligibles
      carrierOrder finiteSets sorted sizes priority fallback : M}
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
    (obstruction : (∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) ∨
      (Realize E ![previous] finiteFormula ∧ ¬ Realize E ![theta] finiteFormula))
    (finiteIndexSpec : ∀ s, E s finiteSets ↔ (∀ i, E i s → E i theta) ∧ Realize E ![s] finiteFormula)
    (sortedSpec : ∀ s code, EdgeSpec E sorted s code ↔ E s finiteSets ∧ SortedCode E w carrierOrder s code)
    (sizesMap : Realize E ![sizes, finiteSets, w] (mapsTo 0 1 2))
    (sizeSpec : ∀ s n, EdgeSpec E sizes s n ↔ E s finiteSets ∧ ∃ code graph,
      EdgeSpec E sorted s code ∧ OrderedPairSpec E code n graph)
    (order : WellOrderCode E finiteSets priority)
    (sizeFirst : ∀ s t m n, E s finiteSets → E t finiteSets → EdgeSpec E sizes s m →
      EdgeSpec E sizes t n → E m n → EdgeSpec E priority s t)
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
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (characterIn : E character characters) :
    ∃! block, ProposalWitness E w scalars vectors basis scalarZero zero one alphabet eval theta original
      coefficientMap previous blocks finiteSets priority fallback indices transitions block ∧
      Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
      (∀ j old b, E j previous → EdgeSpec E blocks j old → E b old → ¬ E b block) ∧
      ∀ b, E b block → ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible := by
  obtain ⟨selected, projection, projected, chosen, point, generating, pivot, vector, graph, support, edges, block,
    selectedSpec, linear, coordinateSpec, unionSpec, projectedFormula, projectedSpec, chosenSpec, chosenUnique,
    chosenSub, chosenFinite, pointFirst, generatingSpec, pivotEdge, normalized, normalizedUnique, nonzero,
    graphSpec, supportSpec, edgeSpec, finite, nonempty, blockSpec, blockSupport, avoids, eligible⟩ :=
    exists_fixedOrder_normalized_freshEligibleBlock E model omegaSpec field space setup basisSpec blocksOn blockFinite blockSub
      disjoint originalInj fullSpec fullIndependent ordinalTheta obstruction finiteIndexSpec sortedSpec sizesMap sizeSpec order sizeFirst
      familyLinear eigenGenerators finiteSpec coeffMap coeffSpec supportsOn supportsSpec pairCart transitionSpec system subsetsSpec
      characterOn characterSpec powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec characterIn
  have witness : ProposalWitness E w scalars vectors basis scalarZero zero one alphabet eval theta original
      coefficientMap previous blocks finiteSets priority fallback indices transitions block :=
    ⟨selected, projection, projected, chosen, point, generating, pivot, vector, graph, support, edges,
      unionSpec, coordinateSpec, projectedFormula, chosenSpec, chosenSub, pointFirst, generatingSpec, pivotEdge,
      normalized, normalizedUnique, graphSpec, supportSpec, edgeSpec, blockSpec⟩
  refine ⟨block, ⟨witness, finite, nonempty, avoids, eligible⟩, ?_⟩
  intro other otherSpec
  have originalOn := ((realize_mapsTo E ![original, theta, vectors] 0 1 2).mp
    ((realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj).1).1
  exact proposalWitness_block_unique E model ordinalTheta originalOn coeffInj (fun g hg => ((finiteSpec g).mp hg).1)
    coeffSpec order witness otherSpec.1

#print axioms existsUnique_fixedOrder_eligibleProposal

#print axioms proposalWitness_block_unique
#print axioms normalizedProposalTail_unique

end OAI.PartitionConsistency.InternalProposalTailUnique
