import InternalLinearKernelDependence
import InternalSourceBlockEligibility
import InternalUniformSourceBlocks

/-! A fresh eligible source block from the projected-family argument. -/

namespace OAI.PartitionConsistency.InternalFreshEligibleBlocks

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalZeroWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalProjectionLinearity InternalIndependentSubsets InternalLinearSpan
open InternalLinearKernelDependence InternalSourceBlockEligibility InternalFiniteGraphReachability
open InternalPointReachabilitySystem InternalPowerSets InternalCompressedCharacters InternalUniformSourceBlocks

variable {M : Type*} (E : M → M → Prop)

/-- Under the displayed nonembedding and construction hypotheses, a fresh
nonempty finite source block consists of points eligible for the character. -/
theorem exists_fresh_eligible_sourceBlock (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original generating indices family character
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
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (obstruction : ∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (eigenGenerators : ∀ i op b, E i indices → EdgeSpec E family i op → E b generating →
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
    ∃ vector graph support edges block,
      Spanned E w scalars vectors generating zero alphabet eval vector ∧ vector ≠ zero ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph ∧
      SupportSpec E basis scalarZero graph support ∧
      (∀ x y, EdgeSpec E edges x y ↔ E x support ∧ E y support ∧
        ∃ label input out, E label indices ∧ OrderedPairSpec E input label x ∧
          EdgeSpec E transitions input out ∧ E y out) ∧
      Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
      (∀ b, E b block ↔ SourceVertex E support edges b) ∧
      (∀ b, E b block → E b support) ∧
      (∀ j old b, E j previous → EdgeSpec E blocks j old → E b old → ¬ E b block) ∧
      ∀ b, E b block → ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible := by
  obtain ⟨vector, graph, support, span, nonzero, graphSpec, supportSpec, _, _, avoids, eigen⟩ :=
    exists_nonzero_bitEigenvector_avoiding_pastBlocks E model omegaSpec field space setup basisSpec blocksOn blockFinite
      blockSub disjoint originalInj generatingSpec independent ordinalTheta obstruction familyLinear eigenGenerators
  have vectorIn : E vector vectors := by
    obtain ⟨_, _, _, fold⟩ := span
    exact wordFold_result_mem E fold
  have graphEdge := (coeffSpec vector graph).mpr ⟨vectorIn, graphSpec⟩
  obtain ⟨edges, block, edgeSpec, finite, nonempty, blockSpec, blockSub, eligible⟩ :=
    exists_eligible_sourceCharacterBlock E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
      familyLinear vectorIn graphEdge supportSpec nonzero eigen supportsOn supportsSpec pairCart transitionSpec system
      subsetsSpec characterOn characterSpec powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec characterIn
  refine ⟨vector, graph, support, edges, block, span, nonzero, graphSpec, supportSpec, edgeSpec, finite, nonempty,
    blockSpec, blockSub, ?_, eligible⟩
  intro j old b hj edge oldIn blockIn
  exact avoids j old b hj edge oldIn (blockSub b blockIn)

theorem exists_fresh_uniform_eligible_block (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original generating indices family character
      finiteSpace coefficientMap supports pairSpace transitions characters subsets characterGraph powers stages eligibles blockMap : M}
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
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (obstruction : ∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (eigenGenerators : ∀ i op b, E i indices → EdgeSpec E family i op → E b generating →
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
    (characterIn : E character characters)
    (blockMapOn : Realize E ![blockMap, system.finiteSets] (functionOn 0 1))
    (blockMapSpec : ∀ vertices result, EdgeSpec E blockMap vertices result ↔ E vertices system.finiteSets ∧
      ∃ square edges, Realize E ![square, vertices, vertices] (cartesian 0 1 2) ∧
        Realize E ![indices, transitions, square, edges] adjacencyValue ∧
        ∀ x, E x result ↔ SourceVertex E vertices edges x) :
    ∃ vector graph support block,
      Spanned E w scalars vectors generating zero alphabet eval vector ∧ vector ≠ zero ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph ∧
      SupportSpec E basis scalarZero graph support ∧ EdgeSpec E blockMap support block ∧
      Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
      (∀ b, E b block → E b support) ∧
      (∀ j old b, E j previous → EdgeSpec E blocks j old → E b old → ¬ E b block) ∧
      ∀ b, E b block → ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible := by
  obtain ⟨vector, graph, support, edges, block, span, nonzero, graphSpec, supportSpec,
    edgeSpec, finite, nonempty, blockSpec, blockSub, avoids, eligible⟩ :=
    exists_fresh_eligible_sourceBlock E model omegaSpec field space setup basisSpec blocksOn blockFinite blockSub
      disjoint originalInj generatingSpec independent ordinalTheta obstruction familyLinear eigenGenerators
      finiteSpec coeffMap coeffSpec supportsOn supportsSpec pairCart transitionSpec system subsetsSpec characterOn
      characterSpec powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec characterIn
  have vectorIn : E vector vectors := by
    obtain ⟨_, _, _, fold⟩ := span
    exact wordFold_result_mem E fold
  have graphEdge := (coeffSpec vector graph).mpr ⟨vectorIn, graphSpec⟩
  have graphIn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap).2 vector graph vectorIn graphEdge
  obtain ⟨_, canonicalSupport, finiteSupport, canonicalSpec⟩ := (finiteSpec graph).mp graphIn
  have sameSupport : canonicalSupport = support := model_extensionality E model fun b =>
    (canonicalSpec b).trans (supportSpec b).symm
  have supportIn : E support system.finiteSets := (system.finiteSpec support).mpr
    ⟨fun b hb => ((supportSpec b).mp hb).1, sameSupport ▸ finiteSupport⟩
  obtain ⟨canonicalBlock, canonicalEdge, _⟩ :=
    ((realize_functionOn E ![blockMap, system.finiteSets] 0 1).mp blockMapOn).2 support supportIn
  have value : Realize E ![indices, transitions, support, canonicalBlock] sourceBlockValue :=
    (realize_sourceBlockValue E indices transitions support canonicalBlock).mpr ((blockMapSpec support canonicalBlock).mp canonicalEdge).2
  have sameBlock := sourceBlock_eq_of_adjacency E model value edgeSpec blockSpec
  subst canonicalBlock
  exact ⟨vector, graph, support, block, span, nonzero, graphSpec, supportSpec, canonicalEdge,
    finite, nonempty, blockSub, avoids, eligible⟩

#print axioms exists_fresh_uniform_eligible_block

#print axioms exists_fresh_eligible_sourceBlock

end OAI.PartitionConsistency.InternalFreshEligibleBlocks
