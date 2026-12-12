import InternalSourceCharacterBlock
import InternalCompressedEligibilityMeaning

/-! Source blocks consist of eligible points for their character. -/

namespace OAI.PartitionConsistency.InternalSourceBlockEligibility

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalPointReachabilitySystem InternalPowerSets InternalCompressedCharacters InternalCompressedEligibilityMeaning
open InternalProjectionLinearity InternalSourceCharacterBlock InternalFiniteGraphReachability

variable {M : Type*} (E : M → M → Prop)

/-- If every point of a block has a nonempty finite compressed-character
component covered by a finite word family, then that character is eligible at
every point of the block. -/
theorem sourceBlock_character_eligible (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap characters transitions
      subsets characterGraph powers stages eligibles block character : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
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
    (blockSub : ∀ center, E center block → E center basis)
    (components : ∀ center, E center block → ∃ component familyWords pair reached,
      Realize E ![component] finiteFormula ∧ E center component ∧ E familyWords system.wordFamilies ∧
      OrderedPairSpec E pair center familyWords ∧ EdgeSpec E system.pointReach pair reached ∧
      (∀ b, E b component → E b reached) ∧
      CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap component character) :
    ∀ center, E center block → ∃ eligible, EdgeSpec E eligibles center eligible ∧ E character eligible := by
  intro center centerIn
  obtain ⟨eligible, eligibleEdge, _⟩ := ((realize_functionOn E ![eligibles, basis] 0 1).mp eligibleOn).2
    center (blockSub center centerIn)
  obtain ⟨component, familyWords, pair, reached, finite, centerComp, wordsIn, pairSpec, reachEdge, sub, compressed⟩ :=
    components center centerIn
  have meaning := stageEligibility_iff_nonempty_compression_of_basis E model (character := character) omegaSpec field space setup basisSpec coeffSpec
    system subsetsSpec characterOn characterSpec powersOn powersSpec stagesOn stagesSpec eligibleSpec eligibleEdge
  exact ⟨eligible, eligibleEdge, meaning.mpr ⟨characterIn, familyWords, pair, reached, component,
    wordsIn, pairSpec, reachEdge, sub, finite, ⟨center, centerComp⟩, compressed⟩⟩

theorem exists_eligible_sourceCharacterBlock (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap supports pairSpace transitions
      original originalGraph support character characters subsets characterGraph powers stages eligibles : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ s, Realize E ![s] finiteFormula ∧ SupportSpec E basis scalarZero g s)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (originalIn : E original vectors) (originalEdge : EdgeSpec E coefficientMap original originalGraph)
    (supportSpec : SupportSpec E basis scalarZero originalGraph support)
    (originalNonzero : original ≠ zero)
    (eigen : ∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op original output →
      (E i character → output = original) ∧ (¬ E i character → output = zero))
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
    ∃ edges block, (∀ x y, EdgeSpec E edges x y ↔ E x support ∧ E y support ∧
      ∃ label input out, E label indices ∧ OrderedPairSpec E input label x ∧
        EdgeSpec E transitions input out ∧ E y out) ∧
      Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
      (∀ b, E b block ↔ SourceVertex E support edges b) ∧
      (∀ b, E b block → E b support) ∧
      ∀ center, E center block → ∃ eligible, EdgeSpec E eligibles center eligible ∧ E character eligible := by
  obtain ⟨edges, block, edgeSpec, blockFinite, blockHas, blockSpec, components⟩ := exists_sourceCharacterBlock E model omegaSpec
    field space setup basisSpec finiteSpec coeffMap coeffSpec familyLinear originalIn originalEdge supportSpec originalNonzero
    eigen supportsOn supportsSpec pairCart transitionSpec system
  have blockSupport (b : M) (hb : E b block) : E b support := ((blockSpec b).mp hb).1
  have blockBasis (b : M) (hb : E b block) : E b basis := ((supportSpec b).mp (blockSupport b hb)).1
  have blockComponents (center : M) (centerIn : E center block) : ∃ component familyWords pair reached,
      Realize E ![component] finiteFormula ∧ E center component ∧ E familyWords system.wordFamilies ∧
      OrderedPairSpec E pair center familyWords ∧ EdgeSpec E system.pointReach pair reached ∧
      (∀ b, E b component → E b reached) ∧
      CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap component character := by
    obtain ⟨component, familyWords, pair, reached, finite, centerComp, _, wordsIn, pairSpec, reachEdge, sub, compressed⟩ :=
      components center centerIn
    exact ⟨component, familyWords, pair, reached, finite, centerComp, wordsIn, pairSpec, reachEdge, sub, compressed⟩
  have eligible := sourceBlock_character_eligible E model omegaSpec field space setup basisSpec coeffSpec system
    subsetsSpec characterOn characterSpec powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec characterIn blockBasis blockComponents
  exact ⟨edges, block, edgeSpec, blockFinite, blockHas, blockSpec, blockSupport, eligible⟩

#print axioms exists_eligible_sourceCharacterBlock

#print axioms sourceBlock_character_eligible

end OAI.PartitionConsistency.InternalSourceBlockEligibility
