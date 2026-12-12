import InternalSourceCompressionComplete
import InternalSupportAdjacency
import InternalSourceBlockWordFamilies

/-! Source blocks of joint eigenvectors yield compressed-character witnesses. -/

namespace OAI.PartitionConsistency.InternalSourceCharacterBlock

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalCompressedCharacters InternalPointReachabilitySystem InternalFiniteGraphReachability
open InternalSourceBlockWordFamilies InternalSupportAdjacency InternalSourceCompressionComplete InternalFiniteSets
open InternalBasisCoefficientGraph InternalCombinationCodeUnique

variable {M : Type*} (E : M → M → Prop)

/-- A represented nonzero vector has a point in its basis support. -/
theorem basisSupport_nonempty_of_nonzero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval vector graph support : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (graphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (supportSpec : SupportSpec E basis scalarZero graph support) (nonzero : vector ≠ zero) :
    ∃ b, E b support := by
  classical
  by_contra empty
  have allZero (b a : M) (edge : EdgeSpec E graph b a) : a = scalarZero := by
    by_contra ne
    have graphOn := (show ∃ code, CombinationGraph E w scalars basis scalarZero alphabet code graph ∧
      WordFold E w alphabet eval vectors zero code vector from graphSpec)
    obtain ⟨code, combGraph, fold⟩ := graphOn
    obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩ := combGraph
    have bIn := InternalWordInduction.edge_mem_domain E assignment.1 edge
    exact empty ⟨b, (supportSpec b).mpr ⟨bIn, a, edge, ne⟩⟩
  obtain ⟨code, combGraph, fold⟩ := graphSpec
  obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩ := combGraph
  have combination : Combination E w scalars basis alphabet code coefficients :=
    ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩
  have tagsMap := ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  exact nonzero ((basis_fold_zero_iff_coefficientAssignment_zero E model omegaSpec field space setup basisSpec
    combination fold coeffMap tagsMap assignment).mpr allZero)

#print axioms basisSupport_nonempty_of_nonzero

/-- A joint eigenvector with nonempty finite basis support has a canonical
nonempty finite source block. Each point of that block lies in a finite
source component whose compression realizes the character and which is
covered by a finite family of label words. -/
theorem exists_sourceCharacterBlock (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap supports pairSpace transitions
      original originalGraph support character : M}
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
    (system : PointReachabilitySystem E w indices basis transitions) :
    ∃ edges block, (∀ x y, EdgeSpec E edges x y ↔ E x support ∧ E y support ∧
      ∃ label input out, E label indices ∧ OrderedPairSpec E input label x ∧
        EdgeSpec E transitions input out ∧ E y out) ∧
      Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
      (∀ b, E b block ↔ SourceVertex E support edges b) ∧
      ∀ center, E center block → ∃ component familyWords pair reached,
        Realize E ![component] finiteFormula ∧ E center component ∧ (∀ b, E b component → E b block) ∧
        E familyWords system.wordFamilies ∧ OrderedPairSpec E pair center familyWords ∧
        EdgeSpec E system.pointReach pair reached ∧ (∀ b, E b component → E b reached) ∧
        CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap component character := by
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have originalGraphIn := coeffInfo.2 original originalGraph originalIn originalEdge
  obtain ⟨_, finiteSupport, finiteSupportProof, finiteSupportSpec⟩ := (finiteSpec originalGraph).mp originalGraphIn
  have sameSupport : finiteSupport = support := model_extensionality E model fun b =>
    (finiteSupportSpec b).trans (supportSpec b).symm
  have supportFinite : Realize E ![support] finiteFormula := sameSupport ▸ finiteSupportProof
  have supportHas := basisSupport_nonempty_of_nonzero E model omegaSpec field space setup basisSpec
    ((coeffSpec original originalGraph).mp originalEdge).2 supportSpec originalNonzero
  have supportSub (b : M) (hb : E b support) : E b basis := ((supportSpec b).mp hb).1
  obtain ⟨edges, edgeSpec⟩ := exists_supportAdjacency E model support indices transitions
  have edgeLabels (x y : M) (hx : E x support) (hy : E y support) (edge : EdgeSpec E edges x y) :
      ∃ label pair out, E label indices ∧ OrderedPairSpec E pair label x ∧ EdgeSpec E transitions pair out ∧ E y out :=
    ((edgeSpec x y).mp edge).2.2
  obtain ⟨block, blockFinite, blockHas, blockSpec, components⟩ :=
    exists_sourceBlock_with_wordFamilies E model omegaSpec system supportSub edgeLabels supportFinite supportHas
  refine ⟨edges, block, edgeSpec, blockFinite, blockHas, blockSpec, ?_⟩
  intro center centerBlock
  obtain ⟨component, familyWords, pair, reached, componentFinite, centerIn, componentBlock, incoming,
    wordsIn, pairSpec, reachEdge, reachedSub⟩ := components center centerBlock
  have componentSub (b : M) (inComponent : E b component) : E b support :=
    ((blockSpec b).mp (componentBlock b inComponent)).1
  have noIncoming (b c : M) (bSupport : E b support) (bOutside : ¬ E b component)
      (cSelected : E c component) : ¬ EdgeSpec E edges b c := by
    intro edge
    exact bOutside (incoming b c bSupport cSelected edge)
  have edgeOfSupport (i op b out s c : M) (hi : E i indices) (opEdge : EdgeSpec E family i op)
      (bSupport : E b support) (bOutside : ¬ E b component) (outEdge : EdgeSpec E op b out)
      (supportEdge : EdgeSpec E supports out s) (cSupport : E c s) (cSelected : E c component) :
      EdgeSpec E edges b c := by
    obtain ⟨input, inputPair⟩ := orderedPair_exists E model i b
    have inputIn := ((realize_cartesian E ![pairSpace, indices, basis] 0 1 2).mp pairCart input).mpr
      ⟨i, b, hi, supportSub b bSupport, inputPair⟩
    have transition := (transitionSpec input s).mpr ⟨inputIn, i, b, op, out, inputPair, opEdge, outEdge, supportEdge⟩
    exact (edgeSpec b c).mpr ⟨bSupport, componentSub c cSelected, i, input, s, hi, inputPair, transition, cSupport⟩
  have compressed := compressedCharacter_of_noIncoming E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    familyLinear originalIn originalEdge supportSpec componentSub ⟨center, centerIn⟩ eigen supportsOn supportsSpec edgeOfSupport noIncoming
  exact ⟨component, familyWords, pair, reached, componentFinite, centerIn, componentBlock,
    wordsIn, pairSpec, reachEdge, reachedSub, compressed⟩

#print axioms exists_sourceCharacterBlock

end OAI.PartitionConsistency.InternalSourceCharacterBlock
