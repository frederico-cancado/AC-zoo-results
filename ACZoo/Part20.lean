module

public import ACZoo.Part03
public import ACZoo.Part10
public import ACZoo.Part16
public import ACZoo.Part17
public import ACZoo.Part18
public import ACZoo.Part19

@[expose] public section

/- InternalSourceBlockEligibility · Frederico Cançado, CC BY 4.0. -/
section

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





end OAI.PartitionConsistency.InternalSourceBlockEligibility

end

/- InternalUniformSourceBlocks · Frederico Cançado, CC BY 4.0. -/
section

/-! Canonical support graphs and source blocks in a single internal function. -/

namespace OAI.PartitionConsistency.InternalUniformSourceBlocks

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalSupportAdjacency InternalFiniteGraphReachability
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalPointReachabilitySystem InternalPowerSets InternalCompressedCharacters InternalProjectionLinearity
open InternalSourceBlockEligibility

set_option maxHeartbeats 200000

variable {M : Type*} (E : M → M → Prop)

/-- An adjacency graph contains exactly the labeled edges lying in the square. -/
def adjacencyValue : Formula 4 :=
  .all ((Formula.mem 4 3).iff ((Formula.mem 4 2).conj (rename ![0, 1, 4] supportEdgeMember)))

theorem realize_adjacencyValue (labels transitions square edges : M) :
    Realize E ![labels, transitions, square, edges] adjacencyValue ↔
      ∀ pair, E pair edges ↔ E pair square ∧
        ∃ x y label input out, OrderedPairSpec E pair x y ∧ E label labels ∧
          OrderedPairSpec E input label x ∧ EdgeSpec E transitions input out ∧ E y out := by
  have env (pair : M) : Fin.snoc ![labels, transitions, square, edges] pair ∘ ![0, 1, 4] =
      Fin.snoc ![labels, transitions] pair := by
    funext i; fin_cases i <;> rfl
  simp only [adjacencyValue, Realize, realize_rename, env, realize_supportEdgeMember]
  simp [Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- A block is the source-vertex set of the canonical support graph. -/
def sourceBlockValue : Formula 4 :=
  .ex (.ex ((cartesian 4 2 2).conj
    ((rename ![0, 1, 4, 5] adjacencyValue).conj
      (.all ((Formula.mem 6 3).iff (sourceVertex 2 5 6))))))

theorem realize_sourceBlockValue (labels transitions vertices block : M) :
    Realize E ![labels, transitions, vertices, block] sourceBlockValue ↔
      ∃ square edges, Realize E ![square, vertices, vertices] (cartesian 0 1 2) ∧
        Realize E ![labels, transitions, square, edges] adjacencyValue ∧
        ∀ x, E x block ↔ SourceVertex E vertices edges x := by
  have env (square edges : M) : Fin.snoc (Fin.snoc ![labels, transitions, vertices, block] square) edges ∘ ![0, 1, 4, 5] =
      ![labels, transitions, square, edges] := by
    funext i; fin_cases i <;> rfl
  have cart (square edges : M) :
      Realize E ![labels, transitions, vertices, block, square, edges] (cartesian 4 2 2) ↔
      Realize E ![square, vertices, vertices] (cartesian 0 1 2) := by
    rw [realize_cartesian, realize_cartesian]
    simp
  simp only [sourceBlockValue, Realize, realize_rename, realize_sourceVertex, env]
  simp [Fin.snoc, Fin.castLT, Fin.castPred, iff_def, cart]

/-- The canonical graph has exactly the labeled support edges. -/
theorem adjacency_edges (model : Models E ZF) {labels transitions vertices square edges : M}
    (squareSpec : Realize E ![square, vertices, vertices] (cartesian 0 1 2))
    (adj : Realize E ![labels, transitions, square, edges] adjacencyValue) :
    ∀ x y, EdgeSpec E edges x y ↔ E x vertices ∧ E y vertices ∧
      ∃ label input out, E label labels ∧ OrderedPairSpec E input label x ∧
        EdgeSpec E transitions input out ∧ E y out := by
  have member := (realize_adjacencyValue E labels transitions square edges).mp adj
  intro x y
  constructor
  · rintro ⟨p, hp, pair⟩
    obtain ⟨squareIn, u, v, label, input, out, otherPair, labelIn, inputPair, transition, outIn⟩ := (member p).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E otherPair pair
    obtain ⟨u, v, uIn, vIn, cartPair⟩ := ((realize_cartesian E ![square, vertices, vertices] 0 1 2).mp squareSpec p).mp squareIn
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E cartPair pair
    exact ⟨uIn, vIn, label, input, out, labelIn, inputPair, transition, outIn⟩
  · rintro ⟨xIn, yIn, label, input, out, labelIn, inputPair, transition, outIn⟩
    obtain ⟨p, pair⟩ := orderedPair_exists E model x y
    exact ⟨p, (member p).mpr ⟨((realize_cartesian E ![square, vertices, vertices] 0 1 2).mp squareSpec p).mpr
      ⟨x, y, xIn, yIn, pair⟩, x, y, label, input, out, pair, labelIn, inputPair, transition, outIn⟩, pair⟩

/-- Reachability and source membership depend only on graph edges. -/
theorem reach_iff_of_edges {vertices first second x y : M}
    (same : ∀ u v, EdgeSpec E first u v ↔ EdgeSpec E second u v) :
    Reach E vertices first x y ↔ Reach E vertices second x y := by
  constructor <;> intro h
  · exact ⟨h.1, h.2.1, fun closed sub start step =>
      h.2.2 closed sub start (fun u v hu hv edge => step u v hu hv ((same u v).mp edge))⟩
  · exact ⟨h.1, h.2.1, fun closed sub start step =>
      h.2.2 closed sub start (fun u v hu hv edge => step u v hu hv ((same u v).mpr edge))⟩

theorem sourceVertex_iff_of_edges {vertices first second x : M}
    (same : ∀ u v, EdgeSpec E first u v ↔ EdgeSpec E second u v) :
    SourceVertex E vertices first x ↔ SourceVertex E vertices second x := by
  simp only [SourceVertex, reach_iff_of_edges E same]

/-- Any source block with the same labeled support edges is the canonical value. -/
theorem sourceBlock_eq_of_adjacency (model : Models E ZF) {labels transitions vertices block otherEdges otherBlock : M}
    (value : Realize E ![labels, transitions, vertices, block] sourceBlockValue)
    (otherSpec : ∀ x y, EdgeSpec E otherEdges x y ↔ E x vertices ∧ E y vertices ∧
      ∃ label input out, E label labels ∧ OrderedPairSpec E input label x ∧
        EdgeSpec E transitions input out ∧ E y out)
    (otherBlockSpec : ∀ x, E x otherBlock ↔ SourceVertex E vertices otherEdges x) : block = otherBlock := by
  obtain ⟨square, edges, squareSpec, adj, blockSpec⟩ :=
    (realize_sourceBlockValue E labels transitions vertices block).mp value
  have same (x y : M) : EdgeSpec E edges x y ↔ EdgeSpec E otherEdges x y :=
    (adjacency_edges E model squareSpec adj x y).trans (otherSpec x y).symm
  exact model_extensionality E model fun x =>
    (blockSpec x).trans ((sourceVertex_iff_of_edges E same).trans (otherBlockSpec x).symm)

/-- A single internal map takes every supplied vertex set to its canonical
source block. The input family may include infinite or empty sets. -/
theorem exists_uniformSourceBlocks (model : Models E ZF) (labels transitions vertexSets : M) :
    ∃ graph, Realize E ![graph, vertexSets] (functionOn 0 1) ∧
      ∀ vertices block, EdgeSpec E graph vertices block ↔ E vertices vertexSets ∧
        ∃ square edges, Realize E ![square, vertices, vertices] (cartesian 0 1 2) ∧
          Realize E ![labels, transitions, square, edges] adjacencyValue ∧
          ∀ x, E x block ↔ SourceVertex E vertices edges x := by
  have env (vertices block : M) : Fin.snoc (Fin.snoc ![labels, transitions] vertices) block =
      ![labels, transitions, vertices, block] := by
    funext i; fin_cases i <;> rfl
  have total (vertices : M) (_ : E vertices vertexSets) : ∃! block,
      Realize E (Fin.snoc (Fin.snoc ![labels, transitions] vertices) block) sourceBlockValue := by
    simp only [env]
    obtain ⟨square, squareSpec⟩ := exists_cartesian E model vertices vertices
    obtain ⟨edges, edgeSpec⟩ := (realize_separation E supportEdgeMember).mp
      (model _ (IsZFAxiom.separation supportEdgeMember)) ![labels, transitions] square
    have adj : Realize E ![labels, transitions, square, edges] adjacencyValue :=
      (realize_adjacencyValue E labels transitions square edges).mpr fun pair =>
        (edgeSpec pair).trans (and_congr_right fun _ => realize_supportEdgeMember E labels transitions pair)
    obtain ⟨block, blockSpec⟩ := exists_sourceVertices E model vertices edges
    refine ⟨block, (realize_sourceBlockValue E labels transitions vertices block).mpr
      ⟨square, edges, squareSpec, adj, blockSpec⟩, ?_⟩
    intro other otherProof
    obtain ⟨otherSquare, otherEdges, otherSquareSpec, otherAdj, otherBlock⟩ :=
      (realize_sourceBlockValue E labels transitions vertices other).mp otherProof
    have squareEq : otherSquare = square := model_extensionality E model fun pair =>
      ((realize_cartesian E ![otherSquare, vertices, vertices] 0 1 2).mp otherSquareSpec pair).trans
        (((realize_cartesian E ![square, vertices, vertices] 0 1 2).mp squareSpec pair).symm)
    subst otherSquare
    have edgesEq : otherEdges = edges := model_extensionality E model fun pair =>
      ((realize_adjacencyValue E labels transitions square otherEdges).mp otherAdj pair).trans
        (((realize_adjacencyValue E labels transitions square edges).mp adj pair).symm)
    subst otherEdges
    exact model_extensionality E model fun x => (otherBlock x).trans (blockSpec x).symm
  obtain ⟨graph, on, edges⟩ := exists_functionGraph E model sourceBlockValue ![labels, transitions] vertexSets total
  exact ⟨graph, on, fun vertices block => (realize_edge E ![graph, vertices, block] 0 1 2).symm.trans
    ((edges vertices block).trans (and_congr_right fun _ => (by
      rw [env]
      exact realize_sourceBlockValue E labels transitions vertices block)))⟩

theorem uniformBlock_eligible (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap supports pairSpace transitions
      original originalGraph support character characters subsets characterGraph powers stages eligibles blockMap vertexSets block : M}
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
    (characterIn : E character characters)
    (blockMapSpec : ∀ vertices result, EdgeSpec E blockMap vertices result ↔ E vertices vertexSets ∧
      ∃ square edges, Realize E ![square, vertices, vertices] (cartesian 0 1 2) ∧
        Realize E ![indices, transitions, square, edges] adjacencyValue ∧
        ∀ x, E x result ↔ SourceVertex E vertices edges x)
    (blockEdge : EdgeSpec E blockMap support block) :
    Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
      (∀ b, E b block → E b support) ∧
      ∀ center, E center block → ∃ eligible, EdgeSpec E eligibles center eligible ∧ E character eligible := by
  obtain ⟨otherEdges, otherBlock, otherSpec, finite, nonempty, blockSpec, sub, eligible⟩ :=
    exists_eligible_sourceCharacterBlock E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
      familyLinear originalIn originalEdge supportSpec originalNonzero eigen supportsOn supportsSpec pairCart transitionSpec
      system subsetsSpec characterOn characterSpec powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec characterIn
  have value : Realize E ![indices, transitions, support, block] sourceBlockValue :=
    (realize_sourceBlockValue E indices transitions support block).mpr ((blockMapSpec support block).mp blockEdge).2
  have equal := sourceBlock_eq_of_adjacency E model value otherSpec blockSpec
  subst otherBlock
  exact ⟨finite, nonempty, sub, eligible⟩





end OAI.PartitionConsistency.InternalUniformSourceBlocks

end

/- InternalFreshEligibleBlocks · Frederico Cançado, CC BY 4.0. -/
section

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





end OAI.PartitionConsistency.InternalFreshEligibleBlocks

end

/- InternalNormalizedProposalStep · Frederico Cançado, CC BY 4.0. -/
section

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







end OAI.PartitionConsistency.InternalNormalizedProposalStep

end

/- InternalFixedOrderMinimal · Frederico Cançado, CC BY 4.0. -/
section

/-! Minimal dependence using one supplied size-first order. -/

namespace OAI.PartitionConsistency.InternalFixedOrderMinimal

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionVectorSpace InternalProjectionLinearity InternalPastBlockProjections InternalFunctionSpaces
open InternalBasisCoordinates InternalLinearBasis InternalIndependentSubsets InternalOrdinalRecursion
open InternalLeastDependentSubset InternalMinimalDependentDeletion InternalFirstDependentFormula InternalFinitePastDependence
open InternalSortedFiniteSubsets InternalWellOrderCodes InternalCanonicalBasisProjection InternalWordOperations
open InternalNormalizedProposalStep InternalZeroWordFold InternalBasisSupportMap InternalLinearKernelDependence
open InternalIndependentImageKernel InternalWordFold InternalBasisCoefficientGraph InternalLinearSpan
open InternalSourceBlockEligibility InternalPointReachabilitySystem InternalPowerSets InternalCompressedCharacters InternalFiniteGraphReachability

variable {M : Type*} (E : M → M → Prop)

/-- The fixed first-order selector supplies the minimal dependent restriction
and its independent one-point deletion for the actual past-block projection. -/
theorem exists_fixedOrder_minimalPastDependence (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original carrierOrder finiteSets sorted sizes priority fallback : M}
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
      (Realize E ![previous] finiteFormula ∧ ¬ Realize E ![theta] finiteFormula))
    (finiteSpec : ∀ s, E s finiteSets ↔ (∀ i, E i s → E i theta) ∧ Realize E ![s] finiteFormula)
    (sortedSpec : ∀ s code, EdgeSpec E sorted s code ↔ E s finiteSets ∧ SortedCode E w carrierOrder s code)
    (sizesMap : Realize E ![sizes, finiteSets, w] (mapsTo 0 1 2))
    (sizeSpec : ∀ s n, EdgeSpec E sizes s n ↔ E s finiteSets ∧ ∃ code graph,
      EdgeSpec E sorted s code ∧ OrderedPairSpec E code n graph)
    (order : WellOrderCode E finiteSets priority)
    (sizeFirst : ∀ s t m n, E s finiteSets → E t finiteSets → EdgeSpec E sizes s m →
      EdgeSpec E sizes t n → E m n → EdgeSpec E priority s t) :
    ∃ selected projection projected chosen point reduced restricted image,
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
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] finiteSets) priority) fallback) chosen)
        (firstOrDefault indexedDependent) ∧
      (∀ other, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] finiteSets) priority) fallback) other)
        (firstOrDefault indexedDependent) → other = chosen) ∧
      (∀ i, E i chosen → E i theta) ∧ Realize E ![chosen] finiteFormula ∧
      IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected chosen ∧
      Realize E (Fin.snoc ![chosen] point) firstIndex ∧
      (∀ x, E x reduced ↔ E x chosen ∧ x ≠ point) ∧
      History E projected reduced restricted ∧
      (∀ v, E v image ↔ ∃ i, E i reduced ∧ EdgeSpec E restricted i v) ∧
      Realize E ![restricted, reduced, vectors] (injection 0 1 2) ∧
      Independent E w scalars vectors image scalarZero zero alphabet eval := by
  obtain ⟨selected, projection, projected, family, selectedSpec, linear, coordinateWitness, kernelAvoids, projectedMap, projectedSpec, familySpec, dependent⟩ :=
    exists_dependentPast_of_either E model omegaSpec field space setup basisSpec blocksOn blockFinite blockSub
      disjoint originalMap ordinalTheta obstruction
  obtain ⟨chosen, ⟨chosenFormula, chosenIn, chosenDependent, first⟩, _⟩ :=
    existsUnique_firstDependent_of_indexedDependence E model omegaSpec projectedMap familySpec dependent finiteSpec order
  have uniqueFormula (other : M) (h : Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] finiteSets) priority) fallback) other)
      (firstOrDefault indexedDependent)) : other = chosen := by
    obtain ⟨_, _, unique⟩ := existsUnique_firstOrDefault E model indexedDependent
      ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] (fallback := fallback) order
    exact (unique other h).trans (unique chosen chosenFormula).symm
  have chosenData := (finiteSpec chosen).mp chosenIn
  have sizesOn := ((realize_mapsTo E ![sizes, finiteSets, w] 0 1 2).mp sizesMap).1
  obtain ⟨size, chosenSize, _⟩ := ((realize_functionOn E ![sizes, finiteSets] 0 1).mp sizesOn).2 chosen chosenIn
  have noSmaller := least_dependentSubset_no_smaller E sizeFirst chosenIn chosenSize first
  obtain ⟨point, firstPoint, _⟩ := leastDependent_has_firstIndex E model ordinalTheta projectedMap chosenData.1 chosenDependent
  have pointIn := ((realize_firstIndex E chosen point).mp firstPoint).1
  have projectedOn := ((realize_mapsTo E ![projected, theta, vectors] 0 1 2).mp projectedMap).1
  obtain ⟨reduced, restricted, image, reducedSpec, history, imageSpec, restrictedInj, independent⟩ :=
    leastDependent_deletion_independent E model omegaSpec finiteSpec sortedSpec sizesMap sizeSpec chosenIn chosenSize
      pointIn projectedOn noSmaller
  exact ⟨selected, projection, projected, chosen, point, reduced, restricted, image,
    selectedSpec, linear, coordinateWitness, kernelAvoids, projectedMap, projectedSpec, chosenFormula, uniqueFormula,
    chosenData.1, chosenData.2, chosenDependent, firstPoint, reducedSpec, history, imageSpec, restrictedInj, independent⟩

theorem exists_fixedOrder_normalized_freshEigenvector (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original fullGenerating indices family character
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
    (finiteSpec : ∀ s, E s finiteSets ↔ (∀ i, E i s → E i theta) ∧ Realize E ![s] finiteFormula)
    (sortedSpec : ∀ s code, EdgeSpec E sorted s code ↔ E s finiteSets ∧ SortedCode E w carrierOrder s code)
    (sizesMap : Realize E ![sizes, finiteSets, w] (mapsTo 0 1 2))
    (sizeSpec : ∀ s n, EdgeSpec E sizes s n ↔ E s finiteSets ∧ ∃ code graph,
      EdgeSpec E sorted s code ∧ OrderedPairSpec E code n graph)
    (order : WellOrderCode E finiteSets priority)
    (sizeFirst : ∀ s t m n, E s finiteSets → E t finiteSets → EdgeSpec E sizes s m →
      EdgeSpec E sizes t n → E m n → EdgeSpec E priority s t)
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (eigenGenerators : ∀ i op b, E i indices → EdgeSpec E family i op → E b fullGenerating →
      (E i character → EdgeSpec E op b b) ∧ (¬ E i character → EdgeSpec E op b zero)) :
    ∃ selected projection projected chosen point generating pivot vector graph support,
      (∀ b, E b selected ↔ ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block) ∧
      LinearMapSpec E scalars vectors add action projection ∧
      (∃ coefficientMap, Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
        (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
          VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
        Realize E ![basis, scalarZero, selected, vectors, coefficientMap, projection] coordinateProjection) ∧
      Realize E ![projected, theta, vectors] (mapsTo 0 1 2) ∧
      (∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
        EdgeSpec E original i u ∧ EdgeSpec E projection u v) ∧
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] finiteSets) priority) fallback) chosen)
        (firstOrDefault indexedDependent) ∧
      (∀ other, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] finiteSets) priority) fallback) other)
        (firstOrDefault indexedDependent) → other = chosen) ∧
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
    selectedSpec, linear, coordinateWitness, kernelAvoids, projectedMap, projectedSpec, chosenFormula, chosenUnique, chosenSub, chosenFinite,
    chosenDependent, pointFirst, reducedSpec, history, imageSpec, restrictedInj, imageIndependent⟩ :=
    exists_fixedOrder_minimalPastDependence E model omegaSpec field space setup basisSpec blocksOn blockFinite blockSub
      disjoint originalMap ordinalTheta obstruction finiteSpec sortedSpec sizesMap sizeSpec order sizeFirst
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
    linear, coordinateWitness, projectedMap, projectedSpec, chosenFormula, chosenUnique, chosenSub, chosenFinite, chosenDependent, pointFirst, generatingSpec, pivotEdge,
    normalized, unique, nonzero, basisGraphSpec, supportSpec, supportFinite, supportNonempty, avoids, eigen⟩

theorem exists_fixedOrder_normalized_freshEligibleBlock (model : Models E ZF)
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
    (characterIn : E character characters) :
    ∃ selected projection projected chosen point generating pivot vector graph support edges block,
      (∀ b, E b selected ↔ ∃ j old, E j previous ∧ EdgeSpec E blocks j old ∧ E b old) ∧
      LinearMapSpec E scalars vectors add action projection ∧
      Realize E ![basis, scalarZero, selected, vectors, coefficientMap, projection] coordinateProjection ∧
      Realize E ![previous, blocks, selected] pastBlockUnion ∧
      Realize E ![original, projection, theta, vectors, projected] projectedFamily ∧
      (∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
        EdgeSpec E original i u ∧ EdgeSpec E projection u v) ∧
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] finiteSets) priority) fallback) chosen)
        (firstOrDefault indexedDependent) ∧
      (∀ other, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] finiteSets) priority) fallback) other)
        (firstOrDefault indexedDependent) → other = chosen) ∧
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
    linear, coordinateWitness, projectedMap, projectedSpec, chosenFormula, chosenUnique, chosenSub, chosenFinite, chosenDependent, pointFirst, generatingSpec, pivotEdge,
    normalized, unique, nonzero, graphSpec, supportSpec, supportFinite, supportNonempty, avoids, eigen⟩ :=
    exists_fixedOrder_normalized_freshEigenvector E model omegaSpec field space setup basisSpec blocksOn blockFinite blockSub
      disjoint originalInj fullSpec fullIndependent ordinalTheta obstruction finiteIndexSpec sortedSpec sizesMap sizeSpec order sizeFirst
      familyLinear eigenGenerators
  have vectorIn : E vector vectors := by
    have normalizedMeaning := (realize_normalizedKernel E w scalars vectors generating scalarZero zero one alphabet eval
      projection pivot vector).mp normalized
    obtain ⟨code, coefficients, combination, fold⟩ := normalizedMeaning.1
    exact wordFold_result_mem E fold
  obtain ⟨constructedCoeff, constructedOn, constructedSpec, coordinateFormula⟩ := coordinateWitness
  have coeffOn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap).1
  have sameCoeff : constructedCoeff = coefficientMap := functionGraph_ext E model constructedOn coeffOn fun v g =>
    (constructedSpec v g).trans (coeffSpec v g).symm
  subst constructedCoeff
  have graphEdge := (coeffSpec vector graph).mpr ⟨vectorIn, graphSpec⟩
  obtain ⟨edges, block, edgeSpec, finite, nonempty, blockSpec, blockSupport, eligible⟩ :=
    exists_eligible_sourceCharacterBlock E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
      familyLinear vectorIn graphEdge supportSpec nonzero eigen supportsOn supportsSpec pairCart transitionSpec system
      subsetsSpec characterOn characterSpec powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec characterIn
  refine ⟨selected, projection, projected, chosen, point, generating, pivot, vector, graph, support, edges, block,
    selectedSpec, linear, coordinateFormula, (realize_pastBlockUnion E previous blocks selected).mpr selectedSpec,
    (realize_projectedFamily E original projection theta vectors projected).mpr ⟨projectedMap, projectedSpec⟩,
    projectedSpec, chosenFormula, chosenUnique, chosenSub, chosenFinite, pointFirst, generatingSpec, pivotEdge, normalized, unique, nonzero, graphSpec, supportSpec,
    edgeSpec, finite, nonempty, blockSpec, blockSupport, ?_, eligible⟩
  intro j old b hj oldEdge bOld bBlock
  exact avoids j old b hj oldEdge bOld (blockSupport b bBlock)

/-- The history union, its coordinate projection, its projected family, and
the fixed-order dependent-set selection are jointly unique. -/
theorem pastProjection_and_choice_unique (model : Models E ZF)
    {w scalars vectors basis scalarZero zero alphabet eval finiteSpace coefficientMap
      previous blocks original theta finiteSets priority fallback
      selected projection projected chosen otherSelected otherProjection otherProjected otherChosen : M}
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (finiteMaps : ∀ g, E g finiteSpace → Realize E ![g, basis, scalars] (mapsTo 0 1 2))
    (order : WellOrderCode E finiteSets priority)
    (firstUnion : Realize E ![previous, blocks, selected] pastBlockUnion)
    (firstProjection : Realize E ![basis, scalarZero, selected, vectors, coefficientMap, projection] coordinateProjection)
    (firstFamily : Realize E ![original, projection, theta, vectors, projected] projectedFamily)
    (firstChosen : Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] finiteSets) priority) fallback) chosen)
      (firstOrDefault indexedDependent))
    (otherUnion : Realize E ![previous, blocks, otherSelected] pastBlockUnion)
    (otherProjectionFormula : Realize E ![basis, scalarZero, otherSelected, vectors, coefficientMap, otherProjection] coordinateProjection)
    (otherFamily : Realize E ![original, otherProjection, theta, vectors, otherProjected] projectedFamily)
    (otherChosenFormula : Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, scalarZero, zero, alphabet, eval, otherProjected] finiteSets) priority) fallback) otherChosen)
      (firstOrDefault indexedDependent)) :
    otherSelected = selected ∧ otherProjection = projection ∧ otherProjected = projected ∧ otherChosen = chosen := by
  have selectedEq : otherSelected = selected := model_extensionality E model fun b =>
    ((realize_pastBlockUnion E previous blocks otherSelected).mp otherUnion b).trans
      (((realize_pastBlockUnion E previous blocks selected).mp firstUnion b).symm)
  subst otherSelected
  have projectionEq : otherProjection = projection := coordinateProjection_unique E model coeffInj finiteMaps
    ((realize_coordinateProjection E _ _ _ _ _ _).mp otherProjectionFormula)
    ((realize_coordinateProjection E _ _ _ _ _ _).mp firstProjection)
  subst otherProjection
  obtain ⟨firstMap, firstEdges⟩ := (realize_projectedFamily E original projection theta vectors projected).mp firstFamily
  obtain ⟨otherMap, otherEdges⟩ := (realize_projectedFamily E original projection theta vectors otherProjected).mp otherFamily
  have firstOn := ((realize_mapsTo E ![projected, theta, vectors] 0 1 2).mp firstMap).1
  have otherOn := ((realize_mapsTo E ![otherProjected, theta, vectors] 0 1 2).mp otherMap).1
  have projectedEq : otherProjected = projected := functionGraph_ext E model otherOn firstOn fun i v =>
    (otherEdges i v).trans (firstEdges i v).symm
  subst otherProjected
  obtain ⟨_, _, unique⟩ := existsUnique_firstOrDefault E model indexedDependent
    ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] (fallback := fallback) order
  have chosenEq := (unique otherChosen otherChosenFormula).trans (unique chosen firstChosen).symm
  exact ⟨rfl, rfl, rfl, chosenEq⟩









end OAI.PartitionConsistency.InternalFixedOrderMinimal

end

/- InternalProposalTailUnique · Frederico Cançado, CC BY 4.0. -/
section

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






end OAI.PartitionConsistency.InternalProposalTailUnique

end

/- InternalProposalFormula · Frederico Cançado, CC BY 4.0. -/
section

/-! First-order encoding of the canonical proposal relation. -/

namespace OAI.PartitionConsistency.InternalProposalFormula

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalPowerSets InternalMinimalDependentDeletion
open InternalIndependentImageKernel InternalUniformSourceBlocks InternalCanonicalBasisProjection
open InternalFirstDependentFormula InternalLeastDependentSubset
open InternalProposalTailUnique InternalZeroWordFold InternalSetOperations
open InternalWellOrderCodes

variable {M : Type*} (E : M → M → Prop)

/-- First-order proposal relation. Parameters are the ambient structures,
history, fixed order and support transitions, followed by the output block. -/
def proposalBody : Formula 30 :=
    ((rename ![12,13,20] pastBlockUnion).conj
    ((rename ![3,4,20,2,11,21] coordinateProjection).conj
    ((rename ![10,21,9,2,22] projectedFamily).conj
    ((rename ![0,1,2,4,5,7,8,22,14,15,16,23] (firstOrDefault indexedDependent)).conj
    ((Formula.all ((Formula.mem 30 23).imp (Formula.mem 30 9))).conj
    ((rename ![23,24] firstIndex).conj
    ((subsetImage 10 23 25).conj ((edge 10 24 26).conj
    ((rename ![0,1,2,25,4,5,6,7,8,21,26,27] normalizedKernel).conj
    ((Formula.all ((rename ![0,1,2,25,4,5,6,7,8,21,26,30] normalizedKernel).imp (Formula.equal 30 27))).conj
    ((edge 11 27 28).conj ((supportSpec 3 4 28 29).conj
      (rename ![17,18,29,19] sourceBlockValue)))))))))))))

def proposalFormula : Formula 20 :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex proposalBody)))))))))

/-- Semantic reading of the first-order proposal relation. -/
def ProposalMeaning (w scalars vectors basis scalarZero zero one alphabet eval theta original
    coefficientMap previous blocks finiteSets priority fallback indices transitions block : M) : Prop :=
  ∃ selected projection projected chosen point generating pivot vector graph support,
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
    EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph support ∧
    Realize E ![indices, transitions, support, block] sourceBlockValue

def ProposalBodyMeaning (v : Fin 30 → M) : Prop :=
     Realize E ![v 12, v 13, v 20] pastBlockUnion ∧
      Realize E ![v 3, v 4, v 20, v 2, v 11, v 21] coordinateProjection ∧
      Realize E ![v 10, v 21, v 9, v 2, v 22] projectedFamily ∧
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![v 0, v 1, v 2, v 4, v 5, v 7, v 8, v 22] (v 14)) (v 15)) (v 16)) (v 23))
        (firstOrDefault indexedDependent) ∧
      (∀ i, E i (v 23) → E i (v 9)) ∧ Realize E (Fin.snoc ![v 23] (v 24)) firstIndex ∧
      (∀ x, E x (v 25) ↔ ∃ i, E i (v 23) ∧ EdgeSpec E (v 10) i x) ∧ EdgeSpec E (v 10) (v 24) (v 26) ∧
      Realize E (Fin.snoc ![v 0, v 1, v 2, v 25, v 4, v 5, v 6, v 7, v 8, v 21, v 26] (v 27)) normalizedKernel ∧
      (∀ other, Realize E (Fin.snoc ![v 0, v 1, v 2, v 25, v 4, v 5, v 6, v 7, v 8, v 21, v 26] other) normalizedKernel → other = v 27) ∧
      EdgeSpec E (v 11) (v 27) (v 28) ∧ SupportSpec E (v 3) (v 4) (v 28) (v 29) ∧
      Realize E ![v 17, v 18, v 29, v 19] sourceBlockValue

theorem realize_proposalBody (v : Fin 30 → M) :
    Realize E v proposalBody ↔ ProposalBodyMeaning E v := by
  have env0 : v ∘ ![12, 13, 20] = ![v 12, v 13, v 20] := by
    funext i; fin_cases i <;> rfl
  have env1 : v ∘ ![3, 4, 20, 2, 11, 21] = ![v 3, v 4, v 20, v 2, v 11, v 21] := by
    funext i; fin_cases i <;> rfl
  have env2 : v ∘ ![10, 21, 9, 2, 22] = ![v 10, v 21, v 9, v 2, v 22] := by
    funext i; fin_cases i <;> rfl
  have env3 : v ∘ ![0, 1, 2, 4, 5, 7, 8, 22, 14, 15, 16, 23] = ![v 0, v 1, v 2, v 4, v 5, v 7, v 8, v 22, v 14, v 15, v 16, v 23] := by
    funext i; fin_cases i <;> rfl
  have env4 : v ∘ ![23, 24] = ![v 23, v 24] := by
    funext i; fin_cases i <;> rfl
  have env5 : v ∘ ![0, 1, 2, 25, 4, 5, 6, 7, 8, 21, 26, 27] = ![v 0, v 1, v 2, v 25, v 4, v 5, v 6, v 7, v 8, v 21, v 26, v 27] := by
    funext i; fin_cases i <;> rfl
  have env6 : v ∘ ![17, 18, 29, 19] = ![v 17, v 18, v 29, v 19] := by
    funext i; fin_cases i <;> rfl
  have envOther (x : M) : Fin.snoc v x ∘ ![0, 1, 2, 25, 4, 5, 6, 7, 8, 21, 26, 30] = ![v 0, v 1, v 2, v 25, v 4, v 5, v 6, v 7, v 8, v 21, v 26, x] := by
    funext i; fin_cases i <;> rfl
  have snoc9 (x : M) : (Fin.snoc v x : Fin 31 → M) 9 = v 9 := by rfl
  have snoc23 (x : M) : (Fin.snoc v x : Fin 31 → M) 23 = v 23 := by rfl
  have snoc27 (x : M) : (Fin.snoc v x : Fin 31 → M) 27 = v 27 := by rfl
  have snoc30 (x : M) : (Fin.snoc v x : Fin 31 → M) 30 = x := by rfl
  have eqChoice : ![v 0, v 1, v 2, v 4, v 5, v 7, v 8, v 22, v 14, v 15, v 16, v 23] =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![v 0, v 1, v 2, v 4, v 5, v 7, v 8, v 22] (v 14)) (v 15)) (v 16)) (v 23) := by
    funext i; fin_cases i <;> rfl
  have eqPoint : ![v 23, v 24] = Fin.snoc ![v 23] (v 24) := by
    funext i; fin_cases i <;> rfl
  have eqVector (x : M) : ![v 0, v 1, v 2, v 25, v 4, v 5, v 6, v 7, v 8, v 21, v 26, x] =
      Fin.snoc ![v 0, v 1, v 2, v 25, v 4, v 5, v 6, v 7, v 8, v 21, v 26] x := by
    funext i; fin_cases i <;> rfl
  simp only [proposalBody, ProposalBodyMeaning, Realize, realize_rename, realize_edge, realize_subsetImage, realize_supportSpec,
    env0, env1, env2, env3, env4, env5, env6, envOther, snoc9, snoc23, snoc27, snoc30, eqChoice, eqPoint, eqVector]

/-- Semantic reading before naming the ten existential witnesses. -/
def ProposalFormulaMeaning (params : Fin 20 → M) : Prop :=
  ∃ selected projection projected chosen point generating pivot vector graph support,
    ProposalBodyMeaning E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params selected) projection) projected)
        chosen) point) generating) pivot) vector) graph) support)

theorem realize_proposalFormula (params : Fin 20 → M) :
    Realize E params proposalFormula ↔ ProposalFormulaMeaning E params := by
  simp only [proposalFormula, ProposalFormulaMeaning, Realize, realize_proposalBody]

theorem proposalFormulaMeaning_named (w scalars vectors basis scalarZero zero one alphabet eval theta original
    coefficientMap previous blocks finiteSets priority fallback indices transitions block : M) :
    ProposalFormulaMeaning E ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap, previous, blocks, finiteSets, priority, fallback, indices, transitions, block] ↔
    ProposalMeaning E w scalars vectors basis scalarZero zero one alphabet eval theta original
      coefficientMap previous blocks finiteSets priority fallback indices transitions block := by
  simp only [ProposalFormulaMeaning, ProposalMeaning]
  apply exists_congr; intro selected
  apply exists_congr; intro projection
  apply exists_congr; intro projected
  apply exists_congr; intro chosen
  apply exists_congr; intro point
  apply exists_congr; intro generating
  apply exists_congr; intro pivot
  apply exists_congr; intro vector
  apply exists_congr; intro graph
  apply exists_congr; intro support
  let env : Fin 30 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap, previous, blocks, finiteSets, priority, fallback, indices, transitions, block]) selected) projection) projected) chosen) point) generating) pivot) vector) graph) support
  change ProposalBodyMeaning E env ↔ _
  have e0 : env 0 = w := by rfl
  have e1 : env 1 = scalars := by rfl
  have e2 : env 2 = vectors := by rfl
  have e3 : env 3 = basis := by rfl
  have e4 : env 4 = scalarZero := by rfl
  have e5 : env 5 = zero := by rfl
  have e6 : env 6 = one := by rfl
  have e7 : env 7 = alphabet := by rfl
  have e8 : env 8 = eval := by rfl
  have e9 : env 9 = theta := by rfl
  have e10 : env 10 = original := by rfl
  have e11 : env 11 = coefficientMap := by rfl
  have e12 : env 12 = previous := by rfl
  have e13 : env 13 = blocks := by rfl
  have e14 : env 14 = finiteSets := by rfl
  have e15 : env 15 = priority := by rfl
  have e16 : env 16 = fallback := by rfl
  have e17 : env 17 = indices := by rfl
  have e18 : env 18 = transitions := by rfl
  have e19 : env 19 = block := by rfl
  have e20 : env 20 = selected := by rfl
  have e21 : env 21 = projection := by rfl
  have e22 : env 22 = projected := by rfl
  have e23 : env 23 = chosen := by rfl
  have e24 : env 24 = point := by rfl
  have e25 : env 25 = generating := by rfl
  have e26 : env 26 = pivot := by rfl
  have e27 : env 27 = vector := by rfl
  have e28 : env 28 = graph := by rfl
  have e29 : env 29 = support := by rfl
  simp only [ProposalBodyMeaning, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29]

theorem proposalMeaning_iff_witness (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta original coefficientMap
      previous blocks finiteSets priority fallback indices transitions block : M}
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g) :
    ProposalMeaning E w scalars vectors basis scalarZero zero one alphabet eval theta original
      coefficientMap previous blocks finiteSets priority fallback indices transitions block ↔
    ProposalWitness E w scalars vectors basis scalarZero zero one alphabet eval theta original
      coefficientMap previous blocks finiteSets priority fallback indices transitions block := by
  constructor
  · rintro ⟨selected, projection, projected, chosen, point, generating, pivot, vector, graph, support,
      unionSpec, projectionSpec, projectedSpec, chosenSpec, chosenSub, pointSpec, generatingSpec, pivotSpec,
      normalized, normalizedUnique, coeffEdge, supportSpec, blockValue⟩
    obtain ⟨square, edges, squareSpec, adj, blockSpec⟩ :=
      (realize_sourceBlockValue E indices transitions support block).mp blockValue
    exact ⟨selected, projection, projected, chosen, point, generating, pivot, vector, graph, support, edges,
      unionSpec, projectionSpec, projectedSpec, chosenSpec, chosenSub, pointSpec, generatingSpec, pivotSpec,
      normalized, normalizedUnique, ((coeffSpec vector graph).mp coeffEdge).2, supportSpec,
      adjacency_edges E model squareSpec adj, blockSpec⟩
  · rintro ⟨selected, projection, projected, chosen, point, generating, pivot, vector, graph, support, edges,
      unionSpec, projectionSpec, projectedSpec, chosenSpec, chosenSub, pointSpec, generatingSpec, pivotSpec,
      normalized, normalizedUnique, graphSpec, supportSpec, edgeSpec, blockSpec⟩
    have vectorIn : E vector vectors := by
      obtain ⟨_, _, fold⟩ := graphSpec
      exact wordFold_result_mem E fold
    obtain ⟨single, singleSpec⟩ := unorderedPair_exists E model support support
    have supportIn : E support single := (singleSpec support).mpr (.inl rfl)
    obtain ⟨blockMap, blockOn, blockMapSpec⟩ := exists_uniformSourceBlocks E model indices transitions single
    obtain ⟨canonical, canonicalEdge, _⟩ := ((realize_functionOn E ![blockMap, single] 0 1).mp blockOn).2 support supportIn
    obtain ⟨_, square, canonicalEdges, squareSpec, adj, canonicalSpec⟩ := (blockMapSpec support canonical).mp canonicalEdge
    have value := (realize_sourceBlockValue E indices transitions support canonical).mpr
      ⟨square, canonicalEdges, squareSpec, adj, canonicalSpec⟩
    have same := sourceBlock_eq_of_adjacency E model value edgeSpec blockSpec
    subst canonical
    exact ⟨selected, projection, projected, chosen, point, generating, pivot, vector, graph, support,
      unionSpec, projectionSpec, projectedSpec, chosenSpec, chosenSub, pointSpec, generatingSpec, pivotSpec,
      normalized, normalizedUnique, (coeffSpec vector graph).mpr ⟨vectorIn, graphSpec⟩, supportSpec, value⟩

theorem realize_proposalFormula_iff_witness (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta original coefficientMap
      previous blocks finiteSets priority fallback indices transitions block : M}
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g) :
    Realize E ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original,
      coefficientMap, previous, blocks, finiteSets, priority, fallback, indices, transitions, block] proposalFormula ↔
    ProposalWitness E w scalars vectors basis scalarZero zero one alphabet eval theta original
      coefficientMap previous blocks finiteSets priority fallback indices transitions block :=
  (realize_proposalFormula E _).trans ((proposalFormulaMeaning_named E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
    (proposalMeaning_iff_witness E model coeffSpec))

/-- Totalize any first-order relation with at most one value using a fallback. -/
def uniqueOrDefault {n : ℕ} (candidate : Formula (n + 1)) : Formula (n + 2) :=
  let selected : Fin (n + 2) := Fin.last (n + 1)
  let fallback : Fin (n + 2) := (Fin.last n).castSucc
  let args : Fin (n + 1) → Fin (n + 2) :=
    Fin.snoc (fun i : Fin n => i.castSucc.castSucc) selected
  let other : Fin (n + 3) := Fin.last (n + 2)
  let otherArgs : Fin (n + 1) → Fin (n + 3) :=
    Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc) other
  (rename args candidate).disj ((Formula.all (rename otherArgs candidate).neg).conj (Formula.equal selected fallback))

theorem realize_uniqueOrDefault {n : ℕ} (candidate : Formula (n + 1)) (params : Fin n → M)
    (fallback selected : M) :
    Realize E (Fin.snoc (Fin.snoc params fallback) selected) (uniqueOrDefault candidate) ↔
      Realize E (Fin.snoc params selected) candidate ∨
        ((∀ other, ¬ Realize E (Fin.snoc params other) candidate) ∧ selected = fallback) := by
  have selectedEnv : (Fin.snoc (Fin.snoc params fallback) selected) ∘
      Fin.snoc (fun i : Fin n => i.castSucc.castSucc) (Fin.last (n + 1)) = Fin.snoc params selected := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Function.comp_apply]
  have otherEnv (other : M) : (Fin.snoc (Fin.snoc (Fin.snoc params fallback) selected) other) ∘
      Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc) (Fin.last (n + 2)) = Fin.snoc params other := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Function.comp_apply]
  simp [uniqueOrDefault, Realize, realize_rename, selectedEnv, otherEnv]

theorem existsUnique_uniqueOrDefault {n : ℕ} (candidate : Formula (n + 1)) (params : Fin n → M)
    (fallback : M) (atMostOne : ∀ x y, Realize E (Fin.snoc params x) candidate →
      Realize E (Fin.snoc params y) candidate → x = y) :
    ∃! selected, Realize E (Fin.snoc (Fin.snoc params fallback) selected) (uniqueOrDefault candidate) := by
  classical
  by_cases has : ∃ x, Realize E (Fin.snoc params x) candidate
  · obtain ⟨x, hx⟩ := has
    refine ⟨x, (realize_uniqueOrDefault E candidate params fallback x).mpr (.inl hx), ?_⟩
    intro y hy
    rcases (realize_uniqueOrDefault E candidate params fallback y).mp hy with candidateY | ⟨none, _⟩
    · exact atMostOne y x candidateY hx
    · exact (none x hx).elim
  · have none : ∀ x, ¬ Realize E (Fin.snoc params x) candidate := fun x hx => has ⟨x, hx⟩
    refine ⟨fallback, (realize_uniqueOrDefault E candidate params fallback fallback).mpr (.inr ⟨none, rfl⟩), ?_⟩
    intro y hy
    rcases (realize_uniqueOrDefault E candidate params fallback y).mp hy with candidateY | ⟨_, equal⟩
    · exact (none y candidateY).elim
    · exact equal

/-- When a candidate exists, the totalized rule selects a candidate. -/
theorem uniqueOrDefault_correct_of_exists {n : ℕ} (candidate : Formula (n + 1)) (params : Fin n → M)
    (fallback selected : M) (has : ∃ x, Realize E (Fin.snoc params x) candidate)
    (result : Realize E (Fin.snoc (Fin.snoc params fallback) selected) (uniqueOrDefault candidate)) :
    Realize E (Fin.snoc params selected) candidate := by
  rcases (realize_uniqueOrDefault E candidate params fallback selected).mp result with valid | ⟨none, _⟩
  · exact valid
  · obtain ⟨x, hx⟩ := has
    exact (none x hx).elim

/-- The proposal formula has at most one value for every history; a fixed
fallback therefore gives a total first-order rule for arbitrary histories. -/
theorem existsUnique_totalProposalFormula (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta original coefficientMap
      previous blocks finiteSets priority fallback indices transitions finiteSpace : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (originalOn : Realize E ![original, theta] (functionOn 0 1))
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (finiteMaps : ∀ g, E g finiteSpace → Realize E ![g, basis, scalars] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (order : WellOrderCode E finiteSets priority) (defaultBlock : M) :
    ∃! block, Realize E (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        previous, blocks, finiteSets, priority, fallback, indices, transitions] defaultBlock) block)
      (uniqueOrDefault proposalFormula) := by
  let params : Fin 19 → M := ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta,
    original, coefficientMap, previous, blocks, finiteSets, priority, fallback, indices, transitions]
  have env (block : M) : Fin.snoc params block =
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        previous, blocks, finiteSets, priority, fallback, indices, transitions, block] := by
    funext i; fin_cases i <;> rfl
  apply existsUnique_uniqueOrDefault E proposalFormula params defaultBlock
  intro x y hx hy
  rw [env] at hx hy
  have xWitness := (realize_proposalFormula_iff_witness E model coeffSpec).mp hx
  have yWitness := (realize_proposalFormula_iff_witness E model coeffSpec).mp hy
  exact proposalWitness_block_unique E model ordinalTheta originalOn coeffInj finiteMaps coeffSpec order yWitness xWitness










end OAI.PartitionConsistency.InternalProposalFormula

end

/- InternalProposalRecursion · Frederico Cançado, CC BY 4.0. -/
section

/-! Ordinal recursion for the totalized canonical proposal rule. -/

namespace OAI.PartitionConsistency.InternalProposalRecursion

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalWellOrderCodes InternalOrdinalRecursion
open InternalProposalTailUnique InternalProposalFormula
open InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalProjectionLinearity
open InternalSortedFiniteSubsets InternalPointReachabilitySystem InternalCompressedCharacters InternalPowerSets
open InternalLexicographicOrder InternalOrdinalBounds InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

/-- Reorder the total proposal formula so the recursion index and its history
are its two variable inputs, and the result is its final argument. -/
def proposalStep : Formula 21 :=
  rename ![0,1,2,3,4,5,6,7,8,9,10,11,18,19,12,13,14,15,16,17,20]
    (uniqueOrDefault proposalFormula)

theorem realize_proposalStep (w scalars vectors basis scalarZero zero one alphabet eval theta original coefficientMap
    finiteSets priority fallback indices transitions defaultBlock index history result : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] index) history) result) proposalStep ↔
    Realize E (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        index, history, finiteSets, priority, fallback, indices, transitions] defaultBlock) result)
      (uniqueOrDefault proposalFormula) := by
  have env : (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] index) history) result) ∘
      ![0,1,2,3,4,5,6,7,8,9,10,11,18,19,12,13,14,15,16,17,20] =
      Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        index, history, finiteSets, priority, fallback, indices, transitions] defaultBlock) result := by
    funext i; fin_cases i <;> rfl
  simp only [proposalStep, realize_rename, env]

/-- Every stage is uniquely defined, including stages whose histories do not
satisfy the disjoint-block invariant. -/
theorem existsUnique_proposalStep (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta original coefficientMap
      finiteSets priority fallback indices transitions finiteSpace : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (originalOn : Realize E ![original, theta] (functionOn 0 1))
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (finiteMaps : ∀ g, E g finiteSpace → Realize E ![g, basis, scalars] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (order : WellOrderCode E finiteSets priority) (defaultBlock index history : M) :
    ∃! result, Realize E (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] index) history) result) proposalStep := by
  obtain ⟨result, resultFormula, unique⟩ := existsUnique_totalProposalFormula E model ordinalTheta originalOn
    coeffInj finiteMaps coeffSpec order (previous := index) (blocks := history) defaultBlock
  refine ⟨result, (realize_proposalStep E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr resultFormula, ?_⟩
  intro other otherFormula
  exact unique other ((realize_proposalStep E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp otherFormula)

/-- If a semantic proposal exists, the stage rule returns it rather than the
fallback. This applies to an arbitrary supplied history. -/
theorem proposalStep_selects_witness (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta original coefficientMap
      finiteSets priority fallback indices transitions finiteSpace defaultBlock index history result candidate : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (originalOn : Realize E ![original, theta] (functionOn 0 1))
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (finiteMaps : ∀ g, E g finiteSpace → Realize E ![g, basis, scalars] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (order : WellOrderCode E finiteSets priority)
    (witness : ProposalWitness E w scalars vectors basis scalarZero zero one alphabet eval theta original
      coefficientMap index history finiteSets priority fallback indices transitions candidate)
    (stage : Realize E (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] index) history) result) proposalStep) :
    result = candidate := by
  let params : Fin 19 → M := ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta,
    original, coefficientMap, index, history, finiteSets, priority, fallback, indices, transitions]
  have env (block : M) : Fin.snoc params block =
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        index, history, finiteSets, priority, fallback, indices, transitions, block] := by
    funext i; fin_cases i <;> rfl
  have candidateFormula : Realize E (Fin.snoc params candidate) proposalFormula := by
    rw [env]
    exact (realize_proposalFormula_iff_witness E model coeffSpec).mpr witness
  have resultFormula : Realize E (Fin.snoc params result) proposalFormula :=
    uniqueOrDefault_correct_of_exists E proposalFormula params defaultBlock result ⟨candidate, candidateFormula⟩
      ((realize_proposalStep E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp stage)
  rw [env] at resultFormula
  have resultWitness := (realize_proposalFormula_iff_witness E model coeffSpec).mp resultFormula
  exact proposalWitness_block_unique E model ordinalTheta originalOn coeffInj finiteMaps coeffSpec order witness resultWitness

/-- ZF constructs the ordinal-indexed run of the proposal rule. Its values
are not yet asserted to be nonempty or disjoint. -/
theorem exists_proposalRecursion (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta original coefficientMap
      finiteSets priority fallback indices transitions finiteSpace bound : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (originalOn : Realize E ![original, theta] (functionOn 0 1))
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (finiteMaps : ∀ g, E g finiteSpace → Realize E ![g, basis, scalars] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (order : WellOrderCode E finiteSets priority) (defaultBlock : M)
    (boundOrdinal : Realize E ![bound] (ordinal 0)) :
    ∃ graph, Run E proposalStep
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] graph bound := by
  exact exists_ordinalRecursion E model proposalStep _
    (fun i h => existsUnique_proposalStep E model ordinalTheta originalOn coeffInj finiteMaps coeffSpec order defaultBlock i h)
    boundOrdinal

theorem proposalStep_preserves_validity (model : Models E ZF)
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
    (characterIn : E character characters) (defaultBlock result : M)
    (stage : Realize E (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] previous) blocks) result) proposalStep) :
    Realize E ![result] finiteFormula ∧ (∃ b, E b result) ∧
      (∀ j old b, E j previous → EdgeSpec E blocks j old → E b old → ¬ E b result) ∧
      ∀ b, E b result → ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible := by
  obtain ⟨candidate, ⟨witness, finite, nonempty, avoids, eligible⟩, _⟩ :=
    existsUnique_fixedOrder_eligibleProposal E model omegaSpec field space setup basisSpec blocksOn blockFinite blockSub
      disjoint originalInj fullSpec fullIndependent ordinalTheta obstruction finiteIndexSpec sortedSpec sizesMap sizeSpec order sizeFirst
      familyLinear eigenGenerators finiteSpec coeffMap coeffSpec supportsOn supportsSpec pairCart transitionSpec system subsetsSpec
      characterOn characterSpec powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec coeffInj characterIn
  have originalOn := ((realize_mapsTo E ![original, theta, vectors] 0 1 2).mp
    ((realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj).1).1
  have equal := proposalStep_selects_witness E model ordinalTheta originalOn coeffInj
    (fun g hg => ((finiteSpec g).mp hg).1) coeffSpec order witness stage
  subst result
  exact ⟨finite, nonempty, avoids, eligible⟩

/-- A block at an index is finite, nonempty, basis-valued, eligible and
disjoint from all blocks at earlier indices. -/
def goodProposalAt : Formula 5 := .all ((edge 0 4 5).imp
  ((rename ![5] finiteFormula).conj ((Formula.ex (Formula.mem 6 5)).conj
    ((Formula.all ((Formula.mem 6 5).imp ((Formula.mem 6 1).conj
      (Formula.ex ((edge 2 6 7).conj (Formula.mem 3 7)))))).conj
    (Formula.all (Formula.all (Formula.all
      (((Formula.mem 6 4).conj ((edge 0 6 7).conj (Formula.mem 8 7))).imp (Formula.mem 8 5).neg))))))))

theorem realize_goodProposalAt (graph basis eligibles character index : M) :
    Realize E (Fin.snoc ![graph, basis, eligibles, character] index) goodProposalAt ↔
    ∀ block, EdgeSpec E graph index block → Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
      (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
      ∀ j old b, E j index → EdgeSpec E graph j old → E b old → ¬ E b block := by
  have env (block : M) : ![graph, basis, eligibles, character, index, block] ∘ ![5] = ![block] := by
    funext i; fin_cases i; rfl
  simp [goodProposalAt, Realize, realize_edge, realize_rename, env, and_imp]

/-- Internal ordinal induction propagates any verified local instance of the
proposal invariant throughout a run. -/
theorem goodProposalAt_induction (model : Models E ZF) {bound graph basis eligibles character : M}
    (ordinalBound : Realize E ![bound] (ordinal 0))
    (localStep : ∀ i, E i bound →
      (∀ j, E j bound → E j i → Realize E (Fin.snoc ![graph, basis, eligibles, character] j) goodProposalAt) →
      Realize E (Fin.snoc ![graph, basis, eligibles, character] i) goodProposalAt) :
    ∀ i, E i bound → Realize E (Fin.snoc ![graph, basis, eligibles, character] i) goodProposalAt :=
  internal_wellOrder_induction E model ((realize_membershipWellFounded E ![bound] 0).mp ordinalBound.2.2)
    goodProposalAt ![graph, basis, eligibles, character] localStep

theorem proposalRecursion_has_goodBlocks (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta bound graph original fullGenerating indices family character
      finiteSpace coefficientMap supports pairSpace transitions characters subsets characterGraph powers stages eligibles
      carrierOrder finiteSets sorted sizes priority fallback : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (fullSpec : ∀ v, E v fullGenerating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (fullIndependent : Independent E w scalars vectors fullGenerating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (allObstruction : ∀ previous, E previous bound → (∀ finiteSets target,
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
    (characterIn : E character characters) (defaultBlock : M)
    (boundOrdinal : Realize E ![bound] (ordinal 0))
    (run : Run E proposalStep
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] graph bound) :
    ∀ i block, E i bound → EdgeSpec E graph i block →
      Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
      (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
      ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  have allGood := goodProposalAt_induction E model boundOrdinal (graph := graph) (basis := basis)
    (eligibles := eligibles) (character := character) (by
    intro i hi earlier
    apply (realize_goodProposalAt E graph basis eligibles character i).mpr
    intro current currentEdge
    obtain ⟨history, historySpec, stage⟩ := run.2 i current hi currentEdge
    have earlierGood (j block : M) (hj : E j i) (edge : EdgeSpec E history j block) := by
      have jBound := ordinal_transitive E boundOrdinal hi hj
      have graphEdge := ((historySpec.2 j block).mp edge).2
      exact (realize_goodProposalAt E graph basis eligibles character j).mp (earlier j jBound hj) block graphEdge
    have histFinite (j block : M) (hj : E j i) (edge : EdgeSpec E history j block) : Realize E ![block] finiteFormula :=
      (earlierGood j block hj edge).1
    have histSub (j block b : M) (hj : E j i) (edge : EdgeSpec E history j block) (hb : E b block) : E b basis :=
      ((earlierGood j block hj edge).2.2.1 b hb).1
    have histDisjoint (j k bj bk b : M) (hj : E j i) (hk : E k i)
        (ej : EdgeSpec E history j bj) (ek : EdgeSpec E history k bk) (hbj : E b bj) (hbk : E b bk) : j = k := by
      have iOrdinal := ordinal_of_mem E model boundOrdinal hi
      have linear := (realize_membershipLinear E ![i] 0).mp iOrdinal.2.1
      rcases linear.2.2 j k hj hk with same | before | after
      · exact same
      · have gej := ((historySpec.2 j bj).mp ej).2
        exact ((earlierGood k bk hk ek).2.2.2 j bj b before gej hbj hbk).elim
      · have gek := ((historySpec.2 k bk).mp ek).2
        exact ((earlierGood j bj hj ej).2.2.2 k bk b after gek hbk hbj).elim
    obtain ⟨finite, nonempty, avoids, eligible⟩ := proposalStep_preserves_validity E model omegaSpec field space setup basisSpec
      historySpec.1 histFinite histSub histDisjoint originalInj fullSpec fullIndependent ordinalTheta (allObstruction i hi)
      finiteIndexSpec sortedSpec sizesMap sizeSpec order sizeFirst familyLinear eigenGenerators finiteSpec coeffMap coeffSpec
      supportsOn supportsSpec pairCart transitionSpec system subsetsSpec characterOn characterSpec powersOn powersSpec
      stagesOn stagesSpec eligibleOn eligibleSpec coeffInj characterIn defaultBlock current stage
    refine ⟨finite, nonempty, ?_, ?_⟩
    · intro b hb
      obtain ⟨e, eEdge, charIn⟩ := eligible b hb
      exact ⟨((eligibleSpec b e).mp eEdge).1, e, eEdge, charIn⟩
    · intro j old b hj graphEdge bOld
      exact avoids j old b hj ((historySpec.2 j old).mpr ⟨hj, graphEdge⟩) bOld)
  intro i block hi edge
  exact (realize_goodProposalAt E graph basis eligibles character i).mp (allGood i hi) block edge

theorem exists_goodProposalRecursion (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta bound original fullGenerating indices family character
      finiteSpace coefficientMap supports pairSpace transitions characters subsets characterGraph powers stages eligibles
      carrierOrder finiteSets sorted sizes priority fallback : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (fullSpec : ∀ v, E v fullGenerating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (fullIndependent : Independent E w scalars vectors fullGenerating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (allObstruction : ∀ previous, E previous bound → (∀ finiteSets target,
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
    (characterIn : E character characters) (defaultBlock : M)
    (boundOrdinal : Realize E ![bound] (ordinal 0))
    : ∃ graph, Run E proposalStep
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] graph bound ∧
      ∀ i block, E i bound → EdgeSpec E graph i block →
        Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
        (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
        ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  have originalOn := ((realize_mapsTo E ![original, theta, vectors] 0 1 2).mp
    ((realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj).1).1
  obtain ⟨graph, run⟩ := exists_proposalRecursion E model ordinalTheta originalOn coeffInj
    (fun g hg => ((finiteSpec g).mp hg).1) coeffSpec order defaultBlock boundOrdinal
  refine ⟨graph, run, ?_⟩
  exact proposalRecursion_has_goodBlocks E model omegaSpec field space setup basisSpec originalInj fullSpec fullIndependent
    ordinalTheta allObstruction finiteIndexSpec sortedSpec sizesMap sizeSpec order sizeFirst familyLinear eigenGenerators
    finiteSpec coeffMap coeffSpec supportsOn supportsSpec pairCart transitionSpec system subsetsSpec characterOn characterSpec
    powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec coeffInj characterIn defaultBlock boundOrdinal run












end OAI.PartitionConsistency.InternalProposalRecursion

end

/- InternalOmegaProposalRecursion · Frederico Cançado, CC BY 4.0. -/
section

/-! A verified omega-length proposal run without the nonembedding hypothesis. -/

namespace OAI.PartitionConsistency.InternalOmegaProposalRecursion

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalWellOrderCodes InternalOrdinalRecursion
open InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalProjectionLinearity
open InternalSortedFiniteSubsets InternalPointReachabilitySystem InternalCompressedCharacters InternalPowerSets
open InternalHartogs InternalHartogsInitial InternalOmegaBounds InternalFinitePastDependence InternalProposalRecursion

variable {M : Type*} (E : M → M → Prop)

theorem exists_omega_goodProposalRecursion (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta original fullGenerating indices family character
      finiteSpace coefficientMap supports pairSpace transitions characters subsets characterGraph powers stages eligibles
      carrierOrder finiteSets sorted sizes priority fallback characterFinite hartogsTarget : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (fullSpec : ∀ v, E v fullGenerating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (fullIndependent : Independent E w scalars vectors fullGenerating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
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
    (characterIn : E character characters) (defaultBlock : M)
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hartogsProduct : Realize E ![hartogsTarget, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![hartogsTarget, theta] (hartogsFor 0 1)) :
    ∃ graph, Run E proposalStep
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] graph w ∧
      ∀ i block, E i w → EdgeSpec E graph i block →
        Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
        (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
        ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  have thetaInfinite := (finite_ordinals_below_finiteSubsetHartogs E model characterFiniteSpec omegaSpec hartogsProduct hartogs).1
  have allObstruction (previous : M) (hi : E previous w) :
      (∀ finiteSets target,
        (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
        Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
        ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) ∨
        (Realize E ![previous] finiteFormula ∧ ¬ Realize E ![theta] finiteFormula) :=
    .inr ⟨omega_member_is_finite E model omegaSpec hi, thetaInfinite⟩
  exact exists_goodProposalRecursion E model omegaSpec field space setup basisSpec originalInj fullSpec fullIndependent
    ordinalTheta allObstruction finiteIndexSpec sortedSpec sizesMap sizeSpec order sizeFirst familyLinear eigenGenerators
    finiteSpec coeffMap coeffSpec supportsOn supportsSpec pairCart transitionSpec system subsetsSpec characterOn characterSpec
    powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec coeffInj characterIn defaultBlock
    (omega_is_ordinal E model omegaSpec)



end OAI.PartitionConsistency.InternalOmegaProposalRecursion

end

/- InternalUniformProposalRuns · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniformly indexed runs of the canonical proposal recursion. -/

namespace OAI.PartitionConsistency.InternalUniformProposalRuns

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalWellOrderCodes InternalOrdinalRecursion
open InternalProposalRecursion InternalUniformOrdinalRecursion InternalUniformCharacterSlices
open InternalOmegaProposalRecursion InternalOmegaBounds InternalHartogs
open InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalProjectionLinearity
open InternalSortedFiniteSubsets InternalPointReachabilitySystem InternalCompressedCharacters InternalPowerSets

variable {M : Type*} (E : M → M → Prop)

/-- Move the varying original eigenfamily to the final parameter position. -/
def varyingProposalStep : Formula 21 :=
  rename ![0,1,2,3,4,5,6,7,8,9,17,10,11,12,13,14,15,16,18,19,20] proposalStep

theorem realize_varyingProposalStep (w scalars vectors basis scalarZero zero one alphabet eval theta
    coefficientMap finiteSets priority fallback indices transitions defaultBlock original index history result : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] original) index) history) result) varyingProposalStep ↔
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] index) history) result) proposalStep := by
  have env : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] original) index) history) result) ∘
      ![0,1,2,3,4,5,6,7,8,9,17,10,11,12,13,14,15,16,18,19,20] =
      Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] index) history) result := by
    funext i; fin_cases i <;> rfl
  simp only [varyingProposalStep, realize_rename, env]

theorem varyingRun_iff (w scalars vectors basis scalarZero zero one alphabet eval theta coefficientMap
    finiteSets priority fallback indices transitions defaultBlock original graph bound : M) :
    Run E varyingProposalStep (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] original) graph bound ↔
    Run E proposalStep
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] graph bound := by
  unfold Run
  refine and_congr Iff.rfl ?_
  apply forall_congr' fun i => forall_congr' fun value => ?_
  apply imp_congr_right fun _ => imp_congr_right fun _ => ?_
  apply exists_congr fun history => and_congr_right fun _ => ?_
  exact realize_varyingProposalStep E w scalars vectors basis scalarZero zero one alphabet eval theta coefficientMap
    finiteSets priority fallback indices transitions defaultBlock original i history value

/-- Assemble the proposal run for each character from an internal map of
character-indexed eigenfamily graphs. Block validity is a separate theorem. -/
theorem exists_uniformProposalRuns (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta coefficientMap
      finiteSets priority fallback indices transitions finiteSpace characters slices bound : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (slicesOn : Realize E ![slices, characters] (functionOn 0 1))
    (sliceOn : ∀ character slice, E character characters → EdgeSpec E slices character slice →
      Realize E ![slice, theta] (functionOn 0 1))
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (finiteMaps : ∀ g, E g finiteSpace → Realize E ![g, basis, scalars] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (order : WellOrderCode E finiteSets priority) (defaultBlock : M)
    (ordinalBound : Realize E ![bound] (ordinal 0)) :
    ∃ family, Realize E ![family, characters] (functionOn 0 1) ∧
      ∀ character graph, EdgeSpec E family character graph ↔ E character characters ∧
        ∃ slice, EdgeSpec E slices character slice ∧ Run E proposalStep
          ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, slice, coefficientMap,
            finiteSets, priority, fallback, indices, transitions, defaultBlock] graph bound := by
  let params : Fin 17 → M := ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta,
    coefficientMap, finiteSets, priority, fallback, indices, transitions, defaultBlock]
  have total (character slice : M) (hc : E character characters) (edge : EdgeSpec E slices character slice)
      (i h : M) : ∃! value, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params slice) i) h) value) varyingProposalStep := by
    obtain ⟨value, valueSpec, unique⟩ := existsUnique_proposalStep E model ordinalTheta (sliceOn character slice hc edge)
      coeffInj finiteMaps coeffSpec order defaultBlock i h
    refine ⟨value, (realize_varyingProposalStep E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr valueSpec, ?_⟩
    intro other otherSpec
    exact unique other ((realize_varyingProposalStep E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp otherSpec)
  obtain ⟨family, on, familySpec⟩ := exists_uniformOrdinalRecursions E model varyingProposalStep params slicesOn ordinalBound total
  refine ⟨family, on, fun character graph => ?_⟩
  rw [familySpec character graph]
  refine and_congr_right fun _ => exists_congr fun slice => and_congr_right fun _ => ?_
  exact varyingRun_iff E w scalars vectors basis scalarZero zero one alphabet eval theta coefficientMap
    finiteSets priority fallback indices transitions defaultBlock slice graph bound

/-- Coordinate-unit slices and their proposal runs are simultaneously
assembled in internal graphs. -/
theorem exists_uniformCharacterProposalRuns (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta coefficientMap
      finiteSets priority fallback indices transitions finiteSpace characters domain units bound : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (product : Realize E ![domain, characters, theta] (cartesian 0 1 2))
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (finiteMaps : ∀ g, E g finiteSpace → Realize E ![g, basis, scalars] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (order : WellOrderCode E finiteSets priority) (defaultBlock : M)
    (ordinalBound : Realize E ![bound] (ordinal 0)) :
    ∃ slices family, Realize E ![slices, characters] (functionOn 0 1) ∧
      Realize E ![family, characters] (functionOn 0 1) ∧
      (∀ character slice, EdgeSpec E slices character slice ↔ E character characters ∧
        Realize E ![units, theta, character, slice] characterSliceValue) ∧
      ∀ character graph, EdgeSpec E family character graph ↔ E character characters ∧
        ∃ slice, EdgeSpec E slices character slice ∧ Run E proposalStep
          ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, slice, coefficientMap,
            finiteSets, priority, fallback, indices, transitions, defaultBlock] graph bound := by
  obtain ⟨slices, slicesOn, sliceSpec⟩ := exists_uniformCharacterSlices E model product unitInj
  have sliceOn (character slice : M) (_ : E character characters) (edge : EdgeSpec E slices character slice) :
      Realize E ![slice, theta] (functionOn 0 1) :=
    ((realize_characterSliceValue E units theta character slice).mp ((sliceSpec character slice).mp edge).2).1
  obtain ⟨family, familyOn, familySpec⟩ := exists_uniformProposalRuns E model ordinalTheta slicesOn sliceOn
    coeffInj finiteMaps coeffSpec order defaultBlock ordinalBound
  exact ⟨slices, family, slicesOn, familyOn, sliceSpec, familySpec⟩

theorem exists_uniformOmegaGoodProposalRuns (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta slices indices family
      finiteSpace coefficientMap supports pairSpace transitions characters subsets characterGraph powers stages eligibles
      carrierOrder finiteSets sorted sizes priority fallback characterFinite hartogsTarget : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (finiteIndexSpec : ∀ s, E s finiteSets ↔ (∀ i, E i s → E i theta) ∧ Realize E ![s] finiteFormula)
    (sortedSpec : ∀ s code, EdgeSpec E sorted s code ↔ E s finiteSets ∧ SortedCode E w carrierOrder s code)
    (sizesMap : Realize E ![sizes, finiteSets, w] (mapsTo 0 1 2))
    (sizeSpec : ∀ s n, EdgeSpec E sizes s n ↔ E s finiteSets ∧ ∃ code graph,
      EdgeSpec E sorted s code ∧ OrderedPairSpec E code n graph)
    (order : WellOrderCode E finiteSets priority)
    (sizeFirst : ∀ s t m n, E s finiteSets → E t finiteSets → EdgeSpec E sizes s m →
      EdgeSpec E sizes t n → E m n → EdgeSpec E priority s t)
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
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
    (defaultBlock : M)
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hartogsProduct : Realize E ![hartogsTarget, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![hartogsTarget, theta] (hartogsFor 0 1))
    (slicesOn : Realize E ![slices, characters] (functionOn 0 1))
    (sliceData : ∀ character slice, E character characters → EdgeSpec E slices character slice →
      ∃ fullGenerating, Realize E ![slice, theta, vectors] (injection 0 1 2) ∧
        (∀ v, E v fullGenerating ↔ ∃ i, E i theta ∧ EdgeSpec E slice i v) ∧
        Independent E w scalars vectors fullGenerating scalarZero zero alphabet eval ∧
        ∀ i op b, E i indices → EdgeSpec E family i op → E b fullGenerating →
          (E i character → EdgeSpec E op b b) ∧ (¬ E i character → EdgeSpec E op b zero)) :
    ∃ runs, Realize E ![runs, characters] (functionOn 0 1) ∧
      (∀ character graph, EdgeSpec E runs character graph ↔ E character characters ∧
        ∃ slice, EdgeSpec E slices character slice ∧ Run E proposalStep
          ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, slice, coefficientMap,
            finiteSets, priority, fallback, indices, transitions, defaultBlock] graph w) ∧
      ∀ character graph i block, E character characters → EdgeSpec E runs character graph → E i w → EdgeSpec E graph i block →
        Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
        (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
        ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  have sliceOn (character slice : M) (hc : E character characters) (edge : EdgeSpec E slices character slice) :
      Realize E ![slice, theta] (functionOn 0 1) := by
    obtain ⟨_, inj, _⟩ := sliceData character slice hc edge
    exact ((realize_mapsTo E ![slice, theta, vectors] 0 1 2).mp
      ((realize_injection E ![slice, theta, vectors] 0 1 2).mp inj).1).1
  have finiteMaps (g : M) (hg : E g finiteSpace) : Realize E ![g, basis, scalars] (mapsTo 0 1 2) :=
    ((finiteSpec g).mp hg).1
  have omegaOrdinal := omega_is_ordinal E model omegaSpec
  obtain ⟨runs, runsOn, runsSpec⟩ := exists_uniformProposalRuns E model ordinalTheta slicesOn sliceOn
    coeffInj finiteMaps coeffSpec order defaultBlock omegaOrdinal
  refine ⟨runs, runsOn, runsSpec, ?_⟩
  intro character graph i block hc graphEdge hi blockEdge
  obtain ⟨_, slice, sliceEdge, graphRun⟩ := (runsSpec character graph).mp graphEdge
  obtain ⟨fullGenerating, originalInj, fullSpec, fullIndependent, eigenGenerators⟩ := sliceData character slice hc sliceEdge
  obtain ⟨canonical, canonicalRun, good⟩ := exists_omega_goodProposalRecursion E model omegaSpec field space setup basisSpec
    originalInj fullSpec fullIndependent ordinalTheta finiteIndexSpec sortedSpec sizesMap sizeSpec order sizeFirst familyLinear
    eigenGenerators finiteSpec coeffMap coeffSpec supportsOn supportsSpec pairCart transitionSpec system subsetsSpec characterOn
    characterSpec powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec coeffInj hc defaultBlock characterFiniteSpec
    hartogsProduct hartogs
  have same : graph = canonical := run_unique E model proposalStep
    ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, slice, coefficientMap,
      finiteSets, priority, fallback, indices, transitions, defaultBlock]
    (fun k h => existsUnique_proposalStep E model ordinalTheta (sliceOn character slice hc sliceEdge)
      coeffInj finiteMaps coeffSpec order defaultBlock k h) omegaOrdinal graphRun canonicalRun
  subst graph
  exact good i block hi blockEdge






end OAI.PartitionConsistency.InternalUniformProposalRuns

end

/- InternalFiniteProducts · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite products and finite-subset families inside arbitrary models of ZF. -/

namespace OAI.PartitionConsistency.InternalFiniteProducts

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalFiniteRanges InternalFiniteUnions InternalFinitePowerSet
open InternalFinitePastDependence

variable {M : Type*} (E : M → M → Prop)

/-- A family of finite subsets of an internally finite set is itself finite. -/
theorem finite_subsets_of_finite (model : Models E ZF) {a family : M}
    (finite : Realize E ![a] finiteFormula)
    (subsets : ∀ s, E s family → ∀ x, E x s → E x a) :
    Realize E ![family] finiteFormula := by
  obtain ⟨p, hp⟩ := exists_powerSet E model a
  exact finite_of_subset E model (finite_powerSet E model finite hp)
    (fun s hs => (hp s).mpr (subsets s hs))

/-- The Cartesian product of two internally finite sets is internally finite. -/
theorem finite_cartesian (model : Models E ZF) {a b product : M}
    (finiteA : Realize E ![a] finiteFormula) (finiteB : Realize E ![b] finiteFormula)
    (cart : Realize E ![product, a, b] (cartesian 0 1 2)) :
    Realize E ![product] finiteFormula := by
  obtain ⟨u, hu⟩ := exists_binaryUnion E model a b
  obtain ⟨p, hp⟩ := exists_powerSet E model u
  obtain ⟨q, hq⟩ := exists_powerSet E model p
  have finiteU := finite_union E model finiteA finiteB hu
  have finiteP := finite_powerSet E model finiteU hp
  have finiteQ := finite_powerSet E model finiteP hq
  apply finite_of_subset E model finiteQ
  intro z hz
  obtain ⟨x, y, hx, hy, s, d, hs, hd, pair⟩ :=
    ((realize_cartesian E ![product, a, b] 0 1 2).mp cart z).mp hz
  have xs := (hu x).mpr (.inl hx)
  have ys := (hu y).mpr (.inr hy)
  have sing : E s p := (hp s).mpr fun t ht => ((hs t).mp ht).elim (· ▸ xs) (· ▸ xs)
  have doub : E d p := (hp d).mpr fun t ht => ((hd t).mp ht).elim (· ▸ xs) (· ▸ ys)
  exact (hq z).mpr fun t ht => ((pair t).mp ht).elim (· ▸ sing) (· ▸ doub)

/-- A bounded rectangle of the model's omega is internally finite. -/
theorem omega_rectangle_finite (model : Models E ZF) {w m n rectangle : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hm : E m w) (hn : E n w)
    (cart : Realize E ![rectangle, m, n] (cartesian 0 1 2)) :
    Realize E ![rectangle] finiteFormula :=
  finite_cartesian E model (omega_member_is_finite E model omegaSpec hm)
    (omega_member_is_finite E model omegaSpec hn) cart

/-- At a finite history, finite subsets paired with a bounded natural-number
coordinate form an internally finite set. -/
theorem finite_history_bounded_labels (model : Models E ZF) {w history finiteSets n labels : M}
    (omegaSpec : Realize E ![w] (omega 0)) (historyFinite : Realize E ![history] finiteFormula)
    (subsets : ∀ s, E s finiteSets → ∀ x, E x s → E x history) (hn : E n w)
    (cart : Realize E ![labels, finiteSets, n] (cartesian 0 1 2)) :
    Realize E ![labels] finiteFormula :=
  finite_cartesian E model (finite_subsets_of_finite E model historyFinite subsets)
    (omega_member_is_finite E model omegaSpec hn) cart






end OAI.PartitionConsistency.InternalFiniteProducts

end
