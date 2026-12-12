import InternalSourceBlockEligibility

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

#print axioms uniformBlock_eligible

#print axioms exists_uniformSourceBlocks

end OAI.PartitionConsistency.InternalUniformSourceBlocks
