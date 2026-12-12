import InternalSetOperations

/-! Internal graph reachability as membership in every closed subset. -/

namespace OAI.PartitionConsistency.InternalFiniteGraphReachability

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- The least reachability relation, defined by closed subsets of the vertex set. -/
def Reach (vertices edges start finish : M) : Prop :=
  E start vertices ∧ E finish vertices ∧ ∀ closed,
    (∀ x, E x closed → E x vertices) → E start closed →
    (∀ x y, E x closed → E y vertices → EdgeSpec E edges x y → E y closed) → E finish closed

def graphReach {n : ℕ} (vertices edges start finish : Fin n) : Formula n :=
  let closed : Formula 5 := .all (.all ((Formula.mem 5 4).imp ((Formula.mem 6 0).imp
    ((edge 1 5 6).imp (Formula.mem 6 4)))))
  let body : Formula 4 := (Formula.mem 2 0).conj ((Formula.mem 3 0).conj
    (.all ((subset 4 0).imp ((Formula.mem 2 4).imp (closed.imp (Formula.mem 3 4))))))
  rename ![vertices, edges, start, finish] body

theorem realize_graphReach {n : ℕ} (env : Fin n → M) (vertices edges start finish : Fin n) :
    Realize E env (graphReach vertices edges start finish) ↔ Reach E (env vertices) (env edges) (env start) (env finish) := by
  simp [graphReach, Reach, Realize, realize_rename, realize_subset, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred]

/-- Reflexivity, adjacency and transitivity hold in every ZF model. -/
theorem reach_refl {vertices edges x : M} (hx : E x vertices) : Reach E vertices edges x x := by
  exact ⟨hx, hx, fun _ _ member _ => member⟩

theorem reach_edge {vertices edges x y : M} (hx : E x vertices) (hy : E y vertices)
    (edge : EdgeSpec E edges x y) : Reach E vertices edges x y := by
  exact ⟨hx, hy, fun _ _ member closed => closed x y member hy edge⟩

theorem reach_trans {vertices edges x y z : M}
    (xy : Reach E vertices edges x y) (yz : Reach E vertices edges y z) : Reach E vertices edges x z := by
  refine ⟨xy.1, yz.2.1, ?_⟩
  intro closed sub xIn closedStep
  exact yz.2.2 closed sub (xy.2.2 closed sub xIn closedStep) closedStep

private def reachPair : Formula 3 :=
  .ex (.ex ((orderedPair 2 3 4).conj (graphReach 0 1 3 4)))

private theorem realize_reachPair (vertices edges pair : M) :
    Realize E (Fin.snoc ![vertices, edges] pair) reachPair ↔
      ∃ start finish, OrderedPairSpec E pair start finish ∧ Reach E vertices edges start finish := by
  simp [reachPair, Realize, realize_orderedPair, realize_graphReach]

/-- Separation collects reachability into one internal binary relation. -/
theorem exists_reachGraph (model : Models E ZF) (vertices edges : M) :
    ∃ reach, ∀ x y, EdgeSpec E reach x y ↔ Reach E vertices edges x y := by
  obtain ⟨square, squareSpec⟩ := exists_cartesian E model vertices vertices
  obtain ⟨reach, spec⟩ := (realize_separation E reachPair).mp
    (model _ (IsZFAxiom.separation reachPair)) ![vertices, edges] square
  have member (p : M) : E p reach ↔ E p square ∧
      ∃ x y, OrderedPairSpec E p x y ∧ Reach E vertices edges x y :=
    (spec p).trans (and_congr_right fun _ => realize_reachPair E vertices edges p)
  refine ⟨reach, fun x y => ?_⟩
  constructor
  · rintro ⟨p, hp, pair⟩
    obtain ⟨_, u, v, pair', reachUV⟩ := (member p).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' pair
    exact reachUV
  · intro h
    obtain ⟨p, pair⟩ := orderedPair_exists E model x y
    exact ⟨p, (member p).mpr ⟨((realize_cartesian E ![square, vertices, vertices] 0 1 2).mp squareSpec p).mpr
      ⟨x, y, h.1, h.2.1, pair⟩, x, y, pair, h⟩, pair⟩

/-- A source-component vertex can reach every vertex that reaches it. -/
def SourceVertex (vertices edges x : M) : Prop :=
  E x vertices ∧ ∀ y, E y vertices → Reach E vertices edges y x → Reach E vertices edges x y

def sourceVertex {n : ℕ} (vertices edges x : Fin n) : Formula n :=
  rename ![vertices, edges, x] ((Formula.mem 2 0).conj
    (.all ((Formula.mem 3 0).imp ((graphReach 0 1 3 2).imp (graphReach 0 1 2 3)))) : Formula 3)

theorem realize_sourceVertex {n : ℕ} (env : Fin n → M) (vertices edges x : Fin n) :
    Realize E env (sourceVertex vertices edges x) ↔ SourceVertex E (env vertices) (env edges) (env x) := by
  simp [sourceVertex, SourceVertex, Realize, realize_rename, realize_graphReach, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred]

/-- Source-component membership is stable along predecessors of a source. -/
theorem source_of_reach {vertices edges u v : M} (source : SourceVertex E vertices edges v)
    (uIn : E u vertices) (uv : Reach E vertices edges u v) : SourceVertex E vertices edges u := by
  refine ⟨uIn, ?_⟩
  intro z zIn zu
  exact reach_trans E uv (source.2 z zIn (reach_trans E zu uv))

/-- A predecessor of a source component is reachable back from it. -/
theorem source_predecessor {vertices edges u v z : M} (source : SourceVertex E vertices edges v)
    (uIn : E u vertices) (zIn : E z vertices) (zu : EdgeSpec E edges z u)
    (uv : Reach E vertices edges u v) : Reach E vertices edges z v ∧ Reach E vertices edges v z := by
  have zv := reach_trans E (reach_edge E zIn uIn zu) uv
  exact ⟨zv, source.2 z zIn zv⟩

/-- Separation forms the union of all source strongly connected components. -/
theorem exists_sourceVertices (model : Models E ZF) (vertices edges : M) :
    ∃ source, ∀ x, E x source ↔ SourceVertex E vertices edges x := by
  obtain ⟨source, spec⟩ := (realize_separation E (sourceVertex 0 1 2)).mp
    (model _ (IsZFAxiom.separation (sourceVertex 0 1 2))) ![vertices, edges] vertices
  refine ⟨source, fun x => (spec x).trans ?_⟩
  have meaning : Realize E (Fin.snoc ![vertices, edges] x) (sourceVertex 0 1 2) ↔ SourceVertex E vertices edges x :=
    realize_sourceVertex E (Fin.snoc ![vertices, edges] x) 0 1 2
  rw [meaning]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

#print axioms realize_sourceVertex
#print axioms source_of_reach
#print axioms source_predecessor
#print axioms exists_sourceVertices
#print axioms realize_graphReach
#print axioms reach_refl
#print axioms reach_edge
#print axioms reach_trans
#print axioms exists_reachGraph

end OAI.PartitionConsistency.InternalFiniteGraphReachability
