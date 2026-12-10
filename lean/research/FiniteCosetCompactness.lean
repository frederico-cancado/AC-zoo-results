import CosetTorsorDiagrams
import FiniteChoiceFromTorsors

/-!
# Finite coset compactness from graph torsor compactness

The finite fragments of a fixed-group constraint system supply the diagram
of solution cosets. This completes the typed stable-image direction in the
fixed-group correspondence of Frederico Cançado's algebraic-closures supplement
for constraints presented as heap-closed relations on finite powers.
-/

namespace ACZoo.FiniteTorsors

universe u v

abbrev LocalAssignment {V : Type u} (A : Type v) (scope : List V) :=
  FinitelyEncoded.OnList (fun _ : V => A) scope

def assignmentGroup {V : Type u} {A : Type v} (G : GroupData A) (scope : List V) :
    GroupData (LocalAssignment A scope) where
  mul x y v h := G.mul (x v h) (y v h)
  one _ _ := G.one
  inv x v h := G.inv (x v h)
  mul_assoc x y z := funext (fun v => funext (fun h => G.mul_assoc (x v h) (y v h) (z v h)))
  one_mul x := funext (fun v => funext (fun h => G.one_mul (x v h)))
  mul_one x := funext (fun v => funext (fun h => G.mul_one (x v h)))
  inv_mul x := funext (fun v => funext (fun h => G.inv_mul (x v h)))
  mul_inv x := funext (fun v => funext (fun h => G.mul_inv (x v h)))

/-- Torsor compactness restricted to groups embedding in finite powers of
the chosen group. Lists specify finite coordinate sets. -/
def PowerSubgroupTorsorCompactness (V : Type u) {A : Type v} (G : GroupData A) : Prop :=
  ∀ (I : Type u) (ord : DirectedOrder I) (S : TorsorSystem.{u,max u v} ord FinitelyGraphEncoded),
    (∀ i, ∃ (scope : List V) (f : Hom (S.group i) (assignmentGroup G scope)), Function.Injective f.map) →
    S.HasPointGraph

structure CosetConstraint (V : Type u) {A : Type v} (G : GroupData A) where
  scope : List V
  holds : LocalAssignment A scope → Prop
  closed : (assignmentGroup G scope).HeapClosed holds

namespace CosetConstraint

/-- A relation on a finite power of the group may be supplied by its coset
property. The presentation is existential for each relation. -/
theorem closed_of_coset {V : Type u} {A : Type v} {G : GroupData A} {scope : List V}
    (relation : LocalAssignment A scope → Prop)
    (presentation : ∃ (a : LocalAssignment A scope) (H : LocalAssignment A scope → Prop),
      (∀ x y, H x → H y → H ((assignmentGroup G scope).mul x y)) ∧
      (∀ x, H x → H ((assignmentGroup G scope).inv x)) ∧
      ∀ x, relation x ↔ ∃ h, H h ∧ (assignmentGroup G scope).mul h a = x) :
    (assignmentGroup G scope).HeapClosed relation := by
  obtain ⟨a, H, mulClosed, invClosed, coset⟩ := presentation
  exact (assignmentGroup G scope).heapClosed_of_rightCoset a mulClosed invClosed coset


variable {V C : Type u} {A : Type v} {G : GroupData A} (rules : C → CosetConstraint V G)

private def letterScope : V ⊕ C → List V
  | .inl v => [v]
  | .inr c => (rules c).scope

private def fragmentScope (stage : List (V ⊕ C)) : List V :=
  stage.flatMap (letterScope rules)

private theorem fragmentSubset {s t : List (V ⊕ C)} (h : ∀ l, l ∈ s → l ∈ t)
    (v : V) : v ∈ fragmentScope rules s → v ∈ fragmentScope rules t := by
  simp only [fragmentScope, List.mem_flatMap]
  rintro ⟨l, hl, hv⟩
  exact ⟨l, h l hl, hv⟩

private theorem includesConstraint {s : List (V ⊕ C)} {c : C} (hc : Sum.inr c ∈ s)
    (v : V) (hv : v ∈ (rules c).scope) : v ∈ fragmentScope rules s :=
  List.mem_flatMap.mpr ⟨Sum.inr c, hc, hv⟩

private theorem includesVariable (v : V) : v ∈ fragmentScope rules [.inl v] :=
  List.mem_flatMap.mpr ⟨.inl v, List.mem_cons_self, List.mem_cons_self⟩

private def stageSolution (stage : List (V ⊕ C)) (x : LocalAssignment A (fragmentScope rules stage)) : Prop :=
  ∀ c (hc : Sum.inr c ∈ stage), (rules c).holds (fun v hv => x v (includesConstraint rules hc v hv))

private def constraintLabels (stage : List (V ⊕ C)) : List C :=
  stage.filterMap (Sum.elim (fun _ => none) some)

private theorem label_mem {stage : List (V ⊕ C)} {c : C} (hc : Sum.inr c ∈ stage) :
    c ∈ constraintLabels stage :=
  List.mem_filterMap.mpr ⟨.inr c, hc, rfl⟩

def FinitelySatisfiable : Prop :=
  ∀ subfamily : List C, ∃ x : V → A, ∀ c, c ∈ subfamily → (rules c).holds (fun v _ => x v)

def HasAssignmentGraph : Prop :=
  ∃ answer : V → A → Prop,
    (∀ v, ∃ x, answer v x ∧ ∀ y, answer v y → y = x) ∧
      ∀ c, ∃ x, (rules c).holds x ∧ ∀ v (hv : v ∈ (rules c).scope), answer v (x v hv)

private def diagram (finite : FinitelyEncoded A) (sat : FinitelySatisfiable rules) :
    CosetDiagram (FiniteChoice.listOrder (V ⊕ C)) where
  ambient :=
    { obj := fun s => LocalAssignment A (fragmentScope rules s)
      finite := fun s => (FinitelyEncoded.onList _ (fun _ => finite) (fragmentScope rules s)).toGraph
      restrict := fun h x v hv => x v (fragmentSubset rules h v hv)
      restrict_refl := fun _ _ => rfl
      restrict_trans := fun _ _ _ => rfl }
  group := fun s => assignmentGroup G (fragmentScope rules s)
  group_one _ := rfl
  group_mul _ _ _ := rfl
  solution := stageSolution rules
  inhabited := fun s => by
    obtain ⟨x, hx⟩ := sat (constraintLabels s)
    exact ⟨fun v _ => x v, fun c hc => hx c (label_mem hc)⟩
  closed := fun s x y z hx hy hz => by
    intro c hc
    exact (rules c).closed _ _ _ (hx c hc) (hy c hc) (hz c hc)
  restrict_solution := fun {_ _} h {_} hx c hc => hx c (h (.inr c) hc)

/-- Every finitely satisfiable family of these coset constraints has a
functional graph solving all constraints, given graph torsor compactness. -/
theorem hasAssignmentGraph_of_powerSubgroupCompactness (finite : FinitelyEncoded A)
    (em : ∀ p : Prop, p ∨ ¬ p) (compact : PowerSubgroupTorsorCompactness V G)
    (sat : FinitelySatisfiable rules) : HasAssignmentGraph rules := by
  let D := diagram rules finite sat
  have points := compact _ _ (D.torsorDiagram.stabilize em) fun stage =>
    ⟨fragmentScope rules stage, D.stableGroupEmbedding em stage, D.stableGroupEmbedding_injective em stage⟩
  obtain ⟨answer, total, stages⟩ := D.assignmentGraph_of_stabilizedGraph (fun _ : V => ULift.{u} A) em points
    (fun s v => v ∈ fragmentScope rules s) (fun v => ⟨[.inl v], includesVariable rules v⟩)
    (fun ⦃_ _⦄ h v hv => fragmentSubset rules h v hv)
    (fun _ v hv x => ⟨x v hv⟩) (fun ⦃_ _⦄ _ _ _ _ => rfl)
  refine ⟨fun v a => answer v ⟨a⟩, ?_, ?_⟩
  · intro v
    obtain ⟨⟨a⟩, ha, only⟩ := total v
    exact ⟨a, ha, fun y hy => congrArg ULift.down (only ⟨y⟩ hy)⟩
  · intro c
    obtain ⟨x, hx, agrees⟩ := stages [.inr c]
    have hc : Sum.inr c ∈ ([.inr c] : List (V ⊕ C)) := List.mem_cons_self
    exact ⟨fun v hv => x v (includesConstraint rules hc v hv), hx c hc,
      fun v hv => agrees v (includesConstraint rules hc v hv)⟩

theorem hasAssignmentGraph_of_graphCompactness (finite : FinitelyEncoded A)
    (em : ∀ p : Prop, p ∨ ¬ p) (compact : TorsorSystem.GraphTorsorCompactness.{u,max u v})
    (sat : FinitelySatisfiable rules) : HasAssignmentGraph rules :=
  hasAssignmentGraph_of_powerSubgroupCompactness rules finite em (fun I ord S _ => compact I ord S) sat

end CosetConstraint
end ACZoo.FiniteTorsors
