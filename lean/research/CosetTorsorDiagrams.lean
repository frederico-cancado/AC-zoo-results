import StableTorsorImages

/-!
# Finite solution cosets as a diagram of torsors

The fixed-group coset correspondence in Frederico Cançado's algebraic-closures
supplement uses finite solution sets closed under the heap operation. These
sets have their canonical regular actions by left translations. The diagram
uses the whole coset predicate, so stage basepoints are only local witnesses.
-/

namespace ACZoo.FiniteTorsors

universe u v

namespace GroupData

variable {A : Type v} (G : GroupData A)

private theorem inverse_of_left_inverse {x y : A} (h : G.mul y x = G.one) : G.inv x = y := by
  calc
    G.inv x = G.mul G.one (G.inv x) := (G.one_mul _).symm
    _ = G.mul (G.mul y x) (G.inv x) := congrArg (fun z => G.mul z (G.inv x)) h.symm
    _ = G.mul y (G.mul x (G.inv x)) := G.mul_assoc _ _ _
    _ = y := by rw [G.mul_inv, G.mul_one]

private theorem inverse_inverse (x : A) : G.inv (G.inv x) = x :=
  G.inverse_of_left_inverse (G.mul_inv x)

private theorem inverse_product (x y : A) : G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
  apply G.inverse_of_left_inverse
  rw [G.mul_assoc (G.inv y), ← G.mul_assoc (G.inv x), G.inv_mul, G.one_mul, G.inv_mul]

/-- Nonempty subsets closed under the heap operation are left torsors. -/
def HeapClosed (P : A → Prop) : Prop :=
  ∀ a b c, P a → P b → P c → P (G.mul (G.mul a (G.inv b)) c)

def Preserves (P : A → Prop) (g : A) : Prop :=
  ∀ x, P x → P (G.mul g x)

def Stabilizes (P : A → Prop) (g : A) : Prop :=
  G.Preserves P g ∧ G.Preserves P (G.inv g)

theorem stabilizes_difference {P : A → Prop} (closed : G.HeapClosed P)
    {x y : A} (hx : P x) (hy : P y) : G.Stabilizes P (G.mul x (G.inv y)) := by
  refine ⟨fun z hz => closed x y z hx hy hz, fun z hz => ?_⟩
  rw [G.inverse_product, G.inverse_inverse]
  exact closed y x z hy hx hz

def stabilizer (P : A → Prop) : GroupData {g : A // G.Stabilizes P g} where
  one := ⟨G.one, fun x hx => by rwa [G.one_mul], fun x hx => by
    have invOne := G.inverse_of_left_inverse (G.one_mul G.one)
    rwa [invOne, G.one_mul]⟩
  mul g h := ⟨G.mul g.val h.val, fun x hx => by
    rw [G.mul_assoc]
    exact g.property.1 _ (h.property.1 _ hx), fun x hx => by
    rw [G.inverse_product, G.mul_assoc]
    exact h.property.2 _ (g.property.2 _ hx)⟩
  inv g := ⟨G.inv g.val, g.property.2, fun x hx => by
    rw [G.inverse_inverse]
    exact g.property.1 x hx⟩
  mul_assoc x y z := Subtype.ext (G.mul_assoc x.val y.val z.val)
  one_mul x := Subtype.ext (G.one_mul x.val)
  mul_one x := Subtype.ext (G.mul_one x.val)
  inv_mul x := Subtype.ext (G.inv_mul x.val)
  mul_inv x := Subtype.ext (G.mul_inv x.val)

def heapAction {P : A → Prop} (closed : G.HeapClosed P) :
    RegularAction (G.stabilizer P) (Subtype P) where
  act g x := ⟨G.mul g.val x.val, g.property.1 x.val x.property⟩
  one_act x := Subtype.ext (G.one_mul x.val)
  mul_act g h x := Subtype.ext (G.mul_assoc g.val h.val x.val)
  transitive x y := by
    refine ⟨⟨G.mul y.val (G.inv x.val), G.stabilizes_difference closed y.property x.property⟩, Subtype.ext ?_⟩
    change G.mul (G.mul y.val (G.inv x.val)) x.val = y.val
    rw [G.mul_assoc, G.inv_mul, G.mul_one]
  free x {g h} eq := by
    have equal := congrArg (fun z => G.mul z.val (G.inv x.val)) eq
    apply Subtype.ext
    change G.mul (G.mul g.val x.val) (G.inv x.val) = G.mul (G.mul h.val x.val) (G.inv x.val) at equal
    simpa only [G.mul_assoc, G.mul_inv, G.mul_one] using equal

/-- A right translate of a predicate closed under multiplication and inverse
is closed under the heap operation. The specified translate is a local witness. -/
theorem heapClosed_of_rightCoset {H P : A → Prop} (a : A)
    (mulClosed : ∀ x y, H x → H y → H (G.mul x y))
    (invClosed : ∀ x, H x → H (G.inv x))
    (coset : ∀ x, P x ↔ ∃ h, H h ∧ G.mul h a = x) : G.HeapClosed P := by
  intro x y z hx hy hz
  obtain ⟨b, hb, rfl⟩ := (coset x).mp hx
  obtain ⟨c, hc, rfl⟩ := (coset y).mp hy
  obtain ⟨d, hd, rfl⟩ := (coset z).mp hz
  refine (coset _).mpr ⟨G.mul (G.mul b (G.inv c)) d, mulClosed _ _ (mulClosed _ _ hb (invClosed _ hc)) hd, ?_⟩
  rw [G.inverse_product]
  simp only [G.mul_assoc]
  rw [← G.mul_assoc a (G.inv a), G.mul_inv, G.one_mul]

end GroupData

/-- Finite ambient groups and nonempty solution predicates preserved by the
ambient bonding homomorphisms. Heap closure is a property of each solution set. -/
structure CosetDiagram {I : Type u} (ord : DirectedOrder I) where
  ambient : FiniteDiagram.{u,v} ord
  group (i : I) : GroupData (ambient.obj i)
  group_one {i j : I} (h : ord.le i j) :
    ambient.restrict h (group j).one = (group i).one
  group_mul {i j : I} (h : ord.le i j) (x y : ambient.obj j) :
    ambient.restrict h ((group j).mul x y) = (group i).mul (ambient.restrict h x) (ambient.restrict h y)
  solution (i : I) : ambient.obj i → Prop
  inhabited (i : I) : ∃ x, solution i x
  closed (i : I) : (group i).HeapClosed (solution i)
  restrict_solution {i j : I} (h : ord.le i j) {x : ambient.obj j} :
    solution j x → solution i (ambient.restrict h x)

namespace CosetDiagram

variable {I : Type u} {ord : DirectedOrder I} (D : CosetDiagram.{u,v} ord)

private def ambientBond {i j : I} (h : ord.le i j) : Hom (D.group j) (D.group i) :=
  ⟨D.ambient.restrict h, D.group_one h, D.group_mul h⟩

private theorem restrict_translations {i j : I} (h : ord.le i j) {g : D.ambient.obj j}
    (hg : (D.group j).Stabilizes (D.solution j) g) :
    (D.group i).Stabilizes (D.solution i) (D.ambient.restrict h g) := by
  obtain ⟨x, hx⟩ := D.inhabited j
  let G := D.group j
  have split : g = G.mul (G.mul g x) (G.inv x) := by
    rw [G.mul_assoc, G.mul_inv, G.mul_one]
  have diff : D.ambient.restrict h g =
      (D.group i).mul (D.ambient.restrict h (G.mul g x)) ((D.group i).inv (D.ambient.restrict h x)) := by
    calc
      D.ambient.restrict h g = D.ambient.restrict h (G.mul (G.mul g x) (G.inv x)) :=
        congrArg (D.ambient.restrict h) split
      _ = _ := by
        rw [D.group_mul h, show D.ambient.restrict h (G.inv x) =
          (D.group i).inv (D.ambient.restrict h x) from (D.ambientBond h).map_inv x]
  rw [diff]
  exact (D.group i).stabilizes_difference (D.closed i)
    (D.restrict_solution h (hg.1 x hx)) (D.restrict_solution h hx)

/-- Equip the solution cosets with their canonical translation groups and
restrict both along the supplied homomorphisms. -/
def torsorDiagram : FiniteTorsorDiagram.{u,v} ord where
  groups :=
    { obj := fun i => {g : D.ambient.obj i // (D.group i).Stabilizes (D.solution i) g}
      finite := fun i => (D.ambient.finite i).subtype
      restrict := fun h g => ⟨D.ambient.restrict h g.val, D.restrict_translations h g.property⟩
      restrict_refl := fun i g => Subtype.ext (D.ambient.restrict_refl i g.val)
      restrict_trans := fun hij hjk g => Subtype.ext (D.ambient.restrict_trans hij hjk g.val) }
  points :=
    { obj := fun i => Subtype (D.solution i)
      finite := fun i => (D.ambient.finite i).subtype
      restrict := fun h x => ⟨D.ambient.restrict h x.val, D.restrict_solution h x.property⟩
      restrict_refl := fun i x => Subtype.ext (D.ambient.restrict_refl i x.val)
      restrict_trans := fun hij hjk x => Subtype.ext (D.ambient.restrict_trans hij hjk x.val) }
  group := fun i => (D.group i).stabilizer (D.solution i)
  group_one h := Subtype.ext (D.group_one h)
  group_mul h g k := Subtype.ext (D.group_mul h g.val k.val)
  inhabited i := by
    obtain ⟨x, hx⟩ := D.inhabited i
    exact ⟨⟨x, hx⟩⟩
  action := fun i => (D.group i).heapAction (D.closed i)
  equivariant {i j} h g x := by
    apply Subtype.ext
    change D.ambient.restrict h ((D.group j).mul g.val x.val) =
      (D.group i).mul (D.ambient.restrict h g.val) (D.ambient.restrict h x.val)
    exact D.group_mul h g.val x.val

/-- The stable acting group at each stage is a subgroup of its ambient group. -/
def stableGroupEmbedding (em : ∀ p : Prop, p ∨ ¬ p) (i : I) :
    Hom ((D.torsorDiagram.stabilize em).group i) (D.group i) where
  map := fun g => g.val.val
  map_one := rfl
  map_mul _ _ := rfl

theorem stableGroupEmbedding_injective (em : ∀ p : Prop, p ∨ ¬ p) (i : I) :
    Function.Injective (D.stableGroupEmbedding em i).map :=
  fun _ _ eq => Subtype.ext (Subtype.ext eq)

/-- Torsor compactness glues the values in a diagram of finite solution
cosets. Each finite stage has a solution compatible with the total assignment. -/
theorem assignmentGraph_of_stabilizedGraph {V : Type u} (Value : V → Type v)
    (em : ∀ p : Prop, p ∨ ¬ p) (point : (D.torsorDiagram.stabilize em).HasPointGraph)
    (visible : I → V → Prop) (covers : ∀ v, ∃ i, visible i v)
    (upward : ∀ ⦃i j⦄, ord.le i j → ∀ v, visible i v → visible j v)
    (read : ∀ i v, visible i v → D.ambient.obj i → Value v)
    (readsRestriction : ∀ ⦃i j⦄ (h : ord.le i j) v (seen : visible i v) x,
      read i v seen (D.ambient.restrict h x) = read j v (upward h v seen) x) :
    ∃ assign : (v : V) → Value v → Prop,
      (∀ v, ∃ x, assign v x ∧ ∀ y, assign v y → y = x) ∧
      ∀ i, ∃ localSolution, D.solution i localSolution ∧
        ∀ v (seen : visible i v), assign v (read i v seen localSolution) := by
  obtain ⟨assign, unique, agrees⟩ := D.torsorDiagram.assignmentGraph_of_stabilizedGraph Value em point
    visible covers upward (fun i v seen x => read i v seen x.val)
    (fun ⦃_ _⦄ h v seen x => readsRestriction h v seen x.val)
  refine ⟨assign, unique, fun i => ?_⟩
  obtain ⟨x, reads⟩ := agrees i
  exact ⟨x.val, x.property, reads⟩

theorem assignmentGraph_of_graphCompactness {V : Type u} (Value : V → Type v)
    (em : ∀ p : Prop, p ∨ ¬ p) (compact : TorsorSystem.GraphTorsorCompactness.{u,v})
    (visible : I → V → Prop) (covers : ∀ v, ∃ i, visible i v)
    (upward : ∀ ⦃i j⦄, ord.le i j → ∀ v, visible i v → visible j v)
    (read : ∀ i v, visible i v → D.ambient.obj i → Value v)
    (readsRestriction : ∀ ⦃i j⦄ (h : ord.le i j) v (seen : visible i v) x,
      read i v seen (D.ambient.restrict h x) = read j v (upward h v seen) x) :
    ∃ assign : (v : V) → Value v → Prop,
      (∀ v, ∃ x, assign v x ∧ ∀ y, assign v y → y = x) ∧
      ∀ i, ∃ localSolution, D.solution i localSolution ∧
        ∀ v (seen : visible i v), assign v (read i v seen localSolution) :=
  D.assignmentGraph_of_stabilizedGraph Value em (compact I ord (D.torsorDiagram.stabilize em))
    visible covers upward read readsRestriction

end CosetDiagram
end ACZoo.FiniteTorsors
