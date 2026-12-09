import Init

/-!
# The finite-torsor construction for lifting a prescribed coordinate

This follows the first proof of `thm:torsors` in §5 of Frederico Cançado's
[*Algebraic closures: existence without uniqueness* technical supplement]
(https://github.com/frederico-cancado/AC-zoo-results/blob/0d56c311f6885c604b1e9357de0648da77491696/articles/2026-10-14-algebraic-closures/algebraic_closures_supplement.tex#L168-L193)
(2026-10-15.1).

We build the canonical nonempty finite torsors over the kernel groups on the
tail above the prescribed coordinate. Compatible points on the tail extend to
a unique functional graph over any directed preorder. When an upper-bound
operation is given as data, the same extension is an actual Lean function.
-/

namespace ACZoo.FiniteTorsors

universe u v

/-- Injection into a finite ordinal, a choice-free criterion for finiteness. -/
def FinitelyEncoded (A : Type v) : Prop :=
  ∃ n : Nat, ∃ code : A → Fin n, Function.Injective code

theorem FinitelyEncoded.subtype {A : Type v} {P : A → Prop}
    (h : FinitelyEncoded A) : FinitelyEncoded (Subtype P) := by
  obtain ⟨n, code, injective⟩ := h
  exact ⟨n, fun x => code x.val, fun {_ _} hxy => Subtype.ext (injective hxy)⟩

/-- A finite ordinal labels the elements by a total injective functional graph. -/
def FinitelyGraphEncoded (A : Type v) : Prop :=
  ∃ n : Nat, ∃ code : A → Fin n → Prop,
    (∀ x, ∃ k, code x k) ∧
    (∀ {x j k}, code x j → code x k → j = k) ∧
    (∀ {x y k}, code x k → code y k → x = y)

theorem FinitelyEncoded.toGraph {A : Type v} (finite : FinitelyEncoded A) : FinitelyGraphEncoded A := by
  obtain ⟨n, code, inj⟩ := finite
  exact ⟨n, fun x k => code x = k, fun x => ⟨code x, rfl⟩,
    fun h k => h.symm.trans k, fun h k => inj (h.trans k.symm)⟩

theorem FinitelyGraphEncoded.ofInjective {A : Type u} {B : Type v} (f : A → B)
    (inj : Function.Injective f) (finite : FinitelyGraphEncoded B) : FinitelyGraphEncoded A := by
  obtain ⟨n, code, total, unique, injective⟩ := finite
  exact ⟨n, fun a k => code (f a) k, fun a => total (f a), fun hx hy => unique hx hy,
    fun hx hy => inj (injective hx hy)⟩

theorem FinitelyGraphEncoded.subtype {A : Type v} {P : A → Prop}
    (finite : FinitelyGraphEncoded A) : FinitelyGraphEncoded (Subtype P) :=
  finite.ofInjective Subtype.val (fun {_ _} h => Subtype.ext h)

/-- Compose a total injective functional graph with a finite graph encoding. -/
theorem FinitelyGraphEncoded.ofFunctionalEmbedding {A : Type u} {B : Type v}
    (r : A → B → Prop) (existsValue : ∀ a, ∃ b, r a b)
    (uniqueValue : ∀ {a b c}, r a b → r a c → b = c)
    (injectiveValue : ∀ {a a' b}, r a b → r a' b → a = a')
    (finite : FinitelyGraphEncoded B) : FinitelyGraphEncoded A := by
  obtain ⟨n, code, total, unique, injective⟩ := finite
  refine ⟨n, fun a k => ∃ b, r a b ∧ code b k, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨b, hb⟩ := existsValue a
    obtain ⟨k, hk⟩ := total b
    exact ⟨k, b, hb, hk⟩
  · rintro a i j ⟨b, hb, hi⟩ ⟨c, hc, hj⟩
    cases uniqueValue hb hc
    exact unique hi hj
  · rintro a a' i ⟨b, hb, hi⟩ ⟨c, hc, hj⟩
    cases injective hi hj
    exact injectiveValue hb hc

/-- Group operations and laws without adding a classical library dependency. -/
structure GroupData (A : Type v) where
  mul : A → A → A
  one : A
  inv : A → A
  mul_assoc (x y z : A) : mul (mul x y) z = mul x (mul y z)
  one_mul (x : A) : mul one x = x
  mul_one (x : A) : mul x one = x
  inv_mul (x : A) : mul (inv x) x = one
  mul_inv (x : A) : mul x (inv x) = one

structure Hom {A B : Type v} (G : GroupData A) (H : GroupData B) where
  map : A → B
  map_one : map G.one = H.one
  map_mul (x y : A) : map (G.mul x y) = H.mul (map x) (map y)

structure RegularAction {A : Type v} (G : GroupData A) (X : Type u) where
  act : A → X → X
  one_act (x : X) : act G.one x = x
  mul_act (g h : A) (x : X) : act (G.mul g h) x = act g (act h x)
  transitive (x y : X) : ∃ g, act g x = y
  free (x : X) {g h : A} : act g x = act h x → g = h

namespace Hom

variable {A B C : Type v} {G : GroupData A} {H : GroupData B} {K : GroupData C}

theorem map_inv (φ : Hom G H) (x : A) : φ.map (G.inv x) = H.inv (φ.map x) := by
  have h : H.mul (φ.map (G.inv x)) (φ.map x) = H.one := by
    rw [← φ.map_mul, G.inv_mul, φ.map_one]
  calc
    φ.map (G.inv x) = H.mul (φ.map (G.inv x)) H.one := (H.mul_one _).symm
    _ = H.mul (φ.map (G.inv x)) (H.mul (φ.map x) (H.inv (φ.map x))) := by
      rw [H.mul_inv]
    _ = H.mul (H.mul (φ.map (G.inv x)) (φ.map x)) (H.inv (φ.map x)) :=
      (H.mul_assoc _ _ _).symm
    _ = H.inv (φ.map x) := by rw [h, H.one_mul]

def Fiber (φ : Hom G H) (b : B) := {x : A // φ.map x = b}

def Kernel (φ : Hom G H) := φ.Fiber H.one

def kernelGroup (φ : Hom G H) : GroupData φ.Kernel where
  mul x y := ⟨G.mul x.val y.val, by rw [φ.map_mul, x.property, y.property, H.one_mul]⟩
  one := ⟨G.one, φ.map_one⟩
  inv x := ⟨G.inv x.val, by
    have h : H.inv H.one = H.one := by
      simpa only [H.mul_one] using H.inv_mul H.one
    rw [φ.map_inv, x.property, h]⟩
  mul_assoc x y z := Subtype.ext (G.mul_assoc x.val y.val z.val)
  one_mul x := Subtype.ext (G.one_mul x.val)
  mul_one x := Subtype.ext (G.mul_one x.val)
  inv_mul x := Subtype.ext (G.inv_mul x.val)
  mul_inv x := Subtype.ext (G.mul_inv x.val)

def fiberAct (φ : Hom G H) (b : B) (g : φ.Kernel) (x : φ.Fiber b) : φ.Fiber b :=
  ⟨G.mul g.val x.val, by rw [φ.map_mul, g.property, x.property, H.one_mul]⟩

/-- Multiplication on the left by the kernel acts freely and transitively. -/
def fiberAction (φ : Hom G H) (b : B) : RegularAction (φ.kernelGroup) (φ.Fiber b) where
  act := φ.fiberAct b
  one_act x := Subtype.ext (G.one_mul x.val)
  mul_act g h x := Subtype.ext (G.mul_assoc g.val h.val x.val)
  transitive x y := by
    let g : φ.Kernel := ⟨G.mul y.val (G.inv x.val), by
      rw [φ.map_mul, φ.map_inv, y.property, x.property, H.mul_inv]⟩
    refine ⟨g, Subtype.ext ?_⟩
    change G.mul (G.mul y.val (G.inv x.val)) x.val = y.val
    rw [G.mul_assoc, G.inv_mul, G.mul_one]
  free x {g h} equality := by
    have products := congrArg Subtype.val equality
    change G.mul g.val x.val = G.mul h.val x.val at products
    apply Subtype.ext
    have cancelled := congrArg (fun y => G.mul y (G.inv x.val)) products
    simpa only [G.mul_assoc, G.mul_inv, G.mul_one] using cancelled

/-- Restriction to a fiber along a commuting triangle of group homomorphisms. -/
def restrictFiber (φ : Hom H K) (ψ : Hom G K) (π : Hom G H)
    (triangle : ∀ x, φ.map (π.map x) = ψ.map x) (b : C) (x : ψ.Fiber b) :
    φ.Fiber b :=
  ⟨π.map x.val, (triangle x.val).trans x.property⟩

def restrictKernel (φ : Hom H K) (ψ : Hom G K) (π : Hom G H)
    (triangle : ∀ x, φ.map (π.map x) = ψ.map x) : Hom ψ.kernelGroup φ.kernelGroup where
  map := restrictFiber φ ψ π triangle K.one
  map_one := Subtype.ext π.map_one
  map_mul x y := Subtype.ext (π.map_mul x.val y.val)

/-- A lift along the bonding map stays in the specified fiber. -/
theorem restrictFiber_surjective (φ : Hom H K) (ψ : Hom G K) (π : Hom G H)
    (triangle : ∀ x, φ.map (π.map x) = ψ.map x) (b : C)
    (surjective : Function.Surjective π.map) :
    Function.Surjective (restrictFiber φ ψ π triangle b) := by
  intro y
  obtain ⟨x, h⟩ := surjective y.val
  have hx : ψ.map x = b := (triangle x).symm.trans ((congrArg φ.map h).trans y.property)
  exact ⟨⟨x, hx⟩, Subtype.ext h⟩

theorem restrictFiber_equivariant (φ : Hom H K) (ψ : Hom G K) (π : Hom G H)
    (triangle : ∀ x, φ.map (π.map x) = ψ.map x) (b : C)
    (g : ψ.Kernel) (x : ψ.Fiber b) :
    restrictFiber φ ψ π triangle b (ψ.fiberAct b g x) =
      φ.fiberAct b ((restrictKernel φ ψ π triangle).map g) (restrictFiber φ ψ π triangle b x) :=
  Subtype.ext (π.map_mul g.val x.val)

end Hom

structure DirectedOrder (ι : Type u) where
  le : ι → ι → Prop
  refl (i : ι) : le i i
  trans {i j k : ι} : le i j → le j k → le i k
  upper (i j : ι) : ∃ k, le i k ∧ le j k

namespace DirectedOrder

variable {ι : Type u}

def Tail (ord : DirectedOrder ι) (i₀ : ι) := {j : ι // ord.le i₀ j}

def tailOrder (ord : DirectedOrder ι) (i₀ : ι) : DirectedOrder (ord.Tail i₀) where
  le i j := ord.le i.val j.val
  refl i := ord.refl i.val
  trans := ord.trans
  upper i j := by
    obtain ⟨k, hi, hj⟩ := ord.upper i.val j.val
    exact ⟨⟨k, ord.trans i.property hi⟩, hi, hj⟩

end DirectedOrder

structure GroupSystem {ι : Type u} (ord : DirectedOrder ι)
    (finiteType : Type v → Prop := FinitelyEncoded) where
  carrier : ι → Type v
  group (i : ι) : GroupData (carrier i)
  finite (i : ι) : finiteType (carrier i)
  bond {i j : ι} (h : ord.le i j) : Hom (group j) (group i)
  bond_refl (i : ι) (x : carrier i) : (bond (ord.refl i)).map x = x
  bond_trans {i j k : ι} (hij : ord.le i j) (hjk : ord.le j k) (x : carrier k) :
    (bond hij).map ((bond hjk).map x) = (bond (ord.trans hij hjk)).map x
  surjective {i j : ι} (h : ord.le i j) : Function.Surjective (bond h).map

structure TorsorSystem {ι : Type u} (ord : DirectedOrder ι)
    (finiteType : Type v → Prop := FinitelyEncoded) extends GroupSystem.{u, v} ord finiteType where
  points : ι → Type v
  finitePoints (i : ι) : finiteType (points i)
  inhabitedPoints (i : ι) : Nonempty (points i)
  action (i : ι) : RegularAction (group i) (points i)
  restrict {i j : ι} (h : ord.le i j) : points j → points i
  restrict_refl (i : ι) (x : points i) : restrict (ord.refl i) x = x
  restrict_trans {i j k : ι} (hij : ord.le i j) (hjk : ord.le j k) (x : points k) :
    restrict hij (restrict hjk x) = restrict (ord.trans hij hjk) x
  restrict_surjective {i j : ι} (h : ord.le i j) : Function.Surjective (restrict h)
  equivariant {i j : ι} (h : ord.le i j) (g : carrier j) (x : points j) :
    restrict h ((action j).act g x) = (action i).act ((bond h).map g) (restrict h x)

def TorsorSystem.HasPoint {ι : Type u} {ord : DirectedOrder ι} {finiteType : Type v → Prop}
    (X : TorsorSystem.{u, v} ord finiteType) :
    Prop :=
  ∃ x : (i : ι) → X.points i,
    ∀ ⦃i j : ι⦄ (h : ord.le i j), X.restrict h (x j) = x i

namespace GroupSystem

/-- A coherent functional graph lifting a prescribed coordinate. -/
def IsLiftGraph {ι : Type u} {ord : DirectedOrder ι} {finiteType : Type v → Prop}
    (S : GroupSystem.{u, v} ord finiteType) {i₀ : ι} {a : S.carrier i₀}
    (r : (i : ι) → S.carrier i → Prop) : Prop :=
  (∀ i, ∃ x, r i x) ∧
  (∀ i (x y : S.carrier i), r i x → r i y → x = y) ∧
  (∀ (i j : ι) (h : ord.le i j) (x : S.carrier j), r j x → r i ((S.bond h).map x)) ∧
  r i₀ a

/-- The system of fibers and kernels on the tail above the chosen index. -/
def fiberSystemWith {ι : Type u} {ord : DirectedOrder ι} {finiteType : Type v → Prop}
    (S : GroupSystem.{u, v} ord finiteType) {i₀ : ι} (a : S.carrier i₀)
    (subtypeFinite : ∀ {A : Type v} {P : A → Prop}, finiteType A → finiteType (Subtype P)) :
    TorsorSystem (ord.tailOrder i₀) finiteType where
  carrier j := (S.bond j.property).Kernel
  group j := (S.bond j.property).kernelGroup
  finite j := subtypeFinite (S.finite j.val)
  bond {i j} h := Hom.restrictKernel (S.bond i.property) (S.bond j.property) (S.bond h)
    (S.bond_trans i.property h)
  bond_refl i x := Subtype.ext (S.bond_refl i.val x.val)
  bond_trans hij hjk x := Subtype.ext (S.bond_trans hij hjk x.val)
  surjective {i j} h := Hom.restrictFiber_surjective
    (S.bond i.property) (S.bond j.property) (S.bond h) (S.bond_trans i.property h)
    (S.group i₀).one (S.surjective h)
  points j := (S.bond j.property).Fiber a
  finitePoints j := subtypeFinite (S.finite j.val)
  inhabitedPoints j := by
    obtain ⟨x, hx⟩ := S.surjective j.property a
    exact ⟨⟨x, hx⟩⟩
  action j := (S.bond j.property).fiberAction a
  restrict {i j} h := Hom.restrictFiber (S.bond i.property) (S.bond j.property) (S.bond h)
    (S.bond_trans i.property h) a
  restrict_refl i x := Subtype.ext (S.bond_refl i.val x.val)
  restrict_trans hij hjk x := Subtype.ext (S.bond_trans hij hjk x.val)
  restrict_surjective {i j} h := Hom.restrictFiber_surjective
    (S.bond i.property) (S.bond j.property) (S.bond h) (S.bond_trans i.property h)
    a (S.surjective h)
  equivariant {i j} h g x := Hom.restrictFiber_equivariant
    (S.bond i.property) (S.bond j.property) (S.bond h) (S.bond_trans i.property h) a g x

variable {ι : Type u} {ord : DirectedOrder ι} (S : GroupSystem.{u, v} ord)
variable {i₀ : ι} (a : S.carrier i₀)

/-- The fiber system with function data for finite encodings. -/
def fiberSystem : TorsorSystem (ord.tailOrder i₀) := S.fiberSystemWith a FinitelyEncoded.subtype

abbrev TailPoint := (j : ord.Tail i₀) → (S.fiberSystem a).points j

variable {a} (p : S.TailPoint a)

def TailCoherent : Prop :=
  ∀ ⦃i j : ord.Tail i₀⦄ (h : ord.le i.val j.val), (S.bond h).map (p j).val = (p i).val

/-- The value obtained by restricting from any upper index in the tail. -/
def TailValue (i : ι) (x : S.carrier i) : Prop :=
  ∃ (j : ord.Tail i₀) (h : ord.le i j.val), (S.bond h).map (p j).val = x

theorem tailValue_exists (i : ι) : ∃ x, S.TailValue p i x := by
  obtain ⟨j, h₀j, hij⟩ := ord.upper i₀ i
  exact ⟨(S.bond hij).map (p ⟨j, h₀j⟩).val, ⟨j, h₀j⟩, hij, rfl⟩

theorem tailValue_unique (coherent : S.TailCoherent p) {i : ι} {x y : S.carrier i}
    (hx : S.TailValue p i x) (hy : S.TailValue p i y) : x = y := by
  obtain ⟨j, hij, hx⟩ := hx
  obtain ⟨k, hik, hy⟩ := hy
  obtain ⟨l, hjl, hkl⟩ := (ord.tailOrder i₀).upper j k
  calc
    x = (S.bond hij).map (p j).val := hx.symm
    _ = (S.bond hij).map ((S.bond hjl).map (p l).val) :=
      congrArg (S.bond hij).map (coherent hjl).symm
    _ = (S.bond (ord.trans hij hjl)).map (p l).val := S.bond_trans hij hjl (p l).val
    _ = (S.bond (ord.trans hik hkl)).map (p l).val := rfl
    _ = (S.bond hik).map ((S.bond hkl).map (p l).val) :=
      (S.bond_trans hik hkl (p l).val).symm
    _ = (S.bond hik).map (p k).val := congrArg (S.bond hik).map (coherent hkl)
    _ = y := hy

theorem tailValue_restrict {i j : ι} (hij : ord.le i j) {x : S.carrier j}
    (hx : S.TailValue p j x) : S.TailValue p i ((S.bond hij).map x) := by
  obtain ⟨k, hjk, hx⟩ := hx
  exact ⟨k, ord.trans hij hjk, (S.bond_trans hij hjk (p k).val).symm.trans
    (congrArg (S.bond hij).map hx)⟩

theorem tailValue_on_tail (i : ord.Tail i₀) : S.TailValue p i.val (p i).val :=
  ⟨i, ord.refl i.val, S.bond_refl i.val (p i).val⟩

theorem tailValue_at_base : S.TailValue p i₀ a :=
  ⟨⟨i₀, ord.refl i₀⟩, ord.refl i₀, (p ⟨i₀, ord.refl i₀⟩).property⟩

/-- Every coherent lift extending the tail point has exactly the indicated graph. -/
theorem tailValue_iff_of_liftGraph {r : (i : ι) → S.carrier i → Prop}
    (graph : S.IsLiftGraph (a := a) r) (agrees : ∀ j : ord.Tail i₀, r j.val (p j).val)
    (i : ι) (x : S.carrier i) : S.TailValue p i x ↔ r i x := by
  have restricts : ∀ y, S.TailValue p i y → r i y := by
    rintro y ⟨j, hij, rfl⟩
    exact graph.2.2.1 i j.val hij (p j).val (agrees j)
  refine ⟨restricts x, ?_⟩
  intro hx
  obtain ⟨y, hy⟩ := S.tailValue_exists p i
  exact (graph.2.1 i y x (restricts y hy) hx) ▸ hy

/-- Torsor compactness lifts the prescribed point in the functional-graph encoding. -/
theorem projection_graph_of_torsor_compactness
    (compact : ∀ X : TorsorSystem.{u, v} (ord.tailOrder i₀), X.HasPoint) :
    ∃ r : (i : ι) → S.carrier i → Prop, S.IsLiftGraph (a := a) r := by
  obtain ⟨p, hp⟩ := compact (S.fiberSystem a)
  have coherent : S.TailCoherent p := fun {_ _} h => congrArg Subtype.val (hp h)
  exact ⟨S.TailValue p, S.tailValue_exists p, fun _ _ _ => S.tailValue_unique p coherent,
    fun _ _ h _ => S.tailValue_restrict p h, S.tailValue_at_base p⟩

/-- With an explicit upper-bound operation, the lifted point is a Lean function. -/
theorem projection_of_torsor_compactness
    (upper : ∀ i j, {k : ι // ord.le i k ∧ ord.le j k})
    (compact : ∀ X : TorsorSystem.{u, v} (ord.tailOrder i₀), X.HasPoint) :
    ∃ f : (i : ι) → S.carrier i,
      (∀ ⦃i j : ι⦄ (h : ord.le i j), (S.bond h).map (f j) = f i) ∧ f i₀ = a := by
  obtain ⟨p, hp⟩ := compact (S.fiberSystem a)
  have coherent : S.TailCoherent p := fun {_ _} h => congrArg Subtype.val (hp h)
  let f (i : ι) : S.carrier i :=
    let k := upper i₀ i
    (S.bond k.property.2).map (p ⟨k.val, k.property.1⟩).val
  have hasValue (i : ι) : S.TailValue p i (f i) :=
    ⟨⟨(upper i₀ i).val, (upper i₀ i).property.1⟩, (upper i₀ i).property.2, rfl⟩
  refine ⟨f, ?_, S.tailValue_unique p coherent (hasValue i₀) (S.tailValue_at_base p)⟩
  intro i j h
  exact S.tailValue_unique p coherent (S.tailValue_restrict p h (hasValue j)) (hasValue i)

end GroupSystem

end ACZoo.FiniteTorsors

#print axioms ACZoo.FiniteTorsors.Hom.fiberAction
#print axioms ACZoo.FiniteTorsors.Hom.restrictFiber_surjective
#print axioms ACZoo.FiniteTorsors.GroupSystem.fiberSystem
#print axioms ACZoo.FiniteTorsors.GroupSystem.projection_graph_of_torsor_compactness
#print axioms ACZoo.FiniteTorsors.GroupSystem.projection_of_torsor_compactness
