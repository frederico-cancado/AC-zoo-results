import EquivariantDescent
import FiniteChoiceFromTorsors

/-!
# Finite equivariant automorphism groups and surjective descent maps

This develops the doubled-orbit construction in the proof of `P ⇒ T` in
§5 of the *Algebraic closures: existence without uniqueness* supplement.
Permutations are represented by bijection graphs, so descent does not need
an inverse function for a propositionally surjective bonding map.
-/

namespace ACZoo.FiniteTorsors

universe u v

namespace TorsorSystem

variable {I : Type u} {ord : DirectedOrder I} {finiteType : Type v → Prop}
    (X : TorsorSystem.{u, v} ord finiteType)

structure OrbitPerm (i : I) where
  relates : X.TwoOrbits i → X.TwoOrbits i → Prop
  spec : X.IsEquivariantBijectionGraph i relates

namespace OrbitPerm

variable {X} {i j : I}

theorem ext {p q : X.OrbitPerm i} (iff : ∀ x y, p.relates x y ↔ q.relates x y) : p = q := by
  cases p with
  | mk r hr =>
    cases q with
    | mk s hs =>
      have eq : r = s := funext fun x => funext fun y => propext (iff x y)
      cases eq
      rfl

def identity (X : TorsorSystem.{u, v} ord finiteType) (i : I) : X.OrbitPerm i :=
  ⟨Eq, ⟨fun x => ⟨x, rfl⟩, fun h k => h.symm.trans k, fun x => ⟨x, rfl⟩,
    fun h k => h.trans k.symm, fun g {_ _} h => congrArg (X.twoOrbitAction i g) h⟩⟩

def reverse (p : X.OrbitPerm i) : X.OrbitPerm i :=
  ⟨fun x y => p.relates y x, ⟨p.spec.rightTotal, p.spec.rightUnique,
    p.spec.leftTotal, p.spec.leftUnique, fun g {_ _} h => p.spec.equivariant g h⟩⟩

def compose (p q : X.OrbitPerm i) : X.OrbitPerm i where
  relates x y := ∃ z, q.relates x z ∧ p.relates z y
  spec := by
    constructor
    · intro x
      obtain ⟨z, hx⟩ := q.spec.leftTotal x
      obtain ⟨y, hy⟩ := p.spec.leftTotal z
      exact ⟨y, z, hx, hy⟩
    · rintro x y y' ⟨z, hx, hy⟩ ⟨z', hx', hy'⟩
      cases q.spec.leftUnique hx hx'
      exact p.spec.leftUnique hy hy'
    · intro y
      obtain ⟨z, hy⟩ := p.spec.rightTotal y
      obtain ⟨x, hx⟩ := q.spec.rightTotal z
      exact ⟨x, z, hx, hy⟩
    · rintro x x' y ⟨z, hx, hy⟩ ⟨z', hx', hy'⟩
      cases p.spec.rightUnique hy hy'
      exact q.spec.rightUnique hx hx'
    · rintro g x y ⟨z, hx, hy⟩
      exact ⟨X.twoOrbitAction i g z, q.spec.equivariant g hx, p.spec.equivariant g hy⟩

def group (X : TorsorSystem.{u, v} ord finiteType) (i : I) : GroupData (X.OrbitPerm i) where
  mul := compose
  one := identity X i
  inv := reverse
  mul_assoc p q r := ext fun x w => by
    constructor
    · rintro ⟨y, hxy, z, hyz, hzw⟩
      exact ⟨z, ⟨y, hxy, hyz⟩, hzw⟩
    · rintro ⟨z, ⟨y, hxy, hyz⟩, hzw⟩
      exact ⟨y, hxy, z, hyz, hzw⟩
  one_mul p := ext fun x y => ⟨fun ⟨_, hp, h⟩ => h ▸ hp, fun h => ⟨y, h, rfl⟩⟩
  mul_one p := ext fun x y => ⟨fun ⟨_, h, hp⟩ => h.symm ▸ hp, fun h => ⟨x, rfl, h⟩⟩
  inv_mul p := ext fun x y => by
    constructor
    · rintro ⟨z, hx, hy⟩
      exact p.spec.rightUnique hx hy
    · rintro rfl
      obtain ⟨z, hz⟩ := p.spec.leftTotal x
      exact ⟨z, hz, hz⟩
  mul_inv p := ext fun x y => by
    constructor
    · rintro ⟨z, hx, hy⟩
      exact p.spec.leftUnique hx hy
    · rintro rfl
      obtain ⟨z, hz⟩ := p.spec.rightTotal x
      exact ⟨z, hz, hz⟩

def Projected (h : ord.le i j) (p : X.OrbitPerm j) (x y : X.TwoOrbits i) : Prop :=
  ∃ a b, p.relates a b ∧ X.twoOrbitBond h a = x ∧ X.twoOrbitBond h b = y

private theorem uniqueProjected (h : ord.le i j) (p : X.OrbitPerm j)
    {x y y' : X.TwoOrbits i} (hy : p.Projected h x y) (hy' : p.Projected h x y') : y = y' := by
  obtain ⟨a, b, hab, ha, hb⟩ := hy
  obtain ⟨a', b', hab', ha', hb'⟩ := hy'
  obtain ⟨g, hg, ga⟩ := (X.twoOrbitBond_eq_iff_kernelOrbit h a a').mp (ha.trans ha'.symm)
  have gb : X.twoOrbitAction j g b = b' := p.spec.leftUnique (ga ▸ p.spec.equivariant g hab) hab'
  exact hb.symm.trans (((X.twoOrbitBond_eq_iff_kernelOrbit h b b').mpr ⟨g, hg, gb⟩).trans hb')

def project (h : ord.le i j) (p : X.OrbitPerm j) : X.OrbitPerm i where
  relates := p.Projected h
  spec := by
    constructor
    · intro x
      obtain ⟨a, ha⟩ := X.twoOrbitBond_surjective h x
      obtain ⟨b, hb⟩ := p.spec.leftTotal a
      exact ⟨X.twoOrbitBond h b, a, b, hb, ha, rfl⟩
    · exact p.uniqueProjected h
    · intro y
      obtain ⟨b, hb⟩ := X.twoOrbitBond_surjective h y
      obtain ⟨a, ha⟩ := p.spec.rightTotal b
      exact ⟨X.twoOrbitBond h a, a, b, ha, rfl, hb⟩
    · rintro x x' y ⟨a, b, hab, ha, hb⟩ ⟨a', b', hab', ha', hb'⟩
      exact p.reverse.uniqueProjected h ⟨b, a, hab, hb, ha⟩ ⟨b', a', hab', hb', ha'⟩
    · rintro g x y ⟨a, b, hab, ha, hb⟩
      obtain ⟨k, hk⟩ := X.surjective h g
      refine ⟨X.twoOrbitAction j k a, X.twoOrbitAction j k b, p.spec.equivariant k hab, ?_, ?_⟩
      · rw [X.twoOrbitBond_equivariant, hk, ha]
      · rw [X.twoOrbitBond_equivariant, hk, hb]

def projectHom (X : TorsorSystem.{u, v} ord finiteType) (h : ord.le i j) : Hom (group X j) (group X i) where
  map := project h
  map_one := ext fun x y => by
    constructor
    · rintro ⟨a, b, eq, ha, hb⟩
      exact ha.symm.trans ((congrArg (X.twoOrbitBond h) eq).trans hb)
    · rintro rfl
      obtain ⟨a, ha⟩ := X.twoOrbitBond_surjective h x
      exact ⟨a, a, rfl, ha, ha⟩
  map_mul p q := ext fun x y => by
    constructor
    · rintro ⟨a, c, ⟨b, hab, hbc⟩, ha, hc⟩
      exact ⟨X.twoOrbitBond h b, ⟨a, b, hab, ha, rfl⟩, ⟨b, c, hbc, rfl, hc⟩⟩
    · rintro ⟨_, ⟨a, b, hab, ha, hb⟩, ⟨b', c, hbc, hb', hc⟩⟩
      obtain ⟨g, hg, eq⟩ := (X.twoOrbitBond_eq_iff_kernelOrbit h b b').mp (hb.trans hb'.symm)
      refine ⟨X.twoOrbitAction j g a, c, ⟨b', eq ▸ q.spec.equivariant g hab, hbc⟩, ?_, hc⟩
      rw [X.twoOrbitBond_equivariant, hg, X.twoOrbitAction_one, ha]

theorem project_reflexive (p : X.OrbitPerm i) : p.project (ord.refl i) = p := ext fun x y => by
  have reflexive (z : X.TwoOrbits i) : X.twoOrbitBond (ord.refl i) z = z := by
    cases z with
    | inl a => exact congrArg Sum.inl (X.bond_refl i a)
    | inr a => exact congrArg Sum.inr (X.restrict_refl i a)
  constructor
  · rintro ⟨a, b, hab, ha, hb⟩
    rw [reflexive] at ha hb
    exact ha ▸ hb ▸ hab
  · intro h
    exact ⟨x, y, h, reflexive x, reflexive y⟩

theorem project_transitive {k : I} (hij : ord.le i j) (hjk : ord.le j k) (p : X.OrbitPerm k) :
    (p.project hjk).project hij = p.project (ord.trans hij hjk) := ext fun x y => by
  have compose (z : X.TwoOrbits k) : X.twoOrbitBond hij (X.twoOrbitBond hjk z) =
      X.twoOrbitBond (ord.trans hij hjk) z := by
    cases z with
    | inl a => exact congrArg Sum.inl (X.bond_trans hij hjk a)
    | inr a => exact congrArg Sum.inr (X.restrict_trans hij hjk a)
  constructor
  · rintro ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, ha, hb⟩
    exact ⟨a, b, hab, (compose a).symm.trans ha, (compose b).symm.trans hb⟩
  · rintro ⟨a, b, hab, ha, hb⟩
    exact ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, (compose a).trans ha, (compose b).trans hb⟩

def component {i : I} : X.TwoOrbits i → Bool
  | .inl _ => false
  | .inr _ => true

private theorem component_action (g : X.carrier i) (x : X.TwoOrbits i) :
    component (X.twoOrbitAction i g x) = component x := by cases x <;> rfl

private theorem component_bond (h : ord.le i j) (x : X.TwoOrbits j) :
    component (X.twoOrbitBond h x) = component x := by cases x <;> rfl

private theorem action_mul (g k : X.carrier i) (x : X.TwoOrbits i) :
    X.twoOrbitAction i ((X.group i).mul g k) x =
      X.twoOrbitAction i g (X.twoOrbitAction i k x) := by
  cases x with
  | inl a => exact congrArg Sum.inl ((X.group i).mul_assoc g k a)
  | inr x => exact congrArg Sum.inr ((X.action i).mul_act g k x)

private theorem action_free {g k : X.carrier i} (x : X.TwoOrbits i)
    (eq : X.twoOrbitAction i g x = X.twoOrbitAction i k x) : g = k := by
  cases x with
  | inl a =>
    have translated := congrArg (fun b => (X.group i).mul b ((X.group i).inv a)) (Sum.inl.inj eq)
    simpa only [(X.group i).mul_assoc, (X.group i).mul_inv, (X.group i).mul_one] using translated
  | inr a => exact (X.action i).free a (Sum.inr.inj eq)

private theorem same_orbit (x y : X.TwoOrbits i) (eq : component x = component y) :
    ∃ g, X.twoOrbitAction i g x = y := by
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      refine ⟨(X.group i).mul b ((X.group i).inv a), congrArg Sum.inl ?_⟩
      rw [(X.group i).mul_assoc, (X.group i).inv_mul, (X.group i).mul_one]
    | inr b => contradiction
  | inr a =>
    cases y with
    | inl b => contradiction
    | inr b =>
      obtain ⟨g, hg⟩ := (X.action i).transitive a b
      exact ⟨g, congrArg Sum.inr hg⟩

def JointOrbit (a b x y : X.TwoOrbits i) : Prop :=
  ∃ g, X.twoOrbitAction i g a = x ∧ X.twoOrbitAction i g b = y

def PresentedGraph (a₀ a₁ b₀ b₁ x y : X.TwoOrbits i) : Prop :=
  JointOrbit a₀ b₀ x y ∨ JointOrbit a₁ b₁ x y

private theorem presented_total {a₀ a₁ : X.TwoOrbits i}
    (separated : component a₀ ≠ component a₁) (b₀ b₁ x : X.TwoOrbits i) :
    ∃ y, PresentedGraph a₀ a₁ b₀ b₁ x y := by
  have side : component a₀ = component x ∨ component a₁ = component x := by
    cases h₀ : component a₀ <;> cases h₁ : component a₁ <;> cases hx : component x <;> simp_all
  rcases side with same | same
  · obtain ⟨g, hg⟩ := same_orbit a₀ x same
    exact ⟨_, Or.inl ⟨g, hg, rfl⟩⟩
  · obtain ⟨g, hg⟩ := same_orbit a₁ x same
    exact ⟨_, Or.inr ⟨g, hg, rfl⟩⟩

private theorem presented_unique {a₀ a₁ : X.TwoOrbits i}
    (separated : component a₀ ≠ component a₁) {b₀ b₁ x y z : X.TwoOrbits i}
    (hy : PresentedGraph a₀ a₁ b₀ b₁ x y) (hz : PresentedGraph a₀ a₁ b₀ b₁ x z) : y = z := by
  rcases hy with ⟨g, hg, hgy⟩ | ⟨g, hg, hgy⟩ <;> rcases hz with ⟨k, hk, hkz⟩ | ⟨k, hk, hkz⟩
  · have same := action_free a₀ (hg.trans hk.symm)
    exact hgy.symm.trans (same ▸ hkz)
  · exact False.elim (separated ((component_action g a₀).symm.trans
      ((congrArg component (hg.trans hk.symm)).trans (component_action k a₁))))
  · exact False.elim (separated ((component_action k a₀).symm.trans
      ((congrArg component (hk.trans hg.symm)).trans (component_action g a₁))))
  · have same := action_free a₁ (hg.trans hk.symm)
    exact hgy.symm.trans (same ▸ hkz)

private theorem jointOrbit_symm {a b x y : X.TwoOrbits i} :
    JointOrbit a b x y → JointOrbit b a y x :=
  fun ⟨g, hg, hk⟩ => ⟨g, hk, hg⟩

private theorem presented_reverse {a₀ a₁ b₀ b₁ x y : X.TwoOrbits i} :
    PresentedGraph a₀ a₁ b₀ b₁ x y → PresentedGraph b₀ b₁ a₀ a₁ y x :=
  Or.imp jointOrbit_symm jointOrbit_symm

private theorem jointOrbit_action {a b x y : X.TwoOrbits i} (g : X.carrier i) :
    JointOrbit a b x y → JointOrbit a b (X.twoOrbitAction i g x) (X.twoOrbitAction i g y) := by
  rintro ⟨k, hk, hky⟩
  refine ⟨(X.group i).mul g k, (action_mul g k a).trans ?_, (action_mul g k b).trans ?_⟩
  · exact congrArg (X.twoOrbitAction i g) hk
  · exact congrArg (X.twoOrbitAction i g) hky

def presented (a₀ a₁ b₀ b₁ : X.TwoOrbits i) (sources : component a₀ ≠ component a₁)
    (targets : component b₀ ≠ component b₁) : X.OrbitPerm i where
  relates := PresentedGraph a₀ a₁ b₀ b₁
  spec := by
    constructor
    · exact presented_total sources b₀ b₁
    · exact presented_unique sources
    · intro y
      obtain ⟨x, hx⟩ := presented_total targets a₀ a₁ y
      exact ⟨x, presented_reverse hx⟩
    · intro x x' y hx hx'
      exact presented_unique targets (presented_reverse hx) (presented_reverse hx')
    · intro g x y h
      exact Or.imp (jointOrbit_action g) (jointOrbit_action g) h

private theorem separates (p : X.OrbitPerm i) {a₀ a₁ b₀ b₁ : X.TwoOrbits i}
    (separated : component a₀ ≠ component a₁) (h₀ : p.relates a₀ b₀) (h₁ : p.relates a₁ b₁) :
    component b₀ ≠ component b₁ := by
  intro eq
  obtain ⟨g, hg⟩ := same_orbit b₀ b₁ eq
  have same := p.spec.rightUnique (hg ▸ p.spec.equivariant g h₀) h₁
  exact separated ((component_action g a₀).symm.trans (congrArg component same))

private theorem jointOrbit_projects (h : ord.le i j) (p : X.OrbitPerm i)
    {a b x y : X.TwoOrbits j} (base : p.relates (X.twoOrbitBond h a) (X.twoOrbitBond h b))
    (orbit : JointOrbit a b x y) : p.relates (X.twoOrbitBond h x) (X.twoOrbitBond h y) := by
  obtain ⟨g, rfl, rfl⟩ := orbit
  rw [X.twoOrbitBond_equivariant, X.twoOrbitBond_equivariant]
  exact p.spec.equivariant ((X.bond h).map g) base

/-- Lift the two images of locally chosen orbit representatives. -/
theorem project_surjective (X : TorsorSystem.{u, v} ord finiteType) (h : ord.le i j) :
    Function.Surjective (projectHom X h).map := by
  intro p
  obtain ⟨x⟩ := X.inhabitedPoints j
  let a₀ : X.TwoOrbits j := .inl (X.group j).one
  let a₁ : X.TwoOrbits j := .inr x
  have sources : component a₀ ≠ component a₁ := Bool.noConfusion
  obtain ⟨c₀, hc₀⟩ := p.spec.leftTotal (X.twoOrbitBond h a₀)
  obtain ⟨c₁, hc₁⟩ := p.spec.leftTotal (X.twoOrbitBond h a₁)
  have cSeparated : component c₀ ≠ component c₁ := by
    apply p.separates _ hc₀ hc₁
    simpa only [component_bond] using sources
  obtain ⟨b₀, hb₀⟩ := X.twoOrbitBond_surjective h c₀
  obtain ⟨b₁, hb₁⟩ := X.twoOrbitBond_surjective h c₁
  have targets : component b₀ ≠ component b₁ := by
    rw [← component_bond h b₀, ← component_bond h b₁, hb₀, hb₁]
    exact cSeparated
  let lifted := presented a₀ a₁ b₀ b₁ sources targets
  refine ⟨lifted, ext fun y z => ?_⟩
  have projects (y z) : (lifted.project h).relates y z → p.relates y z := by
    rintro ⟨a, b, orbit, rfl, rfl⟩
    exact orbit.elim (jointOrbit_projects h p (hb₀.symm ▸ hc₀))
      (jointOrbit_projects h p (hb₁.symm ▸ hc₁))
  refine ⟨projects y z, ?_⟩
  intro relates
  obtain ⟨z', hz'⟩ := (lifted.project h).spec.leftTotal y
  exact (p.spec.leftUnique (projects y z' hz') relates) ▸ hz'

/-- An equivariant bijection graph is determined on two orbit representatives. -/
theorem determined {p q : X.OrbitPerm i} {a₀ a₁ b₀ b₁ : X.TwoOrbits i}
    (sources : component a₀ ≠ component a₁)
    (p₀ : p.relates a₀ b₀) (p₁ : p.relates a₁ b₁)
    (q₀ : q.relates a₀ b₀) (q₁ : q.relates a₁ b₁) : p = q := by
  apply ext
  intro x y
  obtain ⟨z, point⟩ := presented_total sources b₀ b₁ x
  have atPoint (r : X.OrbitPerm i) (r₀ : r.relates a₀ b₀) (r₁ : r.relates a₁ b₁) :
      r.relates x z := by
    rcases point with ⟨g, rfl, rfl⟩ | ⟨g, rfl, rfl⟩
    · exact r.spec.equivariant g r₀
    · exact r.spec.equivariant g r₁
  have pz := atPoint p p₀ p₁
  have qz := atPoint q q₀ q₁
  exact ⟨fun h => (p.spec.leftUnique pz h) ▸ qz, fun h => (q.spec.leftUnique qz h) ▸ pz⟩

private theorem sum_finite {A : Type u} {B : Type v}
    (aFinite : FinitelyEncoded A) (bFinite : FinitelyEncoded B) :
    FinitelyEncoded (A ⊕ B) := by
  obtain ⟨n, codeA, injA⟩ := aFinite
  obtain ⟨m, codeB, injB⟩ := bFinite
  let encode : A ⊕ B → Fin (n + m)
    | .inl a => ⟨(codeA a).val, Nat.lt_of_lt_of_le (codeA a).isLt (Nat.le_add_right _ _)⟩
    | .inr b => ⟨n + (codeB b).val, Nat.add_lt_add_left (codeB b).isLt n⟩
  refine ⟨n + m, encode, ?_⟩
  intro x y sameCode
  have h := congrArg Fin.val sameCode
  cases x with
  | inl a =>
    cases y with
    | inl b => exact congrArg Sum.inl (injA (Fin.ext h))
    | inr b =>
      have bound := (codeA a).isLt
      change (codeA a).val = n + (codeB b).val at h
      have impossible : n ≤ (codeA a).val := h.symm ▸ Nat.le_add_right n (codeB b).val
      exact False.elim ((Nat.not_le_of_lt bound) impossible)
  | inr a =>
    cases y with
    | inl b =>
      have bound := (codeA b).isLt
      change n + (codeB a).val = (codeA b).val at h
      have impossible : n ≤ (codeA b).val := h ▸ Nat.le_add_right n (codeB a).val
      exact False.elim ((Nat.not_le_of_lt bound) impossible)
    | inr b => exact congrArg Sum.inr (injB (Fin.ext (Nat.add_left_cancel h)))

private theorem ordinal_finite (n : Nat) : FinitelyEncoded (Fin n) :=
  ⟨n, id, fun {_ _} h => h⟩

private theorem sum_graphFinite {A : Type u} {B : Type v}
    (aFinite : FinitelyGraphEncoded A) (bFinite : FinitelyGraphEncoded B) :
    FinitelyGraphEncoded (A ⊕ B) := by
  obtain ⟨n, codeA, totalA, uniqueA, injA⟩ := aFinite
  obtain ⟨m, codeB, totalB, uniqueB, injB⟩ := bFinite
  let relates (x : A ⊕ B) (y : Fin n ⊕ Fin m) : Prop :=
    match x, y with
    | .inl x, .inl y => codeA x y
    | .inr x, .inr y => codeB x y
    | _, _ => False
  apply FinitelyGraphEncoded.ofFunctionalEmbedding relates _ _ _
    (sum_finite (ordinal_finite n) (ordinal_finite m)).toGraph
  · intro x
    cases x with
    | inl x =>
      obtain ⟨k, hk⟩ := totalA x
      exact ⟨.inl k, hk⟩
    | inr x =>
      obtain ⟨k, hk⟩ := totalB x
      exact ⟨.inr k, hk⟩
  · intro x y z hy hz
    cases x <;> cases y <;> cases z
    all_goals first
      | exact False.elim hy
      | exact False.elim hz
      | exact congrArg Sum.inl (uniqueA hy hz)
      | exact congrArg Sum.inr (uniqueB hy hz)
  · intro x y k hx hy
    cases x <;> cases y <;> cases k
    all_goals first
      | exact False.elim hx
      | exact False.elim hy
      | exact congrArg Sum.inl (injA hx hy)
      | exact congrArg Sum.inr (injB hx hy)

private theorem prod_graphFinite {A : Type u} {B : Type v}
    (aFinite : FinitelyGraphEncoded A) (bFinite : FinitelyGraphEncoded B) :
    FinitelyGraphEncoded (A × B) := by
  obtain ⟨n, codeA, totalA, uniqueA, injA⟩ := aFinite
  obtain ⟨m, codeB, totalB, uniqueB, injB⟩ := bFinite
  let relates (x : A × B) (y : Fin n × Fin m) : Prop := codeA x.1 y.1 ∧ codeB x.2 y.2
  apply FinitelyGraphEncoded.ofFunctionalEmbedding relates _ _ _
    ((ordinal_finite n).prod (ordinal_finite m)).toGraph
  · intro x
    obtain ⟨a, ha⟩ := totalA x.1
    obtain ⟨b, hb⟩ := totalB x.2
    exact ⟨(a, b), ha, hb⟩
  · exact fun {_ _ _} hy hz => Prod.ext (uniqueA hy.1 hz.1) (uniqueB hy.2 hz.2)
  · exact fun {_ _ _} hx hy => Prod.ext (injA hx.1 hy.1) (injB hx.2 hy.2)

/-- Numbering via the images of the two representatives chosen at this one stage. -/
theorem finiteWith (X : TorsorSystem.{u, v} ord finiteType) (i : I)
    (carrierFinite : FinitelyGraphEncoded (X.carrier i))
    (pointsFinite : FinitelyGraphEncoded (X.points i)) : FinitelyGraphEncoded (X.OrbitPerm i) := by
  obtain ⟨x⟩ := X.inhabitedPoints i
  let a₀ : X.TwoOrbits i := .inl (X.group i).one
  let a₁ : X.TwoOrbits i := .inr x
  have sources : component a₀ ≠ component a₁ := Bool.noConfusion
  have finiteStage := sum_graphFinite carrierFinite pointsFinite
  let relates (p : X.OrbitPerm i) (pair : X.TwoOrbits i × X.TwoOrbits i) :=
    p.relates a₀ pair.1 ∧ p.relates a₁ pair.2
  apply FinitelyGraphEncoded.ofFunctionalEmbedding relates _ _ _ (prod_graphFinite finiteStage finiteStage)
  · intro p
    obtain ⟨y₀, hy₀⟩ := p.spec.leftTotal a₀
    obtain ⟨y₁, hy₁⟩ := p.spec.leftTotal a₁
    exact ⟨(y₀, y₁), hy₀, hy₁⟩
  · exact fun {p _ _} h k => Prod.ext (p.spec.leftUnique h.1 k.1) (p.spec.leftUnique h.2 k.2)
  · exact fun {_ _ _} h k => determined sources h.1 h.2 k.1 k.2

theorem finite (X : TorsorSystem.{u, v} ord) (i : I) : FinitelyGraphEncoded (X.OrbitPerm i) :=
  finiteWith X i (X.finite i).toGraph (X.finitePoints i).toGraph

end OrbitPerm

open OrbitPerm (component)

/-- A choice-free presentation of the two-element group in the desired universe. -/
def boolGroup : GroupData (ULift.{v} Bool) where
  mul a b := ⟨a.down ^^ b.down⟩
  one := ⟨false⟩
  inv := id
  mul_assoc a b c := congrArg ULift.up (Bool.xor_assoc a.down b.down c.down)
  one_mul a := congrArg ULift.up (Bool.false_xor a.down)
  mul_one a := congrArg ULift.up (Bool.xor_false a.down)
  inv_mul a := congrArg ULift.up (Bool.xor_self a.down)
  mul_inv a := congrArg ULift.up (Bool.xor_self a.down)

theorem boolGroup_finite : FinitelyGraphEncoded (ULift.{v} Bool) := by
  apply FinitelyEncoded.toGraph
  refine ⟨2, fun a => if a.down then 1 else 0, ?_⟩
  intro ⟨a⟩ ⟨b⟩ h
  cases a <;> cases b <;> first | rfl | contradiction

/-- Record explicitly whether the permutation preserves or exchanges the two orbits. -/
structure SignedPerm (i : I) where
  perm : X.OrbitPerm i
  flip : Bool
  sign {x y : X.TwoOrbits i} : perm.relates x y → component y = (flip ^^ component x)

namespace SignedPerm

variable {X} {i j : I}

theorem ext {p q : X.SignedPerm i} (same : p.perm = q.perm) : p = q := by
  let origin : X.TwoOrbits i := .inl (X.group i).one
  obtain ⟨y, hy⟩ := p.perm.spec.leftTotal origin
  have left := p.sign hy
  have right := q.sign (same ▸ hy)
  have flips : p.flip = q.flip := by
    change component y = (p.flip ^^ false) at left
    change component y = (q.flip ^^ false) at right
    rw [Bool.xor_false] at left right
    exact left.symm.trans right
  cases p with
  | mk p swap hp =>
    cases q with
    | mk q swap' hq =>
      cases same
      cases flips
      rfl

def mul (p q : X.SignedPerm i) : X.SignedPerm i where
  perm := p.perm.compose q.perm
  flip := p.flip ^^ q.flip
  sign := by
    rintro x y ⟨z, hx, hy⟩
    rw [p.sign hy, q.sign hx, Bool.xor_assoc]

def one (X : TorsorSystem.{u, v} ord finiteType) (i : I) : X.SignedPerm i where
  perm := OrbitPerm.identity X i
  flip := false
  sign := by intro x y h; rw [Bool.false_xor]; exact congrArg component h.symm

def inv (p : X.SignedPerm i) : X.SignedPerm i where
  perm := p.perm.reverse
  flip := p.flip
  sign := by
    intro x y h
    rw [p.sign h, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

def group (X : TorsorSystem.{u, v} ord finiteType) (i : I) : GroupData (X.SignedPerm i) where
  mul := mul
  one := one X i
  inv := inv
  mul_assoc p q r := ext ((OrbitPerm.group X i).mul_assoc p.perm q.perm r.perm)
  one_mul p := ext ((OrbitPerm.group X i).one_mul p.perm)
  mul_one p := ext ((OrbitPerm.group X i).mul_one p.perm)
  inv_mul p := ext ((OrbitPerm.group X i).inv_mul p.perm)
  mul_inv p := ext ((OrbitPerm.group X i).mul_inv p.perm)

def project (h : ord.le i j) (p : X.SignedPerm j) : X.SignedPerm i where
  perm := p.perm.project h
  flip := p.flip
  sign := by
    rintro x y ⟨z, w, hw, rfl, rfl⟩
    simpa only [OrbitPerm.component_bond] using p.sign hw

def projectHom (X : TorsorSystem.{u, v} ord finiteType) (h : ord.le i j) :
    Hom (group X j) (group X i) where
  map := project h
  map_one := ext (OrbitPerm.projectHom X h).map_one
  map_mul p q := ext ((OrbitPerm.projectHom X h).map_mul p.perm q.perm)

theorem project_surjective (X : TorsorSystem.{u, v} ord finiteType) (h : ord.le i j) :
    Function.Surjective (projectHom X h).map := by
  intro q
  obtain ⟨p, agrees⟩ := OrbitPerm.project_surjective X h q.perm
  change p.project h = q.perm at agrees
  let lifted : X.SignedPerm j := ⟨p, q.flip, by
    intro x y relates
    have projects : (p.project h).relates (X.twoOrbitBond h x) (X.twoOrbitBond h y) :=
      ⟨x, y, relates, rfl, rfl⟩
    have projectedSign := q.sign (agrees ▸ projects)
    exact (OrbitPerm.component_bond h y).symm.trans (projectedSign.trans
      (congrArg (fun b => q.flip ^^ b) (OrbitPerm.component_bond h x)))⟩
  exact ⟨lifted, ext agrees⟩

/-- The inverse system of equivariant graph automorphisms with their indicated signs. -/
def groupSystemWith (X : TorsorSystem.{u, v} ord finiteType)
    (asGraph : ∀ {A : Type v}, finiteType A → FinitelyGraphEncoded A) :
    GroupSystem ord FinitelyGraphEncoded where
  carrier := X.SignedPerm
  group := group X
  finite i := FinitelyGraphEncoded.ofInjective SignedPerm.perm (fun {_ _} h => ext h)
    (OrbitPerm.finiteWith X i (asGraph (X.finite i)) (asGraph (X.finitePoints i)))
  bond := projectHom X
  bond_refl _ p := ext p.perm.project_reflexive
  bond_trans hij hjk p := ext (p.perm.project_transitive hij hjk)
  surjective := project_surjective X

def groupSystem (X : TorsorSystem.{u, v} ord) : GroupSystem ord FinitelyGraphEncoded :=
  groupSystemWith X FinitelyEncoded.toGraph

def flipHom (X : TorsorSystem.{u, v} ord finiteType) (i : I) : Hom (group X i) boolGroup where
  map p := ⟨p.flip⟩
  map_one := rfl
  map_mul _ _ := rfl

theorem flip_surjective (X : TorsorSystem.{u, v} ord finiteType) (i : I) :
    Function.Surjective (flipHom X i).map := by
  rintro ⟨b⟩
  cases b with
  | false => exact ⟨one X i, rfl⟩
  | true =>
    obtain ⟨a, swap⟩ := X.exists_swapGraph i
    refine ⟨⟨⟨X.SwapGraph i a, swap⟩, true, ?_⟩, rfl⟩
    intro x y h
    cases x <;> cases y <;> first | rfl | exact False.elim h

theorem flip_commutes (X : TorsorSystem.{u, v} ord finiteType) (h : ord.le i j) (p : X.SignedPerm j) :
    (flipHom X i).map ((projectHom X h).map p) = (flipHom X j).map p := rfl

end SignedPerm

end TorsorSystem

end ACZoo.FiniteTorsors

#print axioms ACZoo.FiniteTorsors.TorsorSystem.OrbitPerm.group
#print axioms ACZoo.FiniteTorsors.TorsorSystem.OrbitPerm.projectHom
#print axioms ACZoo.FiniteTorsors.TorsorSystem.OrbitPerm.project_surjective
#print axioms ACZoo.FiniteTorsors.TorsorSystem.OrbitPerm.finite
#print axioms ACZoo.FiniteTorsors.TorsorSystem.SignedPerm.groupSystem
#print axioms ACZoo.FiniteTorsors.TorsorSystem.SignedPerm.flip_surjective
