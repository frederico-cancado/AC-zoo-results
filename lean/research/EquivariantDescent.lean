import FiniteTorsors

/-!
# Equivariant descent for the two regular orbits of a torsor

This formalizes the component swap and the descent of equivariant
permutations in §5 of Frederico Cançado's
[*Algebraic closures: existence without uniqueness* technical supplement]
(https://github.com/frederico-cancado/AC-zoo-results/blob/0d56c311f6885c604b1e9357de0648da77491696/articles/2026-10-14-algebraic-closures/algebraic_closures_supplement.tex#L194-L200)
(2026-10-15.1). Both occur in the proof from finite-group projection to torsor
compactness.
-/

namespace ACZoo.FiniteTorsors.TorsorSystem

universe u v

variable {I : Type u} {ord : DirectedOrder I} {finiteType : Type v → Prop}
    (X : TorsorSystem.{u, v} ord finiteType)

abbrev TwoOrbits (i : I) := Sum (X.carrier i) (X.points i)

def twoOrbitAction (i : I) (g : X.carrier i) : X.TwoOrbits i → X.TwoOrbits i
  | .inl a => .inl ((X.group i).mul g a)
  | .inr x => .inr ((X.action i).act g x)

def twoOrbitBond {i j : I} (h : ord.le i j) : X.TwoOrbits j → X.TwoOrbits i
  | .inl a => .inl ((X.bond h).map a)
  | .inr x => .inr (X.restrict h x)

theorem twoOrbitBond_surjective {i j : I} (h : ord.le i j) :
    Function.Surjective (X.twoOrbitBond h) := by
  intro x
  cases x with
  | inl a =>
    obtain ⟨b, hb⟩ := X.surjective h a
    exact ⟨.inl b, congrArg Sum.inl hb⟩
  | inr a =>
    obtain ⟨b, hb⟩ := X.restrict_surjective h a
    exact ⟨.inr b, congrArg Sum.inr hb⟩

theorem twoOrbitBond_equivariant {i j : I} (h : ord.le i j)
    (g : X.carrier j) (x : X.TwoOrbits j) :
    X.twoOrbitBond h (X.twoOrbitAction j g x) =
      X.twoOrbitAction i ((X.bond h).map g) (X.twoOrbitBond h x) := by
  cases x with
  | inl a => exact congrArg Sum.inl ((X.bond h).map_mul g a)
  | inr a => exact congrArg Sum.inr (X.equivariant h g a)

theorem twoOrbitAction_one (i : I) (x : X.TwoOrbits i) :
    X.twoOrbitAction i (X.group i).one x = x := by
  cases x with
  | inl a => exact congrArg Sum.inl ((X.group i).one_mul a)
  | inr a => exact congrArg Sum.inr ((X.action i).one_act a)

/-- Two elements have the same image exactly when they are in one kernel orbit. -/
theorem twoOrbitBond_eq_iff_kernelOrbit {i j : I} (h : ord.le i j) (x y : X.TwoOrbits j) :
    X.twoOrbitBond h x = X.twoOrbitBond h y ↔
      ∃ g : X.carrier j, (X.bond h).map g = (X.group i).one ∧ X.twoOrbitAction j g x = y := by
  constructor
  · intro eq
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have ab : (X.bond h).map a = (X.bond h).map b := Sum.inl.inj eq
        refine ⟨(X.group j).mul b ((X.group j).inv a), ?_, ?_⟩
        · rw [(X.bond h).map_mul, (X.bond h).map_inv, ab, (X.group i).mul_inv]
        · apply congrArg Sum.inl
          rw [(X.group j).mul_assoc, (X.group j).inv_mul, (X.group j).mul_one]
      | inr b => cases eq
    | inr a =>
      cases y with
      | inl b => cases eq
      | inr b =>
        have ab : X.restrict h a = X.restrict h b := Sum.inr.inj eq
        obtain ⟨g, hg⟩ := (X.action j).transitive a b
        refine ⟨g, (X.action i).free (X.restrict h a) ?_, congrArg Sum.inr hg⟩
        rw [(X.action i).one_act, ← X.equivariant, hg, ab]
  · rintro ⟨g, hg, rfl⟩
    rw [X.twoOrbitBond_equivariant, hg, X.twoOrbitAction_one]

structure IsEquivariantBijectionGraph (i : I) (r : X.TwoOrbits i → X.TwoOrbits i → Prop) : Prop where
  leftTotal (x : X.TwoOrbits i) : ∃ y, r x y
  leftUnique {x y y' : X.TwoOrbits i} : r x y → r x y' → y = y'
  rightTotal (y : X.TwoOrbits i) : ∃ x, r x y
  rightUnique {x x' y : X.TwoOrbits i} : r x y → r x' y → x = x'
  equivariant (g : X.carrier i) {x y : X.TwoOrbits i} :
    r x y → r (X.twoOrbitAction i g x) (X.twoOrbitAction i g y)

/-- Lower-stage graph obtained by projecting both ends of the permutation. -/
def DescentGraph {i j : I} (h : ord.le i j) (f : X.TwoOrbits j → X.TwoOrbits j)
    (x y : X.TwoOrbits i) : Prop :=
  ∃ z, X.twoOrbitBond h z = x ∧ X.twoOrbitBond h (f z) = y

/-- An equivariant permutation descends to a bijective equivariant graph. -/
theorem descends {i j : I} (h : ord.le i j) (f : X.TwoOrbits j → X.TwoOrbits j)
    (injective : Function.Injective f) (surjective : Function.Surjective f)
    (equivariant : ∀ g x, f (X.twoOrbitAction j g x) = X.twoOrbitAction j g (f x)) :
    X.IsEquivariantBijectionGraph i (X.DescentGraph h f) where
  leftTotal x := by
    obtain ⟨z, hz⟩ := X.twoOrbitBond_surjective h x
    exact ⟨X.twoOrbitBond h (f z), z, hz, rfl⟩
  leftUnique := by
    intro x y y' first second
    obtain ⟨z, hz, hy⟩ := first
    obtain ⟨z', hz', hy'⟩ := second
    have same := hz.trans hz'.symm
    obtain ⟨g, hg, hgz⟩ := (X.twoOrbitBond_eq_iff_kernelOrbit h z z').mp same
    have orbit : X.twoOrbitAction j g (f z) = f z' := (equivariant g z).symm.trans (congrArg f hgz)
    exact hy.symm.trans (((X.twoOrbitBond_eq_iff_kernelOrbit h (f z) (f z')).mpr
      ⟨g, hg, orbit⟩).trans hy')
  rightTotal y := by
    obtain ⟨z, hz⟩ := X.twoOrbitBond_surjective h y
    obtain ⟨w, hw⟩ := surjective z
    exact ⟨X.twoOrbitBond h w, w, rfl, (congrArg (X.twoOrbitBond h) hw).trans hz⟩
  rightUnique := by
    intro x x' y first second
    obtain ⟨z, hx, hz⟩ := first
    obtain ⟨z', hx', hz'⟩ := second
    have same := hz.trans hz'.symm
    obtain ⟨g, hg, orbit⟩ := (X.twoOrbitBond_eq_iff_kernelOrbit h (f z) (f z')).mp same
    have hgz : X.twoOrbitAction j g z = z' := injective ((equivariant g z).trans orbit)
    exact hx.symm.trans (((X.twoOrbitBond_eq_iff_kernelOrbit h z z').mpr ⟨g, hg, hgz⟩).trans hx')
  equivariant g := by
    rintro x y ⟨z, hx, hy⟩
    obtain ⟨k, hk⟩ := X.surjective h g
    refine ⟨X.twoOrbitAction j k z, ?_, ?_⟩
    · rw [X.twoOrbitBond_equivariant, hk, hx]
    · rw [equivariant, X.twoOrbitBond_equivariant, hk, hy]

/-- Any single-valued graph giving the indicated images agrees with descent. -/
theorem descent_iff {i j : I} (h : ord.le i j) (f : X.TwoOrbits j → X.TwoOrbits j)
    (r : X.TwoOrbits i → X.TwoOrbits i → Prop)
    (unique : ∀ {x y y'}, r x y → r x y' → y = y')
    (factors : ∀ z, r (X.twoOrbitBond h z) (X.twoOrbitBond h (f z))) (x y : X.TwoOrbits i) :
    X.DescentGraph h f x y ↔ r x y := by
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact factors z
  · intro hr
    obtain ⟨z, hz⟩ := X.twoOrbitBond_surjective h x
    exact ⟨z, hz, unique (hz ▸ factors z) hr⟩

/-- Given one local point, swap each group element with its translate of that point. -/
def SwapGraph (i : I) (a : X.points i) : X.TwoOrbits i → X.TwoOrbits i → Prop
  | .inl g, .inr x => (X.action i).act g a = x
  | .inr x, .inl g => (X.action i).act g a = x
  | _, _ => False

theorem swapGraph_symm (i : I) (a : X.points i) (x y : X.TwoOrbits i) :
    X.SwapGraph i a x y ↔ X.SwapGraph i a y x := by
  cases x <;> cases y <;> exact Iff.rfl

theorem swapGraph (i : I) (a : X.points i) : X.IsEquivariantBijectionGraph i (X.SwapGraph i a) := by
  have totalLeft (x : X.TwoOrbits i) : ∃ y, X.SwapGraph i a x y := by
    cases x with
    | inl g => exact ⟨.inr ((X.action i).act g a), rfl⟩
    | inr y =>
      obtain ⟨g, hg⟩ := (X.action i).transitive a y
      exact ⟨.inl g, hg⟩
  have uniqueLeft {x y z : X.TwoOrbits i} (hy : X.SwapGraph i a x y)
      (hz : X.SwapGraph i a x z) : y = z := by
    cases x <;> cases y <;> cases z
    all_goals first
      | exact False.elim hy
      | exact False.elim hz
      | exact congrArg Sum.inr (hy.symm.trans hz)
      | exact congrArg Sum.inl ((X.action i).free a (hy.trans hz.symm))
  refine ⟨totalLeft, uniqueLeft, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := totalLeft y
    exact ⟨x, (X.swapGraph_symm i a y x).mp hx⟩
  · intro x x' y hx hx'
    exact uniqueLeft ((X.swapGraph_symm i a x y).mp hx) ((X.swapGraph_symm i a x' y).mp hx')
  · intro k x y h
    cases x <;> cases y
    all_goals first
      | exact False.elim h
      | exact ((X.action i).mul_act _ _ _).trans (congrArg ((X.action i).act k) h)

theorem exists_swapGraph (i : I) :
    ∃ a : X.points i, X.IsEquivariantBijectionGraph i (X.SwapGraph i a) := by
  obtain ⟨a⟩ := X.inhabitedPoints i
  exact ⟨a, X.swapGraph i a⟩

end ACZoo.FiniteTorsors.TorsorSystem

#print axioms ACZoo.FiniteTorsors.TorsorSystem.twoOrbitBond_eq_iff_kernelOrbit
#print axioms ACZoo.FiniteTorsors.TorsorSystem.descends
#print axioms ACZoo.FiniteTorsors.TorsorSystem.exists_swapGraph
