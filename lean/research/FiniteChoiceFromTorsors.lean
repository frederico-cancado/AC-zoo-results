import FiniteTorsors

/-!
# Choosing from finite sets by torsor compactness

This follows the finite-choice part of the proof of `thm:torsors` in §5 of
Frederico Cançado's [*Algebraic closures: existence without uniqueness* technical supplement]
(https://github.com/frederico-cancado/AC-zoo-results/blob/0d56c311f6885c604b1e9357de0648da77491696/articles/2026-10-14-algebraic-closures/algebraic_closures_supplement.tex#L200-L207)
(2026-10-15.1). Finite lists represent finite supports with the order given by
inclusion of their members. Equality of indices is supplied as data.
-/

namespace ACZoo.FiniteTorsors

universe u v w

namespace FinitelyEncoded

theorem ofInjective {A : Type u} {B : Type v} (f : A → B)
    (inj : Function.Injective f) (finite : FinitelyEncoded B) : FinitelyEncoded A := by
  obtain ⟨n, code, hcode⟩ := finite
  exact ⟨n, fun x => code (f x), fun {_ _} eq => inj (hcode eq)⟩

private def pairCode {n m : Nat} (x : Fin n) (y : Fin m) : Fin (m * n) :=
  ⟨m * x.val + y.val, by
    calc
      m * x.val + y.val < m * x.val + m := Nat.add_lt_add_left y.isLt _
      _ = m * (x.val + 1) := (Nat.mul_succ _ _).symm
      _ ≤ m * n := Nat.mul_le_mul_left _ x.isLt⟩

theorem prod {A : Type u} {B : Type v} (finiteA : FinitelyEncoded A)
    (finiteB : FinitelyEncoded B) : FinitelyEncoded (A × B) := by
  obtain ⟨n, a, ha⟩ := finiteA
  obtain ⟨m, b, hb⟩ := finiteB
  refine ⟨m * n, fun x => pairCode (a x.1) (b x.2), ?_⟩
  intro x y h
  have hn := congrArg Fin.val h
  have hm : 0 < m := Nat.zero_lt_of_lt (b x.2).isLt
  apply Prod.ext
  · apply ha
    apply Fin.ext
    have hdiv := congrArg (fun k => k / m) hn
    simpa only [pairCode, Nat.mul_add_div hm, Nat.div_eq_of_lt (b x.2).isLt,
      Nat.div_eq_of_lt (b y.2).isLt, Nat.add_zero] using hdiv
  · apply hb
    apply Fin.ext
    have hmod := congrArg (fun k => k % m) hn
    simpa only [pairCode, Nat.mul_add_mod, Nat.mod_eq_of_lt (b x.2).isLt,
      Nat.mod_eq_of_lt (b y.2).isLt] using hmod

theorem piFin (n : Nat) (A : Fin n → Type u) (finite : ∀ i, FinitelyEncoded (A i)) :
    FinitelyEncoded ((i : Fin n) → A i) := by
  induction n with
  | zero =>
    exact ⟨1, fun _ => 0, fun {x y} _ => funext (fun i => Fin.elim0 i)⟩
  | succ n ih =>
    let f (x : (i : Fin (n + 1)) → A i) := (x 0, fun i : Fin n => x i.succ)
    refine ofInjective f ?_ ((finite 0).prod (ih (fun i => A i.succ) (fun i => finite i.succ)))
    intro x y eq
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact congrArg Prod.fst eq
    · exact congrArg (fun z => z.2 j) eq

abbrev OnList {I : Type u} (A : I → Type v) (L : List I) := (i : I) → i ∈ L → A i

theorem onList {I : Type u} (A : I → Type v) (finite : ∀ i, FinitelyEncoded (A i))
    (L : List I) : FinitelyEncoded (OnList A L) := by
  induction L with
  | nil =>
    exact ⟨1, fun _ => 0, fun {_ _} _ => funext (fun _ => funext (fun h => nomatch h))⟩
  | cons i L ih =>
    let f (x : OnList A (i :: L)) := (x i List.mem_cons_self,
      fun j hj => x j (List.mem_cons_of_mem i hj))
    refine ofInjective f ?_ ((finite i).prod ih)
    intro x y eq
    funext j hj
    rcases List.mem_cons.mp hj with rfl | hjL
    · exact congrArg Prod.fst eq
    · exact congrArg (fun z => z.2 j hjL) eq

end FinitelyEncoded

open FinitelyEncoded (OnList)

/-- An enumeration or permutation with its inverse supplied. -/
structure Bijection (A : Type u) (B : Type v) where
  map : A → B
  inv : B → A
  inv_map (x : A) : inv (map x) = x
  map_inv (y : B) : map (inv y) = y

namespace Bijection

variable {A : Type u} {B : Type v} {C : Type w}

theorem map_injective (f : Bijection A B) : Function.Injective f.map :=
  fun {x y} h => (f.inv_map x).symm.trans ((congrArg f.inv h).trans (f.inv_map y))

theorem ext {f g : Bijection A B} (h : ∀ x, f.map x = g.map x) : f = g := by
  have inverseEq : ∀ y, f.inv y = g.inv y := fun y => f.map_injective
    ((f.map_inv y).trans (((h (g.inv y)).trans (g.map_inv y)).symm))
  cases f with
  | mk f fi hl hr =>
    cases g with
    | mk g gi gl gr =>
      have same : f = g := funext h
      have sameInv : fi = gi := funext inverseEq
      cases same
      cases sameInv
      rfl

def identity (A : Type u) : Bijection A A := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def compose (g : Bijection B C) (f : Bijection A B) : Bijection A C where
  map x := g.map (f.map x)
  inv y := f.inv (g.inv y)
  inv_map x := by rw [g.inv_map, f.inv_map]
  map_inv y := by rw [f.map_inv, g.map_inv]

def reverse (f : Bijection A B) : Bijection B A := ⟨f.inv, f.map, f.map_inv, f.inv_map⟩

def permutationGroup (A : Type u) : GroupData (Bijection A A) where
  mul := compose
  one := identity A
  inv := reverse
  mul_assoc _ _ _ := ext (fun _ => rfl)
  one_mul _ := ext (fun _ => rfl)
  mul_one _ := ext (fun _ => rfl)
  inv_mul f := ext f.inv_map
  mul_inv f := ext f.map_inv

def enumerationAction : RegularAction (permutationGroup A) (Bijection A B) where
  act σ x := x.compose σ.reverse
  one_act _ := ext (fun _ => rfl)
  mul_act _ _ _ := ext (fun _ => rfl)
  transitive x y := by
    refine ⟨y.reverse.compose x, ext ?_⟩
    intro a
    exact x.map_inv (y.map a)
  free x {g h} eq := by
    have sameInv : g.reverse = h.reverse := ext fun a => x.map_injective
      (congrArg (fun b : Bijection A B => b.map a) eq)
    exact congrArg reverse sameInv

theorem finDomain_finite {n : Nat} (finiteB : FinitelyEncoded B) :
    FinitelyEncoded (Bijection (Fin n) B) :=
  FinitelyEncoded.ofInjective Bijection.map (fun {_ _} eq => ext (fun a => congrFun eq a))
    (FinitelyEncoded.piFin n (fun _ => B) (fun _ => finiteB))

theorem finCodomain_finite {n : Nat} (enum : Bijection (Fin n) B) : FinitelyEncoded B :=
  ⟨n, enum.inv, enum.reverse.map_injective⟩

end Bijection

namespace FiniteChoice

variable {I : Type u} [DecidableEq I]

def listOrder (I : Type u) : DirectedOrder (List I) where
  le L M := ∀ i, i ∈ L → i ∈ M
  refl _ _ h := h
  trans h k i hi := k i (h i hi)
  upper L M := ⟨L ++ M, fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_right _ h⟩

private def restrict {A : I → Type v} {L M : List I} (h : (listOrder I).le L M)
    (x : OnList A M) : OnList A L :=
  fun i hi => x i (h i hi)

private theorem restrict_surjective {A : I → Type v} {L M : List I}
    (h : (listOrder I).le L M) (inhabited : Nonempty (OnList A M)) :
    Function.Surjective (restrict h : OnList A M → OnList A L) := by
  intro x
  obtain ⟨fallback⟩ := inhabited
  let extend (i : I) (hi : i ∈ M) := if hip : i ∈ L then x i hip else fallback i hi
  exact ⟨extend, funext (fun i => funext (fun hi => dite_eq_left hi))⟩

private theorem onList_nonempty {A : I → Type v} (element : ∀ i, Nonempty (A i))
    (L : List I) : Nonempty (OnList A L) := by
  induction L with
  | nil => exact ⟨fun _ h => nomatch h⟩
  | cons i L ih =>
    obtain ⟨x⟩ := element i
    obtain ⟨xs⟩ := ih
    refine ⟨fun j hj => ?_⟩
    by_cases eq : j = i
    · subst j
      exact x
    · exact xs j ((List.mem_cons.mp hj).resolve_left eq)

variable (A : I → Type u) (n : I → Nat)

abbrev Perms := fun i : I => Bijection (Fin (n i)) (Fin (n i))

abbrev Enums := fun i : I => Bijection (Fin (n i)) (A i)

private def stageGroup (L : List I) : GroupData (OnList (Perms n) L) where
  mul x y i hi := (Bijection.permutationGroup _).mul (x i hi) (y i hi)
  one i _ := (Bijection.permutationGroup (Fin (n i))).one
  inv x i hi := (Bijection.permutationGroup _).inv (x i hi)
  mul_assoc _ _ _ := funext fun _ => funext fun _ => (Bijection.permutationGroup _).mul_assoc _ _ _
  one_mul _ := funext fun _ => funext fun _ => (Bijection.permutationGroup _).one_mul _
  mul_one _ := funext fun _ => funext fun _ => (Bijection.permutationGroup _).mul_one _
  inv_mul _ := funext fun _ => funext fun _ => (Bijection.permutationGroup _).inv_mul _
  mul_inv _ := funext fun _ => funext fun _ => (Bijection.permutationGroup _).mul_inv _

private def stageAction (L : List I) : RegularAction (stageGroup n L) (OnList (Enums A n) L) where
  act g x i hi := Bijection.enumerationAction.act (g i hi) (x i hi)
  one_act x := funext fun i => funext fun hi => Bijection.enumerationAction.one_act (x i hi)
  mul_act g h x := funext fun i => funext fun hi => Bijection.enumerationAction.mul_act (g i hi) (h i hi) (x i hi)
  transitive x y := by
    refine ⟨fun i hi => (y i hi).reverse.compose (x i hi), funext (fun i => funext (fun hi => ?_))⟩
    exact Bijection.ext fun a => (x i hi).map_inv ((y i hi).map a)
  free x {g h} eq := by
    funext i hi
    apply Bijection.enumerationAction.free (x i hi)
    exact congrArg (fun z => z i hi) eq

/-- Finite products of enumeration torsors on supports ordered by inclusion. -/
def enumerationSystem (available : ∀ i, Nonempty (Enums A n i)) :
    TorsorSystem (listOrder I) where
  carrier L := OnList (Perms n) L
  group := stageGroup n
  finite L := FinitelyEncoded.onList (Perms n)
    (fun i => Bijection.finDomain_finite ⟨n i, id, fun {_ _} h => h⟩) L
  bond h := ⟨restrict h, rfl, fun _ _ => rfl⟩
  bond_refl _ _ := rfl
  bond_trans _ _ _ := rfl
  surjective h := restrict_surjective h ⟨(stageGroup n _).one⟩
  points L := OnList (Enums A n) L
  finitePoints L := FinitelyEncoded.onList (Enums A n) (fun i => by
    obtain ⟨enum⟩ := available i
    exact Bijection.finDomain_finite (Bijection.finCodomain_finite enum)) L
  inhabitedPoints := onList_nonempty available
  action := stageAction A n
  restrict := restrict
  restrict_refl _ _ := rfl
  restrict_trans _ _ _ := rfl
  restrict_surjective h := restrict_surjective h (onList_nonempty available _)
  equivariant _ _ _ := rfl

/-- From a coherent point, read each first element at its singleton support. -/
theorem finite_choice_of_torsor_compactness
    (positive : ∀ i, 0 < n i)
    (available : ∀ i, Nonempty (Enums A n i))
    (compact : ∀ X : TorsorSystem.{u, u} (listOrder I), X.HasPoint) :
    Nonempty ((i : I) → A i) := by
  obtain ⟨x, _⟩ := compact (enumerationSystem A n available)
  exact ⟨fun i => (x [i] i List.mem_cons_self).map ⟨0, positive i⟩⟩

end FiniteChoice

end ACZoo.FiniteTorsors

#print axioms ACZoo.FiniteTorsors.FiniteChoice.enumerationSystem
#print axioms ACZoo.FiniteTorsors.FiniteChoice.finite_choice_of_torsor_compactness
