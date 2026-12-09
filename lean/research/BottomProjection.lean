import FiniteTorsors

/-!
# A least index for an inverse system of finite groups

The proof of `P ⇒ T` in §5 of the algebraic-closures supplement adjoins an
index carrying the two-element group to the automorphism inverse system.
This module checks the general augmentation and the compatible family
obtained by lifting a prescribed element at the new index.
-/

namespace ACZoo.FiniteTorsors

universe u v

namespace DirectedOrder

variable {I : Type u} (ord : DirectedOrder I)

def WithBottomLE : Option I → Option I → Prop
  | none, _ => True
  | some _, none => False
  | some i, some j => ord.le i j

def withBottom : DirectedOrder (Option I) where
  le := ord.WithBottomLE
  refl i := by cases i with | none => exact True.intro | some i => exact ord.refl i
  trans := by
    intro i j k hij hjk
    cases i with
    | none => exact True.intro
    | some i =>
        cases j with
        | none => exact False.elim hij
        | some j =>
            cases k with
            | none => exact False.elim hjk
            | some k => exact ord.trans hij hjk
  upper i j := by
    cases i with
    | none =>
        cases j with
        | none => exact ⟨none, True.intro, True.intro⟩
        | some j => exact ⟨some j, True.intro, ord.refl j⟩
    | some i =>
        cases j with
        | none => exact ⟨some i, ord.refl i, True.intro⟩
        | some j =>
            obtain ⟨k, hi, hj⟩ := ord.upper i j
            exact ⟨some k, hi, hj⟩

end DirectedOrder

namespace GroupSystem

variable {I : Type u} {ord : DirectedOrder I} {finiteType : Type v → Prop}
    (S : GroupSystem.{u, v} ord finiteType)
variable {B : Type v} (base : GroupData B)

private def bottomCarrier : Option I → Type v
  | none => B
  | some i => S.carrier i

private def bottomGroup : (i : Option I) → GroupData (bottomCarrier S (B := B) i)
  | none => base
  | some i => S.group i

variable (projection : ∀ i, Hom (S.group i) base)

private def bottomBond {i j : Option I} (h : ord.WithBottomLE i j) :
    Hom (bottomGroup S base j) (bottomGroup S base i) :=
  match i, j with
  | none, none => ⟨id, rfl, fun _ _ => rfl⟩
  | none, some j => projection j
  | some _, none => False.elim h
  | some _, some _ => S.bond h

/-- Adjoin a least index with compatible, surjective maps into its finite group. -/
def withBottom (baseFinite : finiteType B)
    (projectionOnto : ∀ i, Function.Surjective (projection i).map)
    (commute : ∀ ⦃i j⦄ (h : ord.le i j) x, (projection i).map ((S.bond h).map x) =
      (projection j).map x) : GroupSystem.{u, v} ord.withBottom finiteType where
  carrier := bottomCarrier S
  group := bottomGroup S base
  finite
    | none => baseFinite
    | some i => S.finite i
  bond := bottomBond S base projection
  bond_refl := by
    intro i x
    cases i with
    | none => rfl
    | some i => exact S.bond_refl i x
  bond_trans := by
    intro i j k hij hjk x
    cases i with
    | none =>
        cases j with
        | none => rfl
        | some j =>
            cases k with
            | none => exact False.elim hjk
            | some k => exact commute hjk x
    | some i =>
        cases j with
        | none => exact False.elim hij
        | some j =>
            cases k with
            | none => exact False.elim hjk
            | some k => exact S.bond_trans hij hjk x
  surjective := by
    intro i j h
    cases i with
    | none =>
        cases j with
        | none => exact fun x => ⟨x, rfl⟩
        | some j => exact projectionOnto j
    | some i =>
        cases j with
        | none => exact False.elim h
        | some j => exact S.surjective h

/-- Limit graphs on the augmented system restrict to graphs on the original
system whose values project to the prescribed base element. -/
theorem lift_graph_from_bottom (baseFinite : finiteType B)
    (projectionOnto : ∀ i, Function.Surjective (projection i).map)
    (commute : ∀ ⦃i j⦄ (h : ord.le i j) x, (projection i).map ((S.bond h).map x) =
      (projection j).map x) (a : B)
    (lifted : ∃ graph, (S.withBottom base projection baseFinite projectionOnto commute).IsLiftGraph
      (i₀ := none) (a := a) graph) :
    ∃ graph : (i : I) → S.carrier i → Prop,
      (∀ i, ∃ x, graph i x) ∧
      (∀ i x y, graph i x → graph i y → x = y) ∧
      (∀ i j (h : ord.le i j) x, graph j x → graph i ((S.bond h).map x)) ∧
      (∀ i x, graph i x → (projection i).map x = a) := by
  obtain ⟨graph, total, unique, compatible, atBottom⟩ := lifted
  refine ⟨fun i => graph (some i), fun i => total (some i), fun i => unique (some i),
    fun i j h => compatible (some i) (some j) h, ?_⟩
  intro i x hx
  exact unique none _ a (compatible none (some i) True.intro x hx) atBottom

end GroupSystem
end ACZoo.FiniteTorsors
