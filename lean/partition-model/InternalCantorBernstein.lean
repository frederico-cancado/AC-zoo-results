import InternalCardinalMinima
import InternalPowerSets

/-!
# Cantor–Bernstein inside an arbitrary ZF model

Separation constructs the least subset of `a` containing the complement of
the range of `g : b → a` and closed under `g ∘ f`. A second Separation proves
the fixed-point equation for this subset. The bijection is `f` on the subset
and the inverse of `g` on its complement, assembled by Replacement.
-/

namespace OAI.PartitionConsistency.InternalCantorBernstein

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices
open InternalGraphOperations InternalFiniteRanges InternalCardinalMinima InternalPowerSets

variable {M : Type*} (E : M → M → Prop)

def ClosedSet (a b g h t : M) : Prop :=
  (∀ x, E x a → ¬ RangeAt E g b x → E x t) ∧
  ∀ x y, E x t → EdgeSpec E h x y → E y t

def closedSet {n : ℕ} (a b g h t : Fin n) : Formula n :=
  let roots : Formula 5 := .all (((Formula.mem 5 0).conj (rangeAt 2 1 5).neg).imp (Formula.mem 5 4))
  let step : Formula 5 := .all (.all (((Formula.mem 5 4).conj (edge 3 5 6)).imp (Formula.mem 6 4)))
  rename ![a, b, g, h, t] (roots.conj step)

theorem realize_closedSet {n : ℕ} (v : Fin n → M) (a b g h t : Fin n) :
    Realize E v (closedSet a b g h t) ↔ ClosedSet E (v a) (v b) (v g) (v h) (v t) := by
  simp only [closedSet, ClosedSet, Realize, realize_rename, realize_rangeAt, realize_edge, and_imp]
  rfl

def everyClosedSet : Formula 5 := .all (((subset 5 0).conj (closedSet 0 1 2 3 5)).imp (Formula.mem 4 5))

theorem realize_everyClosedSet (a b g h x : M) :
    Realize E (Fin.snoc ![a, b, g, h] x) everyClosedSet ↔
      ∀ t, (∀ y, E y t → E y a) → ClosedSet E a b g h t → E x t := by
  simp only [everyClosedSet, Realize, realize_subset, realize_closedSet, and_imp]
  rfl

def oneClosureStep : Formula 5 := (rangeAt 1 0 4).neg.disj (rangeAt 2 3 4)

theorem realize_oneClosureStep (b g h s x : M) : Realize E (Fin.snoc ![b, g, h, s] x) oneClosureStep ↔
    ¬ RangeAt E g b x ∨ RangeAt E h s x := by
  simp only [oneClosureStep, Realize, realize_rangeAt]
  rfl

theorem exists_bernsteinSet (model : Models E ZF) {a b g h : M}
    (mapsH : Realize E ![h, a, a] (mapsTo 0 1 2)) :
    ∃ s, (∀ x, E x s → E x a) ∧ ClosedSet E a b g h s ∧
      ∀ x, E x s → RangeAt E h s x ∨ ¬ RangeAt E g b x := by
  obtain ⟨s, spec⟩ := (realize_separation E everyClosedSet).mp
    (model _ (IsZFAxiom.separation everyClosedSet)) ![a, b, g, h] a
  have member (x : M) : E x s ↔ E x a ∧ ∀ t, (∀ y, E y t → E y a) → ClosedSet E a b g h t → E x t :=
    (spec x).trans (and_congr_right fun _ => realize_everyClosedSet E a b g h x)
  have inside (x : M) (hx : E x s) : E x a := ((member x).mp hx).1
  have into := (realize_mapsTo E ![h, a, a] 0 1 2).mp mapsH
  have closed : ClosedSet E a b g h s := by
    constructor
    · intro x hx root
      exact (member x).mpr ⟨hx, fun t _ ht => ht.1 x hx root⟩
    · intro x y hx step
      obtain ⟨hxA, inherits⟩ := (member x).mp hx
      exact (member y).mpr ⟨into.2 x y hxA step, fun t sub ht => ht.2 x y (inherits t sub ht) step⟩
  obtain ⟨t, specT⟩ := (realize_separation E oneClosureStep).mp
    (model _ (IsZFAxiom.separation oneClosureStep)) ![b, g, h, s] a
  have memberT (x : M) : E x t ↔ E x a ∧ (¬ RangeAt E g b x ∨ RangeAt E h s x) :=
    (specT x).trans (and_congr_right fun _ => realize_oneClosureStep E b g h s x)
  have tInside (x : M) (hx : E x t) : E x a := ((memberT x).mp hx).1
  have sub (x : M) (hx : E x t) : E x s := by
    obtain ⟨hxA, root | ⟨y, hyS, edgeH⟩⟩ := (memberT x).mp hx
    · exact closed.1 x hxA root
    · exact closed.2 y x hyS edgeH
  have closedT : ClosedSet E a b g h t := by
    constructor
    · exact fun x hx root => (memberT x).mpr ⟨hx, .inl root⟩
    · exact fun x y hx step => (memberT y).mpr ⟨into.2 x y (tInside x hx) step, .inr ⟨x, sub x hx, step⟩⟩
  refine ⟨s, inside, closed, ?_⟩
  intro x hx
  have hxT := ((member x).mp hx).2 t tInside closedT
  exact (((memberT x).mp hxT).2).symm

def bernsteinEdge : Formula 5 := ((Formula.mem 3 2).conj (edge 0 3 4)).disj
  ((Formula.mem 3 2).neg.conj (edge 1 4 3))

theorem realize_bernsteinEdge (f g s x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, g, s] x) y) bernsteinEdge ↔
      (E x s ∧ EdgeSpec E f x y) ∨ (¬ E x s ∧ EdgeSpec E g y x) := by
  simp only [bernsteinEdge, Realize, realize_edge]
  rfl

theorem exists_bijection_of_mutual_injections (model : Models E ZF) {a b f g : M}
    (forward : Realize E ![f, a, b] (injection 0 1 2))
    (backward : Realize E ![g, b, a] (injection 0 1 2)) :
    ∃ k, Realize E ![k, a, b] (injection 0 1 2) ∧ Realize E ![k, a, b] (surjection 0 1 2) := by
  classical
  have injF := (realize_injection E ![f, a, b] 0 1 2).mp forward
  have injG := (realize_injection E ![g, b, a] 0 1 2).mp backward
  have mapsF := (realize_mapsTo E ![f, a, b] 0 1 2).mp injF.1
  have mapsG := (realize_mapsTo E ![g, b, a] 0 1 2).mp injG.1
  have funcF := (realize_functionOn E ![f, a] 0 1).mp mapsF.1
  have funcG := (realize_functionOn E ![g, b] 0 1).mp mapsG.1
  have domainG (y x : M) (gyx : EdgeSpec E g y x) : E y b := by
    obtain ⟨pair, hPair, repr⟩ := gyx
    obtain ⟨d, hd, t, repr'⟩ := funcG.1 pair hPair
    obtain ⟨eq, _⟩ := orderedPair_injective E repr' repr
    exact eq ▸ hd
  obtain ⟨h, hMap, hEdges⟩ := exists_composition E model injF.1 injG.1
  obtain ⟨s, inside, closed, fixed⟩ := exists_bernsteinSet E model (b := b) (g := g) hMap
  have total (x : M) (hx : E x a) : ∃! y,
      Realize E (Fin.snoc (Fin.snoc ![f, g, s] x) y) bernsteinEdge := by
    by_cases hxS : E x s
    · obtain ⟨y, val, unique⟩ := funcF.2 x hx
      refine ⟨y, (realize_bernsteinEdge E f g s x y).mpr (.inl ⟨hxS, val⟩), fun z hz => ?_⟩
      rcases (realize_bernsteinEdge E f g s x z).mp hz with yes | no
      · exact unique z yes.2
      · exact (no.1 hxS).elim
    · have root : ¬ ¬ RangeAt E g b x := fun absent => hxS (closed.1 x hx absent)
      obtain ⟨y, hyB, val⟩ := not_not.mp root
      refine ⟨y, (realize_bernsteinEdge E f g s x y).mpr (.inr ⟨hxS, val⟩), fun z hz => ?_⟩
      rcases (realize_bernsteinEdge E f g s x z).mp hz with yes | no
      · exact (hxS yes.1).elim
      · exact injG.2 z y x (domainG z x no.2) hyB no.2 val
  obtain ⟨k, graph, edges⟩ := exists_functionGraph E model bernsteinEdge ![f, g, s] a total
  have edge' (x y : M) : EdgeSpec E k x y ↔ E x a ∧
      ((E x s ∧ EdgeSpec E f x y) ∨ (¬ E x s ∧ EdgeSpec E g y x)) :=
    (realize_edge E ![k, x, y] 0 1 2).symm.trans ((edges x y).trans
      (and_congr_right fun _ => realize_bernsteinEdge E f g s x y))
  have maps : Realize E ![k, a, b] (mapsTo 0 1 2) := (realize_mapsTo E ![k, a, b] 0 1 2).mpr
    ⟨graph, fun x y hx hxy => ((edge' x y).mp hxy).2.elim
      (fun yes => mapsF.2 x y hx yes.2) (fun no => domainG y x no.2)⟩
  refine ⟨k, (realize_injection E ![k, a, b] 0 1 2).mpr ⟨maps, ?_⟩,
    (realize_surjection E ![k, a, b] 0 1 2).mpr ⟨maps, ?_⟩⟩
  · intro x z y hx hz hxy hzy
    rcases ((edge' x y).mp hxy).2 with xS | xOutside <;> rcases ((edge' z y).mp hzy).2 with zS | zOutside
    · exact injF.2 x z y hx hz xS.2 zS.2
    · exact (zOutside.1 (closed.2 x z xS.1 ((hEdges x z).mpr ⟨hx, y, xS.2, zOutside.2⟩))).elim
    · exact (xOutside.1 (closed.2 z x zS.1 ((hEdges z x).mpr ⟨hz, y, zS.2, xOutside.2⟩))).elim
    · obtain ⟨v, _, unique⟩ := funcG.2 y (domainG y x xOutside.2)
      exact (unique x xOutside.2).trans (unique z zOutside.2).symm
  · intro y hy
    obtain ⟨x, val, _⟩ := funcG.2 y hy
    have hx := mapsG.2 y x hy val
    by_cases hxS : E x s
    · obtain ⟨z, hz, hzx⟩ := (fixed x hxS).resolve_right (fun absent => absent ⟨y, hy, val⟩)
      obtain ⟨hzA, y', fzy, gYx⟩ := (hEdges z x).mp hzx
      have same : y' = y := injG.2 y' y x (domainG y' x gYx) hy gYx val
      exact ⟨z, hzA, (edge' z y).mpr ⟨hzA, .inl ⟨hz, same ▸ fzy⟩⟩⟩
    · exact ⟨x, hx, (edge' x y).mpr ⟨hx, .inr ⟨hxS, val⟩⟩⟩

theorem mutual_injections_iff_bijection (model : Models E ZF) {a b : M} :
    (Injects E a b ∧ Injects E b a) ↔ Equinumerous E a b := by
  constructor
  · rintro ⟨⟨_, inj⟩, ⟨_, reverse⟩⟩
    exact exists_bijection_of_mutual_injections E model inj reverse
  · rintro ⟨k, inj, onto⟩
    obtain ⟨g, reverse, _, _⟩ := exists_inverse_bijection E model inj onto
    exact ⟨⟨k, inj⟩, ⟨g, reverse⟩⟩

def cantorBernstein : Sentence := .all (.all (((embeds 0 1).conj (embeds 1 0)).imp (equinumerous 0 1)))

theorem realize_cantorBernstein (model : Models E ZF) : Realize E Fin.elim0 cantorBernstein := by
  intro a b h
  let v : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 a) b
  exact (realize_equinumerous E v 0 1).mpr ((mutual_injections_iff_bijection E model).mp
    ⟨(realize_embeds E v 0 1).mp h.1, (realize_embeds E v 1 0).mp h.2⟩)

end OAI.PartitionConsistency.InternalCantorBernstein
