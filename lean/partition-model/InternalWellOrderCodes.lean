import InternalOrderTypes
import InternalPointedCollapse

/-!
# Internal well-order codes and their unique ordinal types

A binary relation is an internal set of ordered pairs. Its well-order
condition quantifies over internal subsets. The order isomorphism to an
ordinal is an internal graph, and its ordinal target is unique.
-/

namespace OAI.PartitionConsistency.InternalWellOrderCodes

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalBounds InternalOrderTypes InternalPointedCollapse InternalOrdinalOrder InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

structure WellOrderCode (domain rel : M) : Prop where
  irrefl : ∀ x, E x domain → ¬ EdgeSpec E rel x x
  trans : ∀ x y z, E x domain → E y domain → E z domain →
    EdgeSpec E rel x y → EdgeSpec E rel y z → EdgeSpec E rel x z
  total : ∀ x y, E x domain → E y domain → x = y ∨ EdgeSpec E rel x y ∨ EdgeSpec E rel y x
  minimum : ∀ s, (∀ x, E x s → E x domain) → (∃ x, E x s) →
    ∃ m, E m s ∧ ∀ w, E w s → ¬ EdgeSpec E rel w m

def wellOrderCode {n : ℕ} (domain rel : Fin n) : Formula n :=
  let irr : Formula 2 := .all ((Formula.mem 2 0).imp (edge 1 2 2).neg)
  let trans : Formula 2 := .all (.all (.all ((Formula.mem 2 0).imp ((Formula.mem 3 0).imp
    ((Formula.mem 4 0).imp ((edge 1 2 3).imp ((edge 1 3 4).imp (edge 1 2 4))))))))
  let total : Formula 2 := .all (.all ((Formula.mem 2 0).imp ((Formula.mem 3 0).imp
    ((Formula.equal 2 3).disj ((edge 1 2 3).disj (edge 1 3 2))))))
  let minimum : Formula 2 := .all ((subset 2 0).imp ((nonempty 2).imp
    (.ex ((Formula.mem 3 2).conj (.all ((Formula.mem 4 2).imp (edge 1 4 3).neg))))))
  rename ![domain, rel] (irr.conj (trans.conj (total.conj minimum)))

theorem realize_wellOrderCode {n : ℕ} (v : Fin n → M) (domain rel : Fin n) :
    Realize E v (wellOrderCode domain rel) ↔ WellOrderCode E (v domain) (v rel) := by
  simp only [wellOrderCode, Realize, realize_rename, realize_edge, realize_subset, realize_nonempty]
  constructor
  · rintro ⟨irr, trans, total, minimum⟩
    exact ⟨irr, trans, total, minimum⟩
  · intro h
    exact ⟨h.irrefl, h.trans, h.total, h.minimum⟩

/-- An isomorphism between the coded order and membership on the ordinal. -/
structure OrdinalPresentation (domain rel o f : M) : Prop where
  ordinal : Realize E ![o] (SetLanguage.ordinal 0)
  injection : Realize E ![f, domain, o] (SetLanguage.injection 0 1 2)
  surjection : Realize E ![f, domain, o] (SetLanguage.surjection 0 1 2)
  order : ∀ x y u v, E x domain → E y domain → EdgeSpec E f x u → EdgeSpec E f y v →
    (EdgeSpec E rel x y ↔ E u v)

private def ordinalOrderPreserved : Formula 4 :=
  .all (.all (.all (.all ((Formula.mem 4 0).imp
    ((Formula.mem 5 0).imp ((edge 3 4 6).imp ((edge 3 5 7).imp
      ((edge 1 4 5).iff (Formula.mem 6 7)))))))))

private theorem realize_ordinalOrderPreserved (v : Fin 4 → M) :
    Realize E v ordinalOrderPreserved ↔
      ∀ x y u t, E x (v 0) → E y (v 0) → EdgeSpec E (v 3) x u → EdgeSpec E (v 3) y t →
        (EdgeSpec E (v 1) x y ↔ E u t) := by
  simp only [ordinalOrderPreserved, Realize, realize_edge, ← iff_def]
  rfl

def ordinalPresentation {n : ℕ} (domain rel o f : Fin n) : Formula n :=
  rename ![domain, rel, o, f]
    ((ordinal 2).conj ((injection 3 0 2).conj ((surjection 3 0 2).conj ordinalOrderPreserved)))

theorem realize_ordinalPresentation {n : ℕ} (v : Fin n → M) (domain rel o f : Fin n) :
    Realize E v (ordinalPresentation domain rel o f) ↔
      OrdinalPresentation E (v domain) (v rel) (v o) (v f) := by
  let ctx := v ∘ ![domain, rel, o, f]
  have ordinalEq : Realize E ctx (ordinal 2) ↔ Realize E ![v o] (ordinal 0) := by
    have same : ctx ∘ ![(2 : Fin 4)] = ![v o] ∘ ![(0 : Fin 1)] := by
      funext i
      fin_cases i
      rfl
    simp only [ordinal, transitiveSet, membershipLinear, membershipWellFounded, Realize, realize_rename, same]
  have injEq : Realize E ctx (injection 3 0 2) ↔ Realize E ![v f, v domain, v o] (injection 0 1 2) :=
    (realize_injection E ctx 3 0 2).trans (realize_injection E ![v f, v domain, v o] 0 1 2).symm
  have surjEq : Realize E ctx (surjection 3 0 2) ↔ Realize E ![v f, v domain, v o] (surjection 0 1 2) :=
    (realize_surjection E ctx 3 0 2).trans (realize_surjection E ![v f, v domain, v o] 0 1 2).symm
  rw [ordinalPresentation, realize_rename]
  change (Realize E ctx (ordinal 2) ∧ Realize E ctx (injection 3 0 2) ∧
    Realize E ctx (surjection 3 0 2) ∧ Realize E ctx ordinalOrderPreserved) ↔ _
  rw [ordinalEq, injEq, surjEq, realize_ordinalOrderPreserved]
  exact ⟨fun ⟨ord, inj, surj, order⟩ => ⟨ord, inj, surj, order⟩,
    fun h => ⟨h.ordinal, h.injection, h.surjection, h.order⟩⟩

theorem exists_ordinalPresentation (model : Models E ZF) {domain rel : M}
    (h : WellOrderCode E domain rel) : ∃ o f, OrdinalPresentation E domain rel o f := by
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc ![rel] x) y) (edge 0 1 2) ↔ EdgeSpec E rel x y :=
    realize_edge E _ 0 1 2
  obtain ⟨o, f, ordinalO, injective, surjective, order⟩ := exists_orderType E model (d := domain)
    (edge 0 1 2) ![rel] meaning h.irrefl h.trans h.total h.minimum
  exact ⟨o, f, ordinalO, injective, surjective, order⟩

theorem wellOrder_of_ordinalPresentation (model : Models E ZF) {domain rel o f : M}
    (h : OrdinalPresentation E domain rel o f) : WellOrderCode E domain rel := by
  have inj := (realize_injection E ![f, domain, o] 0 1 2).mp h.injection
  have map := (realize_mapsTo E ![f, domain, o] 0 1 2).mp inj.1
  have values := (realize_functionOn E ![f, domain] 0 1).mp map.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx before
    obtain ⟨u, hu, _⟩ := values.2 x hx
    exact mem_irrefl E model u ((h.order x x u u hx hx hu hu).mp before)
  · intro x y z hx hy hz xy yz
    obtain ⟨u, hu, _⟩ := values.2 x hx
    obtain ⟨v, hv, _⟩ := values.2 y hy
    obtain ⟨w, hw, _⟩ := values.2 z hz
    have uv := (h.order x y u v hx hy hu hv).mp xy
    have vw := (h.order y z v w hy hz hv hw).mp yz
    have ordW := ordinal_of_mem E model h.ordinal (map.2 z w hz hw)
    exact (h.order x z u w hx hz hu hw).mpr (ordinal_transitive E ordW vw uv)
  · intro x y hx hy
    obtain ⟨u, hu, _⟩ := values.2 x hx
    obtain ⟨v, hv, _⟩ := values.2 y hy
    have ordU := ordinal_of_mem E model h.ordinal (map.2 x u hx hu)
    have ordV := ordinal_of_mem E model h.ordinal (map.2 y v hy hv)
    rcases ordinal_trichotomy E model ordU ordV with equal | before | after
    · exact .inl (inj.2 x y v hx hy (equal ▸ hu) hv)
    · exact .inr (.inl ((h.order x y u v hx hy hu hv).mpr before))
    · exact .inr (.inr ((h.order y x v u hy hx hv hu).mpr after))
  · intro s sub inhabited
    obtain ⟨range, rangeSpec⟩ := exists_image E model map.1 sub
    obtain ⟨x, hx⟩ := inhabited
    obtain ⟨u, hu, _⟩ := values.2 x (sub x hx)
    obtain ⟨m, hm, least⟩ := foundation_minimal E model
      ⟨u, (rangeSpec u).mpr ⟨x, hx, hu⟩⟩
    obtain ⟨a, ha, hValue⟩ := (rangeSpec m).mp hm
    refine ⟨a, ha, fun w hw smaller => ?_⟩
    obtain ⟨b, hB, _⟩ := values.2 w (sub w hw)
    exact least b ((rangeSpec b).mpr ⟨w, hw, hB⟩)
      ((h.order w a b m (sub w hw) (sub a ha) hB hValue).mp smaller)

theorem ordinalPresentation_unique (model : Models E ZF) {domain rel a b f g : M}
    (p : OrdinalPresentation E domain rel a f) (q : OrdinalPresentation E domain rel b g) : a = b := by
  have onto₁ := (realize_surjection E ![f, domain, a] 0 1 2).mp p.surjection
  have onto₂ := (realize_surjection E ![g, domain, b] 0 1 2).mp q.surjection
  have collapse {o h : M} (p : OrdinalPresentation E domain rel o h) (x u : M)
      (hx : E x domain) (hu : EdgeSpec E h x u) (z : M) :
      E z u ↔ ∃ y, E y domain ∧ EdgeSpec E rel y x ∧ EdgeSpec E h y z := by
    have onto := (realize_surjection E ![h, domain, o] 0 1 2).mp p.surjection
    constructor
    · intro hzu
      have inO := ordinal_transitive E p.ordinal ((realize_mapsTo E ![h, domain, o] 0 1 2).mp onto.1 |>.2 x u hx hu) hzu
      obtain ⟨y, hy, hz⟩ := onto.2 z inO
      exact ⟨y, hy, (p.order y x z u hy hx hz hu).mpr hzu, hz⟩
    · rintro ⟨y, hy, before, hz⟩
      exact (p.order y x z u hy hx hz hu).mp before
  have agrees := collapses_agree E model onto₁.1 onto₂.1 (EdgeSpec E rel) (collapse p) (collapse q)
  have fMap := (realize_mapsTo E ![f, domain, a] 0 1 2).mp onto₁.1
  have gMap := (realize_mapsTo E ![g, domain, b] 0 1 2).mp onto₂.1
  have fOn := (realize_functionOn E ![f, domain] 0 1).mp fMap.1
  have gOn := (realize_functionOn E ![g, domain] 0 1).mp gMap.1
  apply model_extensionality E model
  intro z
  constructor
  · intro hz
    obtain ⟨x, hx, hf⟩ := onto₁.2 z hz
    obtain ⟨w, hg, _⟩ := gOn.2 x hx
    exact (agrees x z w hx hf hg).symm ▸ gMap.2 x w hx hg
  · intro hz
    obtain ⟨x, hx, hg⟩ := onto₂.2 z hz
    obtain ⟨w, hf, _⟩ := fOn.2 x hx
    exact agrees x w z hx hf hg ▸ fMap.2 x w hx hf

end OAI.PartitionConsistency.InternalWellOrderCodes
