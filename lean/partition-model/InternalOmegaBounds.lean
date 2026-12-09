import InternalFinitePreimages

/-!
# Bounds for finite internal families of natural numbers

The model's omega is an ordinal, and an internal map into omega from any of
its members has bounded image. The bound follows by induction on the model's
natural-number domain, even when that domain is externally nonstandard.
-/

namespace OAI.PartitionConsistency.InternalOmegaBounds

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalFiniteSets InternalOmegaInduction InternalFinitePreimages
open InternalOrdinalOrder InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)

theorem omega_is_ordinal (model : Models E ZF) {w : M} (hW : Realize E ![w] (omega 0)) :
    Realize E ![w] (ordinal 0) := by
  have subsetOfOmega (x : M) (hx : E x w) : ∀ y, E y x → E y w := by
    let φ : Formula 2 := subset 1 0
    have meaning (t : M) : Realize E (Fin.snoc ![w] t) φ ↔ ∀ y, E y t → E y w :=
      realize_subset E (Fin.snoc ![w] t) 1 0
    refine (meaning x).mp (omega_induction E model hW φ ![w] ?_ ?_ x hx)
    · exact fun z _ hz => (meaning z).mpr fun y hy => (hz y hy).elim
    · intro i j hi _ succ ih
      exact (meaning j).mpr fun y hy => ((succ y).mp hy).elim ((meaning i).mp ih y) (fun eq => eq.symm ▸ hi)
  refine ordinal_of_transitive_linear E model ((realize_transitiveSet E ![w] 0).mpr
    fun x y hx hy => subsetOfOmega x hx y hy) ?_
  exact (realize_membershipLinear E ![w] 0).mpr
    ⟨fun x _ => mem_irrefl E model x,
      fun x y z _ _ hz hxy hyz => ordinal_transitive E (ordinal_of_omega_mem E model hW hz) hyz hxy,
      fun x y hx hy => ordinal_trichotomy E model (ordinal_of_omega_mem E model hW hx)
        (ordinal_of_omega_mem E model hW hy)⟩

def boundedMaps : Formula 2 := .all ((mapsTo 2 1 0).imp
  (.ex ((Formula.mem 3 0).conj (.all ((Formula.mem 4 1).imp
    (.all ((edge 2 4 5).imp (Formula.mem 5 3))))))))

theorem realize_boundedMaps (w n : M) : Realize E (Fin.snoc ![w] n) boundedMaps ↔
    ∀ f, Realize E ![f, n, w] (mapsTo 0 1 2) →
      ∃ j, E j w ∧ ∀ i x, E i n → EdgeSpec E f i x → E x j := by
  simp only [boundedMaps, Realize, realize_edge]
  apply forall_congr'
  intro f
  refine imp_congr ((realize_mapsTo E _ 2 1 0).trans (realize_mapsTo E ![f, n, w] 0 1 2).symm) ?_
  constructor <;> intro h <;> obtain ⟨j, hj, bounds⟩ := h <;> exact ⟨j, hj, fun i x hi edge => bounds i hi x edge⟩

theorem exists_bound_for_omegaMap (model : Models E ZF) {w n f : M}
    (hW : Realize E ![w] (omega 0)) (hn : E n w) (hf : Realize E ![f, n, w] (mapsTo 0 1 2)) :
    ∃ j, E j w ∧ ∀ i x, E i n → EdgeSpec E f i x → E x j := by
  have hInd := ((realize_omega E ![w] 0).mp hW).1
  have hOrdinal := omega_is_ordinal E model hW
  have claim := omega_induction E model hW boundedMaps ![w] (by
    intro z hz empty
    exact (realize_boundedMaps E w z).mpr fun _ _ => ⟨z, hz, fun i _ hi => (empty i hi).elim⟩) (by
    intro i j hi _ succ ih
    apply (realize_boundedMaps E w j).mpr
    intro g maps
    have hg := (realize_mapsTo E ![g, j, w] 0 1 2).mp maps
    obtain ⟨smaller, graph, edges⟩ := exists_graphRestriction E model hg.1
      (fun x hx => (succ x).mpr (.inl hx))
    have hmaps : Realize E ![smaller, i, w] (mapsTo 0 1 2) :=
      (realize_mapsTo E ![smaller, i, w] 0 1 2).mpr ⟨graph, fun x y hx h =>
        hg.2 x y ((succ x).mpr (.inl hx)) ((edges x y).mp h).2⟩
    obtain ⟨k, hk, bounds⟩ := (realize_boundedMaps E w i).mp ih smaller hmaps
    have hiJ := (succ i).mpr (.inr rfl)
    obtain ⟨y, val, single⟩ := ((realize_functionOn E ![g, j] 0 1).mp hg.1).2 i hiJ
    have hy := hg.2 i y hiJ val
    have common : ∃ a, E a w ∧ E y a ∧ E k a := by
      rcases ordinal_comparable E ![w] 0 hOrdinal hy hk with eq | lt | gt
      · obtain ⟨a, ha, h⟩ := hInd.2 k hk
        exact ⟨a, ha, (h y).mpr (.inr eq), (h k).mpr (.inr rfl)⟩
      · obtain ⟨a, ha, h⟩ := hInd.2 k hk
        exact ⟨a, ha, (h y).mpr (.inl lt), (h k).mpr (.inr rfl)⟩
      · obtain ⟨a, ha, h⟩ := hInd.2 y hy
        exact ⟨a, ha, (h y).mpr (.inr rfl), (h k).mpr (.inl gt)⟩
    obtain ⟨a, ha, hya, hka⟩ := common
    refine ⟨a, ha, fun x z hx edge => ?_⟩
    rcases (succ x).mp hx with old | latest
    · exact ordinal_transitive E (ordinal_of_omega_mem E model hW ha) hka
        (bounds x z old ((edges x z).mpr ⟨old, edge⟩))
    · subst x
      exact (single z edge).symm ▸ hya)
  exact (realize_boundedMaps E w n).mp (claim n hn) f hf

end OAI.PartitionConsistency.InternalOmegaBounds
