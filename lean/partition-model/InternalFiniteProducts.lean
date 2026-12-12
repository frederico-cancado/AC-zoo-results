import InternalFinitePowerSet
import InternalFiniteUnions
import InternalFinitePastDependence

/-! Finite products and finite-subset families inside arbitrary models of ZF. -/

namespace OAI.PartitionConsistency.InternalFiniteProducts

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalFiniteRanges InternalFiniteUnions InternalFinitePowerSet
open InternalFinitePastDependence

variable {M : Type*} (E : M → M → Prop)

/-- A family of finite subsets of an internally finite set is itself finite. -/
theorem finite_subsets_of_finite (model : Models E ZF) {a family : M}
    (finite : Realize E ![a] finiteFormula)
    (subsets : ∀ s, E s family → ∀ x, E x s → E x a) :
    Realize E ![family] finiteFormula := by
  obtain ⟨p, hp⟩ := exists_powerSet E model a
  exact finite_of_subset E model (finite_powerSet E model finite hp)
    (fun s hs => (hp s).mpr (subsets s hs))

/-- The Cartesian product of two internally finite sets is internally finite. -/
theorem finite_cartesian (model : Models E ZF) {a b product : M}
    (finiteA : Realize E ![a] finiteFormula) (finiteB : Realize E ![b] finiteFormula)
    (cart : Realize E ![product, a, b] (cartesian 0 1 2)) :
    Realize E ![product] finiteFormula := by
  obtain ⟨u, hu⟩ := exists_binaryUnion E model a b
  obtain ⟨p, hp⟩ := exists_powerSet E model u
  obtain ⟨q, hq⟩ := exists_powerSet E model p
  have finiteU := finite_union E model finiteA finiteB hu
  have finiteP := finite_powerSet E model finiteU hp
  have finiteQ := finite_powerSet E model finiteP hq
  apply finite_of_subset E model finiteQ
  intro z hz
  obtain ⟨x, y, hx, hy, s, d, hs, hd, pair⟩ :=
    ((realize_cartesian E ![product, a, b] 0 1 2).mp cart z).mp hz
  have xs := (hu x).mpr (.inl hx)
  have ys := (hu y).mpr (.inr hy)
  have sing : E s p := (hp s).mpr fun t ht => ((hs t).mp ht).elim (· ▸ xs) (· ▸ xs)
  have doub : E d p := (hp d).mpr fun t ht => ((hd t).mp ht).elim (· ▸ xs) (· ▸ ys)
  exact (hq z).mpr fun t ht => ((pair t).mp ht).elim (· ▸ sing) (· ▸ doub)

/-- A bounded rectangle of the model's omega is internally finite. -/
theorem omega_rectangle_finite (model : Models E ZF) {w m n rectangle : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hm : E m w) (hn : E n w)
    (cart : Realize E ![rectangle, m, n] (cartesian 0 1 2)) :
    Realize E ![rectangle] finiteFormula :=
  finite_cartesian E model (omega_member_is_finite E model omegaSpec hm)
    (omega_member_is_finite E model omegaSpec hn) cart

/-- At a finite history, finite subsets paired with a bounded natural-number
coordinate form an internally finite set. -/
theorem finite_history_bounded_labels (model : Models E ZF) {w history finiteSets n labels : M}
    (omegaSpec : Realize E ![w] (omega 0)) (historyFinite : Realize E ![history] finiteFormula)
    (subsets : ∀ s, E s finiteSets → ∀ x, E x s → E x history) (hn : E n w)
    (cart : Realize E ![labels, finiteSets, n] (cartesian 0 1 2)) :
    Realize E ![labels] finiteFormula :=
  finite_cartesian E model (finite_subsets_of_finite E model historyFinite subsets)
    (omega_member_is_finite E model omegaSpec hn) cart

#print axioms finite_subsets_of_finite
#print axioms finite_cartesian
#print axioms omega_rectangle_finite
#print axioms finite_history_bounded_labels

end OAI.PartitionConsistency.InternalFiniteProducts
