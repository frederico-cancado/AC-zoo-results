module

public import FixedFieldProjectionLabels
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Ordinal bounds on finite labels

Section 2 of *Bases over one fixed field and the axiom of choice* uses the
Hartogs ordinal of the finite labels paired with natural numbers. A family
indexed by this ordinal cannot inject into the labels and ranks formed from
any earlier stage. These are typed statements in Mathlib's classical ambient
metatheory.
-/

@[expose] public section

namespace ACZoo.FixedFieldLinear

open Cardinal Ordinal

universe u

/-- Finite labels paired with natural numbers have cardinality `max #B ℵ₀`,
including when `B` is empty. -/
theorem finiteLabelCardinal (B : Type u) : #(Finset B × ℕ) = max #B ℵ₀ := by
  rw [mk_prod, Cardinal.lift_uzero, mk_nat, lift_aleph0,
    mul_eq_max_of_aleph0_le_right (mk_ne_zero_iff.mpr ⟨∅⟩) le_rfl]
  rcases finite_or_infinite B with finite | infinite
  · let _ := Fintype.ofFinite B
    rw [max_eq_right (lt_aleph0_of_finite (Finset B)).le,
      max_eq_right (lt_aleph0_of_finite B).le]
  · rw [mk_finset_of_infinite B]

/-- An earlier stage of an uncountable initial ordinal has too few finite
labels paired with natural numbers to code the full ordinal. -/
theorem no_finiteLabelEmbedding_of_lt_initial {ξ θ : Ordinal.{u}}
    (initial : θ.IsInitial) (uncountable : ω < θ) (earlier : ξ < θ) :
    ¬ Nonempty (θ.ToType ↪ Finset ξ.ToType × ℕ) := by
  have below : #(Finset ξ.ToType × ℕ) < #θ.ToType := by
    rw [finiteLabelCardinal, mk_toType, mk_toType, max_lt_iff, ← card_omega0]
    exact ⟨initial.card_lt_card.mpr earlier, initial.card_lt_card.mpr uncountable⟩
  exact fun embedding => below.not_ge ((le_def _ _).mpr embedding)

/-- The classical ordinal representative of the Hartogs number of the finite
labels of `A` paired with natural numbers. -/
noncomputable def finiteLabelHartogs (A : Type u) : Ordinal.{u} :=
  (Order.succ #(Finset A × ℕ)).ord

/-- Exactly the ordinals below the bound embed into the finite labels paired
with natural numbers. -/
theorem lt_finiteLabelHartogs_iff (A : Type u) (ξ : Ordinal.{u}) :
    ξ < finiteLabelHartogs A ↔ Nonempty (ξ.ToType ↪ Finset A × ℕ) := by
  rw [finiteLabelHartogs, lt_ord, Order.lt_succ_iff, ← mk_toType, le_def]

/-- No embedding exists at the Hartogs bound itself. -/
theorem finiteLabelHartogs_noEmbedding (A : Type u) :
    ¬ Nonempty ((finiteLabelHartogs A).ToType ↪ Finset A × ℕ) :=
  fun embedding => lt_irrefl _ ((lt_finiteLabelHartogs_iff A _).mpr embedding)

/-- The Hartogs bound is an uncountable initial ordinal. -/
theorem finiteLabelHartogs_initial (A : Type u) :
    (finiteLabelHartogs A).IsInitial ∧ ω < finiteLabelHartogs A := by
  refine ⟨isInitial_ord _, ?_⟩
  rw [finiteLabelHartogs, lt_ord, Order.lt_succ_iff, card_omega0, finiteLabelCardinal]
  exact le_max_right _ _

/-- At an earlier stage below the Hartogs bound, the projections of the long
family onto the union of the earlier blocks are linearly dependent. -/
theorem projectedFamily_dependent_of_lt_finiteLabelHartogs {A : Type u}
    {F C : Type*} [Field F] {ξ : Ordinal.{u}} (earlier : ξ < finiteLabelHartogs A)
    (blocks : ξ.ToType → Finset C) (vectors : (finiteLabelHartogs A).ToType → C →₀ F)
    [DecidablePred (fun c => ∃ b, c ∈ blocks b)] :
    ¬ LinearIndependent F (fun i => (vectors i).filter (fun c => ∃ b, c ∈ blocks b)) := by
  obtain ⟨initial, uncountable⟩ := finiteLabelHartogs_initial A
  exact projectedFamily_dependent_of_noEmbedding blocks vectors
    (no_finiteLabelEmbedding_of_lt_initial initial uncountable earlier)

/-- info: 'ACZoo.FixedFieldLinear.finiteLabelCardinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteLabelCardinal

/-- info: 'ACZoo.FixedFieldLinear.no_finiteLabelEmbedding_of_lt_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_finiteLabelEmbedding_of_lt_initial

/-- info: 'ACZoo.FixedFieldLinear.lt_finiteLabelHartogs_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lt_finiteLabelHartogs_iff

/-- info: 'ACZoo.FixedFieldLinear.finiteLabelHartogs_noEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteLabelHartogs_noEmbedding

/-- info: 'ACZoo.FixedFieldLinear.finiteLabelHartogs_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteLabelHartogs_initial

/-- info: 'ACZoo.FixedFieldLinear.projectedFamily_dependent_of_lt_finiteLabelHartogs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms projectedFamily_dependent_of_lt_finiteLabelHartogs

end ACZoo.FixedFieldLinear
