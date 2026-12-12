/-
Adapted from Frederico Cançado’s AC ZOO archive: lean/linear-algebra/FixedFieldSupportRank.lean
Repository: https://github.com/frederico-cancado/AC-zoo-results
Source revision: 9c014f843f3ed467e6e704ec64581d160e37fcd2
Source material is licensed CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
The source formalization was developed with Codex assistance. This adaptation changes
module paths and namespaces, and removes in-source axiom reports for package tooling.
-/

module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Finsupp.Supported


/-!
# Bounding basis classes with a common support

This checks the finiteness and size bound used to group basis vectors by their
exact supports in §3 of Frederico Cançado's *Bases over one fixed field and
the axiom of choice* (7 December 2026). It uses Mathlib's ambient metatheory.
-/

@[expose] public section

namespace Papers.cancado_fixed_field_bases

namespace ACZoo.FixedFieldLinear

universe u v w

private theorem basis_independent_in_ambient {R : Type u} {M : Type v} {C : Type w}
    [Ring R] [AddCommGroup M] [Module R M] {W : Submodule R M}
    (basis : Module.Basis C R W) : LinearIndependent R (W.subtype ∘ basis) :=
  basis.linearIndependent.map' W.subtype (Submodule.ker_subtype W)

/-- An independent family of finitely supported vectors whose supports lie in
one finite set has size at most the cardinality of that set. -/
theorem independent_support_rank_bound {F : Type u} [Field F] {Y : Type v} {C : Type w}
    (vectors : C → Y →₀ F) (independent : LinearIndependent F vectors) (support : Finset Y)
    (supported : ∀ i, (vectors i).support ⊆ support) : Finite C ∧ Nat.card C ≤ support.card := by
  classical
  let e : Y → Y →₀ F := fun y => Finsupp.single y 1
  let generators := support.image e
  have contained : Set.range vectors ⊆ Submodule.span F (generators : Set (Y →₀ F)) := by
    change Set.range vectors ⊆ Submodule.span F (↑(support.image e) : Set (Y →₀ F))
    rw [Finset.coe_image]
    change Set.range vectors ⊆
      Submodule.span F ((fun y => Finsupp.single y (1 : F)) '' (support : Set Y))
    rw [← Finsupp.supported_eq_span_single]
    rintro _ ⟨i, rfl⟩
    exact (Finsupp.mem_supported F (vectors i)).mpr (Finset.coe_subset.mpr (supported i))
  have finite := independent.finite_of_le_span_finite vectors (generators : Set (Y →₀ F)) contained
  let _ : Finite C := finite
  let _ : Fintype C := Fintype.ofFinite C
  refine ⟨finite, ?_⟩
  rw [Nat.card_eq_fintype_card]
  have bound : Fintype.card C ≤ generators.card := by
    simpa only [Finset.coe_sort_coe, Fintype.card_coe] using
      linearIndependent_le_span_aux' vectors independent (generators : Set (Y →₀ F)) contained
  exact bound.trans Finset.card_image_le

/-- Every exact-support class of a basis has cardinality at most the size of
that support. -/
theorem exact_basis_support_rank_bound {F : Type u} [Field F] {Y : Type v} {C : Type w}
    {W : Submodule F (Y →₀ F)} (basis : Module.Basis C F W) (support : Finset Y) :
    let indices := {i : C // (basis i : Y →₀ F).support = support}
    Finite indices ∧ Nat.card indices ≤ support.card := by
  let indices := {i : C // (basis i : Y →₀ F).support = support}
  let vectors : indices → Y →₀ F := (W.subtype ∘ basis) ∘ Subtype.val
  have independent : LinearIndependent F vectors :=
    (basis_independent_in_ambient basis).comp Subtype.val Subtype.val_injective
  exact independent_support_rank_bound vectors independent support (fun i => by
    change (basis i.val : Y →₀ F).support ⊆ support
    rw [i.property])



end ACZoo.FixedFieldLinear

end Papers.cancado_fixed_field_bases
