module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Bounding an independent family by its coordinate support

The finite-support estimate in §3 of Frederico Cançado's *Bases over one fixed field
and the axiom of choice* applies to any basis over a semiring satisfying the strong
rank condition.
-/

open Cardinal Module

variable {R M ι κ : Type*} [Semiring R] [StrongRankCondition R] [AddCommMonoid M] [Module R M]

/-- A linearly independent family supported on a common finite set of basis coordinates
has cardinality at most the size of that set. -/
public theorem LinearIndependent.cardinal_le_card_of_repr_support_subset
    {v : κ → M} (hv : LinearIndependent R v) (b : Basis ι R M) {s : Finset ι}
    (hs : ∀ i, (b.repr (v i)).support ⊆ s) : #κ ≤ s.card := by
  classical
  have h : Set.range v ≤ Submodule.span R (b '' (s : Set ι)) := by
    rintro _ ⟨i, rfl⟩
    exact b.mem_span_image.mpr (Finset.coe_subset.mpr (hs i))
  rw [← Finset.coe_image] at h
  simpa only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_image_of_injective _ b.injective]
    using linearIndependent_le_span' v hv _ h

/-- A single fiber of the coordinate-support map on an independent family contains
at most as many indices as there are coordinates in that support. -/
public theorem LinearIndependent.cardinal_fiber_repr_support_le
    {v : κ → M} (hv : LinearIndependent R v) (b : Basis ι R M) (s : Finset ι) :
    #{i : κ // (b.repr (v i)).support = s} ≤ s.card := by
  apply (hv.comp Subtype.val Subtype.val_injective).cardinal_le_card_of_repr_support_subset b
  intro i
  exact le_of_eq i.property
