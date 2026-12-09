module

public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import FixedFieldExtensions

/-!
# A section from the augmentation-kernel retraction

The last paragraph of §3 of Frederico Cançado, *Bases over one fixed field
and the axiom of choice* (7 December 2026). This file uses the actual linear
push-forward on finitely supported functions. The kernel's extension property
is a hypothesis. The basis regrouping and representation of its new index
set in a powerset are separate steps of the manuscript.
-/

@[expose] public section

namespace ACZoo.FixedFieldLinear

open scoped BigOperators

universe u v w

variable (F : Type u) [Field F] {Y : Type v} {I : Type w}

/-- The linear map sending the basis vector at `y` to the basis vector at `p y`. -/
noncomputable def pushForward (p : Y → I) : (Y →₀ F) →ₗ[F] (I →₀ F) :=
  Finsupp.lmapDomain F F p

theorem pushForward_single (p : Y → I) (y : Y) (c : F) :
    pushForward F p (Finsupp.single y c) = Finsupp.single (p y) c :=
  Finsupp.mapDomain_single

/-- The subspace of vectors whose total coefficient in every fiber is zero. -/
noncomputable abbrev FiberKernel (p : Y → I) := LinearMap.ker (pushForward F p)

theorem exists_kernel_retraction (p : Y → I)
    (extension : HasExtensionsIn.{max u v,u,max u v} F (FiberKernel F p)) :
    ∃ R : (Y →₀ F) →ₗ[F] FiberKernel F p, ∀ x : FiberKernel F p, R x = x :=
  extension (Y →₀ F) (FiberKernel F p) LinearMap.id

/-- Subtract the kernel component from a coordinate basis vector. -/
noncomputable def correctedVector (p : Y → I) (R : (Y →₀ F) →ₗ[F] FiberKernel F p)
    (y : Y) : Y →₀ F :=
  Finsupp.single y 1 - (R (Finsupp.single y 1) : Y →₀ F)

theorem correctedVector_eq_of_same_fiber (p : Y → I) (R : (Y →₀ F) →ₗ[F] FiberKernel F p)
    (fixed : ∀ x : FiberKernel F p, R x = x) {y z : Y} (same : p y = p z) :
    correctedVector F p R y = correctedVector F p R z := by
  let iy : Y →₀ F := Finsupp.single y 1
  let iz : Y →₀ F := Finsupp.single z 1
  have pushes : pushForward F p iy = pushForward F p iz := by
    simp [iy, iz, pushForward_single, same]
  have difference_in_kernel : iy - iz ∈ FiberKernel F p := by
    change pushForward F p (iy - iz) = 0
    rw [map_sub, pushes, sub_self]
  have identity := congrArg Subtype.val (fixed ⟨iy - iz, difference_in_kernel⟩)
  change (R (iy - iz) : Y →₀ F) = iy - iz at identity
  rw [map_sub] at identity
  apply sub_eq_zero.mp
  change iy - (R iy : Y →₀ F) - (iz - (R iz : Y →₀ F)) = 0
  rw [sub_sub_sub_comm]
  change (iy - iz) - ((R iy - R iz : FiberKernel F p) : Y →₀ F) = 0
  rw [identity, sub_self]

theorem pushForward_correctedVector (p : Y → I) (R : (Y →₀ F) →ₗ[F] FiberKernel F p)
    (y : Y) : pushForward F p (correctedVector F p R y) = Finsupp.single (p y) 1 := by
  have kernel_zero : pushForward F p (R (Finsupp.single y 1)) = 0 :=
    (R (Finsupp.single y 1)).property
  rw [correctedVector, map_sub, kernel_zero, sub_zero, pushForward_single]

/-- The coefficients of the corrected vector in its own fiber sum to one. -/
theorem correctedVector_fiber_sum [DecidableEq I] (p : Y → I)
    (R : (Y →₀ F) →ₗ[F] FiberKernel F p) (y : Y) :
    ∑ z ∈ (correctedVector F p R y).support with p z = p y, correctedVector F p R y z = 1 := by
  calc
    _ = (pushForward F p (correctedVector F p R y)) (p y) :=
      (Finsupp.mapDomain_apply_eq_sum p _).symm
    _ = 1 := by rw [pushForward_correctedVector]; simp

/-- The support of a corrected vector meets its own fiber, because its
push-forward has coefficient one on that fiber. -/
theorem correctedVector_support_meets_fiber (p : Y → I)
    (R : (Y →₀ F) →ₗ[F] FiberKernel F p) (y : Y) :
    ∃ z, z ∈ (correctedVector F p R y).support ∧ p z = p y := by
  classical
  have hit : p y ∈ (pushForward F p (correctedVector F p R y)).support := by
    rw [pushForward_correctedVector]
    exact Finsupp.mem_support_iff.mpr (by simp)
  have image_hit : p y ∈ (correctedVector F p R y).support.image p :=
    Finsupp.mapDomain_support hit
  exact Finset.mem_image.mp image_hit

/-- The unique least support element in the specified fiber. The definition
uses any representative only to express the common corrected vector. -/
def SelectsFromKernelSupport [LE Y] (p : Y → I) (R : (Y →₀ F) →ₗ[F] FiberKernel F p)
    (i : I) (z : Y) : Prop :=
  p z = i ∧ ∀ y, p y = i →
    z ∈ (correctedVector F p R y).support ∧
      ∀ x ∈ (correctedVector F p R y).support, p x = i → z ≤ x

/-- A retraction onto the kernel of the push-forward supplies the canonical
section graph of a surjection, when its domain has a linear order. -/
theorem kernel_retraction_sectionGraph [LinearOrder Y] (p : Y → I) (surjective : Function.Surjective p)
    (R : (Y →₀ F) →ₗ[F] FiberKernel F p) (fixed : ∀ x : FiberKernel F p, R x = x) :
    ∀ i, ∃! z, SelectsFromKernelSupport F p R i z := by
  classical
  intro i
  obtain ⟨y, hy⟩ := surjective i
  let eligible := (correctedVector F p R y).support.filter (fun x => p x = i)
  obtain ⟨z, hzs, hz⟩ := correctedVector_support_meets_fiber F p R y
  have nonempty : eligible.Nonempty := ⟨z, Finset.mem_filter.mpr ⟨hzs, hz.trans hy⟩⟩
  let least := eligible.min' nonempty
  have least_mem : least ∈ eligible := eligible.min'_mem nonempty
  have least_sel : SelectsFromKernelSupport F p R i least := by
    refine ⟨(Finset.mem_filter.mp least_mem).2, ?_⟩
    intro y' hy'
    rw [correctedVector_eq_of_same_fiber F p R fixed (hy'.trans hy.symm)]
    exact ⟨(Finset.mem_filter.mp least_mem).1,
      fun x hx hxi => eligible.min'_le x (Finset.mem_filter.mpr ⟨hx, hxi⟩)⟩
  refine ⟨least, least_sel, ?_⟩
  intro other hother
  have in_support : other ∈ (correctedVector F p R y).support := (hother.2 y hy).1
  have least_le : least ≤ other := (least_sel.2 y hy).2 other in_support hother.1
  have other_le : other ≤ least := (hother.2 y hy).2 least (least_sel.2 y hy).1 least_sel.1
  exact le_antisymm other_le least_le

/-- info: 'ACZoo.FixedFieldLinear.exists_kernel_retraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exists_kernel_retraction

/-- info: 'ACZoo.FixedFieldLinear.correctedVector_eq_of_same_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms correctedVector_eq_of_same_fiber

/-- info: 'ACZoo.FixedFieldLinear.pushForward_correctedVector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pushForward_correctedVector

/-- info: 'ACZoo.FixedFieldLinear.correctedVector_fiber_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms correctedVector_fiber_sum

/-- info: 'ACZoo.FixedFieldLinear.correctedVector_support_meets_fiber' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms correctedVector_support_meets_fiber

/-- info: 'ACZoo.FixedFieldLinear.kernel_retraction_sectionGraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms kernel_retraction_sectionGraph

end ACZoo.FixedFieldLinear
