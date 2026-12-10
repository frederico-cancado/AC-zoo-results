module

public import FixedFieldExtensions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Isomorphisms

import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Scalar extension, point separation, and linear compactness

This checks the three-way equivalence in Proposition `prop:linear-compactness-equivalence` of Frederico Cançado's
technical supplement to *Algebraic closures: existence without uniqueness*
(version 2026-10-15.1). The finite systems establish that the assignment of
constants respects all linear relations among the coefficient vectors.
The argument uses Mathlib's ambient metatheory.
-/

@[expose] public section

namespace ACZoo.LinearEquationCompactness

open ACZoo.FixedFieldLinear

universe u

variable {F I J : Type u} [Field F]

/-- Evaluate a finite coefficient vector at the assignment `x`. -/
noncomputable abbrev evaluate (x : I → F) : (I →₀ F) →ₗ[F] F :=
  Finsupp.linearCombination F x

/-- The compactness principle for systems in one universe over the fixed field. -/
def HasLinearCompactness (F : Type u) [Field F] : Prop :=
  ∀ (I J : Type u) (a : J → I →₀ F) (b : J → F),
    (∀ s : Finset J, ∃ x : I → F, ∀ j ∈ s, evaluate x (a j) = b j) →
    ∃ x : I → F, ∀ j, evaluate x (a j) = b j

/-- Finite satisfiability makes every finite homogeneous relation among the
coefficient rows hold among the constants. Extension of the resulting
functional supplies a simultaneous solution. -/
theorem compactness_of_extension (extension : HasExtensionsIn.{u,u,u} F F) :
    HasLinearCompactness F := by
  classical
  intro I J a b finiteSolutions
  let rowSpan := Finsupp.linearCombination F a
  let combineConstants := Finsupp.linearCombination F b
  have respectsRelations : LinearMap.ker rowSpan ≤ LinearMap.ker combineConstants := by
    intro weights hzero
    obtain ⟨x, hx⟩ := finiteSolutions weights.support
    have same : combineConstants weights =
        Finsupp.linearCombination F (evaluate x ∘ a) weights := by
      simp only [combineConstants, Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply]
      exact Finset.sum_congr rfl fun j hj => by
        change weights j • b j = weights j • evaluate x (a j)
        rw [hx j hj]
    rw [Finsupp.linearCombination_linear_comp, LinearMap.comp_apply] at same
    exact LinearMap.mem_ker.mpr (same.trans (by
      change evaluate x (rowSpan weights) = 0
      rw [LinearMap.mem_ker.mp hzero, map_zero]))
  let onSpan := ((LinearMap.ker rowSpan).liftQ combineConstants respectsRelations).comp
    rowSpan.quotKerEquivRange.symm.toLinearMap
  obtain ⟨global, agrees⟩ := extension (I →₀ F) (LinearMap.range rowSpan) onSpan
  let x (i : I) := global (Finsupp.single i 1)
  have evaluation : evaluate x = global := by
    apply Finsupp.lhom_ext
    intro i c
    have scale : Finsupp.single i c = c • Finsupp.single i (1 : F) := by simp
    rw [scale, map_smul, map_smul]
    simp [x, Finsupp.linearCombination_single]
  refine ⟨x, fun j => ?_⟩
  let w : J →₀ F := Finsupp.single j 1
  have row : (rowSpan.quotKerEquivRange (Submodule.Quotient.mk w) : I →₀ F) = a j := by
    rw [LinearMap.quotKerEquivRange_apply_mk]
    simp [rowSpan, w]
  have applied := agrees (rowSpan.quotKerEquivRange (Submodule.Quotient.mk w))
  rw [row] at applied
  rw [evaluation, applied]
  simp [onSpan, combineConstants, w, Submodule.liftQ_apply]


private inductive ExtensionConstraint (F V W : Type u) where
  | add (x y : V)
  | smul (a : F) (x : V)
  | onSubspace (x : W)

section Extension

variable {V : Type u} [AddCommGroup V] [Module F V] (W : Submodule F V)

private noncomputable def coefficients : ExtensionConstraint F V W → V →₀ F
  | .add x y => Finsupp.single (x + y) 1 - (Finsupp.single x 1 + Finsupp.single y 1)
  | .smul a x => Finsupp.single (a • x) 1 - a • Finsupp.single x 1
  | .onSubspace x => Finsupp.single x 1

private def constant (f : W →ₗ[F] F) : ExtensionConstraint F V W → F
  | .add _ _ | .smul _ _ => 0
  | .onSubspace x => f x

private noncomputable def involved : ExtensionConstraint F V W → Finset V := by
  classical
  exact fun
    | .add x y => {x, y, x + y}
    | .smul a x => {x, a • x}
    | .onSubspace x => {x.val}

set_option maxHeartbeats 650000 in
private theorem finite_extension_constraints (f : W →ₗ[F] F) (S : Finset (ExtensionConstraint F V W)) :
    ∃ x : V → F, ∀ c ∈ S, evaluate x (coefficients W c) = constant W f c := by
  classical
  let points := S.biUnion (involved W)
  let D := Submodule.span F (points : Set V)
  let W' := W.comap D.subtype
  let inclusion : W' →ₗ[F] W := D.subtype.restrict (fun _ h => h)
  obtain ⟨complement, split⟩ := W'.exists_isCompl
  let localFunctional := (f.comp inclusion).comp (W'.projectionOnto complement split)
  have agrees (z : W) (hz : (z : V) ∈ D) : localFunctional ⟨z, hz⟩ = f z := by
    let z' : W' := ⟨⟨z, hz⟩, z.property⟩
    change f (inclusion (W'.projectionOnto complement split (z' : D))) = f z
    rw [Submodule.projectionOnto_apply_left]
    rfl
  let x (v : V) : F := if hv : v ∈ D then localFunctional ⟨v, hv⟩ else 0
  have fromD (v : V) (hv : v ∈ D) : x v = localFunctional ⟨v, hv⟩ := dite_eq_left hv
  have inD {c v} (hc : c ∈ S) (hv : v ∈ involved W c) : v ∈ D :=
    Submodule.subset_span (Finset.mem_biUnion.mpr ⟨c, hc, hv⟩)
  refine ⟨x, ?_⟩
  intro c hc
  cases c with
  | add a b =>
    have ha := inD (v := a) hc (by simp [involved])
    have hb := inD (v := b) hc (by simp [involved])
    have sum : x (a + b) = x a + x b := by
      let a' : D := ⟨a, ha⟩
      let b' : D := ⟨b, hb⟩
      calc
        x (a + b) = localFunctional (a' + b') := fromD _ (D.add_mem ha hb)
        _ = localFunctional a' + localFunctional b' := map_add _ _ _
        _ = x a + x b := congrArg₂ (· + ·) (fromD a ha).symm (fromD b hb).symm
    simp only [coefficients, constant, evaluate, map_sub, map_add, Finsupp.linearCombination_single,
      one_smul, sum, sub_self]
  | smul a v =>
    have hv := inD (v := v) hc (by simp [involved])
    have scalar : x (a • v) = a • x v := by
      let v' : D := ⟨v, hv⟩
      calc
        x (a • v) = localFunctional (a • v') := fromD _ (D.smul_mem a hv)
        _ = a • localFunctional v' := map_smul _ _ _
        _ = a • x v := congrArg (a • ·) (fromD v hv).symm
    simp only [coefficients, constant, evaluate, map_sub, map_smul, Finsupp.linearCombination_single,
      one_smul, scalar, sub_self]
  | onSubspace v =>
    have hv := inD (v := v.val) hc (by simp [involved])
    simp only [coefficients, constant, evaluate, Finsupp.linearCombination_single, one_smul]
    exact (fromD v hv).trans (agrees v hv)

end Extension

/-- Apply compactness to additivity, scalar-linearity and the given values
on the subspace. A single finite-dimensional span handles each finite
subsystem. -/
theorem extension_of_compactness (compact : HasLinearCompactness F) :
    HasExtensionsIn.{u,u,u} F F := by
  intro V _ _ W f
  obtain ⟨x, solves⟩ := compact V (ExtensionConstraint F V W)
    (coefficients W) (constant W f) (finite_extension_constraints W f)
  have add (a b : V) : x (a + b) = x a + x b := by
    apply sub_eq_zero.mp
    simpa [coefficients, constant, evaluate] using solves (.add a b)
  have smul (a : F) (v : V) : x (a • v) = a • x v := by
    apply sub_eq_zero.mp
    simpa [coefficients, constant, evaluate] using solves (.smul a v)
  exact ⟨⟨⟨x, add⟩, smul⟩, fun v => by
    simpa [coefficients, constant, evaluate] using solves (.onSubspace v)⟩

/-- Extend the functional taking value one on a chosen generator of its line. -/
theorem point_separation_of_extension (extension : HasExtensionsIn.{u,u,u} F F) :
    HasPointSeparationIn.{u,u} F := by
  intro V _ _ v hv
  let parametrization := LinearMap.toSpanSingleton F V v
  have injective : Function.Injective parametrization := by
    intro a b same
    apply sub_eq_zero.mp
    by_contra nonzero
    exact smul_ne_zero nonzero hv (by
      change parametrization (a - b) = 0
      rw [map_sub, same, sub_self])
  let line := LinearEquiv.ofInjective parametrization injective
  obtain ⟨h, agrees⟩ := extension V (LinearMap.range parametrization) line.symm.toLinearMap
  exact ⟨h, by simpa [line, parametrization] using
    (agrees (line 1)).trans (line.symm_apply_apply 1)⟩

theorem point_separation_iff_extension :
    HasPointSeparationIn.{u,u} F ↔ HasExtensionsIn.{u,u,u} F F :=
  ⟨scalar_extends_of_point_separation, point_separation_of_extension⟩

theorem extension_iff_compactness :
    HasExtensionsIn.{u,u,u} F F ↔ HasLinearCompactness F :=
  ⟨compactness_of_extension, extension_of_compactness⟩

/-- info: 'ACZoo.LinearEquationCompactness.point_separation_iff_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms point_separation_iff_extension

/-- info: 'ACZoo.LinearEquationCompactness.extension_iff_compactness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms extension_iff_compactness

end ACZoo.LinearEquationCompactness
