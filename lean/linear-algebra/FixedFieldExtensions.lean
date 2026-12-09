module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Linear extension over a fixed field

The scalar and product extension arguments in §1 of Frederico Cançado,
*Bases over one fixed field and the axiom of choice* (7 December 2026).
The basis hypothesis is an existential statement for each space in the
indicated universe. The product argument extends one scalar functional on a
direct sum, so it does not select a family of coordinate extensions.
These theorems use Mathlib's ambient classical metatheory.
-/

@[expose] public section

namespace ACZoo.FixedFieldLinear

universe u v w x

/-- The fixed-field basis hypothesis for vector spaces in one universe. -/
def HasBasisIn.{m,s} (F : Type s) [Field F] : Prop :=
  ∀ (V : Type m) [AddCommGroup V] [Module F V],
    ∃ ι : Type m, Nonempty (Module.Basis ι F V)

/-- Extension of linear maps into `H` from subspaces of spaces in one universe. -/
def HasExtensionsIn.{m,s,t} (F : Type s) [Field F] (H : Type t)
    [AddCommGroup H] [Module F H] : Prop :=
  ∀ (V : Type m) [AddCommGroup V] [Module F V] (W : Submodule F V)
    (f : W →ₗ[F] H), ∃ g : V →ₗ[F] H, ∀ w : W, g w = f w

variable {F : Type u} [Field F]

/-- Extend a scalar functional using a single nonzero coordinate in a basis of
the quotient by its kernel. -/
theorem scalar_extends (bases : HasBasisIn.{v,u} F) : HasExtensionsIn.{v,u,u} F F := by
  classical
  intro V _ _ W f
  by_cases zero : ∀ z : W, f z = 0
  · exact ⟨0, fun z => (zero z).symm⟩
  obtain ⟨z, hz⟩ := not_forall.mp zero
  let w : W := (f z)⁻¹ • z
  have hw : f w = 1 := by simp [w, hz]
  let K : Submodule F V := (LinearMap.ker f).map W.subtype
  let q : V →ₗ[F] V ⧸ K := K.mkQ
  have q_zero (x : W) (hx : f x = 0) : q x = 0 :=
    (Submodule.Quotient.mk_eq_zero K).mpr ⟨x, hx, rfl⟩
  have qw_ne : q w ≠ 0 := by
    intro h
    obtain ⟨x, hx, hxw⟩ := (Submodule.Quotient.mk_eq_zero K).mp h
    have eq : x = w := Subtype.ext hxw
    subst x
    exact one_ne_zero (hw.symm.trans hx)
  obtain ⟨ι, ⟨b⟩⟩ := bases (V ⧸ K)
  have some_coord : ∃ i, b.coord i (q w) ≠ 0 :=
    not_forall.mp fun all_zero => qw_ne (b.forall_coord_eq_zero_iff.mp all_zero)
  obtain ⟨i, hi⟩ := some_coord
  have relation (x : W) : q x = f x • q w := by
    have hzero : f (x - f x • w) = 0 := by simp [hw]
    have h := q_zero (x - f x • w) hzero
    change q ((x : V) - f x • (w : V)) = 0 at h
    rw [map_sub, map_smul] at h
    exact sub_eq_zero.mp h
  refine ⟨(b.coord i (q w))⁻¹ • (b.coord i).comp q, ?_⟩
  intro x
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, relation x, map_smul, smul_eq_mul]
  rw [mul_left_comm, inv_mul_cancel₀ hi, mul_one]

open scoped DirectSum

/-- All coordinates of the extension are restrictions of one scalar functional
on a direct sum. -/
theorem product_extends (bases : HasBasisIn.{v,u} F) (J : Type v) :
    HasExtensionsIn.{v,u,max u v} F (J → F) := by
  classical
  intro V _ _ W g
  let inclusion : (⨁ _ : J, W) →ₗ[F] ⨁ _ : J, V :=
    DirectSum.lmap (fun _ : J => W.subtype)
  have inclusion_injective : Function.Injective inclusion := by
    exact (DirectSum.lmap_injective (fun _ : J => W.subtype)).mpr
      (fun _ => Subtype.val_injective)
  let intoRange := LinearEquiv.ofInjective inclusion inclusion_injective
  let onSmallSum : (⨁ _ : J, W) →ₗ[F] F :=
    DirectSum.toModule F J F (fun j => (LinearMap.proj j).comp g)
  let onRange : LinearMap.range inclusion →ₗ[F] F :=
    onSmallSum.comp intoRange.symm.toLinearMap
  obtain ⟨scalar, extended⟩ := scalar_extends bases (⨁ _ : J, V)
    (LinearMap.range inclusion) onRange
  refine ⟨LinearMap.pi fun j => scalar.comp (DirectSum.lof F J (fun _ => V) j), ?_⟩
  intro x
  funext j
  change scalar (DirectSum.lof F J (fun _ => V) j x) = g x j
  let summand := DirectSum.lof F J (fun _ => W) j x
  have assembled : inclusion summand = DirectSum.lof F J (fun _ => V) j x :=
    DirectSum.lmap_lof (fun _ : J => W.subtype) j x
  calc
    scalar (DirectSum.lof F J (fun _ => V) j x) = scalar (intoRange summand) := by
      exact congrArg scalar assembled.symm
    _ = onRange (intoRange summand) := extended (intoRange summand)
    _ = onSmallSum summand := by simp [onRange]
    _ = g x j := by simp [onSmallSum, summand]

/-- A split summand inherits the extension property. -/
theorem summand_extends {H : Type w} {K : Type x} [AddCommGroup H] [Module F H]
    [AddCommGroup K] [Module F K] (extension : HasExtensionsIn.{v,u,w} F H)
    (embedding : K →ₗ[F] H) (project : H →ₗ[F] K)
    (splits : ∀ x, project (embedding x) = x) : HasExtensionsIn.{v,u,x} F K := by
  intro V _ _ W f
  obtain ⟨g, hg⟩ := extension V W (embedding.comp f)
  refine ⟨project.comp g, ?_⟩
  intro x
  change project (g x) = f x
  rw [hg x]
  exact splits (f x)

/-- info: 'ACZoo.FixedFieldLinear.scalar_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms scalar_extends

/-- info: 'ACZoo.FixedFieldLinear.product_extends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms product_extends

/-- info: 'ACZoo.FixedFieldLinear.summand_extends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms summand_extends

end ACZoo.FixedFieldLinear
