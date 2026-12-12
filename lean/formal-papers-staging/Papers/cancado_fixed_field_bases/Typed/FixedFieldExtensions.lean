/-
Adapted from Frederico Cançado’s AC ZOO archive: lean/linear-algebra/FixedFieldExtensions.lean
Repository: https://github.com/frederico-cancado/AC-zoo-results
Source revision: 9c014f843f3ed467e6e704ec64581d160e37fcd2
Source material is licensed CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
The source formalization was developed with Codex assistance. This adaptation changes
module paths and namespaces, and removes in-source axiom reports for package tooling.
-/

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

namespace Papers.cancado_fixed_field_bases

namespace ACZoo.FixedFieldLinear

universe u v w x

/-- The fixed-field basis hypothesis for vector spaces in one universe. -/
def HasBasisIn.{m, s} (F : Type s) [Field F] : Prop :=
  ∀ (V : Type m) [AddCommGroup V] [Module F V],
    ∃ ι : Type m, Nonempty (Module.Basis ι F V)

/-- Extension of linear maps into `H` from subspaces of spaces in one universe. -/
def HasExtensionsIn.{m, s, t} (F : Type s) [Field F] (H : Type t)
    [AddCommGroup H] [Module F H] : Prop :=
  ∀ (V : Type m) [AddCommGroup V] [Module F V] (W : Submodule F V)
    (f : W →ₗ[F] H), ∃ g : V →ₗ[F] H, ∀ w : W, g w = f w

variable {F : Type u} [Field F]

/-- Nonzero vectors in this universe admit a scalar functional taking value one. -/
def HasPointSeparationIn.{m, s} (F : Type s) [Field F] : Prop :=
  ∀ (V : Type m) [AddCommGroup V] [Module F V] (v : V),
    v ≠ 0 → ∃ h : V →ₗ[F] F, h v = 1

/-- Separate the image of a vector on which the given functional takes value
one, in the quotient by its kernel. -/
theorem scalar_extends_of_point_separation (separates : HasPointSeparationIn.{v, u} F) :
    HasExtensionsIn.{v, u, u} F F := by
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
  obtain ⟨g, hg⟩ := separates (V ⧸ K) (q w) qw_ne
  have relation (x : W) : q x = f x • q w := by
    have hzero : f (x - f x • w) = 0 := by simp [hw]
    have h := q_zero (x - f x • w) hzero
    change q ((x : V) - f x • (w : V)) = 0 at h
    rw [map_sub, map_smul] at h
    exact sub_eq_zero.mp h
  exact ⟨g.comp q, fun x => by simp [relation x, hg]⟩

/-- A basis supplies one nonzero coordinate at each nonzero vector. -/
theorem scalar_extends (bases : HasBasisIn.{v, u} F) : HasExtensionsIn.{v, u, u} F F := by
  apply scalar_extends_of_point_separation
  intro V _ _ point nonzero
  obtain ⟨ι, ⟨basis⟩⟩ := bases V
  have some_coord : ∃ i, basis.coord i point ≠ 0 :=
    not_forall.mp fun all_zero => nonzero (basis.forall_coord_eq_zero_iff.mp all_zero)
  obtain ⟨i, hi⟩ := some_coord
  exact ⟨(basis.coord i point)⁻¹ • basis.coord i, inv_mul_cancel₀ hi⟩

open scoped DirectSum

/-- All coordinates of the extension are restrictions of one scalar functional
on a direct sum. -/
theorem product_extends (bases : HasBasisIn.{v, u} F) (J : Type v) :
    HasExtensionsIn.{v, u, max u v} F (J → F) := by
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
    [AddCommGroup K] [Module F K] (extension : HasExtensionsIn.{v, u, w} F H)
    (embedding : K →ₗ[F] H) (project : H →ₗ[F] K)
    (splits : ∀ x, project (embedding x) = x) : HasExtensionsIn.{v, u, x} F K := by
  intro V _ _ W f
  obtain ⟨g, hg⟩ := extension V W (embedding.comp f)
  refine ⟨project.comp g, ?_⟩
  intro x
  change project (g x) = f x
  rw [hg x]
  exact splits (f x)




end ACZoo.FixedFieldLinear

end Papers.cancado_fixed_field_bases
