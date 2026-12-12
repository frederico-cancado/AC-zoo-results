/-
Adapted from Frederico Cançado’s AC ZOO archive: lean/linear-algebra/FixedFieldBlockSplitting.lean
Repository: https://github.com/frederico-cancado/AC-zoo-results
Source revision: 9c014f843f3ed467e6e704ec64581d160e37fcd2
Source material is licensed CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
The source formalization was developed with Codex assistance. This adaptation changes
module paths and namespaces, and removes in-source axiom reports for package tooling.
-/

module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Papers.cancado_fixed_field_bases.Typed.FixedFieldExtensions


/-!
# Splitting a free space from disjoint nonempty finite blocks

The last paragraph of §1 of Frederico Cançado, *Bases over one fixed field
and the axiom of choice* (7 December 2026). The selected basis and disjoint
blocks are inputs. The scalar extension theorem normalizes every block
sum to one with a single functional. Each basis coordinate in some block
has a unique block owner, which determines its column in the projection.
-/

@[expose] public section

namespace Papers.cancado_fixed_field_bases

namespace ACZoo.FixedFieldLinear

open scoped BigOperators

universe u v w x d

variable (F : Type u) [Field F] {A : Type v} {C : Type w}

private noncomputable def blockVector (blocks : A → Finset C) (a : A) : C →₀ F :=
  ∑ c ∈ blocks a, Finsupp.single c 1

private theorem blockVector_apply [DecidableEq C] (blocks : A → Finset C) (a : A) (c : C) :
    blockVector F blocks a c = if c ∈ blocks a then 1 else 0 := by
  change (Finsupp.lapply c : (C →₀ F) →ₗ[F] F)
    (∑ z ∈ blocks a, Finsupp.single z (1 : F)) = _
  rw [map_sum]
  simp only [Finsupp.lapply_apply, Finsupp.single_apply]
  by_cases h : c ∈ blocks a
  · rw [ite_eq_left h, Finset.sum_eq_single c]
    · simp
    · intro b _ hbc
      simp [hbc]
    · exact fun not_mem => False.elim (not_mem h)
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro b hb
    have hbc : b ≠ c := fun eq => h (eq ▸ hb)
    simp [hbc]

private noncomputable def spread (blocks : A → Finset C) : (A →₀ F) →ₗ[F] (C →₀ F) :=
  Finsupp.linearCombination F (blockVector F blocks)

private theorem spread_apply_at (blocks : A → Finset C)
    (disjoint : Pairwise fun a b => Disjoint (blocks a) (blocks b)) (z : A →₀ F)
    {a : A} {c : C} (hc : c ∈ blocks a) : spread F blocks z c = z a := by
  classical
  rw [spread, Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.smul_apply, blockVector_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · simp [hc]
  · intro b _ hba
    have absent : c ∉ blocks b := fun hb => Finset.disjoint_left.mp (disjoint hba) hb hc
    simp [absent]
  · intro absent
    simp [Finsupp.notMem_support_iff.mp absent, hc]

/-- The canonical block-sum inclusion splits after one scalar extension from
its range. Characteristic zero is unnecessary. -/
theorem exists_block_splitting {H : Type x} [AddCommGroup H] [Module F H]
    (bases : HasBasisIn.{x, u} F) (basis : Module.Basis C F H)
    (blocks : A → Finset C) (nonempty : ∀ a, (blocks a).Nonempty)
    (disjoint : Pairwise fun a b => Disjoint (blocks a) (blocks b)) :
    ∃ (embedding : (A →₀ F) →ₗ[F] H) (project : H →ₗ[F] A →₀ F) (ell : H →ₗ[F] F),
      (∀ a, embedding (Finsupp.single a 1) = ∑ c ∈ blocks a, basis c) ∧
      (∀ h a, project h a = ∑ c ∈ blocks a, basis.repr h c * ell (basis c)) ∧
      ∀ z, project (embedding z) = z := by
  classical
  let embedding := basis.repr.symm.toLinearMap.comp (spread F blocks)
  have embedding_injective : Function.Injective embedding := by
    intro z z' same
    have spread_equal : spread F blocks z = spread F blocks z' := basis.repr.symm.injective same
    ext a
    obtain ⟨c, hc⟩ := nonempty a
    rw [← spread_apply_at F blocks disjoint z hc, ← spread_apply_at F blocks disjoint z' hc,
      spread_equal]
  let intoRange := LinearEquiv.ofInjective embedding embedding_injective
  let sumCoefficients : (A →₀ F) →ₗ[F] F := Finsupp.linearCombination F (fun _ => 1)
  let onRange := sumCoefficients.comp intoRange.symm.toLinearMap
  obtain ⟨ell, ell_agrees⟩ := scalar_extends bases H (LinearMap.range embedding) onRange
  have ell_generator (a : A) : ell (embedding (Finsupp.single a 1)) = 1 := by
    calc
      ell (embedding (Finsupp.single a 1)) = onRange (intoRange (Finsupp.single a 1)) :=
        ell_agrees (intoRange (Finsupp.single a 1))
      _ = sumCoefficients (Finsupp.single a 1) := by simp [onRange]
      _ = 1 := by simp [sumCoefficients]
  let column (c : C) : A →₀ F :=
    if h : ∃ a, c ∈ blocks a then Finsupp.single (Classical.choose h) (ell (basis c)) else 0
  have column_at {a : A} {c : C} (hc : c ∈ blocks a) :
      column c = Finsupp.single a (ell (basis c)) := by
    have present : ∃ a, c ∈ blocks a := ⟨a, hc⟩
    have owner : Classical.choose present = a := by
      by_contra neq
      exact Finset.disjoint_left.mp (disjoint neq) (Classical.choose_spec present) hc
    simp [column, dite_eq_left present, owner]
  have column_coeff (a : A) (c : C) :
      column c a = if c ∈ blocks a then ell (basis c) else 0 := by
    by_cases hc : c ∈ blocks a
    · simp [column_at hc, hc]
    · by_cases present : ∃ b, c ∈ blocks b
      · have other : Classical.choose present ≠ a :=
          fun eq => hc (eq ▸ Classical.choose_spec present)
        simp [column, dite_eq_left present, hc, Finsupp.single_eq_of_ne (Ne.symm other)]
      · simp [column, present, hc]
  let project := (Finsupp.linearCombination F column).comp basis.repr.toLinearMap
  have projection_coeff (h : H) (a : A) :
      project h a = ∑ c ∈ blocks a, basis.repr h c * ell (basis c) := by
    let z := basis.repr h
    change Finsupp.linearCombination F column z a = ∑ c ∈ blocks a, z c * ell (basis c)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
    simp only [Finsupp.smul_apply, smul_eq_mul, column_coeff, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    apply Finset.sum_subset (fun c hc => (Finset.mem_filter.mp hc).2)
    intro c hc absent
    have outside_support : c ∉ z.support :=
      fun inside => absent (Finset.mem_filter.mpr ⟨inside, hc⟩)
    simp [Finsupp.notMem_support_iff.mp outside_support]
  have generator (a : A) : embedding (Finsupp.single a 1) = ∑ c ∈ blocks a, basis c := by
    change basis.repr.symm (Finsupp.linearCombination F (blockVector F blocks)
      (Finsupp.single a 1)) = _
    rw [Finsupp.linearCombination_single, one_smul, blockVector, map_sum]
    simp
  have project_basis (c : C) : project (basis c) = column c := by
    simp [project]
  have projection_generator (a : A) : project (embedding (Finsupp.single a 1)) =
      Finsupp.single a 1 := by
    calc
      project (embedding (Finsupp.single a 1)) = ∑ c ∈ blocks a, project (basis c) := by
        rw [generator, map_sum]
      _ = ∑ c ∈ blocks a, Finsupp.single a (ell (basis c)) :=
        Finset.sum_congr rfl fun c hc => (project_basis c).trans (column_at hc)
      _ = (Finsupp.lsingle a : F →ₗ[F] A →₀ F) (∑ c ∈ blocks a, ell (basis c)) := by
        rw [map_sum]
        rfl
      _ = Finsupp.single a 1 := by rw [← map_sum, ← generator, ell_generator]; rfl
  have splitting : project.comp embedding = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro a t
    change project (embedding (Finsupp.single a t)) = Finsupp.single a t
    have scale : Finsupp.single a t = t • Finsupp.single a (1 : F) := by simp
    rw [scale, map_smul, map_smul, projection_generator]
  exact ⟨embedding, project, ell, generator, projection_coeff,
    fun z => DFunLike.congr_fun splitting z⟩

/-- A free space on the block labels is injective if the original space is. -/
theorem finsupp_extends_of_blocks {H : Type x} [AddCommGroup H] [Module F H]
    (bases : HasBasisIn.{x, u} F) (extension : HasExtensionsIn.{d, u, x} F H)
    (basis : Module.Basis C F H) (blocks : A → Finset C)
    (nonempty : ∀ a, (blocks a).Nonempty)
    (disjoint : Pairwise fun a b => Disjoint (blocks a) (blocks b)) :
    HasExtensionsIn.{d, u, max u v} F (A →₀ F) := by
  obtain ⟨embedding, project, _, _, _, splits⟩ :=
    exists_block_splitting F bases basis blocks nonempty disjoint
  exact summand_extends extension embedding project splits



end ACZoo.FixedFieldLinear

end Papers.cancado_fixed_field_bases
