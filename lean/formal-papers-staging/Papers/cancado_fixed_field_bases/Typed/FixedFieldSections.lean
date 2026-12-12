/-
Adapted from Frederico Cançado’s AC ZOO archive: lean/linear-algebra/FixedFieldSections.lean
Repository: https://github.com/frederico-cancado/AC-zoo-results
Source revision: 9c014f843f3ed467e6e704ec64581d160e37fcd2
Source material is licensed CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
The source formalization was developed with Codex assistance. This adaptation changes
module paths and namespaces, and removes in-source axiom reports for package tooling.
-/

module

public import Papers.cancado_fixed_field_bases.Typed.FixedFieldAllocation
public import Papers.cancado_fixed_field_bases.Typed.FixedFieldKernelSupports
public import Papers.cancado_fixed_field_bases.Typed.FixedFieldSupportPivotCode


/-!
# Sections of surjections from powerset-embeddable domains

This composes Sections 1–3 of Frederico Cançado's *Bases over one fixed field
and the axiom of choice* (7 December 2026) in Mathlib's ambient metatheory.
The replacement basis of the kernel is indexed by subsets of a well-ordered
column type. The product-space argument makes the free space on those
indices injective, and the basis transports that extension property to the
kernel. The resulting retraction gives the unique least support point in
each fiber.
-/

@[expose] public section

namespace Papers.cancado_fixed_field_bases

namespace ACZoo.FixedFieldLinear

universe u

private noncomputable def subsetBit {J : Type*} (S : Set J) : J → Bool :=
  fun j => @decide (j ∈ S) (Classical.propDecidable _)

private theorem subsetBit_injective {J : Type*} : Function.Injective (subsetBit (J := J)) := by
  classical
  intro s t same
  ext j
  have bit := congrFun same j
  by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp_all [subsetBit]

/-- The free space on a type embedded in the powerset of a well-order
has the linear extension property by the allocation construction. -/
theorem finsupp_extends_of_subset_embedding
    {F A J : Type u} [Field F] [LinearOrder J] [WellFoundedLT J]
    (bases : HasBasisIn.{u, u} F) (encode : A ↪ Set J) :
    HasExtensionsIn.{u, u, u} F (A →₀ F) :=
  finsupp_extends_of_binary_embedding bases (subsetBit ∘ encode)
    (subsetBit_injective.comp encode.injective)

/-- A single supplied basis of the kernel, obtained from the fixed-field
hypothesis, suffices to construct a retraction onto that kernel. -/
theorem exists_kernel_retraction_of_subset_embedding
    {F Y I J : Type u} [Field F] [LinearOrder J] [WellFoundedLT J]
    (bases : HasBasisIn.{u, u} F) (encode : Y ↪ Set J) (p : Y → I) :
    ∃ R : (Y →₀ F) →ₗ[F] FiberKernel F p, ∀ z : FiberKernel F p, R z = z := by
  classical
  let codes (y : Y) : Lex (J → Bool) := toLex (subsetBit (encode y))
  let yOrder : LinearOrder Y :=
    LinearOrder.lift' codes ((toLex.injective.comp subsetBit_injective).comp encode.injective)
  let _ : LinearOrder Y := yOrder
  obtain ⟨B, ⟨basis⟩⟩ := bases (FiberKernel F p)
  let replace := exactSupportReplacementBasis basis Classical.em
  let supportCode := supportPivotEmbedding basis Classical.em (fun s => s.orderIsoOfFin rfl) encode
  have hExtend := finsupp_extends_of_subset_embedding bases supportCode
  exact exists_kernel_retraction F p
    (summand_extends hExtend replace.repr.toLinearMap replace.repr.symm.toLinearMap
      replace.repr.symm_apply_apply)

/-- The section exists by taking the least point in the common corrected
support on each fiber. Its domain is coded by subsets of a well-order. -/
theorem exists_section_of_subset_embedding
    {F Y I J : Type u} [Field F] [LinearOrder J] [WellFoundedLT J]
    (bases : HasBasisIn.{u, u} F) (encode : Y ↪ Set J) (p : Y → I) (onto : Function.Surjective p) :
    ∃ s : I → Y, Function.RightInverse s p := by
  let _ : LinearOrder Y :=
    LinearOrder.lift' (fun y => (toLex (subsetBit (encode y)) : Lex (J → Bool)))
      ((toLex.injective.comp subsetBit_injective).comp encode.injective)
  obtain ⟨R, fixed⟩ := exists_kernel_retraction_of_subset_embedding bases encode p
  have canonical := kernel_retraction_sectionGraph F p onto R fixed
  exact ⟨fun i => Classical.choose (canonical i),
    fun i => (Classical.choose_spec (canonical i)).1.1⟩



end ACZoo.FixedFieldLinear

end Papers.cancado_fixed_field_bases
