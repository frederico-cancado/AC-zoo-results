import InternalCodedInheritedBasis
import InternalCodedSubspaceBasisReduction

/-! Fixed-field basis hypothesis implies choice in internal models of ZF. -/

namespace OAI.PartitionConsistency.InternalFixedFieldChoiceComplete

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFunctionVectorSpaceSpecs
open InternalFields InternalFixedFieldBasis InternalLinearBasis InternalSubspaceCosets InternalSubspaceVectorSpace
open InternalFiberSumLinearity InternalCodedSections InternalCodedKernelSection InternalCodedInheritedBasis

variable {M : Type*} (E : M → M → Prop)

/-- The fixed-field basis principle gives sections of every surjection whose
domain embeds into the powerset of an ordinal. -/
theorem codedSections_of_fixedFieldBases (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one) :
    CodedSectionPrinciple E := by
  intro domain codomain projection onto domainCoding
  obtain ⟨w, wInductive, wLeast⟩ := exists_omega E model
  have hw := (realize_omega E ![w] 0).mpr ⟨wInductive, wLeast⟩
  obtain ⟨source, sourceSquare, sourceAdd, sourceZero, sourceProduct, sourceAction,
    sourceSpace, sourceSpec, sourceZeroValues, sourceAddSpec, sourceActionSpec⟩ :=
    exists_finiteSupportVectorSpaceWithSpecs E model (domain := domain) field.scalarLaws
  obtain ⟨target, targetSquare, targetAdd, targetZero, targetProduct, targetAction,
    targetSpace, targetSpec, _, targetAddSpec, targetActionSpec⟩ :=
    exists_finiteSupportVectorSpaceWithSpecs E model (domain := codomain) field.scalarLaws
  have projectionOn := ((realize_mapsTo E ![projection, domain, codomain] 0 1 2).mp
    ((realize_surjection E ![projection, domain, codomain] 0 1 2).mp onto).1).1
  obtain ⟨pushforward, kernel, linear, pushSpec, kernelSpec, kernelSub⟩ :=
    exists_fiberSumLinearMap_with_kernel E model hw field sourceSpace targetSpace sourceSpec targetSpec
      projectionOn sourceAddSpec sourceActionSpec targetAddSpec targetActionSpec
  obtain ⟨kernelSquare, kernelAdd, kernelProduct, kernelAction, kernelSpace,
    addForward, addBack, actionForward, actionBack⟩ := exists_subspaceVectorSpace E model sourceSpace kernelSub
  have kernelCart : Realize E ![kernelSquare, kernel, kernel] (cartesian 0 1 2) :=
    (realize_cartesian E ![kernelSquare, kernel, kernel] 0 1 2).mpr
      ((realize_cartesian E ![kernelSquare, kernel] 0 1 1).mp kernelSpace.additiveGroup.2.1)
  obtain ⟨alphabet, evalProduct, eval, setup⟩ := exists_combinationSetup E model
    kernelSpace.productCart kernelSpace.actionMap kernelCart kernelSpace.additiveGroup.2.2.1
  obtain ⟨basis, basisSpec, basisCoding⟩ := pointwiseFiniteSubspace_has_codedBasis E model hw field bases domainCoding
    sourceSpace sourceSpec sourceAddSpec sourceActionSpec sourceZeroValues kernelSub kernelSpace
    addForward addBack actionForward actionBack setup
  exact codedKernelBasis_gives_codedSection E model hw field bases onto sourceSpace targetSpace sourceSpec targetSpec
    linear pushSpec kernelSpec kernelSub kernelSpace addForward addBack actionForward actionBack setup basisSpec basisCoding domainCoding

/-- In every model of ZF, a basis for every vector space over a fixed field
implies the internal axiom of choice. -/
theorem AC_of_fixedFieldBases (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one) :
    Realize E Fin.elim0 AC :=
  AC_of_codedSections E model (codedSections_of_fixedFieldBases E model field bases)

/-- The first-order fixed-field basis-implies-choice target holds in every
model of ZF. -/
theorem realize_fixedFieldBasisImpliesAC_of_ZF (model : Models E ZF) :
    Realize E Fin.elim0 fixedFieldBasisImpliesAC := by
  apply (realize_fixedFieldBasisImpliesAC E).mpr
  intro scalars square add mul zero one field bases
  exact AC_of_fixedFieldBases E model field bases

/-- First-order completeness converts the all-models result to a finite
formal derivation from the ZF theory. -/
theorem derives_fixedFieldBasisImpliesAC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 fixedFieldBasisImpliesAC) := by
  classical
  let sentence := fixedFieldBasisImpliesAC
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_fixedFieldBasisImpliesAC_of_ZF member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

#print axioms derives_fixedFieldBasisImpliesAC

#print axioms codedSections_of_fixedFieldBases
#print axioms AC_of_fixedFieldBases
#print axioms realize_fixedFieldBasisImpliesAC_of_ZF

end OAI.PartitionConsistency.InternalFixedFieldChoiceComplete
