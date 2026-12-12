import InternalCodedKernelSection
import InternalFiberSumLinearity
import InternalFunctionVectorSpaceSpecs
import InternalSubspaceVectorSpace

/-! The remaining coded-basis lemma implies the fixed-field choice result. -/

namespace OAI.PartitionConsistency.InternalCodedSubspaceBasisReduction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFunctionVectorSpaceSpecs
open InternalFields InternalFixedFieldBasis InternalLinearBasis InternalSubspaceCosets InternalSubspaceVectorSpace
open InternalFiberSumLinearity InternalCodedSections InternalCodedKernelSection

variable {M : Type*} (E : M → M → Prop)

/-- The precise remaining basis-coding statement for subspaces of finite
support function spaces over a fixed internal field. -/
def CodedBasisForFiniteSubspaces (scalars scalarAdd scalarMul scalarZero one : M) : Prop :=
  ∀ w domain source sourceSquare sourceAdd sourceZero sourceProduct sourceAction kernel
    kernelSquare kernelAdd kernelProduct kernelAction alphabet evalProduct eval,
    Realize E ![w] (omega 0) → CodedByOrdinalPowerset E domain →
    VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction →
    (∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support) →
    SubspaceClosure E scalars source sourceAdd sourceZero sourceAction kernel →
    VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      kernel kernelSquare kernelAdd sourceZero kernelProduct kernelAction →
    (∀ x y z, StepValue E kernelAdd x y z → StepValue E sourceAdd x y z) →
    (∀ x y z, E x kernel → E y kernel → StepValue E sourceAdd x y z → StepValue E kernelAdd x y z) →
    (∀ a x y, StepValue E kernelAction a x y → StepValue E sourceAction a x y) →
    (∀ a x y, E a scalars → E x kernel → StepValue E sourceAction a x y → StepValue E kernelAction a x y) →
    CombinationSetup E scalars kernel kernelAdd kernelAction alphabet evalProduct eval →
    ∃ basis, BasisSpec E w scalars kernel basis scalarZero sourceZero alphabet eval ∧
      CodedByOrdinalPowerset E basis

/-- Assuming the stated coded-basis lemma, the encoded fixed-field basis
principle gives sections for all ordinal-powerset-coded surjections. -/
theorem codedSections_of_codedSubspaceBases (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (codedBases : CodedBasisForFiniteSubspaces E scalars scalarAdd scalarMul scalarZero one) :
    CodedSectionPrinciple E := by
  intro domain codomain projection onto domainCoding
  obtain ⟨w, wInductive, wLeast⟩ := exists_omega E model
  have hw := (realize_omega E ![w] 0).mpr ⟨wInductive, wLeast⟩
  obtain ⟨source, sourceSquare, sourceAdd, sourceZero, sourceProduct, sourceAction,
    sourceSpace, sourceSpec, _, sourceAddSpec, sourceActionSpec⟩ :=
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
  obtain ⟨basis, basisSpec, basisCoding⟩ := codedBases w domain source sourceSquare sourceAdd sourceZero
    sourceProduct sourceAction kernel kernelSquare kernelAdd kernelProduct kernelAction alphabet evalProduct eval
    hw domainCoding sourceSpace sourceSpec kernelSub kernelSpace addForward addBack actionForward actionBack setup
  exact codedKernelBasis_gives_codedSection E model hw field bases onto sourceSpace targetSpace sourceSpec targetSpec
    linear pushSpec kernelSpec kernelSub kernelSpace addForward addBack actionForward actionBack setup basisSpec basisCoding domainCoding

/-- The explicit coded-basis lemma, together with the encoded fixed-field
basis principle, implies AC in every model of ZF. -/
theorem AC_of_codedSubspaceBases (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (codedBases : CodedBasisForFiniteSubspaces E scalars scalarAdd scalarMul scalarZero one) :
    Realize E Fin.elim0 AC :=
  AC_of_codedSections E model (codedSections_of_codedSubspaceBases E model field bases codedBases)

end OAI.PartitionConsistency.InternalCodedSubspaceBasisReduction
