import InternalCodedBasisRetraction
import InternalKernelRetractionFiberSupports

/-! A coded augmentation-kernel basis yields a section. -/

namespace OAI.PartitionConsistency.InternalCodedKernelSection

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFields InternalFixedFieldBasis
open InternalLinearBasis InternalSubspaceCosets InternalWeightedBlockAdditivity InternalCodedSections
open InternalFiniteCoefficientSum InternalFiberSumGraph InternalCodedBasisRetraction InternalKernelRetractionFiberSupports

variable {M : Type*} (E : M → M → Prop)

/-- Under encoded fixed-field bases, a coded basis of the augmentation kernel
provides a section of the given coded surjection. -/
theorem codedKernelBasis_gives_codedSection (model : Models E ZF)
    {w domain codomain projection scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction pushforward kernel
      subSquare subAdd subProduct subAction basis alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (onto : Realize E ![projection, domain, codomain] (surjection 0 1 2))
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain scalarZero f support)
    (linear : LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction pushforward)
    (pushSpec : ∀ f g, EdgeSpec E pushforward f g ↔ E f source ∧
      Realize E ![g, codomain] (functionOn 0 1) ∧
      ∀ index a, EdgeSpec E g index a ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection scalarZero f index masked ∧
          CoefficientSum E w scalars scalarAdd scalarZero domain masked a)
    (kernelSpec : ∀ f, E f kernel ↔ E f source ∧ EdgeSpec E pushforward f targetZero)
    (kernelSub : SubspaceClosure E scalars source sourceAdd sourceZero sourceAction kernel)
    (kernelSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      kernel subSquare subAdd sourceZero subProduct subAction)
    (addForward : ∀ x y z, StepValue E subAdd x y z → StepValue E sourceAdd x y z)
    (addBack : ∀ x y z, E x kernel → E y kernel → StepValue E sourceAdd x y z → StepValue E subAdd x y z)
    (actionForward : ∀ a x y, StepValue E subAction a x y → StepValue E sourceAction a x y)
    (actionBack : ∀ a x y, E a scalars → E x kernel → StepValue E sourceAction a x y → StepValue E subAction a x y)
    (setup : CombinationSetup E scalars kernel subAdd subAction alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars kernel basis scalarZero sourceZero alphabet eval)
    (basisCoding : CodedByOrdinalPowerset E basis)
    (domainCoding : CodedByOrdinalPowerset E domain) :
    ∃ sectionGraph, Section E projection domain codomain sectionGraph := by
  obtain ⟨operator, operatorLinear, operatorRange, operatorFixes⟩ :=
    bases_retract_subspace_with_codedBasis E model omegaSpec field bases sourceSpace kernelSub kernelSpace
      addForward addBack actionForward actionBack setup basisSpec basisCoding
  exact kernelRetraction_gives_codedSection E model omegaSpec field onto sourceSpace targetSpace sourceSpec targetSpec
    linear pushSpec kernelSpec operatorLinear operatorRange operatorFixes domainCoding

end OAI.PartitionConsistency.InternalCodedKernelSection
