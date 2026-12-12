import InternalSubspaceRetractTransport
import InternalRetractMapExtension
import InternalCodedFiniteSpaceInjective
import InternalBasisCoordinateIsomorphism

/-! Retracting a subspace with an ordinal-subset indexed basis. -/

namespace OAI.PartitionConsistency.InternalCodedBasisRetraction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFields InternalFixedFieldBasis
open InternalLinearBasis InternalPointwiseLaws InternalScalarActionLaws InternalSubspaceCosets
open InternalWeightedBlockAdditivity InternalBasisCoordinateIsomorphism InternalRetractMapExtension
open InternalSubspaceRetractTransport InternalProjectionLinearity InternalCodedFiniteSpaceInjective InternalCodedSections

variable {M : Type*} (E : M → M → Prop)

/-- Under the encoded basis hypothesis, a subspace with a supplied basis
which injects into an ordinal powerset is a linear retract of its ambient space. -/
theorem bases_retract_subspace_with_codedBasis (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction subspace
      subSquare subAdd subProduct subAction basis alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (sub : SubspaceClosure E scalars source sourceAdd sourceZero sourceAction subspace)
    (subSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      subspace subSquare subAdd sourceZero subProduct subAction)
    (addForward : ∀ x y z, StepValue E subAdd x y z → StepValue E sourceAdd x y z)
    (addBack : ∀ x y z, E x subspace → E y subspace → StepValue E sourceAdd x y z → StepValue E subAdd x y z)
    (actionForward : ∀ scalar x y, StepValue E subAction scalar x y → StepValue E sourceAction scalar x y)
    (actionBack : ∀ scalar x y, E scalar scalars → E x subspace → StepValue E sourceAction scalar x y → StepValue E subAction scalar x y)
    (setup : CombinationSetup E scalars subspace subAdd subAction alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars subspace basis scalarZero sourceZero alphabet eval)
    (coding : CodedByOrdinalPowerset E basis) :
    ∃ operator, LinearMapSpec E scalars source sourceAdd sourceAction operator ∧
      (∀ x y, E x source → EdgeSpec E operator x y → E y subspace) ∧
      ∀ x, E x subspace → EdgeSpec E operator x x := by
  obtain ⟨small, smallSquare, smallAdd, smallZero, smallProduct, smallAction, smallSpace, finite,
    smallAddSpec, smallActionSpec, extensionProperty⟩ :=
    bases_codedFiniteSpace_has_extension_property E model omegaSpec field bases coding
  obtain ⟨coordinate, inverse, coordInj, _, _, _, coordLinear, inverseLinear, _, inverseSpec⟩ :=
    exists_basisCoordinateLinearIsomorphism E model omegaSpec field subSpace setup basisSpec finite smallAddSpec smallActionSpec
  have retraction (x y z : M) (hx : E x subspace) (xy : EdgeSpec E coordinate x y)
      (yz : EdgeSpec E inverse y z) : z = x := by
    have info := (inverseSpec y z).mp yz
    have injective := (realize_injection E ![coordinate, subspace, small] 0 1 2).mp coordInj
    exact (injective.2 x z y hx info.2.1 xy info.2.2).symm
  exact subspace_retraction_of_split_extension E model space sub subSpace addForward addBack actionForward actionBack
    smallSpace coordLinear inverseLinear retraction
    (fun hom homLinear => extensionProperty source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      subspace hom space sub homLinear)

end OAI.PartitionConsistency.InternalCodedBasisRetraction
