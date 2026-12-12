import InternalFiniteSupportMask
import InternalFiniteCoefficientRealization

/-! Transport a coordinate mask through an internal basis bijection. -/

namespace OAI.PartitionConsistency.InternalBasisCoordinateMask

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalFiniteCoefficientRealization InternalFiniteSupportMask

variable {M : Type*} (E : M → M → Prop)

/-- Every internal subset of a basis determines a coordinate mask on the
original vector space, specified by its action on coefficient graphs. -/
theorem exists_basisCoordinateMask (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval selected : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval) :
    ∃ finiteSpace coefficientMap mask projection,
      (∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) ∧
      Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2) ∧
      Realize E ![coefficientMap, vectors, finiteSpace] (surjection 0 1 2) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      Realize E ![mask, finiteSpace, finiteSpace] (mapsTo 0 1 2) ∧
      (∀ original masked, EdgeSpec E mask original masked ↔ E original finiteSpace ∧
        Realize E ![masked, basis] (functionOn 0 1) ∧
        ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
          ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero))) ∧
      Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
      ∀ vector result, EdgeSpec E projection vector result ↔ E vector vectors ∧
        ∃ original masked, EdgeSpec E coefficientMap vector original ∧ EdgeSpec E mask original masked ∧
          EdgeSpec E coefficientMap result masked := by
  obtain ⟨finiteSpace, coefficientMap, finiteSpec, inj, surj, coeffSpec⟩ :=
    exists_basisCoefficientBijection E model omegaSpec field space setup basisSpec
  obtain ⟨mask, maskMap, maskEdges⟩ := exists_finiteSupportMask E model
    (selected := selected) field.scalarLaws.addGroup.1 finiteSpec
  obtain ⟨inverse, inverseInj, _, inverseEdges⟩ := exists_inverse_bijection E model inj surj
  have coeffMap := ((realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp inj).1
  have inverseMap := ((realize_injection E ![inverse, finiteSpace, vectors] 0 1 2).mp inverseInj).1
  obtain ⟨first, firstMap, firstEdges⟩ := exists_composition E model coeffMap maskMap
  obtain ⟨projection, projectionMap, projectionEdges⟩ := exists_composition E model firstMap inverseMap
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have maskInfo := (realize_mapsTo E ![mask, finiteSpace, finiteSpace] 0 1 2).mp maskMap
  have projectionSpec (vector result : M) : EdgeSpec E projection vector result ↔ E vector vectors ∧
      ∃ original masked, EdgeSpec E coefficientMap vector original ∧ EdgeSpec E mask original masked ∧
        EdgeSpec E coefficientMap result masked := by
    rw [projectionEdges vector result]
    constructor
    · rintro ⟨hv, masked, firstEdge, inverseEdge⟩
      obtain ⟨_, original, coeffEdge, maskEdge⟩ := (firstEdges vector masked).mp firstEdge
      exact ⟨hv, original, masked, coeffEdge, maskEdge, ((inverseEdges masked result).mp inverseEdge).2.2⟩
    · rintro ⟨hv, original, masked, coeffEdge, maskEdge, resultEdge⟩
      have originalIn := coeffInfo.2 vector original hv coeffEdge
      have maskedIn := maskInfo.2 original masked originalIn maskEdge
      have resultIn := ((coeffSpec result masked).mp resultEdge).1
      exact ⟨hv, masked, (firstEdges vector masked).mpr ⟨hv, original, coeffEdge, maskEdge⟩,
        (inverseEdges masked result).mpr ⟨maskedIn, resultIn, resultEdge⟩⟩
  exact ⟨finiteSpace, coefficientMap, mask, projection, finiteSpec, inj, surj, coeffSpec, maskMap, maskEdges,
    projectionMap, projectionSpec⟩

#print axioms exists_basisCoordinateMask

end OAI.PartitionConsistency.InternalBasisCoordinateMask
