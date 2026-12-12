import InternalRankOneLinearMap
import InternalNormalizeFunctional
import InternalFieldCancellation
import InternalCompressedWitnessUnique
import InternalBasisSpanSupport

/-! Elimination of a nonzero selected basis coordinate. -/

namespace OAI.PartitionConsistency.InternalCoordinatePivotElimination

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalFunctionSpaces
open InternalLinearBasis InternalBasisCoordinates InternalBasisCoordinateScaling InternalNormalizeFunctional
open InternalRankOneLinearMap InternalFieldCancellation InternalAdditiveFunctional InternalProjectionLinearity
open InternalCompressedWitnessUnique InternalSubspaceCosets InternalBasisSpanSupport InternalLinearSpan

variable {M : Type*} (E : M → M → Prop)

/-- A compressed witness has a selected basis coordinate that can be
eliminated by a linear map killing the witness. -/
theorem exists_compressedCoordinateElimination (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d character vector graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (witness : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph) :
    ∃ b elimination, E b basis ∧ E b d ∧ LinearMapSpec E scalars vectors add action elimination ∧
      EdgeSpec E elimination vector zero ∧
      (∀ x y, E x vectors → EdgeSpec E elimination x y →
        ∃ outputGraph, EdgeSpec E coefficientMap y outputGraph ∧ EdgeSpec E outputGraph b scalarZero) ∧
      (∀ subspace, SubspaceClosure E scalars vectors add zero action subspace → E vector subspace →
        ∀ x y, E x subspace → EdgeSpec E elimination x y → E y subspace) ∧
      ∀ x, E x vectors → EdgeSpec E elimination x zero → ∃ coefficient, E coefficient scalars ∧
        StepValue E action coefficient vector x := by
  obtain ⟨b, value, bIn, bSelected, valueEdge, valueNe⟩ :=
    compressedWitness_has_nonzero_coordinate E model omegaSpec field space setup basisSpec coeffSpec witness
  obtain ⟨coordinate, coordinateAdd, coordinateScale, coordMap, coordCoeffSpec, coordSpec⟩ :=
    exists_linearBasisCoordinate E model omegaSpec field space setup basisSpec bIn
  have graphAsCoord := (coordCoeffSpec vector graph).mpr ((coeffSpec vector graph).mp witness.2.2.1)
  have coordinateValue := (coordSpec vector value).mpr ⟨witness.1, graph, graphAsCoord, valueEdge⟩
  have coordInfo := (realize_mapsTo E ![coordinate, vectors, scalars] 0 1 2).mp coordinateAdd.1
  have valueIn := coordInfo.2 vector value witness.1 coordinateValue
  obtain ⟨inverse, inverseIn, inverseRight⟩ := field.inverse value valueIn valueNe
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have inverseNe : inverse ≠ scalarZero := by
    intro eq
    subst inverse
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap valueIn field.scalarLaws.addGroup.1
    have same := (unique scalarZero ⟨field.scalarLaws.addGroup.1, field.scalarLaws.zeroAbsorbs value valueIn⟩).trans
      (unique one ⟨field.scalarLaws.oneIn, inverseRight⟩).symm
    exact field.distinct same
  obtain ⟨reverse, ⟨_, reverseStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap inverseIn valueIn
  have same := field.mulComm value inverse one reverse valueIn inverseIn inverseRight reverseStep
  have inverseOne : StepValue E scalarMul inverse value one := same.symm ▸ reverseStep
  obtain ⟨normalized, normalizedAdd, normalizedScale, normalizedEdges⟩ :=
    exists_scaledScalarFunctional E model field space coordinateAdd coordinateScale inverseIn
  have normalizedPivot := (normalizedEdges vector one).mpr ⟨witness.1, value, coordinateValue, inverseOne⟩
  obtain ⟨elimination, elimLinear, killsPivot, _, elimKernel, preserves, kernelLine⟩ :=
    exists_pivotElimination E model field space normalizedAdd normalizedScale witness.1 normalizedPivot
  refine ⟨b, elimination, bIn, bSelected, elimLinear, killsPivot, ?_, preserves, kernelLine⟩
  intro x y xIn edge
  have normZero := elimKernel x y xIn edge
  obtain ⟨yIn, a, coordA, mulZero⟩ := (normalizedEdges y scalarZero).mp normZero
  have aIn := coordInfo.2 y a yIn coordA
  have aZero := nonzero_mul_eq_zero E model field inverseIn aIn inverseNe mulZero
  subst a
  obtain ⟨_, outputGraph, graphEdge, coordinateZero⟩ := (coordSpec y scalarZero).mp coordA
  exact ⟨outputGraph, (coeffSpec y outputGraph).mpr ((coordCoeffSpec y outputGraph).mp graphEdge), coordinateZero⟩

/-- A nonzero vector in a selected basis span admits the same coordinate
elimination, so the construction can be applied after earlier reductions. -/
theorem exists_spanCoordinateElimination (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval coefficientMap d vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (selectedSub : ∀ b, E b d → E b basis)
    (vectorIn : E vector vectors) (vectorNe : vector ≠ zero)
    (vectorSpan : Spanned E w scalars vectors d zero alphabet eval vector) :
    ∃ b elimination, E b basis ∧ E b d ∧ LinearMapSpec E scalars vectors add action elimination ∧
      EdgeSpec E elimination vector zero ∧
      (∀ x y, E x vectors → EdgeSpec E elimination x y →
        ∃ outputGraph, EdgeSpec E coefficientMap y outputGraph ∧ EdgeSpec E outputGraph b scalarZero) ∧
      (∀ subspace, SubspaceClosure E scalars vectors add zero action subspace → E vector subspace →
        ∀ x y, E x subspace → EdgeSpec E elimination x y → E y subspace) ∧
      ∀ x, E x vectors → EdgeSpec E elimination x zero → ∃ coefficient, E coefficient scalars ∧
        StepValue E action coefficient vector x := by
  obtain ⟨b, coord, value, otherMap, bIn, _, coordEdge, valueNe, otherSpec, coordSpec0⟩ :=
    nonzero_has_nonzero_basisCoordinate E model omegaSpec field space setup basisSpec vectorIn vectorNe
  obtain ⟨_, graph, graphEdge, valueEdge⟩ := (coordSpec0 vector value).mp coordEdge
  have graphSpec := ((otherSpec vector graph).mp graphEdge).2
  have bSelected := spanned_basis_supported E model omegaSpec field space setup basisSpec selectedSub graphSpec vectorSpan
    b value bIn valueEdge valueNe
  obtain ⟨coordinate, coordinateAdd, coordinateScale, coordMap, coordCoeffSpec, coordSpec⟩ :=
    exists_linearBasisCoordinate E model omegaSpec field space setup basisSpec bIn
  have graphAsCoord := (coordCoeffSpec vector graph).mpr ⟨vectorIn, graphSpec⟩
  have coordinateValue := (coordSpec vector value).mpr ⟨vectorIn, graph, graphAsCoord, valueEdge⟩
  have coordInfo := (realize_mapsTo E ![coordinate, vectors, scalars] 0 1 2).mp coordinateAdd.1
  have valueIn := coordInfo.2 vector value vectorIn coordinateValue
  obtain ⟨inverse, inverseIn, inverseRight⟩ := field.inverse value valueIn valueNe
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have inverseNe : inverse ≠ scalarZero := by
    intro eq
    subst inverse
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap valueIn field.scalarLaws.addGroup.1
    have same := (unique scalarZero ⟨field.scalarLaws.addGroup.1, field.scalarLaws.zeroAbsorbs value valueIn⟩).trans
      (unique one ⟨field.scalarLaws.oneIn, inverseRight⟩).symm
    exact field.distinct same
  obtain ⟨reverse, ⟨_, reverseStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap inverseIn valueIn
  have same := field.mulComm value inverse one reverse valueIn inverseIn inverseRight reverseStep
  have inverseOne : StepValue E scalarMul inverse value one := same.symm ▸ reverseStep
  obtain ⟨normalized, normalizedAdd, normalizedScale, normalizedEdges⟩ :=
    exists_scaledScalarFunctional E model field space coordinateAdd coordinateScale inverseIn
  have normalizedPivot := (normalizedEdges vector one).mpr ⟨vectorIn, value, coordinateValue, inverseOne⟩
  obtain ⟨elimination, elimLinear, killsPivot, _, elimKernel, preserves, kernelLine⟩ :=
    exists_pivotElimination E model field space normalizedAdd normalizedScale vectorIn normalizedPivot
  refine ⟨b, elimination, bIn, bSelected, elimLinear, killsPivot, ?_, preserves, kernelLine⟩
  intro x y xIn edge
  have normZero := elimKernel x y xIn edge
  obtain ⟨yIn, a, coordA, mulZero⟩ := (normalizedEdges y scalarZero).mp normZero
  have aIn := coordInfo.2 y a yIn coordA
  have aZero := nonzero_mul_eq_zero E model field inverseIn aIn inverseNe mulZero
  subst a
  obtain ⟨_, outputGraph, graphEdge, coordinateZero⟩ := (coordSpec y scalarZero).mp coordA
  exact ⟨outputGraph, (coeffSpec y outputGraph).mpr ((coordCoeffSpec y outputGraph).mp graphEdge), coordinateZero⟩


#print axioms exists_compressedCoordinateElimination
#print axioms exists_spanCoordinateElimination

end OAI.PartitionConsistency.InternalCoordinatePivotElimination
