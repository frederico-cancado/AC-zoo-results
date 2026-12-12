import InternalCompressedLinearOperator
import InternalCompressedWitnessUnique

/-! Witnesses and compressed operators: the one-eigenvalue case. -/

namespace OAI.PartitionConsistency.InternalCompressedWitnessEigen

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalBasisMaskLinearHelpers InternalCompressedWitnessUnique InternalBasisCoordinateUniqueness

variable {M : Type*} (E : M → M → Prop)

/-- If the bit of a compressed character is one, the corresponding
compressed operator fixes its witness. -/
theorem compressedWitness_fixed (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d character vector graph
      i op output outputGraph result resultGraph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (witness : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph)
    (indexIn : E i indices) (bit : E i character) (opEdge : EdgeSpec E family i op)
    (outputEdge : EdgeSpec E op vector output) (outputGraphEdge : EdgeSpec E coefficientMap output outputGraph)
    (graphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (resultSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval result resultGraph)
    (graphMap : Realize E ![graph, basis, scalars] (mapsTo 0 1 2))
    (outputMap : Realize E ![outputGraph, basis, scalars] (mapsTo 0 1 2))
    (resultMap : Realize E ![resultGraph, basis, scalars] (mapsTo 0 1 2))
    (maskLaw : ∀ b a, EdgeSpec E resultGraph b a ↔ E b basis ∧
      ((E b d ∧ EdgeSpec E outputGraph b a) ∨ (¬ E b d ∧ a = scalarZero))) :
    result = vector := by
  classical
  apply vectors_eq_of_coordinate_values E model omegaSpec field space setup basisSpec.1 resultSpec graphSpec resultMap graphMap
  intro b c a hb resultValue graphValue
  obtain ⟨t, outputValue, _⟩ := ((realize_functionOn E ![outputGraph, basis] 0 1).mp
    ((realize_mapsTo E ![outputGraph, basis, scalars] 0 1 2).mp outputMap).1).2 b hb
  have mask := mask_coordinate_value E outputMap maskLaw hb outputValue resultValue
  by_cases selected : E b d
  · exact (mask.1 selected).trans ((witness.2.2.2.2 i op output outputGraph b a t indexIn opEdge outputEdge outputGraphEdge selected graphValue outputValue).1 bit)
  · have aZero : a = scalarZero := by
      by_contra nonzero
      exact selected (witness.2.2.2.1 b a hb graphValue nonzero)
    exact (mask.2 selected).trans aZero.symm

/-- If the bit of a compressed character is zero, the corresponding
compressed operator sends its witness to the zero vector. -/
theorem compressedWitness_killed (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d character vector graph
      i op output outputGraph result resultGraph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (witness : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph)
    (indexIn : E i indices) (bit : ¬ E i character) (opEdge : EdgeSpec E family i op)
    (outputEdge : EdgeSpec E op vector output) (outputGraphEdge : EdgeSpec E coefficientMap output outputGraph)
    (resultIn : E result vectors)
    (resultSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval result resultGraph)
    (graphMap : Realize E ![graph, basis, scalars] (mapsTo 0 1 2))
    (outputMap : Realize E ![outputGraph, basis, scalars] (mapsTo 0 1 2))
    (maskLaw : ∀ b a, EdgeSpec E resultGraph b a ↔ E b basis ∧
      ((E b d ∧ EdgeSpec E outputGraph b a) ∨ (¬ E b d ∧ a = scalarZero))) :
    result = zero := by
  classical
  by_contra nonzero
  obtain ⟨b, coordinate, value, otherMap, bIn, _, coordinateEdge, valueNe, otherSpec, coordinateSpec⟩ :=
    nonzero_has_nonzero_basisCoordinate E model omegaSpec field space setup basisSpec resultIn nonzero
  obtain ⟨_, otherGraph, otherEdge, valueEdge⟩ := (coordinateSpec result value).mp coordinateEdge
  obtain ⟨code, graphCode, fold⟩ := resultSpec
  obtain ⟨otherCode, otherGraphCode, otherFold⟩ := ((otherSpec result otherGraph).mp otherEdge).2
  have same := basisCombinationGraph_unique E model omegaSpec field space setup basisSpec graphCode otherGraphCode fold otherFold
  subst otherGraph
  obtain ⟨a, graphValue, _⟩ := ((realize_functionOn E ![graph, basis] 0 1).mp
    ((realize_mapsTo E ![graph, basis, scalars] 0 1 2).mp graphMap).1).2 b bIn
  obtain ⟨t, outputValue, _⟩ := ((realize_functionOn E ![outputGraph, basis] 0 1).mp
    ((realize_mapsTo E ![outputGraph, basis, scalars] 0 1 2).mp outputMap).1).2 b bIn
  have mask := mask_coordinate_value E outputMap maskLaw bIn outputValue valueEdge
  apply valueNe
  by_cases selected : E b d
  · exact (mask.1 selected).trans ((witness.2.2.2.2 i op output outputGraph b a t indexIn opEdge outputEdge outputGraphEdge selected graphValue outputValue).2 bit)
  · exact mask.2 selected

#print axioms compressedWitness_fixed
#print axioms compressedWitness_killed

end OAI.PartitionConsistency.InternalCompressedWitnessEigen
