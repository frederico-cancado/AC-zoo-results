import InternalBasisCoordinates
import InternalVectorSupports

/-! Canonical finite supports of all vectors relative to an internal basis. -/

namespace OAI.PartitionConsistency.InternalBasisSupportMap

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalBasisCoordinateUniqueness InternalVectorSupports

variable {M : Type*} (E : M → M → Prop)

/-- A basis determines one internal graph sending each vector to its
finite set of nonzero coordinates. Nonzero vectors have nonempty support. -/
theorem exists_basisSupportMap (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval) :
    ∃ coefficientMap supports, Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
      Realize E ![supports, vectors] (functionOn 0 1) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      (∀ vector support, EdgeSpec E supports vector support ↔ E vector vectors ∧ ∃ graph,
        EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph support) ∧
      (∀ vector support, EdgeSpec E supports vector support → Realize E ![support] finiteFormula) ∧
      (∀ vector support, EdgeSpec E supports vector support → vector ≠ zero → ∃ b, E b support) := by
  obtain ⟨coeffMap, coeffOn, coeffSpec, properties⟩ :=
    exists_basisCoefficientMap E model omegaSpec field space setup basisSpec
  obtain ⟨supports, supportOn, supportEdges⟩ :=
    exists_vectorSupportGraph E model (domain := basis) (zero := scalarZero) coeffOn
  refine ⟨coeffMap, supports, coeffOn, supportOn, coeffSpec, supportEdges, ?_, ?_⟩
  · intro vector support edge
    obtain ⟨_, graph, graphEdge, supportSpec⟩ := (supportEdges vector support).mp edge
    obtain ⟨_, canonical, finite, canonicalSpec⟩ := properties vector graph graphEdge
    have same := model_extensionality E model fun b => (supportSpec b).trans (canonicalSpec b).symm
    exact same.symm ▸ finite
  · intro vector support edge nonzero
    obtain ⟨vectorIn, graph, graphEdge, supportSpec⟩ := (supportEdges vector support).mp edge
    obtain ⟨b, coordinate, value, otherMap, bIn, _, coordinateEdge, valueNe, otherSpec, coordinateSpec⟩ :=
      nonzero_has_nonzero_basisCoordinate E model omegaSpec field space setup basisSpec vectorIn nonzero
    obtain ⟨_, otherGraph, otherEdge, valueEdge⟩ := (coordinateSpec vector value).mp coordinateEdge
    obtain ⟨code, graphCode, fold⟩ := ((coeffSpec vector graph).mp graphEdge).2
    obtain ⟨otherCode, otherGraphCode, otherFold⟩ := ((otherSpec vector otherGraph).mp otherEdge).2
    have same := basisCombinationGraph_unique E model omegaSpec field space setup basisSpec graphCode otherGraphCode fold otherFold
    subst otherGraph
    exact ⟨b, (supportSpec b).mpr ⟨bIn, value, valueEdge, valueNe⟩⟩

#print axioms exists_basisSupportMap

end OAI.PartitionConsistency.InternalBasisSupportMap
