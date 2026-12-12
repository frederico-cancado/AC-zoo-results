import InternalCompressedCharacters

/-! Nonzero compressed eigenvectors require a nonempty coordinate set. -/

namespace OAI.PartitionConsistency.InternalCompressedNonempty

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalBasisCoordinateUniqueness InternalCompressedCharacters

variable {M : Type*} (E : M → M → Prop)

/-- A compressed character has a nonzero coordinate in its specified subset. -/
theorem compressedCharacter_has_coordinate (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d character : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (compressed : CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character) :
    ∃ b, E b basis ∧ E b d := by
  obtain ⟨vector, graph, vectorIn, nonzero, graphEdge, supported, _⟩ := compressed
  obtain ⟨b, coordinate, value, otherMap, bIn, _, coordinateEdge, valueNe, otherSpec, coordinateSpec⟩ :=
    nonzero_has_nonzero_basisCoordinate E model omegaSpec field space setup basisSpec vectorIn nonzero
  obtain ⟨_, otherGraph, otherEdge, valueEdge⟩ := (coordinateSpec vector value).mp coordinateEdge
  obtain ⟨code, graphCode, fold⟩ := ((coeffSpec vector graph).mp graphEdge).2
  obtain ⟨otherCode, otherGraphCode, otherFold⟩ := ((otherSpec vector otherGraph).mp otherEdge).2
  have same := basisCombinationGraph_unique E model omegaSpec field space setup basisSpec graphCode otherGraphCode fold otherFold
  subst otherGraph
  exact ⟨b, bIn, supported b value bIn valueEdge valueNe⟩

/-- The compressed-character set of an empty coordinate subset is empty. -/
theorem empty_has_no_compressedCharacter (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d character : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (empty : EmptySpec E d) :
    ¬ CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  intro compressed
  obtain ⟨b, _, hb⟩ := compressedCharacter_has_coordinate E model omegaSpec field space setup basisSpec coeffSpec compressed
  exact empty b hb

#print axioms compressedCharacter_has_coordinate
#print axioms empty_has_no_compressedCharacter

end OAI.PartitionConsistency.InternalCompressedNonempty
