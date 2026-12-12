import InternalCompressedNonempty

/-! A nonzero compressed eigenvector has a unique bit character. -/

namespace OAI.PartitionConsistency.InternalCompressedWitnessUnique

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalBasisCoordinateUniqueness InternalCompressedCharacters

variable {M : Type*} (E : M → M → Prop)

def CompressedWitness (vectors basis scalarZero zero indices family coefficientMap d character vector graph : M) : Prop :=
  E vector vectors ∧ vector ≠ zero ∧ EdgeSpec E coefficientMap vector graph ∧
    (∀ b a, E b basis → EdgeSpec E graph b a → a ≠ scalarZero → E b d) ∧
    ∀ i op output outputGraph b a t, E i indices → EdgeSpec E family i op → EdgeSpec E op vector output →
      EdgeSpec E coefficientMap output outputGraph → E b d → EdgeSpec E graph b a → EdgeSpec E outputGraph b t →
      (E i character → t = a) ∧ (¬ E i character → t = scalarZero)

theorem compressedCharacter_iff_witness {vectors basis scalarZero zero indices family coefficientMap d character : M} :
    CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character ↔
      ∃ vector graph, CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph := by
  rfl

/-- The coordinate graph of a nonzero compressed witness has a nonzero
coordinate inside the compression set. -/
theorem compressedWitness_has_nonzero_coordinate (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d character vector graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (witness : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph) :
    ∃ b a, E b basis ∧ E b d ∧ EdgeSpec E graph b a ∧ a ≠ scalarZero := by
  obtain ⟨vectorIn, nonzero, graphEdge, supported, _⟩ := witness
  obtain ⟨b, coordinate, value, otherMap, bIn, _, coordinateEdge, valueNe, otherSpec, coordinateSpec⟩ :=
    nonzero_has_nonzero_basisCoordinate E model omegaSpec field space setup basisSpec vectorIn nonzero
  obtain ⟨_, otherGraph, otherEdge, valueEdge⟩ := (coordinateSpec vector value).mp coordinateEdge
  obtain ⟨code, graphCode, fold⟩ := ((coeffSpec vector graph).mp graphEdge).2
  obtain ⟨otherCode, otherGraphCode, otherFold⟩ := ((otherSpec vector otherGraph).mp otherEdge).2
  have same := basisCombinationGraph_unique E model omegaSpec field space setup basisSpec graphCode otherGraphCode fold otherFold
  subst otherGraph
  exact ⟨b, value, bIn, supported b value bIn valueEdge valueNe, valueEdge, valueNe⟩

/-- If a single nonzero vector witnesses two compressed bit characters,
then those characters coincide. -/
theorem compressedWitness_character_unique (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d charA charB vector graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (operatorMap : ∀ i op, EdgeSpec E family i op → Realize E ![op, vectors, vectors] (mapsTo 0 1 2))
    (coeffOn : Realize E ![coefficientMap, vectors] (functionOn 0 1))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (coefficientMaps : ∀ vector graph, EdgeSpec E coefficientMap vector graph → Realize E ![graph, basis, scalars] (mapsTo 0 1 2))
    (subA : ∀ i, E i charA → E i indices) (subB : ∀ i, E i charB → E i indices)
    (witnessA : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d charA vector graph)
    (witnessB : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d charB vector graph) :
    charA = charB := by
  classical
  obtain ⟨b, a, bIn, bd, graphValue, nonzeroA⟩ :=
    compressedWitness_has_nonzero_coordinate E model omegaSpec field space setup basisSpec coeffSpec witnessA
  have vectorIn := witnessA.1
  have compare (i : M) (hi : E i indices) : E i charA ↔ E i charB := by
    obtain ⟨op, opEdge, _⟩ := ((realize_functionOn E ![family, indices] 0 1).mp familyOn).2 i hi
    have opInfo := (realize_mapsTo E ![op, vectors, vectors] 0 1 2).mp (operatorMap i op opEdge)
    obtain ⟨output, outputEdge, _⟩ := ((realize_functionOn E ![op, vectors] 0 1).mp opInfo.1).2 vector vectorIn
    have outputIn := opInfo.2 vector output vectorIn outputEdge
    obtain ⟨outputGraph, outputGraphEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffOn).2 output outputIn
    have outInfo := (realize_mapsTo E ![outputGraph, basis, scalars] 0 1 2).mp (coefficientMaps output outputGraph outputGraphEdge)
    obtain ⟨t, outValue, _⟩ := ((realize_functionOn E ![outputGraph, basis] 0 1).mp outInfo.1).2 b bIn
    have lawA := witnessA.2.2.2.2 i op output outputGraph b a t hi opEdge outputEdge outputGraphEdge bd graphValue outValue
    have lawB := witnessB.2.2.2.2 i op output outputGraph b a t hi opEdge outputEdge outputGraphEdge bd graphValue outValue
    constructor
    · intro inA
      by_contra notB
      exact nonzeroA ((lawA.1 inA).symm.trans (lawB.2 notB))
    · intro inB
      by_contra notA
      exact nonzeroA ((lawB.1 inB).symm.trans (lawA.2 notA))
  exact model_extensionality E model fun i => ⟨fun h => (compare i (subA i h)).mp h, fun h => (compare i (subB i h)).mpr h⟩

#print axioms compressedWitness_has_nonzero_coordinate
#print axioms compressedWitness_character_unique

end OAI.PartitionConsistency.InternalCompressedWitnessUnique
