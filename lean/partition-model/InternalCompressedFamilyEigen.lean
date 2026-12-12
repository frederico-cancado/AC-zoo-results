import InternalCompressedOperatorFamily
import InternalCompressedWitnessEigen

/-! Compressed character witnesses are eigenvectors of a uniform family. -/

namespace OAI.PartitionConsistency.InternalCompressedFamilyEigen

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalProjectionLinearity InternalCompressedWitnessUnique InternalCompressedWitnessEigen

variable {M : Type*} (E : M → M → Prop)

/-- A witness of a compressed character is fixed or killed by each
corresponding member of the uniformly compressed operator family. -/
theorem compressedWitness_family_eigen (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap projection d character vector graph i compressed : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (projectionMap : Realize E ![projection, vectors, vectors] (mapsTo 0 1 2))
    (projectionLaw : ∀ v result original masked, EdgeSpec E projection v result →
      EdgeSpec E coefficientMap v original → EdgeSpec E coefficientMap result masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b d ∧ EdgeSpec E original b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (witness : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph)
    (indexIn : E i indices) (operator : M) (operatorEdge : EdgeSpec E family i operator)
    (compressedLinear : LinearMapSpec E scalars vectors add action compressed)
    (compressedEdges : ∀ x y, EdgeSpec E compressed x y ↔ E x vectors ∧ ∃ middle,
      EdgeSpec E operator x middle ∧ EdgeSpec E projection middle y) :
    (E i character → EdgeSpec E compressed vector vector) ∧
      (¬ E i character → EdgeSpec E compressed vector zero) := by
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have compInfo := (realize_mapsTo E ![compressed, vectors, vectors] 0 1 2).mp compressedLinear.1
  have graphProps (v g : M) (hv : E v vectors) (edge : EdgeSpec E coefficientMap v g) :
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g ∧
      Realize E ![g, basis, scalars] (mapsTo 0 1 2) :=
    ⟨((coeffSpec v g).mp edge).2, ((finiteSpec g).mp (coeffInfo.2 v g hv edge)).1⟩
  obtain ⟨result, resultEdge, _⟩ := ((realize_functionOn E ![compressed, vectors] 0 1).mp compInfo.1).2 vector witness.1
  have resultIn := compInfo.2 vector result witness.1 resultEdge
  obtain ⟨_, output, outputEdge, projectionEdge⟩ := (compressedEdges vector result).mp resultEdge
  have outputIn : E output vectors := edge_mem_domain E
    ((realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionMap).1 projectionEdge
  obtain ⟨outputGraph, outputGraphEdge, _⟩ :=
    ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 output outputIn
  obtain ⟨resultGraph, resultGraphEdge, _⟩ :=
    ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 result resultIn
  have graphP := graphProps vector graph witness.1 witness.2.2.1
  have outputP := graphProps output outputGraph outputIn outputGraphEdge
  have resultP := graphProps result resultGraph resultIn resultGraphEdge
  have mask := projectionLaw output result outputGraph resultGraph projectionEdge outputGraphEdge resultGraphEdge
  constructor
  · intro bit
    have eq := compressedWitness_fixed E model omegaSpec field space setup basisSpec witness indexIn bit operatorEdge
      outputEdge outputGraphEdge graphP.1 resultP.1 graphP.2 outputP.2 resultP.2 mask
    exact eq ▸ resultEdge
  · intro bit
    have eq := compressedWitness_killed E model omegaSpec field space setup basisSpec witness indexIn bit operatorEdge
      outputEdge outputGraphEdge resultIn resultP.1 graphP.2 outputP.2 mask
    exact eq ▸ resultEdge

#print axioms compressedWitness_family_eigen

end OAI.PartitionConsistency.InternalCompressedFamilyEigen
