import InternalFiniteCoefficientRealization
import InternalCompressedWitnessUnique
import InternalLinearSpan
import InternalIndependentSubsets

/-! Compressed-character witnesses lie in the selected coordinate span. -/

namespace OAI.PartitionConsistency.InternalCompressedWitnessSpan

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalCoefficientGraphInjective InternalFiniteCoefficientRealization
open InternalCompressedWitnessUnique InternalLinearSpan InternalIndependentSubsets

variable {M : Type*} (E : M → M → Prop)

/-- A compressed-character witness lies in the finite linear span of its
selected basis subset. The subset itself need not be finite for this lemma. -/
theorem compressedWitness_spanned (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap d character vector graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ v, E v basis → E v vectors)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (witness : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph) :
    Spanned E w scalars vectors d zero alphabet eval vector := by
  have graphSpec := ((coeffSpec vector graph).mp witness.2.2.1).2
  have graphIn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap).2
    vector graph witness.1 witness.2.2.1
  obtain ⟨graphMap, support, finite, supportSpec⟩ := (finiteSpec graph).mp graphIn
  have supportSub (b : M) (hb : E b support) : E b d := by
    obtain ⟨bIn, a, edge, nonzero⟩ := (supportSpec b).mp hb
    exact witness.2.2.2.1 b a bIn edge nonzero
  obtain ⟨other, otherSpec, code, coefficients, combination, fold⟩ :=
    finiteCoefficientGraph_has_vector_supported E model omegaSpec space setup basisSub graphMap finite supportSpec
  have same := vectorCoefficientGraph_same_implies_equal E model omegaSpec field space setup basisSub graphSpec otherSpec
  exact ⟨code, coefficients, combination_mono E supportSub combination, same.symm ▸ fold⟩

#print axioms compressedWitness_spanned

end OAI.PartitionConsistency.InternalCompressedWitnessSpan
