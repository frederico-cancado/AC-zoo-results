import InternalCompressedWitnessSpan
import InternalBasisCoordinateUniqueness
import InternalBasisCoefficientGraph

/-! Support and span relative to an internal basis. -/

namespace OAI.PartitionConsistency.InternalBasisSpanSupport

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalBasisCoordinateUniqueness InternalBasisCoefficientGraph
open InternalCoefficientGraphInjective InternalFiniteCoefficientRealization InternalLinearSpan InternalIndependentSubsets InternalCombinationCodeUnique

variable {M : Type*} (E : M → M → Prop)

/-- A basis coefficient graph supported in a selected subset represents a
vector in the span of that subset. -/
theorem basisSupported_spanned (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval d vector graph support : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ v, E v basis → E v vectors)
    (graphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (graphMap : Realize E ![graph, basis, scalars] (mapsTo 0 1 2))
    (finiteSupport : Realize E ![support] finiteFormula)
    (supportSpec : SupportSpec E basis scalarZero graph support)
    (supportSub : ∀ b, E b support → E b d) : Spanned E w scalars vectors d zero alphabet eval vector := by
  obtain ⟨other, otherSpec, code, coefficients, combination, fold⟩ :=
    finiteCoefficientGraph_has_vector_supported E model omegaSpec space setup basisSub graphMap finiteSupport supportSpec
  have same := vectorCoefficientGraph_same_implies_equal E model omegaSpec field space setup basisSub graphSpec otherSpec
  exact ⟨code, coefficients, combination_mono E supportSub combination, same.symm ▸ fold⟩

/-- A vector in the span of a basis subset has no nonzero coefficient
outside that subset. -/
theorem spanned_independent_supported (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval d vector graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors basis scalarZero zero alphabet eval)
    (selectedSub : ∀ v, E v d → E v basis)
    (graphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (spanned : Spanned E w scalars vectors d zero alphabet eval vector) :
    ∀ b a, E b basis → EdgeSpec E graph b a → a ≠ scalarZero → E b d := by
  obtain ⟨code, coefficients, combination, fold⟩ := spanned
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
  have tagsInfo := (realize_injection E ![tags, n, d] 0 1 2).mp tagsInj
  have tagsMap := (realize_mapsTo E ![tags, n, d] 0 1 2).mp tagsInfo.1
  have tagsBasis : Realize E ![tags, n, basis] (injection 0 1 2) :=
    (realize_injection E ![tags, n, basis] 0 1 2).mpr
      ⟨(realize_mapsTo E ![tags, n, basis] 0 1 2).mpr
        ⟨tagsMap.1, fun i v hi edge => selectedSub v (tagsMap.2 i v hi edge)⟩, tagsInfo.2⟩
  obtain ⟨assigned, _, _, assignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsBasis coeffMap
  have assignedSpec : CombinationGraph E w scalars basis scalarZero alphabet code assigned :=
    ⟨coefficients, n, tags, word, hn, coeffMap, tagsBasis, wordMap, pair, terms, assignment⟩
  obtain ⟨otherCode, otherSpec, otherFold⟩ := graphSpec
  have same := basisCombinationGraph_unique_of_independent E model omegaSpec field space setup independent.1 independent.2 otherSpec assignedSpec otherFold fold
  subst assigned
  intro b a _ edge nonzero
  rcases ((assignment.2 b a).mp edge).2 with ⟨i, tag, _⟩ | ⟨_, zeroEq⟩
  · exact tagsMap.2 i b (edge_mem_domain E tagsMap.1 tag) tag
  · exact (nonzero zeroEq).elim

/-- A vector in the span of a basis subset has no nonzero coefficient
outside that subset. -/
theorem spanned_basis_supported (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval d vector graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (selectedSub : ∀ v, E v d → E v basis)
    (graphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (spanned : Spanned E w scalars vectors d zero alphabet eval vector) :
    ∀ b a, E b basis → EdgeSpec E graph b a → a ≠ scalarZero → E b d :=
  spanned_independent_supported E model omegaSpec field space setup ⟨basisSpec.1, basisSpec.2.2⟩ selectedSub graphSpec spanned

#print axioms basisSupported_spanned
#print axioms spanned_basis_supported
#print axioms spanned_independent_supported

end OAI.PartitionConsistency.InternalBasisSpanSupport
