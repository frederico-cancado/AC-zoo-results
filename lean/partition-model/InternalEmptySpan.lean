import InternalLinearSpan
import InternalIndependentPivotDisjoint

/-! The base case for internal finite-dimensional rank induction. -/

namespace OAI.PartitionConsistency.InternalEmptySpan

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalWordFoldLaws InternalFunctionVectorSpace InternalLinearBasis
open InternalIndependentSubsets InternalLinearSpan InternalIndependentPivotDisjoint

variable {M : Type*} (E : M → M → Prop)

/-- Every vector in the span of an empty internal set is zero. -/
theorem spanned_empty_eq_zero {w scalars vectors generating zero alphabet eval vector : M}
    (empty : EmptySpec E generating)
    (span : Spanned E w scalars vectors generating zero alphabet eval vector) : vector = zero := by
  obtain ⟨code, coefficients, combination, fold⟩ := span
  obtain ⟨n, tags, word, _, _, tagsInj, _, pair, _⟩ := combination
  have tagsInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  have nEmpty : EmptySpec E n := by
    intro i hi
    obtain ⟨v, edge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagsInfo.1).2 i hi
    exact empty v (tagsInfo.2 i v hi edge)
  exact wordFold_empty_value E nEmpty pair fold

/-- An independent family inside the span of an empty set is empty. -/
theorem independent_in_empty_span_empty (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval d : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (empty : EmptySpec E d)
    (spanned : ∀ v, E v generating → Spanned E w scalars vectors d zero alphabet eval v) :
    EmptySpec E generating := by
  intro v hv
  exact (independent_generator_ne_zero E model omegaSpec field space setup independent hv)
    (spanned_empty_eq_zero E empty (spanned v hv))

#print axioms spanned_empty_eq_zero
#print axioms independent_in_empty_span_empty

end OAI.PartitionConsistency.InternalEmptySpan
