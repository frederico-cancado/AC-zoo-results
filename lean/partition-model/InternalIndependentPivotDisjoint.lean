import InternalBasisSpanSupport
import InternalIndependentSpanCoordinates
import InternalIndependentCoefficientLaws
import InternalGeneratorCombination
import InternalBasisNonzero

/-! Independent generators have disjoint pivot lines and complementary spans. -/

namespace OAI.PartitionConsistency.InternalIndependentPivotDisjoint

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalLinearSpan
open InternalBasisCoordinates InternalIndependentSpanCoordinates InternalIndependentCoefficientLaws
open InternalGeneratorCombination InternalBasisSpanSupport InternalBasisNonzero InternalBasisCoefficientGraph

variable {M : Type*} (E : M → M → Prop)

/-- If an independent generator is outside a subset, no nonzero multiple
of it belongs to the span of that subset. -/
theorem independent_pivot_multiple_in_other_span (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval other pivot scalar vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (otherSub : ∀ v, E v other → E v generating)
    (pivotIn : E pivot generating) (pivotOutside : ¬ E pivot other)
    (scalarIn : E scalar scalars) (scale : StepValue E action scalar pivot vector)
    (otherSpan : Spanned E w scalars vectors other zero alphabet eval vector) :
    scalar = scalarZero ∧ vector = zero := by
  have fullSpan : Spanned E w scalars vectors generating zero alphabet eval vector := by
    obtain ⟨code, coefficients, combination, fold⟩ := otherSpan
    exact ⟨code, coefficients, combination_mono E otherSub combination, fold⟩
  obtain ⟨graph, ⟨graphSpec, graphMap, _⟩, _⟩ :=
    existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent fullSpan
  obtain ⟨pivotGraph, pivotSpec, _, pivotValues, _⟩ :=
    generator_has_oneHotCoefficients E model omegaSpec field space setup independent.1 pivotIn
  have pivotOne : EdgeSpec E pivotGraph pivot one := (pivotValues pivot one).mpr ⟨pivotIn, .inl ⟨rfl, rfl⟩⟩
  have graphInfo := (realize_mapsTo E ![graph, generating, scalars] 0 1 2).mp graphMap
  obtain ⟨a, aEdge, _⟩ := ((realize_functionOn E ![graph, generating] 0 1).mp graphInfo.1).2 pivot pivotIn
  have aIn := graphInfo.2 pivot a pivotIn aEdge
  have outside := spanned_independent_supported E model omegaSpec field space setup independent otherSub graphSpec otherSpan
  have aZero : a = scalarZero := by
    classical
    by_contra ne
    exact pivotOutside (outside pivot a pivotIn aEdge ne)
  have mul := independentCoefficientGraph_scale E model omegaSpec field space setup independent.1 independent.2
    scalarIn pivotIn pivotSpec graphSpec scale pivotOne aEdge
  have aEq := field.mulComm scalar one a scalar scalarIn field.scalarLaws.oneIn mul
    (field.scalarLaws.mulUnit scalar scalarIn)
  have scalarZeroEq := aEq.symm.trans aZero
  exact ⟨scalarZeroEq, zeroScalar_action E model field space (independent.1 pivot pivotIn) (scalarZeroEq ▸ scale)⟩

/-- Every member of an internal independent family is nonzero. -/
theorem independent_generator_ne_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval pivot : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (pivotIn : E pivot generating) : pivot ≠ zero := by
  intro equal
  obtain ⟨graph, ⟨code, graphSpec, fold⟩, _, values, _⟩ :=
    generator_has_oneHotCoefficients E model omegaSpec field space setup independent.1 pivotIn
  have graphEdge := (values pivot one).mpr ⟨pivotIn, .inl ⟨rfl, rfl⟩⟩
  obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩ := graphSpec
  have combination : Combination E w scalars generating alphabet code coefficients :=
    ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩
  rcases ((assignment.2 pivot one).mp graphEdge).2 with ⟨i, _, coefficient⟩ | ⟨_, impossible⟩
  · have zeroFold : WordFold E w alphabet eval vectors zero code zero := equal ▸ fold
    exact field.distinct (independent.2 code coefficients combination zeroFold i one coefficient).symm
  · exact field.distinct impossible.symm

#print axioms independent_pivot_multiple_in_other_span
#print axioms independent_generator_ne_zero

end OAI.PartitionConsistency.InternalIndependentPivotDisjoint
