import InternalCanonicalSpanRows
import InternalGeneratorCombination

/-! Spans of uniformly indexed local replacements. -/

namespace OAI.PartitionConsistency.InternalIndexedSpanReplacement

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains InternalSetOperations
open InternalWordFold InternalZeroWordFold InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalLinearSpan
open InternalNormalizedPivotRows InternalGeneratorCombination InternalBasisCoordinates InternalCombinationCodeUnique
open InternalFunctionSpaces InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalSubspaceCosets
open InternalFiniteLinearOrder InternalCanonicalSpanRows

variable {M : Type*} (E : M → M → Prop)

/-- Spanning each generator is enough to span every finite linear
combination, including internally finite combinations in nonstandard models. -/
theorem span_mono_of_generators_spanned (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating replacement alphabet evalProduct eval vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (replacementSub : ∀ v, E v replacement → E v vectors)
    (generatorsSpanned : ∀ v, E v generating → Spanned E w scalars vectors replacement zero alphabet eval v)
    (span : Spanned E w scalars vectors generating zero alphabet eval vector) :
    Spanned E w scalars vectors replacement zero alphabet eval vector := by
  obtain ⟨target, targetSub, targetSpec⟩ := exists_linearSpanSubspace E model omegaSpec field space setup replacementSub
  obtain ⟨code, coefficients, comb, fold⟩ := span
  have inTarget := combinationFold_in_subspace E model omegaSpec setup targetSub (by
    intro v hv
    have spanned := generatorsSpanned v hv
    have vectorIn : E v vectors := by
      obtain ⟨_, _, _, f⟩ := spanned
      exact wordFold_result_mem E f
    exact (targetSpec v).mpr ⟨vectorIn, spanned⟩) comb fold
  exact ((targetSpec vector).mp inTarget).2

/-- If indexed groups cover a family and each local replacement has exactly
the same span as its group, their union has exactly the family's span. -/
theorem indexed_replacements_same_span (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval indices groups replacements : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (groupsOn : Realize E ![groups, indices] (functionOn 0 1))
    (replacementsOn : Realize E ![replacements, indices] (functionOn 0 1))
    (groupSub : ∀ i group, E i indices → EdgeSpec E groups i group → ∀ v, E v group → E v generating)
    (cover : ∀ v, E v generating → ∃ i group, E i indices ∧ EdgeSpec E groups i group ∧ E v group)
    (localForward : ∀ i group rows, E i indices → EdgeSpec E groups i group → EdgeSpec E replacements i rows →
      ∀ v, E v group → Spanned E w scalars vectors rows zero alphabet eval v)
    (localReverse : ∀ i group rows, E i indices → EdgeSpec E groups i group → EdgeSpec E replacements i rows →
      ∀ v, E v rows → Spanned E w scalars vectors group zero alphabet eval v) :
    ∃ unionRows, (∀ row, E row unionRows ↔ ∃ i rows, E i indices ∧ EdgeSpec E replacements i rows ∧ E row rows) ∧
      (∀ row, E row unionRows → E row vectors) ∧
      ∀ v, Spanned E w scalars vectors generating zero alphabet eval v ↔
        Spanned E w scalars vectors unionRows zero alphabet eval v := by
  obtain ⟨range, rangeSpec⟩ := exists_image E model replacementsOn (fun _ h => h)
  obtain ⟨unionRows, unionSpec⟩ := exists_union E model range
  have rowsSpec (row : M) : E row unionRows ↔ ∃ i rows, E i indices ∧ EdgeSpec E replacements i rows ∧ E row rows := by
    rw [unionSpec]
    constructor
    · rintro ⟨rows, hr, hrow⟩
      obtain ⟨i, hi, edge⟩ := (rangeSpec rows).mp hr
      exact ⟨i, rows, hi, edge, hrow⟩
    · rintro ⟨i, rows, hi, edge, hrow⟩
      exact ⟨rows, (rangeSpec rows).mpr ⟨i, hi, edge⟩, hrow⟩
  have rowsSpanned (v : M) (hv : E v unionRows) : Spanned E w scalars vectors generating zero alphabet eval v := by
    obtain ⟨i, rows, hi, rowEdge, rowIn⟩ := (rowsSpec v).mp hv
    obtain ⟨group, groupEdge, _⟩ := ((realize_functionOn E ![groups, indices] 0 1).mp groupsOn).2 i hi
    obtain ⟨code, coefficients, comb, fold⟩ := localReverse i group rows hi groupEdge rowEdge v rowIn
    exact ⟨code, coefficients, combination_mono E (groupSub i group hi groupEdge) comb, fold⟩
  have rowsSub (v : M) (hv : E v unionRows) : E v vectors := by
    obtain ⟨_, _, _, fold⟩ := rowsSpanned v hv
    exact wordFold_result_mem E fold
  have originalSpanned (v : M) (hv : E v generating) : Spanned E w scalars vectors unionRows zero alphabet eval v := by
    obtain ⟨i, group, hi, groupEdge, member⟩ := cover v hv
    obtain ⟨rows, rowEdge, _⟩ := ((realize_functionOn E ![replacements, indices] 0 1).mp replacementsOn).2 i hi
    obtain ⟨code, coefficients, comb, fold⟩ := localForward i group rows hi groupEdge rowEdge v member
    exact ⟨code, coefficients, combination_mono E (fun row hr => (rowsSpec row).mpr ⟨i, rows, hi, rowEdge, hr⟩) comb, fold⟩
  refine ⟨unionRows, rowsSpec, rowsSub, fun v => ⟨?_, ?_⟩⟩
  · exact span_mono_of_generators_spanned E model omegaSpec field space setup rowsSub originalSpanned
  · exact span_mono_of_generators_spanned E model omegaSpec field space setup generatingSub rowsSpanned

/-- The union of the canonical normalized rows has the same span as the
original family, for uniformly indexed finite-support groups that cover it. -/
theorem canonical_group_rows_same_span (model : Models E ZF)
    {w domain scalars scalarSquare add mul scalarZero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval generating supports groups relation replacements : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul scalarZero one)
    (space : VectorSpaceTable E scalars add mul scalarZero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = scalarZero)
    (linear : LinearOn E relation domain)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (groupsOn : Realize E ![groups, supports] (functionOn 0 1))
    (replacementsOn : Realize E ![replacements, supports] (functionOn 0 1))
    (groupSub : ∀ d group, E d supports → EdgeSpec E groups d group → ∀ v, E v group → E v generating)
    (cover : ∀ v, E v generating → ∃ d group, E d supports ∧ EdgeSpec E groups d group ∧ E v group)
    (supportFinite : ∀ d, E d supports → Realize E ![d] finiteFormula)
    (groupBound : ∀ d group, E d supports → EdgeSpec E groups d group →
      ∀ v x a, E v group → EdgeSpec E v x a → a ≠ scalarZero → E x d)
    (rowsCanonical : ∀ d group rows, E d supports → EdgeSpec E groups d group → EdgeSpec E replacements d rows →
      CanonicalSpanRows E w scalars vectors group scalarZero zeroVector alphabet eval domain relation one rows) :
    ∃ unionRows, (∀ row, E row unionRows ↔ ∃ d rows, E d supports ∧ EdgeSpec E replacements d rows ∧ E row rows) ∧
      (∀ row, E row unionRows → E row vectors) ∧
      ∀ v, Spanned E w scalars vectors generating zeroVector alphabet eval v ↔
        Spanned E w scalars vectors unionRows zeroVector alphabet eval v := by
  apply indexed_replacements_same_span E model omegaSpec field space setup generatingSub groupsOn replacementsOn groupSub cover
  · intro d group rows hd groupEdge rowEdge v hv
    have groupVector (u : M) (hu : E u group) : E u vectors := generatingSub u (groupSub d group hd groupEdge u hu)
    obtain ⟨span, _, spanSpec, _, _, spanRows⟩ :=
      canonicalSpanRows_basis_properties E model omegaSpec field space finite actionSpec pointwise setup zeroValues linear
        groupVector (supportFinite d hd) (groupBound d group hd groupEdge) (rowsCanonical d group rows hd groupEdge rowEdge)
    obtain ⟨_, ⟨code, graph, fold⟩, _, _, _⟩ :=
      generator_has_oneHotCoefficients E model omegaSpec field space setup groupVector hv
    obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, _⟩ := graph
    have vSpan : E v span := (spanSpec v).mpr
      ⟨groupVector v hv, code, coefficients, ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩, fold⟩
    exact spanRows v vSpan
  · intro d group rows hd groupEdge rowEdge v hv
    have groupVector (u : M) (hu : E u group) : E u vectors := generatingSub u (groupSub d group hd groupEdge u hu)
    obtain ⟨span, _, spanSpec, rowsSub, _, _⟩ :=
      canonicalSpanRows_basis_properties E model omegaSpec field space finite actionSpec pointwise setup zeroValues linear
        groupVector (supportFinite d hd) (groupBound d group hd groupEdge) (rowsCanonical d group rows hd groupEdge rowEdge)
    exact ((spanSpec v).mp (rowsSub v hv)).2

#print axioms canonical_group_rows_same_span

#print axioms span_mono_of_generators_spanned
#print axioms indexed_replacements_same_span

end OAI.PartitionConsistency.InternalIndexedSpanReplacement
