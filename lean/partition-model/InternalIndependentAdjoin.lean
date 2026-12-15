import InternalSingleActiveCombination
import InternalIndependentSupportedCombination
import InternalNonzeroScaleSpan

/-! Adjoining a vector outside the span preserves internal independence. -/

namespace OAI.PartitionConsistency.InternalIndependentAdjoin

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalWordInduction InternalZeroWordFold InternalLinearBasis InternalFields
open InternalFunctionVectorSpace InternalIndependentSubsets InternalLinearSpan InternalVectorBridge
open InternalBasisCoordinateScaling InternalCombinationSupportedSpan InternalSubspaceCosets
open InternalIndependentSupportedCombination InternalSingleActiveCombination InternalNonzeroScaleSpan

variable {M : Type*} (E : M → M → Prop)

/-- An independent family remains independent after adjoining a vector
outside its span. All sets, operation graphs and finite combinations are
internal to the model. -/
theorem independent_adjoin_outside_span (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating enlarged alphabet evalProduct eval pivot : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (pivotIn : E pivot vectors)
    (outsideSpan : ¬ Spanned E w scalars vectors generating zero alphabet eval pivot)
    (enlargedSpec : ∀ x, E x enlarged ↔ E x generating ∨ x = pivot) :
    Independent E w scalars vectors enlarged scalarZero zero alphabet eval := by
  classical
  have enlargedSub (x : M) (hx : E x enlarged) : E x vectors := by
    rcases (enlargedSpec x).mp hx with old | eq
    · exact independent.1 x old
    · exact eq.symm ▸ pivotIn
  refine ⟨enlargedSub, ?_⟩
  intro code coefficients combination fold requested value coeffEdge
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, wordEdges⟩ :=
    combination_wordEdges E model combination
  have tagInfo := (realize_mapsTo E ![tags, n, enlarged] 0 1 2).mp
    ((realize_injection E ![tags, n, enlarged] 0 1 2).mp tagsInj).1
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tagsValues := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2
  have coeffValues := ((realize_functionOn E ![coefficients, n] 0 1).mp coeffInfo.1).2
  have inj := (realize_injection E ![tags, n, enlarged] 0 1 2).mp tagsInj
  have pivotCoeffZero : ∀ i scalar, E i n → EdgeSpec E tags i pivot →
      EdgeSpec E coefficients i scalar → scalar = scalarZero := by
    intro i scalar iIn tagAt coeffAt
    obtain ⟨singleton, singletonSpec⟩ := unorderedPair_exists E model pivot pivot
    have singletonMeaning (x : M) : E x singleton ↔ x = pivot := by
      simpa [or_self] using singletonSpec x
    obtain ⟨outside, left, right, leftCode, rightCode, leftValue, rightValue, outsideSpec,
      leftComb, _, leftFold, rightFold, _, rightSpan, sum,
      ⟨leftWord, leftWordMap, leftPair, leftTerms⟩, leftNonzero, preserved⟩ :=
      combinationFold_split_taggedFamily E model omegaSpec field space setup enlargedSub hn coeffMap
        tagsInj wordMap pair wordEdges fold (selected := singleton)
    have leftAt : EdgeSpec E left i scalar :=
      preserved i pivot scalar tagAt coeffAt ((singletonMeaning pivot).mpr rfl)
    have outsideSub (x : M) (hx : E x outside) : E x generating := by
      obtain ⟨newIn, notSingleton⟩ := (outsideSpec x).mp hx
      rcases (enlargedSpec x).mp newIn with old | eq
      · exact old
      · exact (notSingleton ((singletonMeaning x).mpr eq)).elim
    have rightOriginal : Spanned E w scalars vectors generating zero alphabet eval rightValue := by
      obtain ⟨c, a, comb, f⟩ := rightSpan
      exact ⟨c, a, combination_mono E outsideSub comb, f⟩
    have leftIn : E leftValue vectors := wordFold_result_mem E leftFold
    have rightIn : E rightValue vectors := wordFold_result_mem E rightFold
    obtain ⟨span, spanSub, spanSpec⟩ :=
      exists_linearSpanSubspace E model omegaSpec field space setup independent.1
    have rightInSpan := (spanSpec rightValue).mpr ⟨rightIn, rightOriginal⟩
    have leftInSpan := (coset_related_zero_iff E space.additiveGroup spanSub leftIn).mp
      ⟨rightValue, rightInSpan, sum⟩
    have leftOriginal := ((spanSpec leftValue).mp leftInSpan).2
    obtain ⟨ln, lt, lw, _, leftMap, _, _, leftCodePair, _⟩ := leftComb
    obtain ⟨sameN, sameWord⟩ := orderedPair_injective E leftCodePair leftPair
    subst ln
    subst lw
    have leftWordEdges (j letter : M) : EdgeSpec E leftWord j letter ↔ E j n ∧
        ∃ a v, EdgeSpec E left j a ∧ EdgeSpec E tags j v ∧ OrderedPairSpec E letter a v := by
      have wi := (realize_mapsTo E ![leftWord, n, alphabet] 0 1 2).mp leftWordMap
      constructor
      · intro edge
        have hj := edge_mem_domain E wi.1 edge
        obtain ⟨a, v, l, ca, tv, wl, lp⟩ := leftTerms j hj
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![leftWord, n] 0 1).mp wi.1).2 j hj
        have equal := (unique l wl).trans (unique letter edge).symm
        exact ⟨hj, a, v, ca, tv, equal ▸ lp⟩
      · rintro ⟨hj, a, v, ca, tv, lp⟩
        obtain ⟨a', v', l, ca', tv', wl, lp'⟩ := leftTerms j hj
        have leftInfo := (realize_mapsTo E ![left, n, scalars] 0 1 2).mp leftMap
        obtain ⟨_, _, uniqueA⟩ := ((realize_functionOn E ![left, n] 0 1).mp leftInfo.1).2 j hj
        obtain ⟨_, _, uniqueV⟩ := tagsValues j hj
        have ea := (uniqueA a' ca').trans (uniqueA a ca).symm
        have ev := (uniqueV v' tv').trans (uniqueV v tv).symm
        subst a'
        subst v'
        have equal := orderedPair_unique E model lp lp'
        exact equal.symm ▸ wl
    have leftOthers (j a : M) (hj : E j n) (jne : j ≠ i) (edge : EdgeSpec E left j a) :
        a = scalarZero := by
      by_contra nonzero
      obtain ⟨v, tv, _⟩ := tagsValues j hj
      have pivotEq := (singletonMeaning v).mp (leftNonzero j v a tv edge nonzero)
      subst v
      exact jne (inj.2 j i pivot hj iIn tv tagAt)
    have scalarIn := coeffInfo.2 i scalar iIn coeffAt
    obtain ⟨scaled, ⟨_, scale⟩, _⟩ := existsUnique_action E model space ⟨scalar, scalarIn⟩ ⟨pivot, pivotIn⟩
    have leftEq : leftValue = scaled := combination_one_active_value E model omegaSpec field space setup
      enlargedSub hn leftMap tagsInj leftWordMap leftPair leftWordEdges leftFold iIn tagAt leftAt leftOthers scale
    have scaledSpan : Spanned E w scalars vectors generating zero alphabet eval scaled := leftEq ▸ leftOriginal
    exact (multiple_in_span_of_outside E model omegaSpec field space setup independent.1 scalarIn pivotIn
      outsideSpan scale scaledSpan).1
  have supported : ∀ i v a, EdgeSpec E tags i v → EdgeSpec E coefficients i a →
      a ≠ scalarZero → E v generating := by
    intro i v a tag coeff nonzero
    have iIn := edge_mem_domain E tagInfo.1 tag
    rcases (enlargedSpec v).mp (tagInfo.2 i v iIn tag) with old | eq
    · exact old
    · subst v
      exact (nonzero (pivotCoeffZero i a iIn tag coeff)).elim
  exact supported_zeroCombination_coefficients_zero E model omegaSpec field space setup enlargedSub independent
    hn coeffMap tagsInj wordMap pair terms fold supported requested value coeffEdge

end OAI.PartitionConsistency.InternalIndependentAdjoin
