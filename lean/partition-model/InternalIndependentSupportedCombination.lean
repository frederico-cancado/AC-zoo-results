import InternalCombinationSupportedSpan
import InternalDisjointIndependentSpans
import InternalIndexedSpanReplacement

/-! Zero combinations supported on an independent subfamily. -/

namespace OAI.PartitionConsistency.InternalIndependentSupportedCombination

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalLinearSpan InternalFields InternalIndependentSubsets InternalBasisCoordinates InternalBasisCoefficientGraph
open InternalCombinationCodeUnique InternalFiniteCoefficientRealization InternalCoefficientGraphInjective
open InternalSubspaceCosets InternalDisjointIndependentSpans InternalWordCodes InternalZeroWordFold
open InternalFiniteSets InternalFiniteOrdinalTypes InternalPointwiseOperations InternalIndexedCombination
open InternalBasisCoordinateScaling InternalPaddedCombination InternalZeroWordFold
open InternalIndexedSpanReplacement InternalCombinationSupportedSpan InternalBasisCoordinateScaling
open InternalFiniteLinearOrder InternalCanonicalSpanRows InternalPointwiseLaws InternalScalarActionLaws

variable {M : Type*} (E : M → M → Prop)

/-! The aligned realization retains the same combination code as its graph. -/
theorem supported_graph_has_aligned_realization (model : Models E ZF)
    {w scalars scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval graph support : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (graphMap : Realize E ![graph, generating, scalars] (mapsTo 0 1 2))
    (finite : Realize E ![support] finiteFormula) (supportSpec : SupportSpec E generating scalarZero graph support) :
    ∃ vector code coefficients, CombinationGraph E w scalars generating scalarZero alphabet code graph ∧
      Combination E w scalars support alphabet code coefficients ∧
      WordFold E w alphabet eval vectors zero code vector := by
  classical
  obtain ⟨w', hw', n, hn, tags, tagsInjSupport, tagsSurj⟩ := (realize_finiteFormula E support).mp finite
  have omegaEq := omega_unique E model hw' omegaSpec
  subst w'
  have tagInfo := (realize_injection E ![tags, n, support] 0 1 2).mp tagsInjSupport
  have tagMap := (realize_mapsTo E ![tags, n, support] 0 1 2).mp tagInfo.1
  have supportSub (v : M) (hv : E v support) : E v generating := ((supportSpec v).mp hv).1
  have tagsInj : Realize E ![tags, n, generating] (injection 0 1 2) :=
    (realize_injection E ![tags, n, generating] 0 1 2).mpr
      ⟨(realize_mapsTo E ![tags, n, generating] 0 1 2).mpr
        ⟨tagMap.1, fun i v hi edge => supportSub v (tagMap.2 i v hi edge)⟩, tagInfo.2⟩
  have onto := (realize_surjection E ![tags, n, support] 0 1 2).mp tagsSurj
  have graphInfo := (realize_mapsTo E ![graph, generating, scalars] 0 1 2).mp graphMap
  obtain ⟨code, coefficients, word, combination, pair, coeffEdges, wordEdges⟩ :=
    exists_combination_of_coefficientGraph E model hn setup.1 generatingSub tagsInj graphMap
  have assignment : CoefficientAssignment E tags coefficients scalarZero generating graph := by
    refine ⟨graphInfo.1, ?_⟩
    intro v a
    constructor
    · intro edge
      have vIn := edge_mem_domain E graphInfo.1 edge
      refine ⟨vIn, ?_⟩
      by_cases appears : ∃ i, EdgeSpec E tags i v
      · obtain ⟨i, tag⟩ := appears
        have hi := edge_mem_domain E tagMap.1 tag
        exact .inl ⟨i, tag, (coeffEdges i a).mpr ⟨hi, v, tag, edge⟩⟩
      · have zeroValue : a = scalarZero := by
          by_contra nonzero
          have supportIn := (supportSpec v).mpr ⟨vIn, a, edge, nonzero⟩
          obtain ⟨i, _, tag⟩ := onto.2 v supportIn
          exact appears ⟨i, tag⟩
        exact .inr ⟨appears, zeroValue⟩
    · rintro ⟨vIn, ⟨i, tag, coeff⟩ | ⟨absent, eq⟩⟩
      · obtain ⟨hi, other, otherTag, valueEdge⟩ := (coeffEdges i a).mp coeff
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagMap.1).2 i hi
        have same := (unique other otherTag).trans (unique v tag).symm
        exact same ▸ valueEdge
      · obtain ⟨value, valueEdge, _⟩ := ((realize_functionOn E ![graph, generating] 0 1).mp graphInfo.1).2 v vIn
        have same : value = scalarZero := by
          by_contra nonzero
          have supportIn := (supportSpec v).mpr ⟨vIn, value, valueEdge, nonzero⟩
          obtain ⟨i, _, tag⟩ := onto.2 v supportIn
          exact absent ⟨i, tag⟩
        exact eq.symm ▸ same ▸ valueEdge
  obtain ⟨n', tags', word', hn', coeffMap, tagsInj', wordMap, pair', terms⟩ := combination
  obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair' pair
  subst n'
  subst word'
  have codeSpec : Realize E ![w, alphabet, code] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨n, hn, word, wordMap, pair⟩
  obtain ⟨vector, ⟨_, fold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 codeSpec
  have fold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, code, vector] 0 1 2 3 4 5 6).mp fold
  have termsNew (i : M) (hi : E i n) : ∃ a v letter, EdgeSpec E coefficients i a ∧
      EdgeSpec E tags i v ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v := by
    obtain ⟨a, ca, _⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp
      ((realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap).1).2 i hi
    obtain ⟨v, tv, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagMap.1).2 i hi
    obtain ⟨letter, letterPair⟩ := orderedPair_exists E model a v
    exact ⟨a, v, letter, ca, tv, (wordEdges i letter).mpr ⟨hi, a, v, ca, tv, letterPair⟩, letterPair⟩
  have graphSpec : CombinationGraph E w scalars generating scalarZero alphabet code graph :=
    ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, termsNew, assignment⟩
  exact ⟨vector, code, coefficients, graphSpec,
    ⟨n, tags, word, hn, coeffMap, tagsInjSupport, wordMap, pair, termsNew⟩, fold'⟩


/-- A zero combination supported on an independent subset has only zero
coefficients, even if its tag list also contains zero-weighted outside tags. -/
theorem supported_zeroCombination_coefficients_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating selected alphabet evalProduct eval n tags word code coefficients : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (selectedIndependent : Independent E w scalars vectors selected scalarZero zero alphabet eval)
    (hn : E n w) (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tagsInj : Realize E ![tags, n, generating] (injection 0 1 2))
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (terms : ∀ i, E i n → ∃ a v letter, EdgeSpec E coefficients i a ∧
      EdgeSpec E tags i v ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v)
    (fold : WordFold E w alphabet eval vectors zero code zero)
    (selectedTags : ∀ i v a, EdgeSpec E tags i v → EdgeSpec E coefficients i a → a ≠ scalarZero → E v selected) :
    ∀ i a, EdgeSpec E coefficients i a → a = scalarZero := by
  classical
  obtain ⟨graph, graphMap, ⟨support, supportFinite, supportSpec⟩, assignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj coeffMap
  have graphSpec : CombinationGraph E w scalars generating scalarZero alphabet code graph :=
    ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩
  have vectorGraph : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval zero graph :=
    ⟨code, graphSpec, fold⟩
  have supportSub (v : M) (hv : E v support) : E v selected := by
    obtain ⟨_, a, edge, ne⟩ := (supportSpec v).mp hv
    rcases ((assignment.2 v a).mp edge).2 with ⟨i, tag, coeff⟩ | ⟨_, eq⟩
    · exact selectedTags i v a tag coeff ne
    · exact (ne eq).elim
  obtain ⟨value, selectedCode, selectedCoeffs, selectedGraph, selectedComb, selectedFold⟩ :=
    supported_graph_has_aligned_realization E model omegaSpec space setup generatingSub graphMap supportFinite supportSpec
  have valueGraph : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval value graph :=
    ⟨selectedCode, selectedGraph, selectedFold⟩
  have valueEq := vectorCoefficientGraph_same_implies_equal E model omegaSpec field space setup generatingSub valueGraph vectorGraph
  subst value
  have selectedComb' := combination_mono E supportSub selectedComb
  have allSelected := selectedIndependent.2 selectedCode selectedCoeffs selectedComb' selectedFold
  intro i a coeffEdge
  by_contra ne
  have ci := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have ti := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  have hi := edge_mem_domain E ci.1 coeffEdge
  obtain ⟨v, tag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp ti.1).2 i hi
  have vIn := ti.2 i v hi tag
  have ga : EdgeSpec E graph v a := (assignment.2 v a).mpr ⟨vIn, .inl ⟨i, tag, coeffEdge⟩⟩
  obtain ⟨otherCoeffs, otherN, otherTags, otherWord, ohn, ocm, otm, owm, op, oterms, otherAssignment⟩ := selectedGraph
  have selectedCombFull := combination_mono E (fun v hv => ((supportSpec v).mp hv).1) selectedComb
  obtain ⟨sn, st, sw, shn, scm, sti, swm, sp, sterms⟩ := selectedCombFull
  have same := combination_presentations_unique E model ohn ocm otm owm op oterms shn scm sti swm sp sterms
  have coeffEq : otherCoeffs = selectedCoeffs := same.2.2
  subst otherCoeffs
  rcases ((otherAssignment.2 v a).mp ga).2 with ⟨j, _, otherCoeff⟩ | ⟨_, eq⟩
  · exact ne (allSelected j a otherCoeff)
  · exact ne eq

/-- If vectors from disjoint spans of one independent family add to zero,
the first vector is zero. -/
theorem zero_sum_disjoint_independent_spans (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating left right alphabet evalProduct eval x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (leftSub : ∀ v, E v left → E v generating) (rightSub : ∀ v, E v right → E v generating)
    (disjoint : ∀ v, E v left → E v right → False)
    (leftSpan : Spanned E w scalars vectors left zero alphabet eval x)
    (rightSpan : Spanned E w scalars vectors right zero alphabet eval y)
    (sum : StepValue E add x y zero) : x = zero := by
  have rightVector (v : M) (hv : E v right) : E v vectors := independent.1 v (rightSub v hv)
  obtain ⟨span, sub, spanSpec⟩ := exists_linearSpanSubspace E model omegaSpec field space setup rightVector
  have yIn : E y vectors := by
    obtain ⟨_, _, _, f⟩ := rightSpan
    exact wordFold_result_mem E f
  have xIn : E x vectors := by
    obtain ⟨_, _, _, f⟩ := leftSpan
    exact wordFold_result_mem E f
  have ySpan : E y span := (spanSpec y).mpr ⟨yIn, rightSpan⟩
  have xSpan : E x span := (coset_related_zero_iff E space.additiveGroup sub xIn).mp ⟨y, ySpan, sum⟩
  exact independent_disjoint_spans_intersect_zero E model omegaSpec field space setup independent leftSub rightSub disjoint
    leftSpan ((spanSpec x).mp xSpan).2

/-- In a zero combination of replacement rows, every coefficient belonging
to an independently generated block is zero when the other rows lie in the
span of a disjoint part of the original independent family. -/
theorem zeroCombination_selectedBlock_coeff_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating group other rows selectedRows alphabet evalProduct eval n tags word code coefficients i row a : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (groupSub : ∀ v, E v group → E v generating) (otherSub : ∀ v, E v other → E v generating)
    (disjoint : ∀ v, E v group → E v other → False)
    (rowsSub : ∀ v, E v rows → E v vectors)
    (selectedIndependent : Independent E w scalars vectors selectedRows scalarZero zero alphabet eval)
    (selectedSpan : ∀ v, E v selectedRows → Spanned E w scalars vectors group zero alphabet eval v)
    (otherSpan : ∀ v, E v rows → ¬ E v selectedRows → Spanned E w scalars vectors other zero alphabet eval v)
    (hn : E n w) (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tagsInj : Realize E ![tags, n, rows] (injection 0 1 2))
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2)) (pair : OrderedPairSpec E code n word)
    (wordEdges : ∀ j letter, EdgeSpec E word j letter ↔ E j n ∧ ∃ c v,
      EdgeSpec E coefficients j c ∧ EdgeSpec E tags j v ∧ OrderedPairSpec E letter c v)
    (fold : WordFold E w alphabet eval vectors zero code zero)
    (tag : EdgeSpec E tags i row) (selectedIn : E row selectedRows) (coeffEdge : EdgeSpec E coefficients i a) :
    a = scalarZero := by
  obtain ⟨outsideRows, left, right, leftCode, rightCode, leftValue, rightValue, outsideSpec,
    leftComb, _, leftFold, _, leftSpan, rightSpan, sum, ⟨leftWord, leftWordMap, leftPair, leftTerms⟩,
    leftNonzero, preserved⟩ :=
    combinationFold_split_taggedFamily E model omegaSpec field space setup rowsSub hn coeffMap tagsInj wordMap pair wordEdges fold
      (selected := selectedRows)
  have groupVectors (v : M) (hv : E v group) : E v vectors := independent.1 v (groupSub v hv)
  have otherVectors (v : M) (hv : E v other) : E v vectors := independent.1 v (otherSub v hv)
  have leftOriginal : Spanned E w scalars vectors group zero alphabet eval leftValue :=
    span_mono_of_generators_spanned E model omegaSpec field space setup groupVectors selectedSpan leftSpan
  have rightOriginal : Spanned E w scalars vectors other zero alphabet eval rightValue :=
    span_mono_of_generators_spanned E model omegaSpec field space setup otherVectors
      (fun v hv => otherSpan v ((outsideSpec v).mp hv).1 ((outsideSpec v).mp hv).2) rightSpan
  have leftZero := zero_sum_disjoint_independent_spans E model omegaSpec field space setup independent groupSub otherSub
    disjoint leftOriginal rightOriginal sum
  subst leftValue
  obtain ⟨ln, lt, lw, _, leftCoeffMap, _, _, leftPair', _⟩ := leftComb
  obtain ⟨sameN, _⟩ := orderedPair_injective E leftPair' leftPair
  subst ln
  have allZero := supported_zeroCombination_coefficients_zero E model omegaSpec field space setup rowsSub selectedIndependent
    hn leftCoeffMap tagsInj leftWordMap leftPair leftTerms leftFold leftNonzero
  exact allZero i a (preserved i row a tag coeffEdge selectedIn)

/-- Canonical normalized replacement rows from all exact-support groups
form an independent family. -/
theorem canonicalRows_independent (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval generating supports groups relation replacements unionRows : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (linear : LinearOn E relation domain)
    (independent : Independent E w scalars vectors generating zero zeroVector alphabet eval)
    (groupsOn : Realize E ![groups, supports] (functionOn 0 1))
    (replacementsOn : Realize E ![replacements, supports] (functionOn 0 1))
    (supportFinite : ∀ d, E d supports → Realize E ![d] finiteFormula)
    (groupEdges : ∀ d group, EdgeSpec E groups d group → ∀ v,
      E v group ↔ E v generating ∧ SupportSpec E domain zero v d)
    (groupBound : ∀ d group, E d supports → EdgeSpec E groups d group →
      ∀ v x a, E v group → EdgeSpec E v x a → a ≠ zero → E x d)
    (rowsCanonical : ∀ d group rows, E d supports → EdgeSpec E groups d group → EdgeSpec E replacements d rows →
      CanonicalSpanRows E w scalars vectors group zero zeroVector alphabet eval domain relation one rows)
    (unionSpec : ∀ row, E row unionRows ↔ ∃ d rows, E d supports ∧ EdgeSpec E replacements d rows ∧ E row rows) :
    Independent E w scalars vectors unionRows zero zeroVector alphabet eval := by
  classical
  have groupSub (d group : M) (edge : EdgeSpec E groups d group) (v : M) (hv : E v group) : E v generating :=
    ((groupEdges d group edge v).mp hv).1
  have localProperties (d group rows : M) (hd : E d supports) (ge : EdgeSpec E groups d group)
      (re : EdgeSpec E replacements d rows) :=
    canonicalSpanRows_basis_properties E model omegaSpec field space finite actionSpec pointwise setup zeroValues linear
      (fun v hv => independent.1 v (groupSub d group ge v hv)) (supportFinite d hd) (groupBound d group hd ge)
      (rowsCanonical d group rows hd ge re)
  have rowInSpan (d group rows v : M) (hd : E d supports) (ge : EdgeSpec E groups d group)
      (re : EdgeSpec E replacements d rows) (hv : E v rows) :
      Spanned E w scalars vectors group zeroVector alphabet eval v := by
    obtain ⟨span, _, spec, rowsSub, _, _⟩ := localProperties d group rows hd ge re
    exact ((spec v).mp (rowsSub v hv)).2
  have rowsSub (v : M) (hv : E v unionRows) : E v vectors := by
    obtain ⟨d, localRows, hd, re, hr⟩ := (unionSpec v).mp hv
    obtain ⟨group, ge, _⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 d hd
    obtain ⟨_, _, _, f⟩ := rowInSpan d group localRows v hd ge re hr
    exact wordFold_result_mem E f
  refine ⟨rowsSub, ?_⟩
  intro code coefficients combination zeroFold i a coeffEdge
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, _, wordEdges⟩ :=
    combination_wordEdges E model combination
  have ci := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have ti := (realize_mapsTo E ![tags, n, unionRows] 0 1 2).mp
    ((realize_injection E ![tags, n, unionRows] 0 1 2).mp tagsInj).1
  have hi := edge_mem_domain E ci.1 coeffEdge
  obtain ⟨row, tag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp ti.1).2 i hi
  have rowIn := ti.2 i row hi tag
  obtain ⟨d, selectedRows, hd, re, rowSelected⟩ := (unionSpec row).mp rowIn
  obtain ⟨group, ge, _⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 d hd
  obtain ⟨_, _, _, _, selectedIndependent, _⟩ := localProperties d group selectedRows hd ge re
  let p : Formula 2 := (Formula.mem 1 0).neg
  obtain ⟨other, otherRaw⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![group] generating
  have otherSpec (v : M) : E v other ↔ E v generating ∧ ¬ E v group := otherRaw v
  have otherSpan (v : M) (hv : E v unionRows) (notSelected : ¬ E v selectedRows) :
      Spanned E w scalars vectors other zeroVector alphabet eval v := by
    obtain ⟨d', rows', hd', re', vr⟩ := (unionSpec v).mp hv
    have different : d' ≠ d := by
      intro eq
      subst d'
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![replacements, supports] 0 1).mp replacementsOn).2 d hd
      have same := (unique rows' re').trans (unique selectedRows re).symm
      exact notSelected (same ▸ vr)
    obtain ⟨group', ge', _⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 d' hd'
    have subsetOther (u : M) (hu : E u group') : E u other := by
      have uGen := groupSub d' group' ge' u hu
      have outside : ¬ E u group := by
        intro ug
        have s' := ((groupEdges d' group' ge' u).mp hu).2
        have s := ((groupEdges d group ge u).mp ug).2
        exact different (model_extensionality E model fun x => (s' x).trans (s x).symm)
      exact (otherSpec u).mpr ⟨uGen, outside⟩
    obtain ⟨c, co, comb, f⟩ := rowInSpan d' group' rows' v hd' ge' re' vr
    exact ⟨c, co, combination_mono E subsetOther comb, f⟩
  exact zeroCombination_selectedBlock_coeff_zero E model omegaSpec field space setup independent
    (groupSub d group ge) (fun v hv => ((otherSpec v).mp hv).1)
    (fun v vg vo => ((otherSpec v).mp vo).2 vg) rowsSub selectedIndependent
    (rowInSpan d group selectedRows · hd ge re) otherSpan hn coeffMap tagsInj wordMap pair wordEdges zeroFold
    tag rowSelected coeffEdge

#print axioms canonicalRows_independent

#print axioms zeroCombination_selectedBlock_coeff_zero

#print axioms zero_sum_disjoint_independent_spans

#print axioms supported_zeroCombination_coefficients_zero

end OAI.PartitionConsistency.InternalIndependentSupportedCombination
