import InternalCombinationMaskSplit
import InternalBasisSpanSupport

/-! Finite combinations are spanned by their nonzero tagged generators. -/

namespace OAI.PartitionConsistency.InternalCombinationSupportedSpan

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalLinearSpan
open InternalFields InternalBasisSpanSupport InternalBasisCoordinates InternalBasisCoefficientGraph InternalCombinationCodeUnique
open InternalIndexedCombination InternalCombinationMaskSplit InternalBasisCoordinateScaling InternalWordCodes InternalZeroWordFold
open InternalAlignedCombinationAddition InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

/-- If every tag carrying a nonzero coefficient belongs to a selected set,
the finite combination value belongs to the selected set's span. -/
theorem combination_nonzeroTags_spanned (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating selected alphabet evalProduct eval n tags word code coefficients result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (hn : E n w) (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tagsInj : Realize E ![tags, n, generating] (injection 0 1 2))
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (terms : ∀ i, E i n → ∃ a v letter, EdgeSpec E coefficients i a ∧
      EdgeSpec E tags i v ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v)
    (fold : WordFold E w alphabet eval vectors zero code result)
    (selectedTags : ∀ i v a, EdgeSpec E tags i v → EdgeSpec E coefficients i a → a ≠ scalarZero → E v selected) :
    Spanned E w scalars vectors selected zero alphabet eval result := by
  obtain ⟨graph, graphMap, ⟨support, supportFinite, supportSpec⟩, assignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj coeffMap
  have graphSpec : CombinationGraph E w scalars generating scalarZero alphabet code graph :=
    ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩
  have vectorGraph : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval result graph :=
    ⟨code, graphSpec, fold⟩
  apply basisSupported_spanned E model omegaSpec field space setup generatingSub vectorGraph graphMap supportFinite supportSpec
  intro v hv
  obtain ⟨_, a, edge, ne⟩ := (supportSpec v).mp hv
  rcases ((assignment.2 v a).mp edge).2 with ⟨i, tag, coeff⟩ | ⟨_, eq⟩
  · exact selectedTags i v a tag coeff ne
  · exact (ne eq).elim

private def taggedIn : Formula 3 := .ex ((edge 0 2 3).conj (Formula.mem 3 1))

private theorem realize_taggedIn (tags selected i : M) :
    Realize E (Fin.snoc ![tags, selected] i) taggedIn ↔ ∃ v, EdgeSpec E tags i v ∧ E v selected := by
  simp [taggedIn, Realize, realize_edge]

/-- The indices whose tags lie in a selected family form an internal set. -/
theorem exists_taggedIndexSet (model : Models E ZF) {n tags selected : M} :
    ∃ indices, ∀ i, E i indices ↔ E i n ∧ ∃ v, EdgeSpec E tags i v ∧ E v selected := by
  obtain ⟨indices, spec⟩ := (realize_separation E taggedIn).mp
    (model _ (IsZFAxiom.separation taggedIn)) ![tags, selected] n
  exact ⟨indices, fun i => (spec i).trans (and_congr_right fun _ => realize_taggedIn E tags selected i)⟩

/-- Given an explicitly tagged finite combination, split it into a value in
the span of a selected family and a value in the span of its complement. -/
theorem combinationFold_split_taggedFamily (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating selected alphabet evalProduct eval n tags word code coefficients result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (hn : E n w) (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tagsInj : Realize E ![tags, n, generating] (injection 0 1 2))
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (wordEdges : ∀ i letter, EdgeSpec E word i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v)
    (fold : WordFold E w alphabet eval vectors zero code result) :
    ∃ outside left right leftCode rightCode leftValue rightValue,
      (∀ v, E v outside ↔ E v generating ∧ ¬ E v selected) ∧
      Combination E w scalars generating alphabet leftCode left ∧
      Combination E w scalars generating alphabet rightCode right ∧
      WordFold E w alphabet eval vectors zero leftCode leftValue ∧
      WordFold E w alphabet eval vectors zero rightCode rightValue ∧
      Spanned E w scalars vectors selected zero alphabet eval leftValue ∧
      Spanned E w scalars vectors outside zero alphabet eval rightValue ∧
      StepValue E add leftValue rightValue result ∧
      (∃ leftWord, Realize E ![leftWord, n, alphabet] (mapsTo 0 1 2) ∧
        OrderedPairSpec E leftCode n leftWord ∧ ∀ i, E i n → ∃ a v letter,
          EdgeSpec E left i a ∧ EdgeSpec E tags i v ∧ EdgeSpec E leftWord i letter ∧
            OrderedPairSpec E letter a v) ∧
      (∀ i v a, EdgeSpec E tags i v → EdgeSpec E left i a → a ≠ scalarZero → E v selected) ∧
      (∀ i v a, EdgeSpec E tags i v → EdgeSpec E coefficients i a → E v selected → EdgeSpec E left i a) := by
  classical
  obtain ⟨indices, indexSpec⟩ := exists_taggedIndexSet E model (n := n) (tags := tags) (selected := selected)
  let p : Formula 2 := (Formula.mem 1 0).neg
  obtain ⟨outside, outsideRaw⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![selected] generating
  have outsideSpec (v : M) : E v outside ↔ E v generating ∧ ¬ E v selected := outsideRaw v
  obtain ⟨_, left, right, _, leftMap, rightMap, leftEdges, rightEdges, pointwise⟩ :=
    exists_complementaryCoefficientMasks E model field coeffMap (selected := indices)
  obtain ⟨leftCode, leftWord, leftComb, leftPair, leftWordMap, leftWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 generatingSub tagsInj leftMap
  obtain ⟨rightCode, rightWord, rightComb, rightPair, rightWordMap, rightWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 generatingSub tagsInj rightMap
  have codeSpec (c f : M) (wm : Realize E ![f, n, alphabet] (mapsTo 0 1 2))
      (pairSpec : OrderedPairSpec E c n f) : Realize E ![w, alphabet, c] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, c] 0 1 2).mpr ⟨n, hn, f, wm, pairSpec⟩
  obtain ⟨leftValue, ⟨_, leftFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 (codeSpec leftCode leftWord leftWordMap leftPair)
  obtain ⟨rightValue, ⟨_, rightFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 (codeSpec rightCode rightWord rightWordMap rightPair)
  have lf : WordFold E w alphabet eval vectors zero leftCode leftValue :=
    (realize_wordFold E ![w, alphabet, eval, vectors, zero, leftCode, leftValue] 0 1 2 3 4 5 6).mp leftFold
  have rf : WordFold E w alphabet eval vectors zero rightCode rightValue :=
    (realize_wordFold E ![w, alphabet, eval, vectors, zero, rightCode, rightValue] 0 1 2 3 4 5 6).mp rightFold
  have tagInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  have tagMap : Realize E ![tags, n, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, n, vectors] 0 1 2).mpr
      ⟨tagInfo.1, fun i v hi edge => generatingSub v (tagInfo.2 i v hi edge)⟩
  have sum := combinationFold_add_aligned E model omegaSpec hn space setup tagMap leftMap rightMap coeffMap
    leftWordMap rightWordMap wordMap leftPair rightPair pair leftWordEdges rightWordEdges wordEdges pointwise lf rf fold
  have termsFor (coeff word' : M) (wm : Realize E ![word', n, alphabet] (mapsTo 0 1 2))
      (we : ∀ i letter, EdgeSpec E word' i letter ↔ E i n ∧ ∃ a v,
        EdgeSpec E coeff i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v) :
      ∀ i, E i n → ∃ a v letter, EdgeSpec E coeff i a ∧ EdgeSpec E tags i v ∧
        EdgeSpec E word' i letter ∧ OrderedPairSpec E letter a v := by
    intro i hi
    obtain ⟨letter, edge, _⟩ := ((realize_functionOn E ![word', n] 0 1).mp
      ((realize_mapsTo E ![word', n, alphabet] 0 1 2).mp wm).1).2 i hi
    obtain ⟨_, a, v, ca, tv, lp⟩ := (we i letter).mp edge
    exact ⟨a, v, letter, ca, tv, edge, lp⟩
  have leftNonzero (i v a : M) (tag : EdgeSpec E tags i v) (coeff : EdgeSpec E left i a)
      (ne : a ≠ scalarZero) : E v selected := by
    rcases ((leftEdges i a).mp coeff).2 with ⟨hi, _⟩ | ⟨_, azero⟩
    · obtain ⟨_, u, tu, hu⟩ := (indexSpec i).mp hi
      have iIn := edge_mem_domain E tagInfo.1 tag
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i iIn
      have eq := (unique u tu).trans (unique v tag).symm
      exact eq ▸ hu
    · exact (ne azero).elim
  have lspan : Spanned E w scalars vectors selected zero alphabet eval leftValue := by
    exact combination_nonzeroTags_spanned E model omegaSpec field space setup generatingSub hn leftMap tagsInj
      leftWordMap leftPair (termsFor left leftWord leftWordMap leftWordEdges) lf leftNonzero
  have rspan : Spanned E w scalars vectors outside zero alphabet eval rightValue := by
    apply combination_nonzeroTags_spanned E model omegaSpec field space setup generatingSub hn rightMap tagsInj
      rightWordMap rightPair (termsFor right rightWord rightWordMap rightWordEdges) rf
    intro i v a tag coeff ne
    rcases ((rightEdges i a).mp coeff).2 with ⟨hi, _⟩ | ⟨_, azero⟩
    · have iIn := edge_mem_domain E tagInfo.1 tag
      have notSelected : ¬ E v selected := fun hv => hi ((indexSpec i).mpr ⟨iIn, v, tag, hv⟩)
      exact (outsideSpec v).mpr ⟨tagInfo.2 i v iIn tag, notSelected⟩
    · exact (ne azero).elim
  refine ⟨outside, left, right, leftCode, rightCode, leftValue, rightValue, outsideSpec,
    leftComb, rightComb, lf, rf, lspan, rspan, sum, ⟨leftWord, leftWordMap, leftPair,
      termsFor left leftWord leftWordMap leftWordEdges⟩, leftNonzero, ?_⟩
  intro i v a tag coeff selectedIn
  have iIn := edge_mem_domain E tagInfo.1 tag
  exact (leftEdges i a).mpr ⟨iIn, .inl ⟨(indexSpec i).mpr ⟨iIn, v, tag, selectedIn⟩, coeff⟩⟩

#print axioms exists_taggedIndexSet
#print axioms combinationFold_split_taggedFamily

#print axioms combination_nonzeroTags_spanned

end OAI.PartitionConsistency.InternalCombinationSupportedSpan
