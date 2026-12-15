import InternalStrippedBlockWitness
import InternalInverseCancellation
import InternalReducedAssociativity
import InternalReducedAppendProduct
import InternalCanonicalMarkerCenter

/-! Reduction of the explicit symmetric spelling of a marker conjugate. -/

namespace OAI.PartitionConsistency.InternalMarkerConjugateReduction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordFold InternalWordReduction InternalWordMonoid
  InternalWordConcatenation InternalReducedWords InternalReducedProduct InternalReducedAssociativity
  InternalRewriteCongruence InternalInverseWords InternalInverseCancellation InternalGroupTable InternalGroupConjugation
  InternalSignedLetterValues InternalReducedAppendProduct InternalCanonicalMarkerCenter

variable {M : Type*} (E : M → M → Prop)

/-- For a reduced initial word followed by a marker with no cancellation,
the group conjugate is the reduction of the literal symmetric spelling
`initial · marker · inverse(initial)`. This does not assert that the literal
spelling is already reduced. -/
theorem markerConjugate_is_symmetricWordReduction_fixedGraph (model : Models E ZF)
    {w alphabet words inverse reduced square op zero initial positive marker middle q inverseProduct inverseOp inverseWords : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (symmetric : ∀ a b, EdgeSpec E inverse a b → EdgeSpec E inverse b a)
    (empty : EmptyWord E w alphabet zero)
    (inverseGraph : InvertingGraph E w alphabet words inverse zero inverseProduct inverseOp)
    (inverseWordsMap : Realize E ![inverseWords, words, words] (mapsTo 0 1 2))
    (inverseEdges : ∀ code result, EdgeSpec E inverseWords code result ↔ E code words ∧ E result words ∧
      WordFold E w alphabet inverseOp words zero code result)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (group : GroupTable E reduced square op zero)
    (sourceProduct : ∀ a b c, StepValue E op a b c → ReducedProduct E w alphabet words inverse a b c)
    (initialIn : E initial reduced) (markerIn : E marker reduced) (middleIn : E middle reduced)
    (positiveIn : E positive alphabet)
    (positiveAppend : Realize E ![zero, positive, marker] (wordAppend 0 1 2))
    (middleAppend : Realize E ![initial, positive, middle] (wordAppend 0 1 2))
    (conjugate : Conjugates E reduced op zero marker initial q) :
    ∃ rawInverse normalizedInverse raw,
      EdgeSpec E inverseWords initial rawInverse ∧
      WordFold E w alphabet inverseOp words zero initial rawInverse ∧
      WordReduction E w alphabet words inverse rawInverse normalizedInverse ∧
      WordConcatenation E w alphabet words initial marker middle ∧
      WordConcatenation E w alphabet words middle rawInverse raw ∧
      WordReduction E w alphabet words inverse raw q := by
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have initialWords := (codes initial).mpr (wordReduced_code E ((reducedMembers initial).mp initialIn))
  have middleWords := (codes middle).mpr (wordReduced_code E ((reducedMembers middle).mp middleIn))
  have markerWords := (codes marker).mpr (wordReduced_code E ((reducedMembers marker).mp markerIn))
  have zeroReduced := (reducedMembers zero).mpr (emptyWord_reduced E empty)
  have zeroWords := (codes zero).mpr (emptyWord_is_wordCode E empty)
  have selfReduction (x : M) (xIn : E x reduced) : WordReduction E w alphabet words inverse x x := by
    have xWords := (codes x).mpr (wordReduced_code E ((reducedMembers x).mp xIn))
    obtain ⟨out, _, reduction⟩ := exists_wordReduction (inverse := inverse) E model omegaSpec wordsSpec xWords
    exact (wordReduction_fixes_reduced E model omegaSpec wordsSpec ((reducedMembers x).mp xIn) reduction) ▸ reduction
  have inverseInfo := (realize_mapsTo E ![inverseWords, words, words] 0 1 2).mp inverseWordsMap
  obtain ⟨rawInverse, inverseEdge, _⟩ := ((realize_functionOn E ![inverseWords, words] 0 1).mp inverseInfo.1).2 initial initialWords
  obtain ⟨_, rawInverseWords, inverseFold⟩ := (inverseEdges initial rawInverse).mp inverseEdge
  obtain ⟨normalizedInverse, normalizedWords, inverseReduction⟩ :=
    exists_wordReduction (inverse := inverse) E model omegaSpec wordsSpec rawInverseWords
  have normalizedIn := (reducedMembers normalizedInverse).mpr
    (wordReduction_output_reduced E model omegaSpec wordsSpec rawInverseWords inverseReduction)
  obtain ⟨rightRaw, rightConcat, _⟩ := existsUnique_concatenation E model omegaSpec wordsSpec initialWords rawInverseWords
  obtain ⟨leftRaw, leftConcat, _⟩ := existsUnique_concatenation E model omegaSpec wordsSpec rawInverseWords initialWords
  obtain ⟨rightCancel, _⟩ := wordInverse_cancels E model omegaSpec wordsSpec inverseMap symmetric empty inverseGraph
    initialWords inverseFold rightConcat leftConcat
  obtain ⟨rightValue, ⟨_, rightProduct⟩, _⟩ :=
    existsUnique_reducedProduct (inverse := inverse) E model omegaSpec wordsSpec initialWords normalizedWords
  have rightRun := wordReduction_concat_to_product E model omegaSpec wordsSpec inverseMap symmetric initialWords rawInverseWords
    (selfReduction initial initialIn) inverseReduction rightConcat rightProduct
  have rightEq : rightValue = zero := (reductionEqual_iff_results_equal E model omegaSpec wordsSpec
    rightCancel.1 zeroWords rightRun (selfReduction zero zeroReduced)).mp rightCancel
  have rightProductZero : ReducedProduct E w alphabet words inverse initial normalizedInverse zero := rightEq ▸ rightProduct
  have inverseStep := reducedProduct_is_groupProduct E model omegaSpec wordsSpec reducedMembers group sourceProduct
    initialIn normalizedIn zeroReduced rightProductZero
  have middleStep := reducedAppend_is_groupProduct E model omegaSpec wordsSpec empty reducedMembers group sourceProduct
    initialIn positiveIn positiveAppend middleAppend middleIn
  obtain ⟨actualInverse, actualMiddle, actualInverseIn, _, inverseLeft, markerStep, finalStep⟩ := conjugate
  have inverseEq := groupInverse_unique E group initialIn actualInverseIn normalizedIn inverseLeft inverseStep
  subst actualInverse
  have cart : Realize E ![square, reduced, reduced] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, reduced, reduced] 0 1 2).mpr
      ((realize_cartesian E ![square, reduced] 0 1 1).mp group.2.1)
  have actualMiddleIn : E actualMiddle reduced := by
    obtain ⟨pair, pairSpec, edge⟩ := markerStep
    have pairIn := ((realize_cartesian E ![square, reduced, reduced] 0 1 2).mp cart pair).mpr
      ⟨initial, marker, initialIn, markerIn, pairSpec⟩
    exact ((realize_mapsTo E ![op, square, reduced] 0 1 2).mp group.2.2.1).2 pair actualMiddle pairIn edge
  obtain ⟨_, _, uniqueMiddle⟩ := existsUnique_stepValue E model cart group.2.2.1 initialIn markerIn
  have middleEq := (uniqueMiddle actualMiddle ⟨actualMiddleIn, markerStep⟩).trans
    (uniqueMiddle middle ⟨middleIn, middleStep⟩).symm
  subst actualMiddle
  obtain ⟨raw, rawConcat, _⟩ := existsUnique_concatenation E model omegaSpec wordsSpec middleWords rawInverseWords
  have qReduction := wordReduction_concat_to_product E model omegaSpec wordsSpec inverseMap symmetric middleWords rawInverseWords
    (selfReduction middle middleIn) inverseReduction rawConcat (sourceProduct middle normalizedInverse q finalStep)
  have firstConcat := wordConcatenation_append E model omegaSpec wordsSpec initialWords zeroWords positiveIn positiveAppend
    (wordConcatenation_empty_right E model omegaSpec wordsSpec initialWords empty) middleAppend
  exact ⟨rawInverse, normalizedInverse, raw, inverseEdge, inverseFold, inverseReduction, firstConcat, rawConcat, qReduction⟩


theorem markerConjugate_is_symmetricWordReduction (model : Models E ZF)
    {w alphabet words inverse reduced square op zero initial positive marker middle q : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (symmetric : ∀ a b, EdgeSpec E inverse a b → EdgeSpec E inverse b a)
    (empty : EmptyWord E w alphabet zero)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (group : GroupTable E reduced square op zero)
    (sourceProduct : ∀ a b c, StepValue E op a b c → ReducedProduct E w alphabet words inverse a b c)
    (initialIn : E initial reduced) (markerIn : E marker reduced) (middleIn : E middle reduced)
    (positiveIn : E positive alphabet)
    (positiveAppend : Realize E ![zero, positive, marker] (wordAppend 0 1 2))
    (middleAppend : Realize E ![initial, positive, middle] (wordAppend 0 1 2))
    (conjugate : Conjugates E reduced op zero marker initial q) :
    ∃ inverseProduct inverseOp inverseWords rawInverse normalizedInverse raw,
      InvertingGraph E w alphabet words inverse zero inverseProduct inverseOp ∧
      Realize E ![inverseWords, words, words] (mapsTo 0 1 2) ∧
      EdgeSpec E inverseWords initial rawInverse ∧
      WordFold E w alphabet inverseOp words zero initial rawInverse ∧
      WordReduction E w alphabet words inverse rawInverse normalizedInverse ∧
      WordConcatenation E w alphabet words initial marker middle ∧
      WordConcatenation E w alphabet words middle rawInverse raw ∧
      WordReduction E w alphabet words inverse raw q := by
  obtain ⟨inverseProduct, inverseOp, inverseWords, inverseGraph, inverseWordsMap, inverseEdges⟩ :=
    exists_wordInverseGraph E model omegaSpec wordsSpec inverseMap empty
  obtain ⟨rawInverse, normalizedInverse, raw, inverseEdge, inverseFold, inverseReduction, firstConcat, rawConcat, qReduction⟩ :=
    markerConjugate_is_symmetricWordReduction_fixedGraph E model omegaSpec wordsSpec inverseMap symmetric empty
      inverseGraph inverseWordsMap inverseEdges reducedMembers group sourceProduct initialIn markerIn middleIn
      positiveIn positiveAppend middleAppend conjugate
  exact ⟨inverseProduct, inverseOp, inverseWords, rawInverse, normalizedInverse, raw, inverseGraph, inverseWordsMap,
    inverseEdge, inverseFold, inverseReduction, firstConcat, rawConcat, qReduction⟩

/-- If a literal symmetric marker spelling is reduced, its reduction is the
same word and therefore supplies a candidate center for that conjugate. -/
theorem reduced_symmetricWord_supplies_center (model : Models E ZF)
    {w alphabet words inverse inverseWords zero initial positive marker middle raw q : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (initialCode : Realize E ![w, alphabet, initial] (wordCode 0 1 2))
    (inverseEdge : EdgeSpec E inverseWords initial raw)
    (markerAppend : Realize E ![zero, positive, marker] (wordAppend 0 1 2))
    (firstConcat : WordConcatenation E w alphabet words initial marker middle)
    {symmetricWord : M} (lastConcat : WordConcatenation E w alphabet words middle raw symmetricWord)
    (symmetricReduced : WordReduced E w alphabet inverse symmetricWord)
    (reduction : WordReduction E w alphabet words inverse symmetricWord q) :
    ∃ center, Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, positive, q] center)
      markerCenterCandidate := by
  have same := wordReduction_fixes_reduced E model omegaSpec wordsSpec symmetricReduced reduction
  subst q
  obtain ⟨center, _, graph, _, pair⟩ := (realize_wordCode E ![w, alphabet, initial] 0 1 2).mp initialCode
  exact ⟨center, (realize_markerCenterCandidate E w alphabet words inverseWords zero positive symmetricWord center).mpr
    ⟨initial, graph, raw, marker, middle, pair, inverseEdge, markerAppend, firstConcat, lastConcat⟩⟩

end OAI.PartitionConsistency.InternalMarkerConjugateReduction
