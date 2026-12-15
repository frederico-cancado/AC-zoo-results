import InternalReducedMarkerSymmetry
import InternalMarkerConjugateReduction
import InternalMarkerCenterPosition

/-! A stripped marker conjugator supplies its actual symmetric center. -/

namespace OAI.PartitionConsistency.InternalStrippedMarkerCenter

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordFold InternalWordReduction InternalWordMonoid
  InternalWordConcatenation InternalReducedWords InternalReducedProduct InternalGroupTable InternalGroupConjugation
  InternalInverseWords InternalMarkerConjugateReduction InternalCanonicalMarkerCenter InternalReducedMarkerSymmetry
  InternalMarkerCenterPosition

variable {M : Type*} (E : M → M → Prop)

/-- A stripped reduced conjugator produces a center candidate for its
marker conjugate. The candidate is the length of the initial word. -/
theorem strippedConjugate_supplies_center (model : Models E ZF)
    {w alphabet words inverse reduced square op zero zeroIndex initial positive negative marker middle q : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (symmetric : ∀ a b, EdgeSpec E inverse a b → EdgeSpec E inverse b a)
    (empty : EmptyWord E w alphabet zero) (emptyIndex : EmptySpec E zeroIndex)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (group : GroupTable E reduced square op zero)
    (sourceProduct : ∀ a b c, StepValue E op a b c → ReducedProduct E w alphabet words inverse a b c)
    (initialIn : E initial reduced) (markerIn : E marker reduced) (middleIn : E middle reduced)
    (positiveIn : E positive alphabet) (opposite : EdgeSpec E inverse positive negative)
    (positiveAppend : Realize E ![zero, positive, marker] (wordAppend 0 1 2))
    (middleAppend : Realize E ![initial, positive, middle] (wordAppend 0 1 2))
    (lastShape : EmptyWord E w alphabet initial ∨ ∃ before letter,
      E before words ∧ E letter alphabet ∧ Realize E ![before, letter, initial] (wordAppend 0 1 2) ∧
        letter ≠ positive ∧ letter ≠ negative)
    (conjugate : Conjugates E reduced op zero marker initial q) :
    ∃ inverseWords center, Realize E ![inverseWords, words, words] (mapsTo 0 1 2) ∧
      Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, positive, q] center)
        markerCenterCandidate := by
  obtain ⟨inverseProduct, inverseOp, inverseWords, rawInverse, normalizedInverse, raw,
    inverseGraph, inverseWordsMap, inverseEdge, inverseFold, inverseReduction, firstConcat, rawConcat, qReduction⟩ :=
    markerConjugate_is_symmetricWordReduction E model omegaSpec wordsSpec inverseMap symmetric empty
      reducedMembers group sourceProduct initialIn markerIn middleIn positiveIn positiveAppend middleAppend conjugate
  have initialReduced := (reducedMembers initial).mp initialIn
  have initialCode := wordReduced_code E initialReduced
  have initialWords := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec initial).mpr initialCode
  have rawReduced := stripped_symmetricWord_reduced E model omegaSpec wordsSpec inverseMap symmetric empty emptyIndex
    inverseGraph positiveIn opposite initialWords initialReduced middleAppend ((reducedMembers middle).mp middleIn)
    lastShape inverseFold rawConcat
  obtain ⟨center, candidate⟩ := reduced_symmetricWord_supplies_center E model omegaSpec wordsSpec
    initialCode inverseEdge positiveAppend firstConcat rawConcat rawReduced qReduction
  exact ⟨inverseWords, center, inverseWordsMap, candidate⟩


/-- The center is compatible with a supplied global inverse-word graph. -/
theorem strippedConjugate_supplies_center_fixedGraph (model : Models E ZF)
    {w alphabet words inverse reduced square op zero zeroIndex initial positive negative marker middle q
      inverseProduct inverseOp inverseWords : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (symmetric : ∀ a b, EdgeSpec E inverse a b → EdgeSpec E inverse b a)
    (empty : EmptyWord E w alphabet zero) (emptyIndex : EmptySpec E zeroIndex)
    (inverseGraph : InvertingGraph E w alphabet words inverse zero inverseProduct inverseOp)
    (inverseWordsMap : Realize E ![inverseWords, words, words] (mapsTo 0 1 2))
    (inverseEdges : ∀ code result, EdgeSpec E inverseWords code result ↔ E code words ∧ E result words ∧
      WordFold E w alphabet inverseOp words zero code result)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (group : GroupTable E reduced square op zero)
    (sourceProduct : ∀ a b c, StepValue E op a b c → ReducedProduct E w alphabet words inverse a b c)
    (initialIn : E initial reduced) (markerIn : E marker reduced) (middleIn : E middle reduced)
    (positiveIn : E positive alphabet) (opposite : EdgeSpec E inverse positive negative)
    (positiveAppend : Realize E ![zero, positive, marker] (wordAppend 0 1 2))
    (middleAppend : Realize E ![initial, positive, middle] (wordAppend 0 1 2))
    (lastShape : EmptyWord E w alphabet initial ∨ ∃ before letter,
      E before words ∧ E letter alphabet ∧ Realize E ![before, letter, initial] (wordAppend 0 1 2) ∧
        letter ≠ positive ∧ letter ≠ negative)
    (conjugate : Conjugates E reduced op zero marker initial q) :
    ∃ center, Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, positive, q] center)
        markerCenterCandidate := by
  obtain ⟨rawInverse, normalizedInverse, raw, inverseEdge, inverseFold, inverseReduction, firstConcat, rawConcat, qReduction⟩ :=
    markerConjugate_is_symmetricWordReduction_fixedGraph E model omegaSpec wordsSpec inverseMap symmetric empty
      inverseGraph inverseWordsMap inverseEdges reducedMembers group sourceProduct initialIn markerIn middleIn positiveIn positiveAppend middleAppend conjugate
  have initialReduced := (reducedMembers initial).mp initialIn
  have initialCode := wordReduced_code E initialReduced
  have initialWords := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec initial).mpr initialCode
  have rawReduced := stripped_symmetricWord_reduced E model omegaSpec wordsSpec inverseMap symmetric empty emptyIndex
    inverseGraph positiveIn opposite initialWords initialReduced middleAppend ((reducedMembers middle).mp middleIn)
    lastShape inverseFold rawConcat
  obtain ⟨center, candidate⟩ := reduced_symmetricWord_supplies_center E model omegaSpec wordsSpec
    initialCode inverseEdge positiveAppend firstConcat rawConcat rawReduced qReduction
  exact ⟨center, candidate⟩

/-- The shared inverse graph identifies the center as the length of the stripped prefix. -/
theorem strippedConjugate_center_is_prefixLength (model : Models E ZF)
    {w alphabet words inverse reduced square op zero zeroIndex initial positive negative marker middle q
      inverseProduct inverseOp inverseWords prefixLength prefixGraph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (symmetric : ∀ a b, EdgeSpec E inverse a b → EdgeSpec E inverse b a)
    (empty : EmptyWord E w alphabet zero) (emptyIndex : EmptySpec E zeroIndex)
    (inverseGraph : InvertingGraph E w alphabet words inverse zero inverseProduct inverseOp)
    (inverseWordsMap : Realize E ![inverseWords, words, words] (mapsTo 0 1 2))
    (inverseEdges : ∀ code result, EdgeSpec E inverseWords code result ↔ E code words ∧ E result words ∧
      WordFold E w alphabet inverseOp words zero code result)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (group : GroupTable E reduced square op zero)
    (sourceProduct : ∀ a b c, StepValue E op a b c → ReducedProduct E w alphabet words inverse a b c)
    (initialIn : E initial reduced) (markerIn : E marker reduced) (middleIn : E middle reduced)
    (positiveIn : E positive alphabet) (opposite : EdgeSpec E inverse positive negative)
    (positiveAppend : Realize E ![zero, positive, marker] (wordAppend 0 1 2))
    (middleAppend : Realize E ![initial, positive, middle] (wordAppend 0 1 2))
    (lastShape : EmptyWord E w alphabet initial ∨ ∃ before letter,
      E before words ∧ E letter alphabet ∧ Realize E ![before, letter, initial] (wordAppend 0 1 2) ∧
        letter ≠ positive ∧ letter ≠ negative)
    (initialPair : OrderedPairSpec E initial prefixLength prefixGraph)
    (conjugate : Conjugates E reduced op zero marker initial q) :
    Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, positive, q] prefixLength)
        markerCenterCandidate ∧
      ∃ length graph, OrderedPairSpec E q length graph ∧ E prefixLength length ∧
        EdgeSpec E graph prefixLength positive ∧ ∀ i letter,
          E i prefixLength → EdgeSpec E prefixGraph i letter → EdgeSpec E graph i letter := by
  obtain ⟨rawInverse, normalizedInverse, raw, inverseEdge, inverseFold, inverseReduction, firstConcat, rawConcat, qReduction⟩ :=
    markerConjugate_is_symmetricWordReduction_fixedGraph E model omegaSpec wordsSpec inverseMap symmetric empty
      inverseGraph inverseWordsMap inverseEdges reducedMembers group sourceProduct initialIn markerIn middleIn positiveIn positiveAppend middleAppend conjugate
  have initialReduced := (reducedMembers initial).mp initialIn
  have initialCode := wordReduced_code E initialReduced
  have initialWords := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec initial).mpr initialCode
  have rawReduced := stripped_symmetricWord_reduced E model omegaSpec wordsSpec inverseMap symmetric empty emptyIndex
    inverseGraph positiveIn opposite initialWords initialReduced middleAppend ((reducedMembers middle).mp middleIn)
    lastShape inverseFold rawConcat
  have same := wordReduction_fixes_reduced E model omegaSpec wordsSpec rawReduced qReduction
  subst q
  exact ⟨(realize_markerCenterCandidate E w alphabet words inverseWords zero positive raw prefixLength).mpr
      ⟨initial, prefixGraph, rawInverse, marker, middle, initialPair, inverseEdge, positiveAppend, firstConcat, rawConcat⟩,
    givenMarkerSplit_locates_marker E model omegaSpec wordsSpec inverseWordsMap empty initialPair inverseEdge
      positiveAppend firstConcat rawConcat⟩

end OAI.PartitionConsistency.InternalStrippedMarkerCenter
