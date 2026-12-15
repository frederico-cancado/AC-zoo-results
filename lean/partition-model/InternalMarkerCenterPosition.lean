import InternalCanonicalMarkerCenter
import InternalConcatenationPositions
import InternalWordMonoid

/-! Candidate symmetric-split centers locate the marker and preserve the prefix. -/

namespace OAI.PartitionConsistency.InternalMarkerCenterPosition

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordReduction
  InternalWordMonoid InternalWordConcatenation InternalConcatenationPositions InternalCanonicalMarkerCenter

variable {M : Type*} (E : M → M → Prop)

/-- In a supplied symmetric marker split, the candidate center is an actual
marker position, and every position of the split prefix is preserved in the
result word. No uniqueness or existence of such splits is asserted. -/
theorem candidateCenter_locates_marker (model : Models E ZF)
    {w alphabet words inverseWords zero marker code center : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverseWords, words, words] (mapsTo 0 1 2))
    (empty : EmptyWord E w alphabet zero)
    (candidate : Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, code] center)
      markerCenterCandidate) :
    ∃ leftCode leftGraph length graph, OrderedPairSpec E leftCode center leftGraph ∧
      OrderedPairSpec E code length graph ∧ E center length ∧ EdgeSpec E graph center marker ∧
      ∀ i letter, E i center → EdgeSpec E leftGraph i letter → EdgeSpec E graph i letter := by
  obtain ⟨leftCode, leftGraph, reversed, singleton, middle, leftPair, inverseEdge, appendSingleton,
    concatFirst, concatLast⟩ :=
    (realize_markerCenterCandidate E w alphabet words inverseWords zero marker code center).mp candidate
  have inverseInfo := (realize_mapsTo E ![inverseWords, words, words] 0 1 2).mp inverseMap
  have leftIn := edge_mem_domain E inverseInfo.1 inverseEdge
  have reversedIn := inverseInfo.2 leftCode reversed leftIn inverseEdge
  have concatEmpty := wordConcatenation_empty_right E model omegaSpec wordsSpec leftIn empty
  have markerAppend := wordConcatenation_append_step E model omegaSpec leftIn appendSingleton concatEmpty concatFirst
  obtain ⟨leftLength, leftGraph', middleLength, middleGraph, leftPair', next, middlePair, _, middleEdges⟩ :=
    (realize_wordAppend E ![leftCode, marker, middle] 0 1 2).mp markerAppend
  obtain ⟨sameLength, sameGraph⟩ := orderedPair_injective E leftPair' leftPair
  subst leftLength
  subst leftGraph'
  have centerMiddle : E center middleLength := (next center).mpr (.inr rfl)
  have markerMiddle : EdgeSpec E middleGraph center marker := (middleEdges center marker).mpr (.inr ⟨rfl, rfl⟩)
  obtain ⟨length, graph, codePair, centerIn, markerEdge⟩ :=
    wordConcatenation_preserves_left_position E model omegaSpec wordsSpec reversedIn middlePair centerMiddle markerMiddle concatLast
  refine ⟨leftCode, leftGraph, length, graph, leftPair, codePair, centerIn, markerEdge, ?_⟩
  intro i letter iIn leftEdge
  have iMiddle : E i middleLength := (next i).mpr (.inl iIn)
  have middleEdge : EdgeSpec E middleGraph i letter := (middleEdges i letter).mpr (.inl ⟨iIn, leftEdge⟩)
  obtain ⟨length', graph', codePair', _, edge⟩ :=
    wordConcatenation_preserves_left_position E model omegaSpec wordsSpec reversedIn middlePair iMiddle middleEdge concatLast
  obtain ⟨_, sameGraph⟩ := orderedPair_injective E codePair' codePair
  exact sameGraph ▸ edge

/-- An explicitly supplied symmetric split locates its marker and preserves
that very split's left prefix in the full word. -/
theorem givenMarkerSplit_locates_marker (model : Models E ZF)
    {w alphabet words inverseWords zero marker code center leftCode leftGraph reversed singleton middle : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverseWords, words, words] (mapsTo 0 1 2))
    (empty : EmptyWord E w alphabet zero)
    (leftPair : OrderedPairSpec E leftCode center leftGraph)
    (inverseEdge : EdgeSpec E inverseWords leftCode reversed)
    (appendSingleton : Realize E ![zero, marker, singleton] (wordAppend 0 1 2))
    (concatFirst : WordConcatenation E w alphabet words leftCode singleton middle)
    (concatLast : WordConcatenation E w alphabet words middle reversed code) :
    ∃ length graph, OrderedPairSpec E code length graph ∧ E center length ∧ EdgeSpec E graph center marker ∧
      ∀ i letter, E i center → EdgeSpec E leftGraph i letter → EdgeSpec E graph i letter := by
  have inverseInfo := (realize_mapsTo E ![inverseWords, words, words] 0 1 2).mp inverseMap
  have leftIn := edge_mem_domain E inverseInfo.1 inverseEdge
  have reversedIn := inverseInfo.2 leftCode reversed leftIn inverseEdge
  have concatEmpty := wordConcatenation_empty_right E model omegaSpec wordsSpec leftIn empty
  have markerAppend := wordConcatenation_append_step E model omegaSpec leftIn appendSingleton concatEmpty concatFirst
  obtain ⟨leftLength, leftGraph', middleLength, middleGraph, leftPair', next, middlePair, _, middleEdges⟩ :=
    (realize_wordAppend E ![leftCode, marker, middle] 0 1 2).mp markerAppend
  obtain ⟨sameLength, sameGraph⟩ := orderedPair_injective E leftPair' leftPair
  subst leftLength
  subst leftGraph'
  have centerMiddle : E center middleLength := (next center).mpr (.inr rfl)
  have markerMiddle : EdgeSpec E middleGraph center marker := (middleEdges center marker).mpr (.inr ⟨rfl, rfl⟩)
  obtain ⟨length, graph, codePair, centerIn, markerEdge⟩ :=
    wordConcatenation_preserves_left_position E model omegaSpec wordsSpec reversedIn middlePair centerMiddle markerMiddle concatLast
  refine ⟨length, graph, codePair, centerIn, markerEdge, ?_⟩
  intro i letter iIn leftEdge
  have iMiddle : E i middleLength := (next i).mpr (.inl iIn)
  have middleEdge : EdgeSpec E middleGraph i letter := (middleEdges i letter).mpr (.inl ⟨iIn, leftEdge⟩)
  obtain ⟨length', graph', codePair', _, edge⟩ :=
    wordConcatenation_preserves_left_position E model omegaSpec wordsSpec reversedIn middlePair iMiddle middleEdge concatLast
  obtain ⟨_, sameGraph⟩ := orderedPair_injective E codePair' codePair
  exact sameGraph ▸ edge


end OAI.PartitionConsistency.InternalMarkerCenterPosition
