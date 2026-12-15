import InternalMarkerCenterPosition
import InternalDecodeChoiceFromCenteredCodes

/-! Conditional choice from selected codes with symmetric marker splits. -/

namespace OAI.PartitionConsistency.InternalChoiceFromMarkerSplits

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordReduction InternalOrdinalBounds InternalOmegaBounds InternalFullChoiceGraphs
  InternalCanonicalMarkerCenter InternalMarkerCenterPosition InternalDecodeChoiceFromCenteredCodes

variable {M : Type*} (E : M → M → Prop)

/-- Given an internal code for each block, a symmetric split for each code,
and a block letter before each least candidate center, ZF constructs a choice
graph. The split and block-prefix hypotheses are not established here. -/
theorem exists_choiceGraph_of_splitCodes (model : Models E ZF)
    {w alphabet words inverseWords zero marker blocks codes : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverseWords, words, words] (mapsTo 0 1 2))
    (empty : EmptyWord E w alphabet zero)
    (codesOn : Realize E ![codes, blocks] (functionOn 0 1))
    (codeSpec : ∀ block code, E block blocks → EdgeSpec E codes block code →
      Realize E ![w, alphabet, code] (wordCode 0 1 2))
    (split : ∀ block code, E block blocks → EdgeSpec E codes block code →
      ∃ center, Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, code] center)
        markerCenterCandidate)
    (prefixHit : ∀ block code center length graph, E block blocks → EdgeSpec E codes block code →
      Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, code] center) leastMarkerCenter →
      OrderedPairSpec E code length graph → ∃ i, E i center ∧ ∃ generator letter sign,
        EdgeSpec E graph i letter ∧ OrderedPairSpec E letter sign generator ∧ E generator block) :
    ∃ choice, Realize E ![choice, blocks] (choiceOn 0 1) := by
  obtain ⟨centers, centersOn, centersSpec⟩ :=
    exists_uniformLeastMarkerCenters E model omegaSpec wordsSpec inverseMap codesOn split
  apply exists_choiceGraph_of_centeredCodes E model omegaSpec codesOn centersOn codeSpec
  intro block code length word center blockIn codeEdge wordPair centerEdge
  obtain ⟨_, selectedCode, selectedEdge, least⟩ := (centersSpec block center).mp centerEdge
  obtain ⟨_, _, codeUnique⟩ := ((realize_functionOn E ![codes, blocks] 0 1).mp codesOn).2 block blockIn
  have same := (codeUnique selectedCode selectedEdge).trans (codeUnique code codeEdge).symm
  subst selectedCode
  have candidate := ((realize_leastMarkerCenter E w alphabet words inverseWords zero marker code center).mp least).2.1
  obtain ⟨_, _, resultLength, resultGraph, _, resultPair, centerIn, markerEdge, _⟩ :=
    candidateCenter_locates_marker E model omegaSpec wordsSpec inverseMap empty candidate
  obtain ⟨sameLength, sameGraph⟩ := orderedPair_injective E resultPair wordPair
  subst resultLength
  subst resultGraph
  exact ⟨centerIn, markerEdge, prefixHit block code center length word blockIn codeEdge least wordPair⟩

end OAI.PartitionConsistency.InternalChoiceFromMarkerSplits
