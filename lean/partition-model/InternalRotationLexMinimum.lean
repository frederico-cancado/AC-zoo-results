import InternalWordRotations
import InternalFiniteWordRangeLexMinimum

/-! Lexicographic minimum of equal-length rotations. -/
namespace OAI.PartitionConsistency.InternalRotationLexMinimum

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalFiniteSets InternalFiniteLinearOrder InternalWordCodes InternalWordOperations InternalWordReduction
  InternalWordConcatenationRange InternalWordRotations InternalWordLexSuccessor InternalFiniteWordRangeLexMinimum

variable {M : Type*} (E : M → M → Prop)

/-- If all internal rotations of a word have its length, the family of
rotations has a unique lexicographic minimum in any supplied linear order.
Preservation of length is an explicit hypothesis here. -/
theorem rotationSet_has_unique_lexLeast_of_equalLength (model : Models E ZF)
    {w alphabet order words zero source len sourceGraph : M}
    (omegaSpec : Realize E ![w] (omega 0)) (lenIn : E len w)
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (empty : EmptyWord E w alphabet zero)
    (linear : LinearOn E order alphabet)
    (sourceMap : Realize E ![sourceGraph, len, alphabet] (mapsTo 0 1 2))
    (sourcePair : OrderedPairSpec E source len sourceGraph)
    (sameLength : ∀ result, E result words → WordRotation E w alphabet words source result →
      ∃ graph, OrderedPairSpec E result len graph ∧ Realize E ![graph, len, alphabet] (mapsTo 0 1 2)) :
    ∃ rotations, (∀ result, E result rotations ↔ E result words ∧
      WordRotation E w alphabet words source result) ∧
      ∃! best, E best rotations ∧ ∀ other, E other rotations → other = best ∨ WordLex E order best other := by
  have sourceCode : Realize E ![w, alphabet, source] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, source] 0 1 2).mpr ⟨len, lenIn, sourceGraph, sourceMap, sourcePair⟩
  have sourceIn := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec source).mpr sourceCode
  obtain ⟨rotations, sourceRotation, rotationSpec⟩ := exists_rotationSet E model omegaSpec wordsSpec empty sourceIn
  refine ⟨rotations, rotationSpec, ?_⟩
  apply fixedWords_have_lexLeast_of_commonFiniteRange E model omegaSpec lenIn linear sourceCode ?_ ⟨source, sourceRotation⟩
  intro result resultIn
  obtain ⟨resultWords, rotation⟩ := (rotationSpec result).mp resultIn
  obtain ⟨graph, pair, maps⟩ := sameLength result resultWords rotation
  refine ⟨graph, pair, maps, ?_⟩
  intro i letter iIn edge
  have occursResult : WordOccurs E result letter := ⟨len, graph, i, pair, iIn, edge⟩
  obtain ⟨n, f, j, refPair, jIn, refEdge⟩ :=
    (rotation_preserves_occurs E model omegaSpec rotation letter).mp occursResult
  exact ⟨n, f, j, refPair, jIn, refEdge⟩

end OAI.PartitionConsistency.InternalRotationLexMinimum
