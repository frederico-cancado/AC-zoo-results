import InternalWordFoldInvariant
import InternalWordConcatenation

/-! Positions already present in a left word survive internal concatenation. -/

namespace OAI.PartitionConsistency.InternalConcatenationPositions

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldInvariant
  InternalWordConcatenation

variable {M : Type*} (E : M → M → Prop)

private def positionValue : Formula 3 :=
  .ex (.ex ((orderedPair 2 3 4).conj ((Formula.mem 0 3).conj (edge 4 0 1))))

private theorem realize_positionValue (index letter code : M) :
    Realize E (Fin.snoc ![index, letter] code) positionValue ↔
      ∃ length graph, OrderedPairSpec E code length graph ∧ E index length ∧ EdgeSpec E graph index letter := by
  simp [positionValue, Realize, realize_orderedPair, realize_edge]

/-- Concatenation preserves each position already present in its left word,
including in nonstandard models where the right word can be externally infinite. -/
theorem wordConcatenation_preserves_left_position (model : Models E ZF)
    {w alphabet words left right result leftLength leftGraph index letter : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (rightIn : E right words)
    (leftPair : OrderedPairSpec E left leftLength leftGraph)
    (indexIn : E index leftLength) (leftEdge : EdgeSpec E leftGraph index letter)
    (concat : WordConcatenation E w alphabet words left right result) :
    ∃ length graph, OrderedPairSpec E result length graph ∧ E index length ∧ EdgeSpec E graph index letter := by
  obtain ⟨rightLength, _, rightWord, _, rightPair⟩ :=
    (realize_wordCode E ![w, alphabet, right] 0 1 2).mp
      (((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec right).mp rightIn)
  obtain ⟨product, op, appendGraph, fold⟩ := concat
  have base := (realize_positionValue E index letter left).mpr ⟨leftLength, leftGraph, leftPair, indexIn, leftEdge⟩
  have resultSpec := wordFold_preserves_formula E model positionValue ![index, letter] omegaSpec rightPair fold base (by
    intro _ state nextLetter next _ _ _ invariant step
    obtain ⟨oldLength, oldGraph, oldPair, indexOld, oldEdge⟩ := (realize_positionValue E index letter state).mp invariant
    obtain ⟨pair, stepPair, stepEdge⟩ := step
    obtain ⟨_, old, newLetter, appendPair, append⟩ := (appendGraph.2.2 pair next).mp stepEdge
    obtain ⟨sameState, sameLetter⟩ := orderedPair_injective E appendPair stepPair
    subst old
    subst newLetter
    obtain ⟨length, graph, nextLength, nextGraph, sourcePair, successor, outputPair, _, edges⟩ :=
      (realize_wordAppend E ![state, nextLetter, next] 0 1 2).mp append
    obtain ⟨sameLength, sameGraph⟩ := orderedPair_injective E sourcePair oldPair
    subst length
    subst graph
    exact (realize_positionValue E index letter next).mpr
      ⟨nextLength, nextGraph, outputPair, (successor index).mpr (.inl indexOld),
        (edges index letter).mpr (.inl ⟨indexOld, oldEdge⟩)⟩)
  exact (realize_positionValue E index letter result).mp resultSpec

end OAI.PartitionConsistency.InternalConcatenationPositions
