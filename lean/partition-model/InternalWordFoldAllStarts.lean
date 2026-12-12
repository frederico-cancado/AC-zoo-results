import InternalWordMonoid
import InternalWordFold
import InternalSetOperations

/-! Simultaneous evaluation of internally finite words from every state. -/

namespace OAI.PartitionConsistency.InternalWordFoldAllStarts

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordCodes InternalWordFold

variable {M : Type*} (E : M → M → Prop)

private def foldValue : Formula 6 :=
  .ex (.ex ((orderedPair 4 6 7).conj (wordFold 0 1 2 3 6 7 5)))

private theorem realize_foldValue (w alphabet action states pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![w, alphabet, action, states] pair) result) foldValue ↔
      ∃ initial code, OrderedPairSpec E pair initial code ∧ WordFold E w alphabet action states initial code result := by
  simp [foldValue, Realize, realize_orderedPair, realize_wordFold]

/-- An internal graph evaluates every coded word from every state. -/
theorem exists_wordFoldAllStarts (model : Models E ZF)
    {w alphabet product action states words : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![action, product, states] (mapsTo 0 1 2))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    ∃ inputs evaluation, Realize E ![inputs, states, words] (cartesian 0 1 2) ∧
      Realize E ![evaluation, inputs, states] (mapsTo 0 1 2) ∧
      ∀ pair result, EdgeSpec E evaluation pair result ↔ E pair inputs ∧
        ∃ initial code, OrderedPairSpec E pair initial code ∧ WordFold E w alphabet action states initial code result := by
  obtain ⟨inputs, inputCart⟩ := exists_cartesian E model states words
  have total (pair : M) (hp : E pair inputs) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![w, alphabet, action, states] pair) result) foldValue := by
    obtain ⟨initial, code, initialIn, codeIn, ordered⟩ :=
      ((realize_cartesian E ![inputs, states, words] 0 1 2).mp inputCart pair).mp hp
    have word := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec code).mp codeIn
    obtain ⟨result, ⟨_, fold⟩, unique⟩ := existsUnique_wordFold E model omegaSpec cart maps initialIn word
    have fold' := (realize_wordFold E ![w, alphabet, action, states, initial, code, result] 0 1 2 3 4 5 6).mp fold
    refine ⟨result, (realize_foldValue E w alphabet action states pair result).mpr ⟨initial, code, ordered, fold'⟩, ?_⟩
    intro other h
    obtain ⟨initial', code', ordered', otherFold⟩ := (realize_foldValue E w alphabet action states pair other).mp h
    obtain ⟨ei, ec⟩ := orderedPair_injective E ordered' ordered
    subst initial'
    subst code'
    exact unique other ⟨InternalWordMonoid.wordFold_mem E otherFold,
      (realize_wordFold E ![w, alphabet, action, states, initial, code, other] 0 1 2 3 4 5 6).mpr otherFold⟩
  obtain ⟨evaluation, on, edgesRaw⟩ := exists_functionGraph E model foldValue ![w, alphabet, action, states] inputs total
  have edges (pair result : M) : EdgeSpec E evaluation pair result ↔ E pair inputs ∧
      ∃ initial code, OrderedPairSpec E pair initial code ∧ WordFold E w alphabet action states initial code result :=
    (realize_edge E ![evaluation, pair, result] 0 1 2).symm.trans
      ((edgesRaw pair result).trans (and_congr_right fun _ => realize_foldValue E w alphabet action states pair result))
  have evalMap : Realize E ![evaluation, inputs, states] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![evaluation, inputs, states] 0 1 2).mpr
      ⟨on, fun pair result _ edge => by
        obtain ⟨_, initial, code, _, fold⟩ := (edges pair result).mp edge
        exact InternalWordMonoid.wordFold_mem E fold⟩
  exact ⟨inputs, evaluation, inputCart, evalMap, edges⟩

#print axioms exists_wordFoldAllStarts

end OAI.PartitionConsistency.InternalWordFoldAllStarts
