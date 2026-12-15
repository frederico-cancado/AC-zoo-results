import InternalReducedWords
import InternalWordMonoid

/-! Prefixes of internally reduced concatenations are reduced. -/

namespace OAI.PartitionConsistency.InternalConcatenationReducedPrefix

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordReduction
  InternalWordMonoid InternalWordConcatenation InternalReducedWords

variable {M : Type*} (E : M → M → Prop)

/-- If a concatenation is reduced, its left part is reduced. The proof uses
internal word induction on the right part and applies in arbitrary ZF models. -/
theorem wordConcatenation_reduced_left (model : Models E ZF)
    {w alphabet words inverse left right result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (leftIn : E left words) (rightIn : E right words)
    (concat : WordConcatenation E w alphabet words left right result)
    (resultReduced : WordReduced E w alphabet inverse result) :
    WordReduced E w alphabet inverse left := by
  let p : Formula 5 := (Formula.mem 4 2).conj (.all (.all
    ((Formula.mem 5 2).imp ((wordConcatenation 0 1 2 5 4 6).imp
      ((wordReduced 0 1 3 6).imp (wordReduced 0 1 3 5))))))
  let params : Fin 4 → M := ![w, alphabet, words, inverse]
  have meaning (c : M) : Realize E (Fin.snoc params c) p ↔ E c words ∧
      ∀ a b, E a words → WordConcatenation E w alphabet words a c b →
        WordReduced E w alphabet inverse b → WordReduced E w alphabet inverse a := by
    simp only [p, params, Realize, realize_wordConcatenation, realize_wordReduced]
    rfl
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have all := word_induction E model omegaSpec p params (by
    intro length c graph lengthIn lengthEmpty pair maps
    have cEmpty : EmptyWord E w alphabet c := ⟨length, graph, lengthIn, lengthEmpty, pair, maps⟩
    apply (meaning c).mpr
    refine ⟨(codes c).mpr (emptyWord_is_wordCode E cEmpty), ?_⟩
    intro a b _ concatenate bReduced
    have same := wordConcatenation_empty_right_value E cEmpty concatenate
    exact same ▸ bReduced) (by
    intro before letter after letterIn append ih
    obtain ⟨beforeIn, beforeProperty⟩ := (meaning before).mp ih
    have afterIn := append_mem_wordSet E model omegaSpec wordsSpec beforeIn letterIn append
    apply (meaning after).mpr
    refine ⟨afterIn, ?_⟩
    intro a b aIn concatAfter bReduced
    obtain ⟨middle, concatBefore, _⟩ := existsUnique_concatenation E model omegaSpec wordsSpec aIn beforeIn
    have middleAppend := wordConcatenation_append_step E model omegaSpec aIn append concatBefore concatAfter
    have middleIn := wordConcatenation_mem E concatBefore
    have middleReduced := wordReduced_of_append E ((codes middle).mp middleIn) middleAppend bReduced
    exact beforeProperty a middle aIn concatBefore middleReduced)
  exact ((meaning right).mp (all right ((codes right).mp rightIn))).2 left result leftIn concat resultReduced

end OAI.PartitionConsistency.InternalConcatenationReducedPrefix
