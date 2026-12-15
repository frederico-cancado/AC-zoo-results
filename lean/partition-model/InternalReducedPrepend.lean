import InternalWordFirstLast
import InternalReductionInvariance
import InternalWordMonoid

/-! Reducedness of an internal word after prepending one letter. -/

namespace OAI.PartitionConsistency.InternalReducedPrepend

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordReduction
  InternalWordMonoid InternalWordConcatenation InternalReducedWords InternalReductionInvariance InternalWordFirstLast InternalWordGenerators

variable {M : Type*} (E : M → M → Prop)

private def firstAt {n : ℕ} (zeroIndex code letter : Fin n) : Formula n :=
  rename ![zeroIndex, code, letter] firstLetterFormula

private theorem realize_firstAt {n : ℕ} (v : Fin n → M) (zeroIndex code letter : Fin n) :
    Realize E v (firstAt zeroIndex code letter) ↔ firstLetter E (v zeroIndex) (v code) (v letter) := by
  have env : v ∘ ![zeroIndex, code, letter] = Fin.snoc (Fin.snoc ![v zeroIndex] (v code)) (v letter) := by
    funext i
    fin_cases i <;> rfl
  rw [firstAt, realize_rename, env]
  exact realize_firstLetterFormula E _ _ _

/-- Prepending a letter to a reduced internal word preserves reducedness if
it does not cancel with the first letter. -/
theorem prepend_singleton_reduced (model : Models E ZF)
    {w alphabet words inverse zeroCode zeroIndex prefixLetter singleton suffix result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (empty : EmptyWord E w alphabet zeroCode) (emptyIndex : EmptySpec E zeroIndex)
    (prefixIn : E prefixLetter alphabet)
    (singletonAppend : Realize E ![zeroCode, prefixLetter, singleton] (wordAppend 0 1 2))
    (suffixIn : E suffix words) (suffixReduced : WordReduced E w alphabet inverse suffix)
    (boundary : ∀ first, firstLetter E zeroIndex suffix first → ¬ EdgeSpec E inverse prefixLetter first)
    (concat : WordConcatenation E w alphabet words singleton suffix result) :
    WordReduced E w alphabet inverse result := by
  let boundaryFormula : Formula 10 := .all ((firstAt 5 8 10).imp ((edge 3 6 10).neg))
  let p : Formula 9 := (Formula.mem 8 2).conj (.all
    ((wordConcatenation 0 1 2 7 8 9).imp ((wordReduced 0 1 3 8).imp
      (boundaryFormula.imp (wordReduced 0 1 3 9)))))
  let params : Fin 8 → M := ![w, alphabet, words, inverse, zeroCode, zeroIndex, prefixLetter, singleton]
  have meaning (c : M) : Realize E (Fin.snoc params c) p ↔ E c words ∧
      ∀ out, WordConcatenation E w alphabet words singleton c out → WordReduced E w alphabet inverse c →
        (∀ first, firstLetter E zeroIndex c first → ¬ EdgeSpec E inverse prefixLetter first) →
        WordReduced E w alphabet inverse out := by
    simp [p, boundaryFormula, params, Realize, realize_wordConcatenation, realize_wordReduced, realize_firstAt,
      realize_edge, Fin.snoc, Fin.castLT, Fin.castPred]
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have zeroWords := (codes zeroCode).mpr (emptyWord_is_wordCode E empty)
  have singletonWords := append_mem_wordSet E model omegaSpec wordsSpec zeroWords prefixIn singletonAppend
  have singletonReduced := singletonWord_reduced (inverse := inverse) E model omegaSpec wordsSpec empty prefixIn singletonAppend
  have all := word_induction E model omegaSpec p params (by
    intro n c graph hn nEmpty pair maps
    have cEmpty : EmptyWord E w alphabet c := ⟨n, graph, hn, nEmpty, pair, maps⟩
    apply (meaning c).mpr
    refine ⟨(codes c).mpr (emptyWord_is_wordCode E cEmpty), ?_⟩
    intro out concatenate _ _
    have same := wordConcatenation_empty_right_value E cEmpty concatenate
    exact same.symm ▸ singletonReduced) (by
    intro before letter after letterIn append ih
    obtain ⟨beforeWords, beforeProperty⟩ := (meaning before).mp ih
    have afterWords := append_mem_wordSet E model omegaSpec wordsSpec beforeWords letterIn append
    apply (meaning after).mpr
    refine ⟨afterWords, ?_⟩
    intro out concatAfter afterReduced afterBoundary
    have beforeReduced := wordReduced_of_append E ((codes before).mp beforeWords) append afterReduced
    have beforeBoundary (first : M) (firstBefore : firstLetter E zeroIndex before first) :
        ¬ EdgeSpec E inverse prefixLetter first :=
      afterBoundary first (firstLetter_append_preserves E append firstBefore)
    obtain ⟨outBefore, concatBefore, _⟩ := existsUnique_concatenation E model omegaSpec wordsSpec singletonWords beforeWords
    have outBeforeReduced := beforeProperty outBefore concatBefore beforeReduced beforeBoundary
    have outAppend := wordConcatenation_append_step E model omegaSpec singletonWords append concatBefore concatAfter
    have outWords := wordConcatenation_mem E concatAfter
    apply wordReduced_append_of_no_cancel E model omegaSpec wordsSpec outBeforeReduced outWords outAppend
    rintro ⟨earlier, earlierIn, last, lastIn, lastAppend, inverseEdge⟩
    rcases word_empty_or_lastAppend E model omegaSpec wordsSpec beforeWords with beforeEmpty |
        ⟨tail, lastBefore, tailIn, lastBeforeIn, tailAppend⟩
    · have outEq := wordConcatenation_empty_right_value E beforeEmpty concatBefore
      have singletonLast : Realize E ![earlier, last, singleton] (wordAppend 0 1 2) := outEq ▸ lastAppend
      have lastEq := (last_append_unique E model ((codes earlier).mp earlierIn) ((codes zeroCode).mp zeroWords)
        singletonLast singletonAppend).2
      have afterFirst := firstLetter_append_empty E model emptyIndex beforeEmpty append
      exact afterBoundary letter afterFirst (lastEq ▸ inverseEdge)
    · obtain ⟨outTail, concatTail, _⟩ := existsUnique_concatenation E model omegaSpec wordsSpec singletonWords tailIn
      have outBeforeAppend := wordConcatenation_append_step E model omegaSpec singletonWords tailAppend concatTail concatBefore
      have outTailWords := wordConcatenation_mem E concatTail
      have lastEq := (last_append_unique E model ((codes earlier).mp earlierIn) ((codes outTail).mp outTailWords)
        lastAppend outBeforeAppend).2
      exact no_cancel_of_reduced_append E afterReduced append
        ⟨tail, tailIn, lastBefore, lastBeforeIn, tailAppend, lastEq ▸ inverseEdge⟩)
  exact ((meaning suffix).mp (all suffix ((codes suffix).mp suffixIn))).2 result concat suffixReduced boundary

end OAI.PartitionConsistency.InternalReducedPrepend
