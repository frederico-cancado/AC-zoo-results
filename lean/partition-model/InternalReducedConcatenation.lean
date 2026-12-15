import InternalWordFirstLast
import InternalReductionInvariance
import InternalWordMonoid

/-! Reducedness of concatenation with a noncancelling boundary. -/

namespace OAI.PartitionConsistency.InternalReducedConcatenation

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

/-- Concatenating reduced internal words preserves reducedness if their boundary does not cancel. -/
theorem concatenate_reduced_of_boundary (model : Models E ZF)
    {w alphabet words inverse zeroIndex left suffix result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (emptyIndex : EmptySpec E zeroIndex)
    (leftIn : E left words) (leftReduced : WordReduced E w alphabet inverse left)
    (suffixIn : E suffix words) (suffixReduced : WordReduced E w alphabet inverse suffix)
    (boundary : ∀ earlier last first, E earlier words →
      Realize E ![earlier, last, left] (wordAppend 0 1 2) →
      firstLetter E zeroIndex suffix first → ¬ EdgeSpec E inverse last first)
    (concat : WordConcatenation E w alphabet words left suffix result) :
    WordReduced E w alphabet inverse result := by
  let boundaryFormula : Formula 9 := .all (.all (.all
    (((Formula.mem 9 2).conj (wordAppend 9 10 6)).imp
      ((firstAt 5 7 11).imp ((edge 3 10 11).neg)))))
  let p : Formula 8 := (Formula.mem 7 2).conj (.all
    ((wordConcatenation 0 1 2 6 7 8).imp ((wordReduced 0 1 3 7).imp
      (boundaryFormula.imp (wordReduced 0 1 3 8)))))
  let params : Fin 7 → M := ![w, alphabet, words, inverse, w, zeroIndex, left]
  have meaning (c : M) : Realize E (Fin.snoc params c) p ↔ E c words ∧
      ∀ out, WordConcatenation E w alphabet words left c out → WordReduced E w alphabet inverse c →
        (∀ earlier last first, E earlier words →
          Realize E ![earlier, last, left] (wordAppend 0 1 2) →
          firstLetter E zeroIndex c first → ¬ EdgeSpec E inverse last first) →
        WordReduced E w alphabet inverse out := by
    simp [p, boundaryFormula, params, Realize, realize_wordConcatenation, realize_wordReduced, realize_firstAt,
      realize_wordAppend, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred]
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have all := word_induction E model omegaSpec p params (by
    intro n c graph hn nEmpty pair maps
    have cEmpty : EmptyWord E w alphabet c := ⟨n, graph, hn, nEmpty, pair, maps⟩
    apply (meaning c).mpr
    refine ⟨(codes c).mpr (emptyWord_is_wordCode E cEmpty), ?_⟩
    intro out concatenate _ _
    have same := wordConcatenation_empty_right_value E cEmpty concatenate
    exact same.symm ▸ leftReduced) (by
    intro before letter after letterIn append ih
    obtain ⟨beforeWords, beforeProperty⟩ := (meaning before).mp ih
    have afterWords := append_mem_wordSet E model omegaSpec wordsSpec beforeWords letterIn append
    apply (meaning after).mpr
    refine ⟨afterWords, ?_⟩
    intro out concatAfter afterReduced afterBoundary
    have beforeReduced := wordReduced_of_append E ((codes before).mp beforeWords) append afterReduced
    have beforeBoundary (earlier last first : M) (earlierIn : E earlier words)
        (lastAppend : Realize E ![earlier, last, left] (wordAppend 0 1 2))
        (firstBefore : firstLetter E zeroIndex before first) :
        ¬ EdgeSpec E inverse last first :=
      afterBoundary earlier last first earlierIn lastAppend (firstLetter_append_preserves E append firstBefore)
    obtain ⟨outBefore, concatBefore, _⟩ := existsUnique_concatenation E model omegaSpec wordsSpec leftIn beforeWords
    have outBeforeReduced := beforeProperty outBefore concatBefore beforeReduced beforeBoundary
    have outAppend := wordConcatenation_append_step E model omegaSpec leftIn append concatBefore concatAfter
    have outWords := wordConcatenation_mem E concatAfter
    apply wordReduced_append_of_no_cancel E model omegaSpec wordsSpec outBeforeReduced outWords outAppend
    rintro ⟨earlier, earlierIn, last, lastIn, lastAppend, inverseEdge⟩
    rcases word_empty_or_lastAppend E model omegaSpec wordsSpec beforeWords with beforeEmpty |
        ⟨tail, lastBefore, tailIn, lastBeforeIn, tailAppend⟩
    · have outEq := wordConcatenation_empty_right_value E beforeEmpty concatBefore
      have leftLast : Realize E ![earlier, last, left] (wordAppend 0 1 2) := outEq ▸ lastAppend
      have afterFirst := firstLetter_append_empty E model emptyIndex beforeEmpty append
      exact afterBoundary earlier last letter earlierIn leftLast afterFirst inverseEdge
    · obtain ⟨outTail, concatTail, _⟩ := existsUnique_concatenation E model omegaSpec wordsSpec leftIn tailIn
      have outBeforeAppend := wordConcatenation_append_step E model omegaSpec leftIn tailAppend concatTail concatBefore
      have outTailWords := wordConcatenation_mem E concatTail
      have lastEq := (last_append_unique E model ((codes earlier).mp earlierIn) ((codes outTail).mp outTailWords)
        lastAppend outBeforeAppend).2
      exact no_cancel_of_reduced_append E afterReduced append
        ⟨tail, tailIn, lastBefore, lastBeforeIn, tailAppend, lastEq ▸ inverseEdge⟩)
  exact ((meaning suffix).mp (all suffix ((codes suffix).mp suffixIn))).2 result concat suffixReduced boundary

end OAI.PartitionConsistency.InternalReducedConcatenation
