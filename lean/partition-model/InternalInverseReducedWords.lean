import InternalReducedPrepend
import InternalInverseFirstLast

/-! Reversal and letter inversion preserve internal word reducedness. -/

namespace OAI.PartitionConsistency.InternalInverseReducedWords

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws InternalWordReduction
  InternalWordMonoid InternalWordConcatenation InternalReducedWords InternalReductionInvariance
  InternalWordFirstLast InternalReducedPrepend InternalInverseWords InternalInverseFirstLast

variable {M : Type*} (E : M → M → Prop)

/-- The inverse fold of any internally reduced word is reduced. The proof is
internal word induction and handles nonstandard word lengths in ZF models. -/
theorem inverseWord_preserves_reduced (model : Models E ZF)
    {w alphabet words inverse zeroCode product op code inverseCode : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (symmetric : ∀ x y, EdgeSpec E inverse x y → EdgeSpec E inverse y x)
    (empty : EmptyWord E w alphabet zeroCode)
    (step : InvertingGraph E w alphabet words inverse zeroCode product op)
    (codeIn : E code words) (codeReduced : WordReduced E w alphabet inverse code)
    (inverseFold : WordFold E w alphabet op words zeroCode code inverseCode) :
    WordReduced E w alphabet inverse inverseCode := by
  let p : Formula 8 := (Formula.mem 7 2).conj ((wordReduced 0 1 3 7).imp
    (.all ((wordFold 0 1 5 2 4 7 8).imp (wordReduced 0 1 3 8))))
  let params : Fin 7 → M := ![w, alphabet, words, inverse, zeroCode, op, product]
  have meaning (c : M) : Realize E (Fin.snoc params c) p ↔ E c words ∧
      (WordReduced E w alphabet inverse c → ∀ r,
        WordFold E w alphabet op words zeroCode c r → WordReduced E w alphabet inverse r) := by
    simp only [p, params, Realize, realize_wordReduced, realize_wordFold]
    rfl
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have zeroWords := (codes zeroCode).mpr (emptyWord_is_wordCode E empty)
  obtain ⟨zeroIndex, _, _, emptyIndex, _, _⟩ := show EmptyWord E w alphabet zeroCode from empty
  have inverseInfo := (realize_mapsTo E ![inverse, alphabet, alphabet] 0 1 2).mp inverseMap
  have all := word_induction E model omegaSpec p params (by
    intro length c graph lengthIn lengthEmpty pair maps
    have cEmpty : EmptyWord E w alphabet c := ⟨length, graph, lengthIn, lengthEmpty, pair, maps⟩
    apply (meaning c).mpr
    refine ⟨(codes c).mpr (emptyWord_is_wordCode E cEmpty), ?_⟩
    intro _ r fold
    have same := wordFold_empty_value E lengthEmpty pair fold
    exact same.symm ▸ emptyWord_reduced E empty) (by
    intro before letter after letterIn append ih
    obtain ⟨beforeWords, beforeProperty⟩ := (meaning before).mp ih
    have afterWords := append_mem_wordSet E model omegaSpec wordsSpec beforeWords letterIn append
    apply (meaning after).mpr
    refine ⟨afterWords, ?_⟩
    intro afterReduced reversed reversedFold
    have beforeReduced := wordReduced_of_append E ((codes before).mp beforeWords) append afterReduced
    obtain ⟨beforeInverse, ⟨beforeInverseWords, beforeInverseRaw⟩, _⟩ :=
      existsUnique_wordFold E model omegaSpec step.1 step.2.1 zeroWords ((codes before).mp beforeWords)
    have beforeInverseFold := (realize_wordFold E _ 0 1 2 3 4 5 6).mp beforeInverseRaw
    have beforeInverseReduced := beforeProperty beforeReduced beforeInverse beforeInverseFold
    obtain ⟨opposite, singleton, oppositeEdge, singletonAppend, concatenation⟩ :=
      wordInverse_append_value E model omegaSpec zeroWords step append beforeInverseFold reversedFold
    have oppositeIn := inverseInfo.2 letter opposite letterIn oppositeEdge
    have boundary (first : M) (firstIn : firstLetter E zeroIndex beforeInverse first) :
        ¬ EdgeSpec E inverse opposite first := by
      intro cancellation
      rcases word_empty_or_lastAppend E model omegaSpec wordsSpec beforeWords with beforeEmpty |
          ⟨tail, last, tailIn, lastIn, tailAppend⟩
      · obtain ⟨length, graph, _, lengthEmpty, pair, _⟩ := beforeEmpty
        have same := wordFold_empty_value E lengthEmpty pair beforeInverseFold
        change beforeInverse = zeroCode at same
        subst beforeInverse
        exact (emptyWord_has_no_first E empty) firstIn
      · obtain ⟨tailInverse, ⟨_, tailInverseRaw⟩, _⟩ :=
          existsUnique_wordFold E model omegaSpec step.1 step.2.1 zeroWords ((codes tail).mp tailIn)
        have tailInverseFold := (realize_wordFold E _ 0 1 2 3 4 5 6).mp tailInverseRaw
        obtain ⟨inverseLast, lastEdge, firstInverseLast⟩ := inverse_append_firstLetter E model omegaSpec wordsSpec
          empty emptyIndex step tailAppend tailInverseFold beforeInverseFold
        have beforeInverseCode := (codes beforeInverse).mp beforeInverseWords
        have firstEq := firstLetter_unique E beforeInverseCode firstIn firstInverseLast
        subst first
        have lastCancellation := inverse_cancellation_reflects E inverseInfo.1 symmetric oppositeIn
          oppositeEdge lastEdge cancellation
        exact no_cancel_of_reduced_append E afterReduced append
          ⟨tail, tailIn, last, lastIn, tailAppend, lastCancellation⟩
    exact prepend_singleton_reduced E model omegaSpec wordsSpec empty emptyIndex oppositeIn singletonAppend
      beforeInverseWords beforeInverseReduced boundary concatenation)
  exact ((meaning code).mp (all code ((codes code).mp codeIn))).2 codeReduced inverseCode inverseFold

end OAI.PartitionConsistency.InternalInverseReducedWords
