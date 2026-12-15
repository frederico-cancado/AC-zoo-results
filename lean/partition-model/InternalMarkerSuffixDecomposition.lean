import InternalMarkerOnlyWords
import InternalReducedWords
import InternalWordMonoid

/-! Splitting a reduced word into a non-marker-ended prefix and marker suffix. -/

namespace OAI.PartitionConsistency.InternalMarkerSuffixDecomposition

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordReduction
  InternalWordMonoid InternalWordConcatenation InternalReducedWords InternalMarkerOnlyWords

variable {M : Type*} (E : M → M → Prop)

private def onlyAt {n : ℕ} (positive negative code : Fin n) : Formula n :=
  rename ![positive, negative, code] markerOnly

private theorem realize_onlyAt {n : ℕ} (v : Fin n → M) (positive negative code : Fin n) :
    Realize E v (onlyAt positive negative code) ↔
      Realize E (Fin.snoc ![v positive, v negative] (v code)) markerOnly := by
  have env : v ∘ ![positive, negative, code] = Fin.snoc ![v positive, v negative] (v code) := by
    funext i
    fin_cases i <;> rfl
  rw [onlyAt, realize_rename, env]

/-- Empty words contain only signed marker letters. -/
theorem markerOnly_empty {w alphabet code positive negative : M}
    (empty : EmptyWord E w alphabet code) : Realize E (Fin.snoc ![positive, negative] code) markerOnly := by
  obtain ⟨length, graph, _, lengthEmpty, pair, _⟩ := empty
  apply (realize_markerOnly E positive negative code).mpr
  intro otherLength otherGraph otherPair i letter iIn _
  obtain ⟨sameLength, _⟩ := orderedPair_injective E otherPair pair
  exact (lengthEmpty i (sameLength ▸ iIn)).elim

/-- Every reduced internal word splits as a reduced word which is empty or
ends in a non-marker letter, followed by an internally finite marker-only
suffix. The result is proved by internal word induction. -/
theorem reducedWord_has_markerSuffix (model : Models E ZF)
    {w alphabet words inverse zero positive negative code : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (empty : EmptyWord E w alphabet zero)
    (codeIn : E code words) (codeReduced : WordReduced E w alphabet inverse code) :
    ∃ initial suffix, E initial words ∧ E suffix words ∧ WordReduced E w alphabet inverse initial ∧
      Realize E (Fin.snoc ![positive, negative] suffix) markerOnly ∧
      WordConcatenation E w alphabet words initial suffix code ∧
      (EmptyWord E w alphabet initial ∨ ∃ before letter,
        E before words ∧ E letter alphabet ∧ Realize E ![before, letter, initial] (wordAppend 0 1 2) ∧
          letter ≠ positive ∧ letter ≠ negative) := by
  classical
  let last : Formula 10 := .ex (.ex ((Formula.mem 10 2).conj ((Formula.mem 11 1).conj
    ((wordAppend 10 11 8).conj (((Formula.equal 11 5).neg).conj ((Formula.equal 11 6).neg))))))
  let body : Formula 10 := (Formula.mem 8 2).conj ((Formula.mem 9 2).conj
    ((wordReduced 0 1 3 8).conj ((onlyAt 5 6 9).conj
      ((wordConcatenation 0 1 2 8 9 7).conj ((emptyWord 0 1 8).disj last)))))
  let p : Formula 8 := (Formula.mem 7 2).conj ((wordReduced 0 1 3 7).imp (.ex (.ex body)))
  let params : Fin 7 → M := ![w, alphabet, words, inverse, zero, positive, negative]
  have meaning (c : M) : Realize E (Fin.snoc params c) p ↔ E c words ∧
      (WordReduced E w alphabet inverse c → ∃ initial suffix, E initial words ∧ E suffix words ∧
        WordReduced E w alphabet inverse initial ∧ Realize E (Fin.snoc ![positive, negative] suffix) markerOnly ∧
        WordConcatenation E w alphabet words initial suffix c ∧
        (EmptyWord E w alphabet initial ∨ ∃ before letter,
          E before words ∧ E letter alphabet ∧ Realize E ![before, letter, initial] (wordAppend 0 1 2) ∧
          letter ≠ positive ∧ letter ≠ negative)) := by
    simp [p, body, last, params, Realize, realize_wordReduced, realize_onlyAt, realize_wordConcatenation,
      realize_emptyWord, realize_wordAppend, Fin.snoc, Fin.castLT, Fin.castPred]
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have zeroWords := (codes zero).mpr (emptyWord_is_wordCode E empty)
  have all := word_induction E model omegaSpec p params (by
    intro length c graph lengthIn lengthEmpty pair maps
    have cEmpty : EmptyWord E w alphabet c := ⟨length, graph, lengthIn, lengthEmpty, pair, maps⟩
    have cWords := (codes c).mpr (emptyWord_is_wordCode E cEmpty)
    apply (meaning c).mpr
    refine ⟨cWords, fun _ => ?_⟩
    exact ⟨c, zero, cWords, zeroWords, emptyWord_reduced E cEmpty, markerOnly_empty E empty,
      wordConcatenation_empty_right E model omegaSpec wordsSpec cWords empty, .inl cEmpty⟩) (by
    intro before letter after letterIn append ih
    obtain ⟨beforeWords, beforeProperty⟩ := (meaning before).mp ih
    have afterWords := append_mem_wordSet E model omegaSpec wordsSpec beforeWords letterIn append
    apply (meaning after).mpr
    refine ⟨afterWords, ?_⟩
    intro afterReduced
    by_cases shape : letter = positive ∨ letter = negative
    · have beforeCode := (codes before).mp beforeWords
      have beforeReduced := wordReduced_of_append E beforeCode append afterReduced
      obtain ⟨initial, suffix, initialWords, suffixWords, initialReduced, suffixOnly, concatenation, lastShape⟩ :=
        beforeProperty beforeReduced
      obtain ⟨nextSuffix, nextSuffixWords, nextAppend⟩ :=
        exists_append_in_wordSet E model omegaSpec wordsSpec suffixWords letterIn
      have nextOnly := (markerOnly_append_iff E nextAppend).mpr ⟨suffixOnly, shape⟩
      have nextConcat := wordConcatenation_append E model omegaSpec wordsSpec initialWords suffixWords letterIn
        nextAppend concatenation append
      exact ⟨initial, nextSuffix, initialWords, nextSuffixWords, initialReduced, nextOnly, nextConcat, lastShape⟩
    · have notPositive : letter ≠ positive := fun h => shape (.inl h)
      have notNegative : letter ≠ negative := fun h => shape (.inr h)
      exact ⟨after, zero, afterWords, zeroWords, afterReduced, markerOnly_empty E empty,
        wordConcatenation_empty_right E model omegaSpec wordsSpec afterWords empty,
        .inr ⟨before, letter, beforeWords, letterIn, append, notPositive, notNegative⟩⟩)
  exact ((meaning code).mp (all code ((codes code).mp codeIn))).2 codeReduced

end OAI.PartitionConsistency.InternalMarkerSuffixDecomposition
