import InternalGroupWordEvaluation

/-!
# Internal word evaluation preserves concatenation

For a supplied letter assignment into a group table, the internal fold on
a concatenation is the product of the two folds. The induction is on word
codes inside the ZF model.
-/

namespace OAI.PartitionConsistency.InternalGroupEvaluationProduct

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalGroupTable InternalWordCodes InternalWordOperations InternalWordInduction
open InternalWordFold InternalWordFoldLaws InternalWordConcatenation InternalWordReduction
open InternalWordMonoid InternalGroupWordEvaluation

variable {M : Type*} (E : M → M → Prop)

private def concatEvaluates : Formula 10 :=
  (Formula.mem 9 2).conj
    (.all (.all (.all ((wordConcatenation 0 1 2 3 9 10).imp
      ((wordFold 0 1 5 6 7 9 11).imp ((wordFold 0 1 5 6 7 10 12).imp (stepValue 8 4 11 12)))))))

private theorem realize_concatEvaluates
    (w alphabet words left leftValue action carrier unit op right : M) :
    Realize E (Fin.snoc ![w, alphabet, words, left, leftValue, action, carrier, unit, op] right)
      concatEvaluates ↔ E right words ∧ ∀ result v r,
        WordConcatenation E w alphabet words left right result →
        WordFold E w alphabet action carrier unit right v →
        WordFold E w alphabet action carrier unit result r →
        StepValue E op leftValue v r := by
  simp [concatEvaluates, Realize, realize_wordConcatenation, realize_wordFold, realize_stepValue]

theorem wordFold_group_concat (model : Models E ZF)
    {w alphabet words product action values carrier square op unit left leftValue right result v r : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op unit)
    (letters : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (cart : Realize E ![product, carrier, alphabet] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ s a t, StepValue E action s a t ↔
      E s carrier ∧ E a alphabet ∧ ∃ v, EdgeSpec E values a v ∧ StepValue E op s v t)
    (leftMem : E left words) (rightMem : E right words)
    (leftFold : WordFold E w alphabet action carrier unit left leftValue)
    (concat : WordConcatenation E w alphabet words left right result)
    (rightFold : WordFold E w alphabet action carrier unit right v)
    (resultFold : WordFold E w alphabet action carrier unit result r) :
    StepValue E op leftValue v r := by
  have letterMap := (realize_mapsTo E ![values, alphabet, carrier] 0 1 2).mp letters
  have letterFunction := (realize_functionOn E ![values, alphabet] 0 1).mp letterMap.1
  have cartSquare : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E _ 0 1 2).mpr ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  let eval := WordFold E w alphabet action carrier unit
  have existsValue (z : M) (hz : E z words) : ∃! t, eval z t := by
    obtain ⟨t, ⟨_, fold⟩, unique⟩ :=
      existsUnique_wordFold E model omegaSpec cart actionMap group.1 ((codes z).mp hz)
    have meaning (s : M) := realize_wordFold E ![w, alphabet, action, carrier, unit, z, s] 0 1 2 3 4 5 6
    exact ⟨t, (meaning t).mp fold, fun s h => unique s ⟨wordFold_mem E h, (meaning s).mpr h⟩⟩
  let params : Fin 9 → M := ![w, alphabet, words, left, leftValue, action, carrier, unit, op]
  have interpretation (z : M) := realize_concatEvaluates E w alphabet words left leftValue action carrier unit op z
  have allWords := word_induction E model omegaSpec concatEvaluates params (by
    intro len code graph lenMem empty pair maps
    apply (interpretation code).mpr
    refine ⟨(codes code).mpr ((realize_wordCode E ![w, alphabet, code] 0 1 2).mpr
      ⟨len, lenMem, graph, maps, pair⟩), ?_⟩
    intro out codeValue outValue hConcat hCode hOut
    have isEmpty : EmptyWord E w alphabet code := ⟨len, graph, lenMem, empty, pair, maps⟩
    have outEq := wordConcatenation_empty_right_value E isEmpty hConcat
    have valueEq := wordFold_empty_value E empty pair hCode
    subst out
    subst codeValue
    obtain ⟨_, _, unique⟩ := existsValue left leftMem
    have same := (unique leftValue leftFold).trans (unique outValue hOut).symm
    exact same ▸ (group.2.2.2.2.1 leftValue (wordFold_mem E leftFold)).2) (by
    intro before letter after letterMem app prior
    obtain ⟨beforeMem, ih⟩ := (interpretation before).mp prior
    have afterMem := append_mem_wordSet E model omegaSpec wordsSpec beforeMem letterMem app
    apply (interpretation after).mpr
    refine ⟨afterMem, ?_⟩
    intro out afterValue outValue hConcat hAfter hOut
    obtain ⟨partialWord, concatPrior, _⟩ := existsUnique_concatenation E model omegaSpec wordsSpec leftMem beforeMem
    obtain ⟨priorValue, hPrior, _⟩ := existsValue before beforeMem
    obtain ⟨partialValue, hPartial, _⟩ := existsValue partialWord (wordConcatenation_mem E concatPrior)
    have productPrior := ih partialWord priorValue partialValue concatPrior hPrior hPartial
    have appBoth := wordConcatenation_append_step E model omegaSpec leftMem app concatPrior hConcat
    have stepRight := wordFold_append_value E model omegaSpec cart actionMap group.1 app hPrior hAfter
    have stepBoth := wordFold_append_value E model omegaSpec cart actionMap group.1 appBoth hPartial hOut
    obtain ⟨_, _, letterValue, hv, productRight⟩ := (actionStep _ _ _).mp stepRight
    obtain ⟨_, _, otherValue, hv', productBoth⟩ := (actionStep _ _ _).mp stepBoth
    obtain ⟨_, _, single⟩ := letterFunction.2 letter letterMem
    have sameLetterValue := (single otherValue hv').trans (single letterValue hv).symm
    subst otherValue
    have hl := wordFold_mem E leftFold
    have hPriorMem := wordFold_mem E hPrior
    have hLetterValue := letterMap.2 letter letterValue letterMem hv
    obtain ⟨canonical, ⟨_, hCanonical⟩, _⟩ := existsUnique_stepValue E model cartSquare group.2.2.1 hl (wordFold_mem E hAfter)
    have equal := group.2.2.2.1 leftValue priorValue letterValue partialValue afterValue outValue canonical
      hl hPriorMem hLetterValue productPrior productRight productBoth hCanonical
    exact equal.symm ▸ hCanonical)
  exact ((interpretation right).mp (allWords right ((codes right).mp rightMem))).2 result v r concat rightFold resultFold

end OAI.PartitionConsistency.InternalGroupEvaluationProduct
