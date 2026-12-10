import InternalInverseWords
import InternalReductionContexts

/-!
# Inverse words cancel inside ZF models

The inverse of an appended word prepends the inverse letter to the inverse
of the earlier word. Model word induction and the two-sided reduction
congruence then give the two cancellation laws.
-/

namespace OAI.PartitionConsistency.InternalInverseCancellation

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws
open InternalWordConcatenation InternalWordMonoid InternalWordReduction InternalInverseWords
open InternalRewriteCongruence InternalReductionContexts

variable {M : Type*} (E : M → M → Prop)

private theorem concatenate_singleton (model : Models E ZF)
    {w alphabet words zero left a singleton output : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hEmpty : EmptyWord E w alphabet zero) (hZero : E zero words) (hLeft : E left words) (ha : E a alphabet)
    (hSingleton : Realize E ![zero, a, singleton] (wordAppend 0 1 2))
    (hOutput : Realize E ![left, a, output] (wordAppend 0 1 2)) :
    WordConcatenation E w alphabet words left singleton output :=
  wordConcatenation_append E model hOmega hWords hLeft hZero ha hSingleton
    (wordConcatenation_empty_right E model hOmega hWords hLeft hEmpty) hOutput

/-- The two concatenations of a word with its inverse both reduce to the empty word. -/
theorem wordInverse_cancels (model : Models E ZF)
    {w alphabet words inverse zero product op code inverted right left : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ a b, EdgeSpec E inverse a b → EdgeSpec E inverse b a)
    (hZero : EmptyWord E w alphabet zero) (hStep : InvertingGraph E w alphabet words inverse zero product op)
    (hCode : E code words) (hFold : WordFold E w alphabet op words zero code inverted)
    (hRight : WordConcatenation E w alphabet words code inverted right)
    (hLeft : WordConcatenation E w alphabet words inverted code left) :
    ReductionEqual E w alphabet words inverse right zero ∧ ReductionEqual E w alphabet words inverse left zero := by
  let body : Formula 10 := (wordFold 0 1 5 2 4 6 7).imp ((wordConcatenation 0 1 2 6 7 8).imp
    ((wordConcatenation 0 1 2 7 6 9).imp ((reductionEqual 0 1 2 3 8 4).conj (reductionEqual 0 1 2 3 9 4))))
  let p : Formula 7 := (Formula.mem 6 2).conj (.all (.all (.all body)))
  let params : Fin 6 → M := ![w, alphabet, words, inverse, zero, op]
  have cal (c : M) : Realize E (Fin.snoc params c) p ↔
      E c words ∧ ∀ q r l, WordFold E w alphabet op words zero c q →
        WordConcatenation E w alphabet words c q r → WordConcatenation E w alphabet words q c l →
        ReductionEqual E w alphabet words inverse r zero ∧ ReductionEqual E w alphabet words inverse l zero := by
    simp only [p, body, params, Realize, realize_wordFold, realize_wordConcatenation, realize_reductionEqual]
    rfl
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  have hz := (codes zero).mpr (emptyWord_is_wordCode E hZero)
  have all := word_induction E model hOmega p params (by
    intro n c f hn hnEmpty pair maps
    have hEmpty : EmptyWord E w alphabet c := ⟨n, f, hn, hnEmpty, pair, maps⟩
    apply (cal c).mpr
    refine ⟨(codes c).mpr (emptyWord_is_wordCode E hEmpty), ?_⟩
    intro q r l hQ hR hL
    obtain ⟨_, _, unique⟩ := existsUnique_emptyWord (alphabet := alphabet) E model hOmega
    have cq : c = zero := (unique c hEmpty).trans (unique zero hZero).symm
    have qz := wordFold_empty_value E hnEmpty pair hQ
    have rz : r = zero := (wordConcatenation_empty_right_value E (qz.symm ▸ hZero) hR).trans cq
    have lz : l = zero := (wordConcatenation_empty_right_value E hEmpty hL).trans qz
    have refl : ReductionEqual E w alphabet words inverse zero zero :=
      reductionEqual_refl E model hOmega hWords hz
    exact ⟨rz.symm ▸ refl, lz.symm ▸ refl⟩) (by
    intro before a after ha happ ih
    obtain ⟨hBefore, previous⟩ := (cal before).mp ih
    have hAfter := append_mem_wordSet E model hOmega hWords hBefore ha happ
    apply (cal after).mpr
    refine ⟨hAfter, ?_⟩
    intro invAfter r l hInvAfter hR hL
    obtain ⟨invBefore, ⟨hInvBeforeMem, fSpec⟩, _⟩ :=
      existsUnique_wordFold E model hOmega hStep.1 hStep.2.1 hz ((codes before).mp hBefore)
    have hInvBefore := (realize_wordFold E ![w, alphabet, op, words, zero, before, invBefore] 0 1 2 3 4 5 6).mp fSpec
    obtain ⟨b, oneB, hab, hOneB, prepend⟩ := wordInverse_append_value E model hOmega hz hStep happ hInvBefore hInvAfter
    have hb := ((realize_mapsTo E ![inverse, alphabet, alphabet] 0 1 2).mp hInv).2 a b ha hab
    have hOneBMem := append_mem_wordSet E model hOmega hWords hz hb hOneB
    obtain ⟨rBefore, rightBefore, _⟩ := existsUnique_concatenation E model hOmega hWords hBefore hInvBeforeMem
    obtain ⟨lBefore, leftBefore, _⟩ := existsUnique_concatenation E model hOmega hWords hInvBeforeMem hBefore
    obtain ⟨rightReduced, leftReduced⟩ := previous invBefore rBefore lBefore hInvBefore rightBefore leftBefore
    constructor
    · obtain ⟨pairAfter, hPairAfterMem, hPairAfter⟩ := exists_append_in_wordSet E model hOmega hWords hAfter hb
      have afterOneB := concatenate_singleton E model hOmega hWords hZero hz hAfter hb hOneB hPairAfter
      obtain ⟨r', rightPair, _⟩ := existsUnique_concatenation E model hOmega hWords hPairAfterMem hInvBeforeMem
      have same := wordConcatenation_assoc E model hOmega hWords hAfter hOneBMem hInvBeforeMem
        afterOneB rightPair prepend hR
      have cancel := reductionEqual_inverse_pair_in_context E model hOmega hWords hInv hSymm
        hBefore ha hb hab happ hPairAfter hInvBeforeMem rightBefore rightPair
      exact same ▸ reductionEqual_trans E model hOmega hWords (cancel.symm E) rightReduced
    · obtain ⟨leftInside, inside, _⟩ := existsUnique_concatenation E model hOmega hWords hInvBeforeMem hAfter
      have insideAppend := wordConcatenation_append_step E model hOmega hInvBeforeMem happ leftBefore inside
      obtain ⟨oneA, _, hOneA⟩ := exists_append_in_wordSet E model hOmega hWords hz ha
      have insideReduced := reductionEqual_append E model hOmega hWords ha insideAppend hOneA leftReduced
      obtain ⟨pairBA, _, hPairBA⟩ := exists_append_in_wordSet E model hOmega hWords hOneBMem ha
      have oneBA := concatenate_singleton E model hOmega hWords hZero hz hOneBMem ha hOneA hPairBA
      obtain ⟨l', outer, _⟩ := existsUnique_concatenation E model hOmega hWords hOneBMem insideReduced.1
      have same := wordConcatenation_assoc E model hOmega hWords hOneBMem hInvBeforeMem hAfter
        prepend hL inside outer
      have cancelInside := reductionEqual_concat_left E model hOmega hWords hInv hSymm hOneBMem
        insideReduced outer oneBA
      have cancelPair := reductionEqual_inverse_pair E model hOmega hWords hInv hSymm hz hb ha
        (hSymm a b hab) hOneB hPairBA
      exact same.symm ▸ reductionEqual_trans E model hOmega hWords cancelInside (cancelPair.symm E))
  exact ((cal code).mp (all code ((codes code).mp hCode))).2 inverted right left hFold hRight hLeft

#print axioms wordInverse_cancels

end OAI.PartitionConsistency.InternalInverseCancellation
