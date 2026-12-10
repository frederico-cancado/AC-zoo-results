import InternalEvaluationHomomorphism
import InternalWordGenerators

/-!
# Internal homomorphisms are determined by their letters

Word induction inside the model proves that agreement on all one-letter
words implies agreement on the reduced carrier. The multiplication step
uses the reduced product of a reduced prefix and a one-letter word.
-/

namespace OAI.PartitionConsistency.InternalEvaluationUniqueness

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalGroupTable InternalWordCodes InternalWordOperations InternalWordInduction
open InternalWordFold InternalWordConcatenation InternalWordReduction InternalWordMonoid
open InternalReducedWords InternalReducedProduct InternalWordGenerators InternalRewriteCongruence
open InternalEvaluationHomomorphism

variable {M : Type*} (E : M → M → Prop)

private def graphsAgree : Formula 5 :=
  (Formula.mem 4 0).conj ((Formula.mem 4 1).imp (.all ((edge 2 4 5).iff (edge 3 4 5))))

private theorem realize_graphsAgree (words reduced f g x : M) :
    Realize E (Fin.snoc ![words, reduced, f, g] x) graphsAgree ↔
      E x words ∧ (E x reduced → ∀ y, EdgeSpec E f x y ↔ EdgeSpec E g x y) := by
  simp only [graphsAgree, Realize, realize_edge, ← iff_def]
  rfl

theorem homomorphisms_eq_of_agree_on_letters (model : Models E ZF)
    {w alphabet words inverse reduced sourceOp zero carrier square targetOp unit f g : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (sourceZero : EmptyWord E w alphabet zero)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (productEdge : ∀ a b c, E a reduced → E b reduced →
      ReducedProduct E w alphabet words inverse a b c → StepValue E sourceOp a b c)
    (target : GroupTable E carrier square targetOp unit)
    (hf : GroupHomomorphism E reduced carrier sourceOp targetOp zero unit f)
    (hg : GroupHomomorphism E reduced carrier sourceOp targetOp zero unit g)
    (agreeLetters : ∀ letter code, E letter alphabet → Realize E ![zero, letter, code] (wordAppend 0 1 2) →
      ∀ value, EdgeSpec E f code value ↔ EdgeSpec E g code value) :
    f = g := by
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have zeroMem := (codes zero).mpr (emptyWord_is_wordCode E sourceZero)
  have zeroReduced := (reducedMembers zero).mpr (emptyWord_reduced E sourceZero)
  have fMap := (realize_mapsTo E ![f, reduced, carrier] 0 1 2).mp hf.1
  have gMap := (realize_mapsTo E ![g, reduced, carrier] 0 1 2).mp hg.1
  have fOn := (realize_functionOn E ![f, reduced] 0 1).mp fMap.1
  have gOn := (realize_functionOn E ![g, reduced] 0 1).mp gMap.1
  have targetSquare : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E _ 0 1 2).mpr ((realize_cartesian E ![square, carrier] 0 1 1).mp target.2.1)
  have allWords := word_induction E model omegaSpec graphsAgree ![words, reduced, f, g] (by
    intro n code graph hn empty pair maps
    have hCode : EmptyWord E w alphabet code := ⟨n, graph, hn, empty, pair, maps⟩
    obtain ⟨_, _, same⟩ := existsUnique_emptyWord (alphabet := alphabet) E model omegaSpec
    have sameCode := (same code hCode).trans (same zero sourceZero).symm
    subst code
    apply (realize_graphsAgree E words reduced f g zero).mpr
    refine ⟨zeroMem, fun _ y => ?_⟩
    obtain ⟨_, _, fUnique⟩ := fOn.2 zero zeroReduced
    obtain ⟨_, _, gUnique⟩ := gOn.2 zero zeroReduced
    exact ⟨fun edge => ((fUnique y edge).trans (fUnique unit hf.2.1).symm).symm ▸ hg.2.1,
      fun edge => ((gUnique y edge).trans (gUnique unit hg.2.1).symm).symm ▸ hf.2.1⟩) (by
    intro before letter after letterMem append old
    obtain ⟨beforeMem, ih⟩ := (realize_graphsAgree E words reduced f g before).mp old
    have afterMem := append_mem_wordSet E model omegaSpec wordsSpec beforeMem letterMem append
    apply (realize_graphsAgree E words reduced f g after).mpr
    refine ⟨afterMem, fun afterReduced y => ?_⟩
    have reduced := (reducedMembers after).mp afterReduced
    have beforeReduced := (reducedMembers before).mpr
      (wordReduced_of_append E ((codes before).mp beforeMem) append reduced)
    obtain ⟨letterWord, hAppend, _⟩ := existsUnique_wordAppend E model omegaSpec
      (emptyWord_is_wordCode E sourceZero) letterMem
    have letterReduced := (reducedMembers letterWord).mpr
      (singletonWord_reduced E model omegaSpec wordsSpec sourceZero letterMem hAppend)
    have concat := wordConcatenation_append E model omegaSpec wordsSpec beforeMem zeroMem letterMem hAppend
      (wordConcatenation_empty_right E model omegaSpec wordsSpec beforeMem sourceZero) append
    obtain ⟨normal, _, hNorm⟩ := exists_wordReduction (inverse := inverse) E model omegaSpec wordsSpec afterMem
    have normalEq := wordReduction_fixes_reduced E model omegaSpec wordsSpec reduced hNorm
    have prod := productEdge before letterWord after beforeReduced letterReduced ⟨after, concat, normalEq ▸ hNorm⟩
    obtain ⟨u₁, fu₁, _⟩ := fOn.2 before beforeReduced
    obtain ⟨u₂, fu₂, _⟩ := fOn.2 letterWord letterReduced
    obtain ⟨a, fa, fUnique⟩ := fOn.2 after afterReduced
    obtain ⟨b, gb, gUnique⟩ := gOn.2 after afterReduced
    have pF := hf.2.2 before letterWord after u₁ u₂ a prod fu₁ fu₂ fa
    have pG := hg.2.2 before letterWord after u₁ u₂ b prod ((ih beforeReduced u₁).mp fu₁)
      ((agreeLetters letter letterWord letterMem hAppend u₂).mp fu₂) gb
    obtain ⟨_, _, productUnique⟩ := existsUnique_stepValue E model targetSquare target.2.2.1
      (fMap.2 before u₁ beforeReduced fu₁) (fMap.2 letterWord u₂ letterReduced fu₂)
    have same := (productUnique a ⟨fMap.2 after a afterReduced fa, pF⟩).trans
      (productUnique b ⟨gMap.2 after b afterReduced gb, pG⟩).symm
    exact ⟨fun edge => ((fUnique y edge).trans same).symm ▸ gb,
      fun edge => ((gUnique y edge).trans same.symm).symm ▸ fa⟩)
  apply functionGraph_ext E model fMap.1 gMap.1
  intro x y
  constructor
  · intro he
    have hx := edge_mem_domain E fMap.1 he
    exact (((realize_graphsAgree E words reduced f g x).mp
      (allWords x (wordReduced_code E ((reducedMembers x).mp hx)))).2 hx y).mp he
  · intro he
    have hx := edge_mem_domain E gMap.1 he
    exact (((realize_graphsAgree E words reduced f g x).mp
      (allWords x (wordReduced_code E ((reducedMembers x).mp hx)))).2 hx y).mpr he

end OAI.PartitionConsistency.InternalEvaluationUniqueness
