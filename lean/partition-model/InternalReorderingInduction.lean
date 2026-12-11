import InternalAlignedReordering
import InternalCommutativeFold

/-! Reduce commutative fold invariance to transposing a final position. -/

namespace OAI.PartitionConsistency.InternalReorderingInduction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteTranspositions InternalEnumerationReordering InternalAlignedReordering
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws
open InternalOmegaInduction InternalOrdinalBounds InternalOrdinalOrder InternalGroupTable InternalCommutativeFold

variable {M : Type*} (E : M → M → Prop)

def foldReorderingInvariant : Formula 5 :=
  .all ((wordReordering 0 1 4 5).imp (.all (.all
    ((wordFold 0 1 2 1 3 4 6).imp ((wordFold 0 1 2 1 3 5 7).imp (Formula.equal 6 7))))))

theorem realize_foldReorderingInvariant (w carrier op zero code : M) :
    Realize E ![w, carrier, op, zero, code] foldReorderingInvariant ↔
      ∀ other, WordReordering E w carrier code other → ∀ x y,
        WordFold E w carrier op carrier zero code x → WordFold E w carrier op carrier zero other y → x = y := by
  simp [foldReorderingInvariant, Realize, realize_wordReordering, realize_wordFold, Fin.snoc, Fin.castPred, Fin.castLT]

attribute [irreducible] foldReorderingInvariant

/-- Full fold invariance follows if swapping the last position with any
other position preserves the fold. -/
theorem wordFold_reordering_of_lastSwap (model : Models E ZF)
    {w carrier square op zero : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (lastSwap : ∀ n ns left right f g j x y, E ns w → SuccessorSpec E ns n → E j ns →
      OrderedPairSpec E left ns f → OrderedPairSpec E right ns g →
      Realize E ![f, ns, carrier] (mapsTo 0 1 2) → Realize E ![g, ns, carrier] (mapsTo 0 1 2) →
      (∀ i value, EdgeSpec E g i value ↔ E i ns ∧ ∃ k, SwapValue j n i k ∧ EdgeSpec E f k value) →
      WordFold E w carrier op carrier zero left x → WordFold E w carrier op carrier zero right y → x = y) :
    ∀ left right x y, WordReordering E w carrier left right →
      WordFold E w carrier op carrier zero left x → WordFold E w carrier op carrier zero right y → x = y := by
  let params : Fin 4 → M := ![w, carrier, op, zero]
  let p : Formula 5 := foldReorderingInvariant
  have env (code : M) : (Fin.snoc params code : Fin 5 → M) = ![w, carrier, op, zero, code] := by
    funext i; fin_cases i <;> rfl
  have meaning (code : M) : Realize E (Fin.snoc params code) p ↔
      ∀ other, WordReordering E w carrier code other → ∀ x y,
        WordFold E w carrier op carrier zero code x → WordFold E w carrier op carrier zero other y → x = y := by
    rw [env]
    exact realize_foldReorderingInvariant E w carrier op zero code
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have foldExists (code : M) (hcode : Realize E ![w, carrier, code] (wordCode 0 1 2)) :
      ∃ x, WordFold E w carrier op carrier zero code x := by
    obtain ⟨x, ⟨_, hx⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 hcode
    exact ⟨x, (realize_wordFold E ![w, carrier, op, carrier, zero, code, x] 0 1 2 3 4 5 6).mp hx⟩
  have claim := omega_induction E model omegaSpec (allWordsOfLength p) (Fin.snoc params carrier) (by
    intro n hn empty
    apply (realize_allWordsOfLength E p params carrier n).mpr
    rintro left ⟨f, leftPair, leftMap⟩
    apply (meaning left).mpr
    intro right reorder x y leftFold rightFold
    obtain ⟨n', m, f', g, q, hn', hm, pairL, pairR, _, _, inj, surj, _⟩ := reorder
    obtain ⟨eqN, _⟩ := orderedPair_injective E pairL leftPair
    subst n'
    have eqM := omega_bijection_eq E model omegaSpec hn hm inj surj
    subst m
    exact (wordFold_empty_value E empty leftPair leftFold).trans
      (wordFold_empty_value E empty pairR rightFold).symm) (by
    intro n ns hn hns succN ih
    apply (realize_allWordsOfLength E p params carrier ns).mpr
    rintro left ⟨f, leftPair, leftMap⟩
    obtain ⟨before, beforeGraph, letter, beforePair, beforeMap, letterIn, leftAppend⟩ :=
      decompose_successor_word E model succN leftPair leftMap
    have ihBefore := (meaning before).mp ((realize_allWordsOfLength E p params carrier n).mp ih before ⟨beforeGraph, beforePair, beforeMap⟩)
    apply (meaning left).mpr
    intro right reorder x y leftFold rightFold
    obtain ⟨n', m, f', g, reindex, hn', hm, pairL, pairR, f'Map, gMap, inj, surj, matching⟩ := reorder
    obtain ⟨eqN, eqF⟩ := orderedPair_injective E pairL leftPair
    subst n'; subst f'
    have eqM := omega_bijection_eq E model omegaSpec hns hm inj surj
    subst m
    obtain ⟨right', g', q, j, jIn, pairR', g'Map, qinj, qsurj, qLast, qMatching, _, _, swapEdges⟩ :=
      exists_last_aligned_reordering E model hns succN leftPair pairR leftMap gMap inj surj matching
    obtain ⟨afterBefore, afterGraph, afterLetter, afterPair, afterMap, _, rightAppend⟩ :=
      decompose_successor_word E model succN pairR' g'Map
    obtain ⟨lettersEq, prefixes⟩ := aligned_appends_cancel E model hn hn leftAppend rightAppend beforePair afterPair
      succN succN leftPair pairR' beforeMap afterMap qinj qsurj qLast qMatching
    have codeBefore : Realize E ![w, carrier, before] (wordCode 0 1 2) :=
      (realize_wordCode E ![w, carrier, before] 0 1 2).mpr ⟨n, hn, beforeGraph, beforeMap, beforePair⟩
    have codeAfter : Realize E ![w, carrier, afterBefore] (wordCode 0 1 2) :=
      (realize_wordCode E ![w, carrier, afterBefore] 0 1 2).mpr ⟨n, hn, afterGraph, afterMap, afterPair⟩
    have codeRight' : Realize E ![w, carrier, right'] (wordCode 0 1 2) :=
      (realize_wordCode E ![w, carrier, right'] 0 1 2).mpr ⟨ns, hns, g', g'Map, pairR'⟩
    obtain ⟨v, beforeFold⟩ := foldExists before codeBefore
    obtain ⟨v', afterFold⟩ := foldExists afterBefore codeAfter
    obtain ⟨z, rightFold'⟩ := foldExists right' codeRight'
    have eqV := ihBefore afterBefore prefixes v v' beforeFold afterFold
    subst v'
    subst afterLetter
    have eqLeft := wordFold_append_congr E model omegaSpec group letterIn leftAppend rightAppend beforeFold afterFold leftFold rightFold'
    have eqRight := lastSwap n ns right right' g g' j y z hns succN jIn pairR pairR' gMap g'Map swapEdges rightFold rightFold'
    exact eqLeft.trans eqRight.symm)
  intro left right x y reorder leftFold rightFold
  have copy := reorder
  obtain ⟨n, _, f, _, _, hn, _, pairL, _, fMap, _, _, _, _⟩ := copy
  exact ((meaning left).mp ((realize_allWordsOfLength E p params carrier n).mp (claim n hn) left ⟨f, pairL, fMap⟩))
    right reorder x y leftFold rightFold

#print axioms wordFold_reordering_of_lastSwap

end OAI.PartitionConsistency.InternalReorderingInduction
