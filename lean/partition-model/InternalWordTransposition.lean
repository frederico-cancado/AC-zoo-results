import InternalReorderingInduction

/-! Internal word transpositions and their restriction to prefixes. -/

namespace OAI.PartitionConsistency.InternalWordTransposition

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteTranspositions InternalEnumerationReordering InternalAlignedReordering
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws
open InternalGroupTable InternalCommutativeFold

variable {M : Type*} (E : M → M → Prop)

/-- Construct the word obtained by exchanging any two positions. -/
theorem exists_transposedWord (model : Models E ZF) {w carrier n left f a b : M}
    (hn : E n w) (leftPair : OrderedPairSpec E left n f)
    (leftMap : Realize E ![f, n, carrier] (mapsTo 0 1 2)) (ha : E a n) (hb : E b n) :
    ∃ right g, OrderedPairSpec E right n g ∧ Realize E ![g, n, carrier] (mapsTo 0 1 2) ∧
      WordReordering E w carrier left right ∧
      ∀ i value, EdgeSpec E g i value ↔ E i n ∧ ∃ k, SwapValue a b i k ∧ EdgeSpec E f k value := by
  obtain ⟨swap, sinj, ssurj, swapEdges⟩ := exists_transposition E model ha hb
  have sm := ((realize_injection E ![swap, n, n] 0 1 2).mp sinj).1
  obtain ⟨g, gMap, gEdges⟩ := exists_composition E model sm leftMap
  obtain ⟨right, rightPair⟩ := orderedPair_exists E model n g
  have swapInfo := (realize_mapsTo E ![swap, n, n] 0 1 2).mp sm
  have reordered : WordReordering E w carrier left right := by
    refine ⟨n, n, f, g, swap, hn, hn, leftPair, rightPair, leftMap, gMap, sinj, ssurj, ?_⟩
    intro i j value edge ef
    have hi := ((swapEdges i j).mp edge).1
    have hj := swapInfo.2 i j hi edge
    have reverse := (swapEdges j i).mpr ⟨hj, swapValue_symm ((swapEdges i j).mp edge).2⟩
    exact (gEdges j value).mpr ⟨hj, i, reverse, ef⟩
  refine ⟨right, g, rightPair, gMap, reordered, ?_⟩
  intro i value
  rw [gEdges i value]
  constructor
  · rintro ⟨hi, k, edge, val⟩
    exact ⟨hi, k, ((swapEdges i k).mp edge).2, val⟩
  · rintro ⟨hi, k, sw, val⟩
    exact ⟨hi, k, (swapEdges i k).mpr ⟨hi, sw⟩, val⟩

theorem swapValue_in_set {n a b i k : M} (ha : E a n) (hb : E b n) (hi : E i n)
    (swap : SwapValue a b i k) : E k n := by
  rcases swap with ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨_, _, eq⟩
  · exact eq.symm ▸ hb
  · exact eq.symm ▸ ha
  · exact eq.symm ▸ hi

theorem swapValue_fixes_outside (model : Models E ZF) {n a b k : M} (ha : E a n) (hb : E b n)
    (swap : SwapValue a b n k) : k = n := by
  rcases swap with ⟨eq, _⟩ | ⟨eq, _, _⟩ | ⟨_, _, eq⟩
  · exact (InternalFiniteSets.mem_irrefl E model n (eq.symm ▸ ha)).elim
  · exact (InternalFiniteSets.mem_irrefl E model n (eq.symm ▸ hb)).elim
  · exact eq

/-- When both exchanged positions belong to the prefix, the last letters
agree and the prefixes differ by that same transposition. -/
theorem transposition_restricts_prefix (model : Models E ZF)
    {carrier n ns left right f g a b : M}
    (succN : SuccessorSpec E ns n) (ha : E a n) (hb : E b n)
    (leftPair : OrderedPairSpec E left ns f) (rightPair : OrderedPairSpec E right ns g)
    (leftMap : Realize E ![f, ns, carrier] (mapsTo 0 1 2))
    (rightMap : Realize E ![g, ns, carrier] (mapsTo 0 1 2))
    (transposed : ∀ i value, EdgeSpec E g i value ↔ E i ns ∧
      ∃ k, SwapValue a b i k ∧ EdgeSpec E f k value) :
    ∃ beforeL beforeR f0 g0 letter,
      OrderedPairSpec E beforeL n f0 ∧ OrderedPairSpec E beforeR n g0 ∧
      Realize E ![f0, n, carrier] (mapsTo 0 1 2) ∧ Realize E ![g0, n, carrier] (mapsTo 0 1 2) ∧
      E letter carrier ∧ Realize E ![beforeL, letter, left] (wordAppend 0 1 2) ∧
      Realize E ![beforeR, letter, right] (wordAppend 0 1 2) ∧
      ∀ i value, EdgeSpec E g0 i value ↔ E i n ∧
        ∃ k, SwapValue a b i k ∧ EdgeSpec E f0 k value := by
  obtain ⟨beforeL, f0, letterL, pairL, mapL, letterIn, appendL⟩ :=
    decompose_successor_word E model succN leftPair leftMap
  obtain ⟨beforeR, g0, letterR, pairR, mapR, _, appendR⟩ :=
    decompose_successor_word E model succN rightPair rightMap
  obtain ⟨nL, fL, nsL, fFull, pairL', _, fullPairL, _, edgesL⟩ :=
    (realize_wordAppend E ![beforeL, letterL, left] 0 1 2).mp appendL
  obtain ⟨nR, gR, nsR, gFull, pairR', _, fullPairR, _, edgesR⟩ :=
    (realize_wordAppend E ![beforeR, letterR, right] 0 1 2).mp appendR
  obtain ⟨eqN, eqF⟩ := orderedPair_injective E pairL' pairL
  obtain ⟨eqM, eqG⟩ := orderedPair_injective E pairR' pairR
  subst nL; subst fL; subst nR; subst gR
  obtain ⟨eqNS, eqFF⟩ := orderedPair_injective E fullPairL leftPair
  obtain ⟨eqMS, eqGF⟩ := orderedPair_injective E fullPairR rightPair
  subst nsL; subst fFull; subst nsR; subst gFull
  have rightLast := (edgesR n letterR).mpr (.inr ⟨rfl, rfl⟩)
  obtain ⟨_, k, swap, leftValue⟩ := (transposed n letterR).mp rightLast
  have eqK := swapValue_fixes_outside E model ha hb swap
  subst k
  have letterEq : letterR = letterL := ((edgesL n letterR).mp leftValue).elim
    (fun h => (mem_irrefl E model n h.1).elim) And.right
  subst letterR
  refine ⟨beforeL, beforeR, f0, g0, letterL, pairL, pairR, mapL, mapR, letterIn, appendL, appendR, ?_⟩
  intro i value
  constructor
  · intro edge
    have hi := edge_mem_domain E ((realize_mapsTo E ![g0, n, carrier] 0 1 2).mp mapR).1 edge
    have rightFull := (edgesR i value).mpr (.inl ⟨hi, edge⟩)
    obtain ⟨_, k, sw, leftFull⟩ := (transposed i value).mp rightFull
    have hk := swapValue_in_set E ha hb hi sw
    have inPrefix := ((edgesL k value).mp leftFull).elim And.right
      (fun h => (mem_irrefl E model n (h.1 ▸ hk)).elim)
    exact ⟨hi, k, sw, inPrefix⟩
  · rintro ⟨hi, k, sw, edge⟩
    have hk := swapValue_in_set E ha hb hi sw
    have leftFull := (edgesL k value).mpr (.inl ⟨hk, edge⟩)
    have rightFull := (transposed i value).mpr ⟨(succN i).mpr (.inl hi), k, sw, leftFull⟩
    exact ((edgesR i value).mp rightFull).elim And.right
      (fun h => (mem_irrefl E model n (h.1 ▸ hi)).elim)

/-- A fold-invariance hypothesis on a prefix length extends to a swap
whose two positions lie in that prefix. -/
theorem wordFold_transposition_of_prefix (model : Models E ZF)
    {w carrier square op zero n ns left right f g a b x y : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (hn : E n w) (succN : SuccessorSpec E ns n) (ha : E a n) (hb : E b n)
    (leftPair : OrderedPairSpec E left ns f) (rightPair : OrderedPairSpec E right ns g)
    (leftMap : Realize E ![f, ns, carrier] (mapsTo 0 1 2))
    (rightMap : Realize E ![g, ns, carrier] (mapsTo 0 1 2))
    (transposed : ∀ i value, EdgeSpec E g i value ↔ E i ns ∧
      ∃ k, SwapValue a b i k ∧ EdgeSpec E f k value)
    (prefixInvariant : ∀ left' right' f' g' x' y',
      OrderedPairSpec E left' n f' → OrderedPairSpec E right' n g' →
      Realize E ![f', n, carrier] (mapsTo 0 1 2) → Realize E ![g', n, carrier] (mapsTo 0 1 2) →
      (∀ i value, EdgeSpec E g' i value ↔ E i n ∧ ∃ k, SwapValue a b i k ∧ EdgeSpec E f' k value) →
      WordFold E w carrier op carrier zero left' x' → WordFold E w carrier op carrier zero right' y' → x' = y')
    (leftFold : WordFold E w carrier op carrier zero left x)
    (rightFold : WordFold E w carrier op carrier zero right y) : x = y := by
  obtain ⟨beforeL, beforeR, f0, g0, letter, pairL, pairR, mapL, mapR, letterIn, appendL, appendR, prefixSwap⟩ :=
    transposition_restricts_prefix E model succN ha hb leftPair rightPair leftMap rightMap transposed
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have codeL : Realize E ![w, carrier, beforeL] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, beforeL] 0 1 2).mpr ⟨n, hn, f0, mapL, pairL⟩
  have codeR : Realize E ![w, carrier, beforeR] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, beforeR] 0 1 2).mpr ⟨n, hn, g0, mapR, pairR⟩
  obtain ⟨v, ⟨_, foldL⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeL
  obtain ⟨v', ⟨_, foldR⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeR
  have fv : WordFold E w carrier op carrier zero beforeL v :=
    (realize_wordFold E ![w, carrier, op, carrier, zero, beforeL, v] 0 1 2 3 4 5 6).mp foldL
  have fv' : WordFold E w carrier op carrier zero beforeR v' :=
    (realize_wordFold E ![w, carrier, op, carrier, zero, beforeR, v'] 0 1 2 3 4 5 6).mp foldR
  have same := prefixInvariant beforeL beforeR f0 g0 v v' pairL pairR mapL mapR prefixSwap fv fv'
  subst v'
  exact wordFold_append_congr E model omegaSpec group letterIn appendL appendR fv fv' leftFold rightFold

#print axioms wordFold_transposition_of_prefix

/-- The deterministic value of a transposition. -/
noncomputable def transposedIndex (a b x : M) : M := by
  classical
  exact if x = a then b else if x = b then a else x

theorem swapValue_iff_transposedIndex {a b x y : M} : SwapValue a b x y ↔ y = transposedIndex a b x := by
  classical
  by_cases xa : x = a
  · subst x
    simp [SwapValue, transposedIndex]
  · by_cases xb : x = b
    · subst x
      simp [SwapValue, transposedIndex, xa]
    · simp [SwapValue, transposedIndex, xa, xb]

/-- Conjugating a distant transposition by a prefix transposition moves the
exchange to the final two positions. -/
theorem transposition_conjugation {a b c x : M}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    transposedIndex a b (transposedIndex a c (transposedIndex a b x)) = transposedIndex b c x := by
  classical
  by_cases xa : x = a
  · subst x
    simp [transposedIndex, ab, ac, bc, Ne.symm ab]
  · by_cases xb : x = b
    · subst x
      simp [transposedIndex, Ne.symm ab, Ne.symm ac, Ne.symm bc]
    · by_cases xc : x = c
      · subst x
        simp [transposedIndex, Ne.symm ac, Ne.symm bc]
      · simp [transposedIndex, xa, xb, xc]

theorem transposedIndex_involutive (a b x : M) : transposedIndex a b (transposedIndex a b x) = x := by
  have first : SwapValue a b x (transposedIndex a b x) := swapValue_iff_transposedIndex.mpr rfl
  exact swapValue_iff_transposedIndex.mp (swapValue_symm first) |>.symm

theorem transposition_braid {a b c x : M} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    transposedIndex a c (transposedIndex a b x) = transposedIndex a b (transposedIndex b c x) := by
  have h := congrArg (transposedIndex a b) (transposition_conjugation (x := x) ab ac bc)
  rw [transposedIndex_involutive] at h
  exact h

theorem swapValue_conjugation {a b c x y z t : M}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xy : SwapValue a b x y) (yz : SwapValue a c y z) (zt : SwapValue a b z t) :
    SwapValue b c x t := by
  rw [swapValue_iff_transposedIndex] at xy yz zt ⊢
  rw [zt, yz, xy, transposition_conjugation ab ac bc]

#print axioms swapValue_conjugation

#print axioms exists_transposedWord
#print axioms transposition_restricts_prefix

end OAI.PartitionConsistency.InternalWordTransposition
