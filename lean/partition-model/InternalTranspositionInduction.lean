import InternalDistantLastSwap

/-! Induction for fold preservation under finite word transpositions. -/

namespace OAI.PartitionConsistency.InternalTranspositionInduction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteTranspositions InternalEnumerationReordering InternalAlignedReordering
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws
open InternalOmegaInduction InternalOrdinalBounds InternalOrdinalOrder InternalGroupTable InternalCommutativeFold InternalPointwiseOperations
open InternalWordTransposition InternalLastTwoTransposition InternalDistantLastSwap InternalZeroWordFold

variable {M : Type*} (E : M → M → Prop)

theorem transposedIndex_comm (a b x : M) : transposedIndex a b x = transposedIndex b a x := by
  classical
  by_cases ab : a = b
  · subst b; rfl
  · by_cases xa : x = a
    · subst x; simp [transposedIndex, ab]
    · by_cases xb : x = b
      · subst x; simp [transposedIndex, Ne.symm ab]
      · simp [transposedIndex, xa, xb]

theorem swapValue_comm {a b x y : M} : SwapValue a b x y ↔ SwapValue b a x y := by
  rw [swapValue_iff_transposedIndex, swapValue_iff_transposedIndex, transposedIndex_comm]

theorem transposedIndex_self (a x : M) : transposedIndex a a x = x := by
  classical
  by_cases h : x = a
  · subst x; simp [transposedIndex]
  · simp [transposedIndex, h]

/-- A swap involving the last position preserves the fold if all swaps on
the predecessor are known to preserve folds. -/
theorem wordFold_lastSwap_of_prefix (model : Models E ZF)
    {w carrier square op zero n ns left right f g j x y : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (hn : E n w) (hns : E ns w) (succN : SuccessorSpec E ns n) (hj : E j ns)
    (leftPair : OrderedPairSpec E left ns f) (rightPair : OrderedPairSpec E right ns g)
    (leftMap : Realize E ![f, ns, carrier] (mapsTo 0 1 2))
    (rightMap : Realize E ![g, ns, carrier] (mapsTo 0 1 2))
    (transposed : ∀ i value, EdgeSpec E g i value ↔ E i ns ∧
      ∃ z, SwapValue j n i z ∧ EdgeSpec E f z value)
    (prefixInvariant : ∀ u v left' right' f' g' x' y', E u n → E v n →
      OrderedPairSpec E left' n f' → OrderedPairSpec E right' n g' →
      Realize E ![f', n, carrier] (mapsTo 0 1 2) → Realize E ![g', n, carrier] (mapsTo 0 1 2) →
      (∀ i value, EdgeSpec E g' i value ↔ E i n ∧ ∃ z, SwapValue u v i z ∧ EdgeSpec E f' z value) →
      WordFold E w carrier op carrier zero left' x' → WordFold E w carrier op carrier zero right' y' → x' = y')
    (foldL : WordFold E w carrier op carrier zero left x)
    (foldR : WordFold E w carrier op carrier zero right y) : x = y := by
  rcases (succN j).mp hj with jOld | jLast
  · rcases omega_zero_or_successor E model omegaSpec hn with empty | ⟨k, hk, succK⟩
    · exact (empty j jOld).elim
    · rcases (succK j).mp jOld with distant | adjacent
      · exact wordFold_distantLastSwap E model omegaSpec group comm hk hn hns succK succN distant
          leftPair rightPair leftMap rightMap transposed prefixInvariant foldL foldR
      · subst j
        exact wordFold_lastTwo_transposition E model omegaSpec group comm hk hn succK succN
          leftPair rightPair leftMap rightMap transposed foldL foldR
  · subst j
    have fg : f = g := by
      apply graph_eq_of_edges E model
        ((realize_mapsTo E ![f, ns, carrier] 0 1 2).mp leftMap).1
        ((realize_mapsTo E ![g, ns, carrier] 0 1 2).mp rightMap).1
      intro i value
      constructor
      · intro edge
        have hi := edge_mem_domain E ((realize_mapsTo E ![f, ns, carrier] 0 1 2).mp leftMap).1 edge
        have sw : SwapValue n n i i := swapValue_iff_transposedIndex.mpr (transposedIndex_self n i).symm
        exact (transposed i value).mpr ⟨hi, i, sw, edge⟩
      · intro edge
        obtain ⟨_, z, sw, fz⟩ := (transposed i value).mp edge
        have eq : z = i := (swapValue_iff_transposedIndex.mp sw).trans (transposedIndex_self n i)
        exact eq ▸ fz
    subst g
    have sameWords : left = right := orderedPair_unique E model leftPair rightPair
    subst right
    have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
      (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
        ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
    have code : Realize E ![w, carrier, left] (wordCode 0 1 2) :=
      (realize_wordCode E ![w, carrier, left] 0 1 2).mpr ⟨ns, hns, f, leftMap, leftPair⟩
    obtain ⟨v, _, unique⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 code
    have eq (z : M) (fold : WordFold E w carrier op carrier zero left z) : z = v :=
      unique z ⟨wordFold_result_mem E fold,
        (realize_wordFold E ![w, carrier, op, carrier, zero, left, z] 0 1 2 3 4 5 6).mpr fold⟩
    exact (eq x foldL).trans (eq y foldR).symm

def swapValueAt {n : ℕ} (a b x y : Fin n) : Formula n := rename ![a, b, x, y] swapValue

theorem realize_swapValueAt {n : ℕ} (v : Fin n → M) (a b x y : Fin n) :
    Realize E v (swapValueAt a b x y) ↔ SwapValue (v a) (v b) (v x) (v y) := by
  simp [swapValueAt, swapValue, SwapValue, Realize]

def TranspositionInvariant (w carrier op zero n : M) : Prop :=
  ∀ a b left right f g x y, E a n → E b n →
    OrderedPairSpec E left n f → OrderedPairSpec E right n g →
    Realize E ![f, n, carrier] (mapsTo 0 1 2) → Realize E ![g, n, carrier] (mapsTo 0 1 2) →
    (∀ i value, EdgeSpec E g i value ↔ E i n ∧ ∃ k, SwapValue a b i k ∧ EdgeSpec E f k value) →
    WordFold E w carrier op carrier zero left x → WordFold E w carrier op carrier zero right y → x = y

def transpositionInvariant : Formula 5 :=
  let edges : Formula 13 := .all (.all ((edge 10 13 14).iff
    ((mem 13 4).conj (.ex ((swapValueAt 5 6 13 15).conj (edge 9 15 14))))))
  let body : Formula 13 := (mem 5 4).imp ((mem 6 4).imp
    ((orderedPair 7 4 9).imp ((orderedPair 8 4 10).imp
    ((mapsTo 9 4 1).imp ((mapsTo 10 4 1).imp
    (edges.imp ((wordFold 0 1 2 1 3 7 11).imp
      ((wordFold 0 1 2 1 3 8 12).imp (Formula.equal 11 12)))))))))
  .all (.all (.all (.all (.all (.all (.all (.all body)))))))

theorem realize_transpositionInvariant (w carrier op zero n : M) :
    Realize E ![w, carrier, op, zero, n] transpositionInvariant ↔ TranspositionInvariant E w carrier op zero n := by
  simp [transpositionInvariant, TranspositionInvariant, Realize, realize_orderedPair, realize_mapsTo,
    realize_edge, realize_wordFold, realize_swapValueAt, iff_def, Fin.snoc, Fin.castPred, Fin.castLT]

attribute [irreducible] transpositionInvariant

/-- Every transposition of an internal finite word preserves its fold in a
commutative internal group. -/
theorem wordFold_transposition_invariant (model : Models E ZF)
    {w carrier square op zero : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba) :
    ∀ n, E n w → TranspositionInvariant E w carrier op zero n := by
  let params : Fin 4 → M := ![w, carrier, op, zero]
  have env (n : M) : (Fin.snoc params n : Fin 5 → M) = ![w, carrier, op, zero, n] := by
    funext i; fin_cases i <;> rfl
  have meaning (n : M) : Realize E (Fin.snoc params n) transpositionInvariant ↔
      TranspositionInvariant E w carrier op zero n := by
    rw [env]
    exact realize_transpositionInvariant E w carrier op zero n
  have claim := omega_induction E model omegaSpec transpositionInvariant params (by
    intro n _ empty
    apply (meaning n).mpr
    intro a _ _ _ _ _ _ _ ha
    exact (empty a ha).elim) (by
    intro n ns hn hns succN ih
    have prefixIH := (meaning n).mp ih
    apply (meaning ns).mpr
    intro a b left right f g x y ha hb leftPair rightPair leftMap rightMap transposed foldL foldR
    rcases (succN a).mp ha with aOld | aLast <;> rcases (succN b).mp hb with bOld | bLast
    · exact wordFold_transposition_of_prefix E model omegaSpec group hn succN aOld bOld leftPair rightPair
        leftMap rightMap transposed (fun l r fl gr u v => prefixIH a b l r fl gr u v aOld bOld) foldL foldR
    · subst b
      exact wordFold_lastSwap_of_prefix E model omegaSpec group comm hn hns succN ha leftPair rightPair
        leftMap rightMap transposed prefixIH foldL foldR
    · subst a
      have reverseSwap (i value : M) : EdgeSpec E g i value ↔ E i ns ∧
          ∃ z, SwapValue b n i z ∧ EdgeSpec E f z value := by
        rw [transposed i value]
        exact and_congr_right fun _ => exists_congr fun z => and_congr swapValue_comm Iff.rfl
      exact wordFold_lastSwap_of_prefix E model omegaSpec group comm hn hns succN hb leftPair rightPair
        leftMap rightMap reverseSwap prefixIH foldL foldR
    · subst a; subst b
      exact wordFold_lastSwap_of_prefix E model omegaSpec group comm hn hns succN ha leftPair rightPair
        leftMap rightMap transposed prefixIH foldL foldR)
  intro n hn
  exact (meaning n).mp (claim n hn)

/-- Arbitrary internal finite word reorderings preserve commutative group folds. -/
theorem wordFold_reordering_invariant (model : Models E ZF)
    {w carrier square op zero : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba) :
    ∀ left right x y, WordReordering E w carrier left right →
      WordFold E w carrier op carrier zero left x → WordFold E w carrier op carrier zero right y → x = y := by
  apply InternalReorderingInduction.wordFold_reordering_of_lastSwap E model omegaSpec group
  intro n ns left right f g j x y hns succN hj pairL pairR mapL mapR transposed foldL foldR
  have nIn : E n ns := (succN n).mpr (.inr rfl)
  exact wordFold_transposition_invariant E model omegaSpec group comm ns hns j n left right f g x y hj nIn
    pairL pairR mapL mapR transposed foldL foldR

#print axioms wordFold_reordering_invariant
#print axioms wordFold_transposition_invariant

#print axioms wordFold_lastSwap_of_prefix

end OAI.PartitionConsistency.InternalTranspositionInduction
