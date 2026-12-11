import InternalAdjacentSwap
import InternalFiniteChainInvariant

/-! Internal finite chains of adjacent swaps preserve commutative folds. -/

namespace OAI.PartitionConsistency.InternalSwapChain

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalWordInduction InternalGroupTable
open InternalAdjacentSwap InternalFiniteChainInvariant

variable {M : Type*} (E : M → M → Prop)

def SwapChain (w alphabet words zero domain trace initial : M) : Prop :=
  Realize E ![trace, domain, words] (mapsTo 0 1 2) ∧
  (E zero domain → EdgeSpec E trace zero initial) ∧
  ∀ i j x y, E i domain → E j domain → SuccessorSpec E j i →
    EdgeSpec E trace i x → EdgeSpec E trace j y → AdjacentSwap E w alphabet words x y

def swapChain {n : ℕ} (w alphabet words zero domain trace initial : Fin n) : Formula n :=
  let step : Formula 11 := (mem 7 4).imp ((mem 8 4).imp ((successor 8 7).imp
    ((edge 5 7 9).imp ((edge 5 8 10).imp (adjacentSwap 0 1 2 9 10)))))
  rename ![w, alphabet, words, zero, domain, trace, initial]
    ((mapsTo 5 4 2).conj (((mem 3 4).imp (edge 5 3 6)).conj
      (.all (.all (.all (.all step))))))

theorem realize_swapChain {n : ℕ} (v : Fin n → M) (w alphabet words zero domain trace initial : Fin n) :
    Realize E v (swapChain w alphabet words zero domain trace initial) ↔
      SwapChain E (v w) (v alphabet) (v words) (v zero) (v domain) (v trace) (v initial) := by
  simp [swapChain, SwapChain, Realize, realize_mapsTo, realize_edge, realize_successor,
    realize_adjacentSwap, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

theorem wordFold_swapChain (model : Models E ZF)
    {w carrier words square op zero indexZero domain trace initial endIndex final out out' : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, carrier] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (zeroSpec : EmptySpec E indexZero) (domainIn : E domain w)
    (chain : SwapChain E w carrier words indexZero domain trace initial)
    (endIn : E endIndex domain) (endEdge : EdgeSpec E trace endIndex final)
    (initialFold : WordFold E w carrier op carrier zero initial out)
    (finalFold : WordFold E w carrier op carrier zero final out') : out = out' := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have graph := (realize_mapsTo E ![trace, domain, words] 0 1 2).mp chain.1
  let p : Formula 6 := wordFold 0 1 2 1 3 5 4
  let params := ![w, carrier, op, zero, out]
  have meaning (x : M) : Realize E (Fin.snoc params x) p ↔ WordFold E w carrier op carrier zero x out := by
    exact realize_wordFold E (Fin.snoc params x) 0 1 2 1 3 5 4
  have invariant := finiteChain_invariant E model omegaSpec zeroSpec domainIn graph.1 chain.2.1 p params
    ((meaning initial).mpr initialFold) (by
      intro i j x y hi hj next ex ey px
      have yIn := graph.2 j y hj ey
      obtain ⟨v, ⟨_, fold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1
        (((realize_wordCodesSet E ![words, w, carrier] 0 1 2).mp wordsSpec y).mp yIn)
      have yFold : WordFold E w carrier op carrier zero y v :=
        (realize_wordFold E ![w, carrier, op, carrier, zero, y, v] 0 1 2 3 4 5 6).mp fold
      have same := wordFold_adjacentSwap E model omegaSpec wordsSpec group comm
        (chain.2.2 i j x y hi hj next ex ey) ((meaning x).mp px) yFold
      exact (meaning y).mpr (same ▸ yFold)) endIndex endIn final endEdge
  have sameFinal : WordFold E w carrier op carrier zero final out := (meaning final).mp invariant
  have finalIn := graph.2 endIndex final endIn endEdge
  obtain ⟨v, _, unique⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1
    (((realize_wordCodesSet E ![words, w, carrier] 0 1 2).mp wordsSpec final).mp finalIn)
  have result (t : M) (fold : WordFold E w carrier op carrier zero final t) : t = v :=
    unique t ⟨InternalZeroWordFold.wordFold_result_mem E fold,
      (realize_wordFold E ![w, carrier, op, carrier, zero, final, t] 0 1 2 3 4 5 6).mpr fold⟩
  exact (result out sameFinal).trans (result out' finalFold).symm

#print axioms wordFold_swapChain

end OAI.PartitionConsistency.InternalSwapChain
