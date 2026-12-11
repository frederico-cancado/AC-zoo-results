import InternalCommutativeFold
import InternalRewriteCongruence

/-! A first-order relation for swapping adjacent letters, with a common prefix
and suffix, and its preservation of commutative group evaluation. -/

namespace OAI.PartitionConsistency.InternalAdjacentSwap

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordFold InternalWordFoldLaws
open InternalGroupTable InternalWordConcatenation InternalCommutativeFold InternalWordInduction InternalRewriteCongruence

variable {M : Type*} (E : M → M → Prop)

def AdjacentSwap (w alphabet words left right : M) : Prop :=
  ∃ pre a b pa pb pab pba suffix,
    E pre words ∧ E suffix words ∧ E a alphabet ∧ E b alphabet ∧
    Realize E ![pre, a, pa] (wordAppend 0 1 2) ∧
    Realize E ![pre, b, pb] (wordAppend 0 1 2) ∧
    Realize E ![pa, b, pab] (wordAppend 0 1 2) ∧
    Realize E ![pb, a, pba] (wordAppend 0 1 2) ∧
    WordConcatenation E w alphabet words pab suffix left ∧
    WordConcatenation E w alphabet words pba suffix right

def adjacentSwap {n : ℕ} (w alphabet words left right : Fin n) : Formula n :=
  let body : Formula 13 :=
    (mem 5 2).conj ((mem 12 2).conj ((mem 6 1).conj ((mem 7 1).conj
      ((wordAppend 5 6 8).conj ((wordAppend 5 7 9).conj
      ((wordAppend 8 7 10).conj ((wordAppend 9 6 11).conj
      ((wordConcatenation 0 1 2 10 12 3).conj
       (wordConcatenation 0 1 2 11 12 4)))))))))
  rename ![w, alphabet, words, left, right]
    (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex body))))))))

theorem realize_adjacentSwap {n : ℕ} (v : Fin n → M) (w alphabet words left right : Fin n) :
    Realize E v (adjacentSwap w alphabet words left right) ↔
      AdjacentSwap E (v w) (v alphabet) (v words) (v left) (v right) := by
  simp [adjacentSwap, AdjacentSwap, Realize, realize_wordAppend, realize_wordConcatenation,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

theorem wordFold_adjacentSwap (model : Models E ZF)
    {w carrier words square op zero left right out out' : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, carrier] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (swap : AdjacentSwap E w carrier words left right)
    (leftFold : WordFold E w carrier op carrier zero left out)
    (rightFold : WordFold E w carrier op carrier zero right out') : out = out' := by
  obtain ⟨pre, a, b, pa, pb, pab, pba, suffix, preIn, suffixIn, ha, hb,
    appA, appB, appAB, appBA, concatAB, concatBA⟩ := swap
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have fold (z : M) (hz : E z words) : ∃ t, WordFold E w carrier op carrier zero z t := by
    obtain ⟨t, ⟨_, ht⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1
      (((realize_wordCodesSet E ![words, w, carrier] 0 1 2).mp wordsSpec z).mp hz)
    exact ⟨t, (realize_wordFold E ![w, carrier, op, carrier, zero, z, t] 0 1 2 3 4 5 6).mp ht⟩
  have paIn := wordAppend_mem E model omegaSpec wordsSpec preIn ha appA
  have pbIn := wordAppend_mem E model omegaSpec wordsSpec preIn hb appB
  have pabIn := wordAppend_mem E model omegaSpec wordsSpec paIn hb appAB
  have pbaIn := wordAppend_mem E model omegaSpec wordsSpec pbIn ha appBA
  obtain ⟨start, foldPre⟩ := fold pre preIn
  obtain ⟨va, foldA⟩ := fold pa paIn
  obtain ⟨vb, foldB⟩ := fold pb pbIn
  obtain ⟨vab, foldAB⟩ := fold pab pabIn
  obtain ⟨vba, foldBA⟩ := fold pba pbaIn
  obtain ⟨vs, foldSuffix⟩ := fold suffix suffixIn
  exact wordFold_swap_with_suffix E model omegaSpec wordsSpec group comm ha hb appA appB appAB appBA
    foldPre foldA foldB foldAB foldBA pabIn pbaIn suffixIn concatAB concatBA foldSuffix leftFold rightFold

end OAI.PartitionConsistency.InternalAdjacentSwap
