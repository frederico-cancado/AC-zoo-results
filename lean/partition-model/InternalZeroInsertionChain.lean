import InternalZeroInsertion
import InternalCombinationReordering
import InternalFiniteChainInvariant

/-! Internal finite chains of zero-term insertions preserve combination folds. -/

namespace OAI.PartitionConsistency.InternalZeroInsertionChain

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalLinearBasis InternalEnumerationReordering
open InternalZeroInsertion InternalCombinationReordering InternalFiniteChainInvariant

variable {M : Type*} (E : M → M → Prop)

/-- Append a zero-coefficient term and then reorder: the combination fold
has the original value. -/
theorem combinationFold_reordered_append_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval before letter appended after vector x y z : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (letterPair : OrderedPairSpec E letter scalarZero vector) (vectorIn : E vector vectors)
    (append : Realize E ![before, letter, appended] (wordAppend 0 1 2))
    (reorder : WordReordering E w alphabet appended after)
    (beforeFold : WordFold E w alphabet eval vectors zero before x)
    (appendedFold : WordFold E w alphabet eval vectors zero appended y)
    (afterFold : WordFold E w alphabet eval vectors zero after z) : x = z := by
  exact (combinationFold_append_zero E model omegaSpec field space setup letterPair vectorIn append beforeFold appendedFold).trans
    (combinationFold_reordering_invariant E model omegaSpec space.additiveGroup space.addComm
      space.productCart space.actionMap setup reorder appendedFold afterFold)

/-- Any internally finite trace of zero-term insertions followed by
reorderings preserves the initial combination-fold value. -/
theorem combinationFold_zeroInsertionChain (model : Models E ZF)
    {w empty scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval domain trace before final index value : M}
    (omegaSpec : Realize E ![w] (omega 0)) (emptySpec : EmptySpec E empty) (domainIn : E domain w)
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (traceGraph : Realize E ![trace, domain] (functionOn 0 1))
    (startEdge : E empty domain → EdgeSpec E trace empty before)
    (transitions : ∀ i j old new, E i domain → E j domain → SuccessorSpec E j i →
      EdgeSpec E trace i old → EdgeSpec E trace j new →
      ∃ letter intermediate vector, E vector vectors ∧ OrderedPairSpec E letter scalarZero vector ∧
        Realize E ![old, letter, intermediate] (wordAppend 0 1 2) ∧
        WordReordering E w alphabet intermediate new)
    (beforeFold : WordFold E w alphabet eval vectors zero before value)
    (indexIn : E index domain) (endEdge : EdgeSpec E trace index final) :
    WordFold E w alphabet eval vectors zero final value := by
  let p : Formula 7 := wordFold 0 1 2 3 4 6 5
  let params : Fin 6 → M := ![w, alphabet, eval, vectors, zero, value]
  have meaning (code : M) : Realize E (Fin.snoc params code) p ↔
      WordFold E w alphabet eval vectors zero code value := by
    rw [show p = wordFold 0 1 2 3 4 6 5 from rfl, realize_wordFold]
    rfl
  have preserved := finiteChain_invariant E model omegaSpec emptySpec domainIn traceGraph startEdge p params
    ((meaning before).mpr beforeFold) (by
      intro i j old new hi hj succ oldEdge newEdge oldProp
      obtain ⟨letter, intermediate, vector, vectorIn, pair, append, reorder⟩ :=
        transitions i j old new hi hj succ oldEdge newEdge
      have oldFold := (meaning old).mp oldProp
      obtain ⟨n, m, f, g, reindex, hn, hm, pairA, pairB, mapA, mapB, ri, rs, matching⟩ := reorder
      have reorder' : WordReordering E w alphabet intermediate new :=
        ⟨n, m, f, g, reindex, hn, hm, pairA, pairB, mapA, mapB, ri, rs, matching⟩
      have intCode : Realize E ![w, alphabet, intermediate] (wordCode 0 1 2) :=
        (realize_wordCode E ![w, alphabet, intermediate] 0 1 2).mpr ⟨n, hn, f, mapA, pairA⟩
      have newCode : Realize E ![w, alphabet, new] (wordCode 0 1 2) :=
        (realize_wordCode E ![w, alphabet, new] 0 1 2).mpr ⟨m, hm, g, mapB, pairB⟩
      obtain ⟨u, ⟨_, intFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 intCode
      obtain ⟨v, ⟨_, newFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 newCode
      have intFold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, intermediate, u] 0 1 2 3 4 5 6).mp intFold
      have newFold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, new, v] 0 1 2 3 4 5 6).mp newFold
      have eq := combinationFold_reordered_append_zero E model omegaSpec field space setup pair vectorIn append reorder'
        oldFold intFold' newFold'
      exact (meaning new).mpr (eq.symm ▸ newFold'))
  exact (meaning final).mp (preserved index indexIn final endEdge)

#print axioms combinationFold_zeroInsertionChain

end OAI.PartitionConsistency.InternalZeroInsertionChain
