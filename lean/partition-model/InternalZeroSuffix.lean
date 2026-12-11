import InternalZeroInsertionChain
import InternalWordConcatenation

/-! A suffix consisting of zero-coefficient terms does not change a fold. -/

namespace OAI.PartitionConsistency.InternalZeroSuffix

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalLinearBasis InternalEnumerationReordering
open InternalZeroInsertionChain InternalWordConcatenation InternalOrdinalBounds InternalOrdinalOrder InternalOmegaBounds

variable {M : Type*} (E : M → M → Prop)

/-- Concatenating an internally finite word of zero-coefficient terms does
not change the value of an encoded linear combination. -/
theorem combinationFold_zeroSuffix (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval words before suffix after n suffixWord x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (suffixPair : OrderedPairSpec E suffix n suffixWord)
    (zeroTerms : ∀ i letter, EdgeSpec E suffixWord i letter →
      ∃ vector, E vector vectors ∧ OrderedPairSpec E letter scalarZero vector)
    (concat : WordConcatenation E w alphabet words before suffix after)
    (beforeFold : WordFold E w alphabet eval vectors zero before x)
    (afterFold : WordFold E w alphabet eval vectors zero after y) : x = y := by
  obtain ⟨appendProduct, appendOp, appendSpec, concatFold⟩ := concat
  obtain ⟨len, word, trace, run, pair, finalEdge⟩ := concatFold
  obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair suffixPair
  subst len
  subst word
  obtain ⟨len, word, domain, hn, pair', wordMap, runOn⟩ := run
  obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair' suffixPair
  subst len
  subst word
  obtain ⟨domain', domainIn, successor⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
  have eqDomain := successor_unique E model runOn.1 successor
  subst domain'
  obtain ⟨empty, _, emptySpec⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.1
  have traceInfo := (realize_mapsTo E ![trace, domain, words] 0 1 2).mp runOn.2.1
  have wordInfo := (realize_mapsTo E ![suffixWord, n, alphabet] 0 1 2).mp wordMap
  have ordN := InternalOrdinalBounds.ordinal_of_mem E model (InternalOmegaBounds.omega_is_ordinal E model omegaSpec) hn
  have transitions (i j old new : M) (hi : E i domain) (hj : E j domain) (succ : SuccessorSpec E j i)
      (oldEdge : EdgeSpec E trace i old) (newEdge : EdgeSpec E trace j new) :
      ∃ letter intermediate vector, E vector vectors ∧ OrderedPairSpec E letter scalarZero vector ∧
        Realize E ![old, letter, intermediate] (wordAppend 0 1 2) ∧
        WordReordering E w alphabet intermediate new := by
    have iInJ : E i j := (succ i).mpr (.inr rfl)
    have iInN : E i n := by
      rcases (runOn.1 j).mp hj with jIn | eq
      · exact InternalOrdinalOrder.ordinal_transitive E ordN jIn iInJ
      · exact eq ▸ iInJ
    obtain ⟨letter, letterEdge, _⟩ := ((realize_functionOn E ![suffixWord, n] 0 1).mp wordInfo.1).2 i iInN
    obtain ⟨vector, vectorIn, letterPair⟩ := zeroTerms i letter letterEdge
    have step := runOn.2.2.2 i j old letter new iInN succ oldEdge letterEdge newEdge
    obtain ⟨p, pair, edge⟩ := step
    obtain ⟨_, code, l, pair', append⟩ := (appendSpec.2.2 p new).mp edge
    obtain ⟨eqOld, eqLetter⟩ := orderedPair_injective E pair' pair
    subst code
    subst l
    have newIn := traceInfo.2 j new hj newEdge
    have newCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec new).mp newIn
    exact ⟨letter, new, vector, vectorIn, letterPair, append, wordReordering_refl E model newCode⟩
  have nInDomain := (runOn.1 n).mpr (.inr rfl)
  have sameFold := combinationFold_zeroInsertionChain E model omegaSpec emptySpec domainIn field space setup
    traceInfo.1 (fun _ => runOn.2.2.1 empty emptySpec) transitions beforeFold nInDomain finalEdge
  have uniqueFold := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1
    (((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec after).mp
      (traceInfo.2 n after nInDomain finalEdge))
  obtain ⟨_, _, unique⟩ := uniqueFold
  exact (unique x ⟨wordFold_result_mem E sameFold, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr sameFold⟩).trans
    (unique y ⟨wordFold_result_mem E afterFold, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr afterFold⟩).symm

/-- A zero-only suffix may be reordered arbitrarily after concatenation
without changing the combination fold. -/
theorem combinationFold_reordered_zeroSuffix (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval words before suffix intermediate after n suffixWord x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (suffixPair : OrderedPairSpec E suffix n suffixWord)
    (zeroTerms : ∀ i letter, EdgeSpec E suffixWord i letter →
      ∃ vector, E vector vectors ∧ OrderedPairSpec E letter scalarZero vector)
    (concat : WordConcatenation E w alphabet words before suffix intermediate)
    (reorder : WordReordering E w alphabet intermediate after)
    (beforeFold : WordFold E w alphabet eval vectors zero before x)
    (afterFold : WordFold E w alphabet eval vectors zero after y) : x = y := by
  have reorderCopy := reorder
  obtain ⟨len, _, word, _, _, hn, _, pair, _, map, _, _, _, _⟩ := reorder
  have code : Realize E ![w, alphabet, intermediate] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, intermediate] 0 1 2).mpr ⟨len, hn, word, map, pair⟩
  obtain ⟨z, ⟨_, fold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 code
  have middleFold := (realize_wordFold E ![w, alphabet, eval, vectors, zero, intermediate, z] 0 1 2 3 4 5 6).mp fold
  exact (combinationFold_zeroSuffix E model omegaSpec field space setup wordsSpec suffixPair zeroTerms concat beforeFold middleFold).trans
    (InternalCombinationReordering.combinationFold_reordering_invariant E model omegaSpec space.additiveGroup space.addComm
      space.productCart space.actionMap setup reorderCopy middleFold afterFold)

#print axioms combinationFold_reordered_zeroSuffix

#print axioms combinationFold_zeroSuffix

end OAI.PartitionConsistency.InternalZeroSuffix
