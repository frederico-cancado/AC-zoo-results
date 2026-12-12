import InternalSortedFiniteSubsets
import InternalWellOrderFromEmbedding
import InternalPointReachabilitySystem

/-! Reduce the finite-word-family order to finite-word well-orderability. -/

namespace OAI.PartitionConsistency.InternalFiniteWordFamilyOrder

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalWordCodes InternalWellOrderCodes InternalSortedFiniteSubsets
open InternalWellOrderFromEmbedding InternalEmbeddingOrdinals InternalPointReachabilitySystem

variable {M : Type*} (E : M → M → Prop)

/-- The finite-word well-orderability principle, restricted to this internal
omega, supplies a well-order of the finite word families in a reachability system. -/
theorem exists_wordFamilyOrder_of_finiteWords (model : Models E ZF)
    {w labels points transitions : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (labelsWO : Realize E ![labels] (wellorderable 0))
    (finiteWordsWO : ∀ alphabet words, Realize E ![alphabet] (wellorderable 0) →
      Realize E ![words, w, alphabet] (wordCodesSet 0 1 2) → Realize E ![words] (wellorderable 0))
    (system : PointReachabilitySystem E w labels points transitions) :
    ∃ order, WellOrderCode E system.wordFamilies order := by
  have wordWO := finiteWordsWO labels system.words labelsWO system.wordsSpec
  obtain ⟨wordOrder, wordOrderSpec⟩ := exists_wellOrder_of_wellorderable E model wordWO
  obtain ⟨wordWords, wordWordsMeaning⟩ := exists_wordCodes E model w system.words
  have wordWordsSpec : Realize E ![wordWords, w, system.words] (wordCodesSet 0 1 2) :=
    (realize_wordCodesSet E ![wordWords, w, system.words] 0 1 2).mpr wordWordsMeaning
  have wordWordsWO := finiteWordsWO system.words wordWords wordWO wordWordsSpec
  have familyWO := finiteSubsets_wellorderable_of_words E model omegaSpec wordOrderSpec system.wordFamilySpec
    wordWordsSpec wordWordsWO
  exact exists_wellOrder_of_wellorderable E model familyWO

#print axioms exists_wordFamilyOrder_of_finiteWords

end OAI.PartitionConsistency.InternalFiniteWordFamilyOrder
