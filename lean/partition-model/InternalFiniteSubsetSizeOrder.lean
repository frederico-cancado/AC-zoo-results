import InternalFiniteWordsWellorderable
import InternalSortedFiniteSubsets
import InternalOwnerHartogs
import InternalWellOrderedStageFibers

/-! A size-first well-order of finite subsets of a well-ordered set. -/

namespace OAI.PartitionConsistency.InternalFiniteSubsetSizeOrder

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalWordCodes InternalWellOrderCodes InternalSortedFiniteSubsets
open InternalFiniteWordsWellorderable InternalWellOrderFromEmbedding InternalWellOrderedStageFibers
open InternalEmbeddingOrdinals InternalOmegaBounds InternalOwnerHartogs

variable {M : Type*} (E : M → M → Prop)

private def stageMember : Formula 3 := edge 0 2 1

/-- Finite subsets of a well-ordered carrier admit a well-order that compares
the lengths of their canonical increasing enumerations first. -/
theorem exists_sizeFirstFiniteSubsetOrder (model : Models E ZF)
    {w carrier carrierOrder : M}
    (omegaSpec : Realize E ![w] (omega 0)) (order : WellOrderCode E carrier carrierOrder) :
    ∃ finiteSets words sorted lengths sizes priority,
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x carrier) ∧ Realize E ![s] finiteFormula) ∧
      Realize E ![words, w, carrier] (wordCodesSet 0 1 2) ∧
      Realize E ![sorted, finiteSets, words] (injection 0 1 2) ∧
      (∀ s code, EdgeSpec E sorted s code ↔ E s finiteSets ∧ SortedCode E w carrierOrder s code) ∧
      Realize E ![lengths, words, w] (mapsTo 0 1 2) ∧
      (∀ code len, EdgeSpec E lengths code len ↔ E code words ∧ ∃ graph, OrderedPairSpec E code len graph) ∧
      Realize E ![sizes, finiteSets, w] (mapsTo 0 1 2) ∧
      (∀ s len, EdgeSpec E sizes s len ↔ E s finiteSets ∧ ∃ code,
        EdgeSpec E sorted s code ∧ EdgeSpec E lengths code len) ∧
      WellOrderCode E finiteSets priority ∧
      ∀ s t m n, E s finiteSets → E t finiteSets → EdgeSpec E sizes s m → EdgeSpec E sizes t n →
        E m n → EdgeSpec E priority s t := by
  obtain ⟨finiteSets, finiteSpec⟩ := exists_finiteSubsetSet E model carrier
  obtain ⟨words, wordMeaning⟩ := exists_wordCodes E model w carrier
  have wordsSpec : Realize E ![words, w, carrier] (wordCodesSet 0 1 2) :=
    (realize_wordCodesSet E ![words, w, carrier] 0 1 2).mpr wordMeaning
  obtain ⟨sorted, sortedInj, sortedSpec⟩ := exists_sortedCodeInjection E model omegaSpec order finiteSpec wordsSpec
  obtain ⟨lengths, lengthsMap, lengthSpec⟩ := exists_wordLengthGraph E model wordsSpec
  have sortedMap := ((realize_injection E ![sorted, finiteSets, words] 0 1 2).mp sortedInj).1
  obtain ⟨sizes, sizesMap, sizesSpec⟩ := exists_composition E model sortedMap lengthsMap
  obtain ⟨carrierOrdinal, carrierEmbedding, presentation⟩ := exists_ordinalPresentation E model order
  have carrierWO : Realize E ![carrier] (wellorderable 0) :=
    (realize_wellorderable E ![carrier] 0).mpr ⟨carrierOrdinal, presentation.ordinal, carrierEmbedding, presentation.injection⟩
  have wordsWO := finiteWords_wellorderable E model omegaSpec carrierWO wordsSpec
  have finiteWO := finiteSubsets_wellorderable_of_words E model omegaSpec order finiteSpec wordsSpec wordsWO
  obtain ⟨tie, tieOrder⟩ := exists_wellOrder_of_wellorderable E model finiteWO
  have fiberOrders (n : M) (_ : E n w) : ∃ fiber,
      (∀ s, E s fiber ↔ E s finiteSets ∧ EdgeSpec E sizes s n) ∧ WellOrderCode E fiber tie := by
    obtain ⟨fiber, raw⟩ := (realize_separation E stageMember).mp
      (model _ (IsZFAxiom.separation stageMember)) ![sizes, n] finiteSets
    have fiberSpec (s : M) : E s fiber ↔ E s finiteSets ∧ EdgeSpec E sizes s n := by
      simpa [stageMember, realize_edge] using raw s
    have sub (s : M) (hs : E s fiber) : E s finiteSets := ((fiberSpec s).mp hs).1
    have fiberOrder : WellOrderCode E fiber tie := ⟨
      fun x hx => tieOrder.irrefl x (sub x hx),
      fun x y z hx hy hz => tieOrder.trans x y z (sub x hx) (sub y hy) (sub z hz),
      fun x y hx hy => tieOrder.total x y (sub x hx) (sub y hy),
      fun a ha inhabited => tieOrder.minimum a (fun x hx => sub x (ha x hx)) inhabited⟩
    exact ⟨fiber, fiberSpec, fiberOrder⟩
  obtain ⟨priority, priorityOrder, prioritySpec⟩ :=
    exists_wellOrder_of_wellOrderedStageFibers E model (omega_is_ordinal E model omegaSpec) sizesMap fiberOrders
  refine ⟨finiteSets, words, sorted, lengths, sizes, priority, finiteSpec, wordsSpec, sortedInj, sortedSpec,
    lengthsMap, lengthSpec, sizesMap, sizesSpec, priorityOrder, ?_⟩
  intro s t m n hs ht sm tn before
  exact (prioritySpec s t hs ht).mpr ⟨m, n, sm, tn, .inl before⟩

/-- A definable nonempty collection of finite subsets has a unique first
member in a supplied well-order. Its size is no larger than the size of any
other candidate whenever the order is size-first. -/
theorem exists_unique_firstCandidate {k : ℕ} (model : Models E ZF)
    (candidate : Formula (k + 1)) (params : Fin k → M)
    {finiteSets priority : M}
    (priorityOrder : WellOrderCode E finiteSets priority)
    (inhabited : ∃ s, E s finiteSets ∧ Realize E (Fin.snoc params s) candidate) :
    ∃! selected, E selected finiteSets ∧ Realize E (Fin.snoc params selected) candidate ∧
      ∀ other, E other finiteSets → Realize E (Fin.snoc params other) candidate →
        ¬ EdgeSpec E priority other selected := by
  obtain ⟨candidateSet, candidateSpec⟩ := (realize_separation E candidate).mp
    (model _ (IsZFAxiom.separation candidate)) params finiteSets
  have candidatesSub (x : M) (hx : E x candidateSet) : E x finiteSets := ((candidateSpec x).mp hx).1
  have candidatesInhabited : ∃ x, E x candidateSet := by
    obtain ⟨x, hx, property⟩ := inhabited
    exact ⟨x, (candidateSpec x).mpr ⟨hx, property⟩⟩
  obtain ⟨selected, selectedIn, minimal⟩ := priorityOrder.minimum candidateSet candidatesSub candidatesInhabited
  obtain ⟨selectedFinite, selectedProperty⟩ := (candidateSpec selected).mp selectedIn
  refine ⟨selected, ⟨selectedFinite, selectedProperty, ?_⟩, ?_⟩
  · intro other otherFinite otherProperty
    exact minimal other ((candidateSpec other).mpr ⟨otherFinite, otherProperty⟩)
  · intro other h
    obtain ⟨otherFinite, otherProperty, otherMinimal⟩ := h
    rcases priorityOrder.total other selected otherFinite selectedFinite with same | before | after
    · exact same
    · exact (minimal other ((candidateSpec other).mpr ⟨otherFinite, otherProperty⟩) before).elim
    · exact (otherMinimal selected selectedFinite selectedProperty after).elim

/-- The first candidate in a size-first order has no candidate of strictly
smaller internal finite size. -/
theorem first_sizeCandidate_no_smaller {k : ℕ} (candidate : Formula (k + 1)) (params : Fin k → M)
    {finiteSets sizes priority selected size : M}
    (sizeFirst : ∀ s t m n, E s finiteSets → E t finiteSets → EdgeSpec E sizes s m →
      EdgeSpec E sizes t n → E m n → EdgeSpec E priority s t)
    (selectedFinite : E selected finiteSets) (selectedSize : EdgeSpec E sizes selected size)
    (minimal : ∀ other, E other finiteSets → Realize E (Fin.snoc params other) candidate →
      ¬ EdgeSpec E priority other selected) :
    ∀ other smaller, E other finiteSets → Realize E (Fin.snoc params other) candidate →
      EdgeSpec E sizes other smaller → ¬ E smaller size := by
  intro other smaller otherFinite otherProperty otherSize before
  exact minimal other otherFinite otherProperty (sizeFirst other selected smaller size otherFinite selectedFinite otherSize selectedSize before)

#print axioms exists_unique_firstCandidate
#print axioms first_sizeCandidate_no_smaller

#print axioms exists_sizeFirstFiniteSubsetOrder

end OAI.PartitionConsistency.InternalFiniteSubsetSizeOrder
