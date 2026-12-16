module

public import ACZoo.Part01
public import ACZoo.Part02
public import ACZoo.Part03
public import ACZoo.Part06
public import ACZoo.Part07
public import ACZoo.Part08
public import ACZoo.Part09
public import ACZoo.Part10
public import ACZoo.Part11
public import ACZoo.Part13
public import ACZoo.Part14
public import ACZoo.Part15
public import ACZoo.Part16
public import ACZoo.Part17

@[expose] public section

/- InternalFiniteSubsetSizeOrder · Frederico Cançado, CC BY 4.0. -/
section

/-! A size-first well-order of finite subsets of a well-ordered set. -/

namespace OAI.PartitionConsistency.InternalFiniteSubsetSizeOrder

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalWordCodes InternalWellOrderCodes InternalSortedFiniteSubsets
open InternalFiniteWordsWellorderable InternalWellOrderFromEmbedding InternalWellOrderedStageFibers
open InternalEmbeddingOrdinals InternalOmegaBounds InternalOwnerHartogs

variable {M : Type*} (E : M → M → Prop)

def stageMember : Formula 3 := edge 0 2 1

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






end OAI.PartitionConsistency.InternalFiniteSubsetSizeOrder

end

/- InternalLeastDependentSubset · Frederico Cançado, CC BY 4.0. -/
section

/-! First-order dependence and canonical least finite index sets. -/

namespace OAI.PartitionConsistency.InternalLeastDependentSubset

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalLinearBasis InternalIndependentSubsets InternalIndependentFormula
open InternalFiniteSubsetSizeOrder InternalOrdinalRecursion InternalPowerSets InternalWellOrderCodes
open InternalSortedFiniteSubsets InternalFiniteSets InternalSetOperations InternalCoordinateTags InternalFiniteRanges
open InternalOrdinalBounds InternalOrdinalOrder InternalFiberOrdinalRanks InternalPastBlockProjections
open InternalFunctionVectorSpace InternalProjectionLinearity InternalFunctionSpaces InternalBasisCoordinates

variable {M : Type*} (E : M → M → Prop)

/-- Indexed independence requires both an injective restricted graph and an
independent set of values. -/
def IndexedDependent (w scalars vectors scalarZero zero alphabet eval projected subset : M) : Prop :=
  ∃ restricted image, History E projected subset restricted ∧
    (∀ v, E v image ↔ ∃ i, E i subset ∧ EdgeSpec E restricted i v) ∧
    ¬ (Realize E ![restricted, subset, vectors] (injection 0 1 2) ∧
      Independent E w scalars vectors image scalarZero zero alphabet eval)

def indexedDependent : Formula 9 :=
  .ex (.ex ((historyOf 7 8 9).conj ((subsetImage 9 8 10).conj
    ((injection 9 8 2).conj (independentFormula 0 1 2 10 3 4 5 6)).neg)))

theorem realize_indexedDependent (w scalars vectors scalarZero zero alphabet eval projected subset : M) :
    Realize E (Fin.snoc ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] subset) indexedDependent ↔
      IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected subset := by
  simp [indexedDependent, IndexedDependent, Realize, realize_historyOf, realize_subsetImage,
    realize_independentFormula, realize_injection, realize_mapsTo]

/-- Once a finite dependent index set is known to exist, a fixed well-order of
finite subsets gives a uniquely determined first dependent index set. When the
order compares sizes first, this set has no smaller dependent size. -/
theorem exists_unique_least_dependentSubset (model : Models E ZF)
    {w scalars vectors scalarZero zero alphabet eval projected finiteSets priority : M}
    (priorityOrder : WellOrderCode E finiteSets priority)
    (inhabited : ∃ s, E s finiteSets ∧ IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected s) :
    ∃! selected, E selected finiteSets ∧
      IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected selected ∧
      ∀ other, E other finiteSets → IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected other →
        ¬ EdgeSpec E priority other selected := by
  have witness : ∃ s, E s finiteSets ∧ Realize E
      (Fin.snoc ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] s) indexedDependent := by
    obtain ⟨s, hs, dependent⟩ := inhabited
    exact ⟨s, hs, (realize_indexedDependent E w scalars vectors scalarZero zero alphabet eval projected s).mpr dependent⟩
  have result := exists_unique_firstCandidate E model indexedDependent
    ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] priorityOrder witness
  simpa only [realize_indexedDependent] using result

/-- The first dependent subset in a size-first order has no strictly smaller
finite dependent subset, in the internal ordinal comparison of sizes. -/
theorem least_dependentSubset_no_smaller
    {finiteSets sizes priority selected size w scalars vectors scalarZero zero alphabet eval projected : M}
    (sizeFirst : ∀ s t m n, E s finiteSets → E t finiteSets → EdgeSpec E sizes s m →
      EdgeSpec E sizes t n → E m n → EdgeSpec E priority s t)
    (selectedFinite : E selected finiteSets) (selectedSize : EdgeSpec E sizes selected size)
    (minimal : ∀ other, E other finiteSets → IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected other →
      ¬ EdgeSpec E priority other selected) :
    ∀ other smaller, E other finiteSets → IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected other →
      EdgeSpec E sizes other smaller → ¬ E smaller size := by
  intro other smaller otherFinite otherDependent otherSize before
  exact minimal other otherFinite otherDependent (sizeFirst other selected smaller size otherFinite selectedFinite otherSize selectedSize before)

/-- A collision in an indexed map already gives a two-element finite
dependent index set, without any choice from an infinite family. -/
theorem finiteDependentSubset_of_collision (model : Models E ZF)
    {w scalars vectors scalarZero zero alphabet eval projected carrier i j value : M}
    (projectedOn : Realize E ![projected, carrier] (functionOn 0 1))
    (iIn : E i carrier) (jIn : E j carrier) (different : i ≠ j)
    (iEdge : EdgeSpec E projected i value) (jEdge : EdgeSpec E projected j value) :
    ∃ s, (∀ x, E x s → E x carrier) ∧ Realize E ![s] finiteFormula ∧
      IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected s := by
  obtain ⟨empty, emptyRealize⟩ := model emptySet IsZFAxiom.emptySet
  have emptySpec := (realize_empty E ![empty] 0).mp emptyRealize
  obtain ⟨singleton, singletonSpec⟩ := unorderedPair_exists E model i i
  have singletonAdd (x : M) : E x singleton ↔ E x empty ∨ x = i := by
    rw [singletonSpec x]
    exact ⟨fun h => h.elim (fun e => .inr e) (fun e => .inr e), fun h => h.elim (fun he => (emptySpec x he).elim) (fun e => .inl e)⟩
  have singletonFinite := adjoin_is_finite E model (empty_is_finite E model emptySpec) (emptySpec i) singletonAdd
  have jOutside : ¬ E j singleton := by
    intro h
    rcases (singletonSpec j).mp h with eq | eq <;> exact different eq.symm
  obtain ⟨s, sSpec⟩ := unorderedPair_exists E model i j
  have sAdd (x : M) : E x s ↔ E x singleton ∨ x = j := by
    rw [sSpec x, singletonSpec x]
    tauto
  have finite := adjoin_is_finite E model singletonFinite jOutside sAdd
  have sub (x : M) (hx : E x s) : E x carrier := by
    rcases (sSpec x).mp hx with rfl | rfl
    · exact iIn
    · exact jIn
  obtain ⟨restricted, restrictedHistory, _⟩ := exists_history E model projectedOn sub
  obtain ⟨image, imageSpec⟩ := exists_image E model restrictedHistory.1 (fun _ h => h)
  have iS : E i s := (sSpec i).mpr (.inl rfl)
  have jS : E j s := (sSpec j).mpr (.inr rfl)
  have iRestricted := (restrictedHistory.2 i value).mpr ⟨iS, iEdge⟩
  have jRestricted := (restrictedHistory.2 j value).mpr ⟨jS, jEdge⟩
  refine ⟨s, sub, finite, restricted, image, restrictedHistory, imageSpec, ?_⟩
  rintro ⟨inj, _⟩
  exact different ((realize_injection E ![restricted, s, vectors] 0 1 2).mp inj |>.2 i j value iS jS iRestricted jRestricted)

/-- A noninjective indexed map has a finite dependent restriction. -/
theorem finiteDependentSubset_of_not_injective (model : Models E ZF)
    {w scalars vectors scalarZero zero alphabet eval projected carrier : M}
    (projectedMap : Realize E ![projected, carrier, vectors] (mapsTo 0 1 2))
    (notInj : ¬ Realize E ![projected, carrier, vectors] (injection 0 1 2)) :
    ∃ s, (∀ x, E x s → E x carrier) ∧ Realize E ![s] finiteFormula ∧
      IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected s := by
  classical
  have collision : ∃ i j value, E i carrier ∧ E j carrier ∧ i ≠ j ∧
      EdgeSpec E projected i value ∧ EdgeSpec E projected j value := by
    by_contra absent
    apply notInj
    refine (realize_injection E ![projected, carrier, vectors] 0 1 2).mpr ⟨projectedMap, ?_⟩
    intro i j value hi hj ei ej
    by_contra different
    exact absent ⟨i, j, value, hi, hj, different, ei, ej⟩
  obtain ⟨i, j, value, hi, hj, different, ei, ej⟩ := collision
  exact finiteDependentSubset_of_collision E model
    ((realize_mapsTo E ![projected, carrier, vectors] 0 1 2).mp projectedMap).1 hi hj different ei ej





/-- If an injectively indexed image is dependent, the finite combination
witness yields a finite dependent set of indices. -/
theorem finiteDependentSubset_of_dependent_image (model : Models E ZF)
    {w scalars vectors scalarZero zero alphabet eval projected carrier family : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (projectedInj : Realize E ![projected, carrier, vectors] (injection 0 1 2))
    (familySpec : ∀ v, E v family ↔ ∃ i, E i carrier ∧ EdgeSpec E projected i v)
    (notIndependent : ¬ Independent E w scalars vectors family scalarZero zero alphabet eval) :
    ∃ s, (∀ x, E x s → E x carrier) ∧ Realize E ![s] finiteFormula ∧
      IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected s := by
  classical
  have projectedInfo := (realize_injection E ![projected, carrier, vectors] 0 1 2).mp projectedInj
  have projectedMap := (realize_mapsTo E ![projected, carrier, vectors] 0 1 2).mp projectedInfo.1
  have familySub (v : M) (hv : E v family) : E v vectors := by
    obtain ⟨i, hi, edge⟩ := (familySpec v).mp hv
    exact projectedMap.2 i v hi edge
  have witness : ∃ code coefficients, Combination E w scalars family alphabet code coefficients ∧
      WordFold E w alphabet eval vectors zero code zero ∧ ∃ i c, EdgeSpec E coefficients i c ∧ c ≠ scalarZero := by
    by_contra absent
    apply notIndependent
    refine ⟨familySub, ?_⟩
    intro code coefficients combination fold i c edge
    by_contra ne
    exact absent ⟨code, coefficients, combination, fold, i, c, edge, ne⟩
  obtain ⟨code, coefficients, combination, zeroFold, position, coefficient, coefficientEdge, nonzero⟩ := witness
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
  obtain ⟨canonicalImage, inverse, imageSpec, inverseInj, inverseSpec⟩ := exists_injectionImageInverse E model projectedInj
  have sameImage : canonicalImage = family := model_extensionality E model fun v => (imageSpec v).trans (familySpec v).symm
  subst canonicalImage
  have tagsMap := ((realize_injection E ![tags, n, family] 0 1 2).mp tagsInj).1
  have inverseMap := ((realize_injection E ![inverse, family, carrier] 0 1 2).mp inverseInj).1
  obtain ⟨indices, indicesMap, indicesSpec⟩ := exists_composition E model tagsMap inverseMap
  have indicesOn := ((realize_mapsTo E ![indices, n, carrier] 0 1 2).mp indicesMap).1
  obtain ⟨s, sSpec⟩ := exists_image E model indicesOn (fun _ h => h)
  have sub (i : M) (hi : E i s) : E i carrier := by
    obtain ⟨k, hk, edge⟩ := (sSpec i).mp hi
    exact ((realize_mapsTo E ![indices, n, carrier] 0 1 2).mp indicesMap).2 k i hk edge
  have finite : Realize E ![s] finiteFormula := finite_subrange E model omegaSpec hn indicesOn (fun i hi => (sSpec i).mp hi)
  obtain ⟨restricted, history, _⟩ := exists_history E model projectedMap.1 sub
  obtain ⟨image, restrictedImage⟩ := exists_image E model history.1 (fun _ h => h)
  have tagsIntoImage : Realize E ![tags, n, image] (mapsTo 0 1 2) := by
    have tm := (realize_mapsTo E ![tags, n, family] 0 1 2).mp tagsMap
    refine (realize_mapsTo E ![tags, n, image] 0 1 2).mpr ⟨tm.1, ?_⟩
    intro k v hk tag
    have vFamily := tm.2 k v hk tag
    obtain ⟨i, inverseEdge, _⟩ := ((realize_functionOn E ![inverse, family] 0 1).mp
      ((realize_mapsTo E ![inverse, family, carrier] 0 1 2).mp inverseMap).1).2 v vFamily
    have indexEdge := (indicesSpec k i).mpr ⟨hk, v, tag, inverseEdge⟩
    have iS := (sSpec i).mpr ⟨k, hk, indexEdge⟩
    have projectedEdge := ((inverseSpec v i).mp inverseEdge).2.2
    exact (restrictedImage v).mpr ⟨i, iS, (history.2 i v).mpr ⟨iS, projectedEdge⟩⟩
  have tagsInfo := (realize_injection E ![tags, n, family] 0 1 2).mp tagsInj
  have tagsIntoImageInj : Realize E ![tags, n, image] (injection 0 1 2) :=
    (realize_injection E ![tags, n, image] 0 1 2).mpr ⟨tagsIntoImage, tagsInfo.2⟩
  have imageCombination : Combination E w scalars image alphabet code coefficients :=
    ⟨n, tags, word, hn, coeffMap, tagsIntoImageInj, wordMap, pair, terms⟩
  refine ⟨s, sub, finite, restricted, image, history, restrictedImage, ?_⟩
  rintro ⟨_, independent⟩
  exact nonzero (independent.2 code coefficients imageCombination zeroFold position coefficient coefficientEdge)



/-- Failure of indexed independence always has a finite dependent restriction. -/
theorem finiteDependentSubset_of_indexedDependence (model : Models E ZF)
    {w scalars vectors scalarZero zero alphabet eval projected carrier family : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (projectedMap : Realize E ![projected, carrier, vectors] (mapsTo 0 1 2))
    (familySpec : ∀ v, E v family ↔ ∃ i, E i carrier ∧ EdgeSpec E projected i v)
    (dependent : ¬ (Realize E ![projected, carrier, vectors] (injection 0 1 2) ∧
      Independent E w scalars vectors family scalarZero zero alphabet eval)) :
    ∃ s, (∀ x, E x s → E x carrier) ∧ Realize E ![s] finiteFormula ∧
      IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected s := by
  classical
  by_cases inj : Realize E ![projected, carrier, vectors] (injection 0 1 2)
  · have notIndependent : ¬ Independent E w scalars vectors family scalarZero zero alphabet eval :=
      fun independent => dependent ⟨inj, independent⟩
    exact finiteDependentSubset_of_dependent_image E model omegaSpec inj familySpec notIndependent
  · exact finiteDependentSubset_of_not_injective E model projectedMap inj



/-- Membership on an internal ordinal is represented by a well-order graph. -/
theorem exists_ordinalMembershipWellOrder (model : Models E ZF) {theta : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0)) :
    ∃ relation, WellOrderCode E theta relation ∧ ∀ x y,
      EdgeSpec E relation x y ↔ E x theta ∧ E y theta ∧ E x y := by
  obtain ⟨relation, rel⟩ := exists_ordinalMembershipRelation E model theta
  have linear := (realize_membershipLinear E ![theta] 0).mp ordinalTheta.2.1
  refine ⟨relation, ⟨?_, ?_, ?_, ?_⟩, rel⟩
  · intro x hx edge
    exact linear.1 x hx ((rel x x).mp edge).2.2
  · intro x y z hx hy hz xy yz
    exact (rel x z).mpr ⟨hx, hz, linear.2.1 x y z hx hy hz ((rel x y).mp xy).2.2 ((rel y z).mp yz).2.2⟩
  · intro x y hx hy
    rcases linear.2.2 x y hx hy with eq | before | after
    · exact .inl eq
    · exact .inr (.inl ((rel x y).mpr ⟨hx, hy, before⟩))
    · exact .inr (.inr ((rel y x).mpr ⟨hy, hx, after⟩))
  · intro set sub inhabited
    obtain ⟨least, leastIn, minimal⟩ := foundation_minimal E model inhabited
    exact ⟨least, leastIn, fun x hx edge => minimal x hx ((rel x least).mp edge).2.2⟩



/-- Construct a size-first order and choose its first dependent finite subset.
Existence of a finite dependent subset is an explicit hypothesis. -/
theorem exists_leastSize_dependentSubset (model : Models E ZF)
    {w carrier carrierOrder scalars vectors scalarZero zero alphabet eval projected : M}
    (omegaSpec : Realize E ![w] (omega 0)) (carrierWellOrder : WellOrderCode E carrier carrierOrder)
    (inhabited : ∃ s, (∀ x, E x s → E x carrier) ∧ Realize E ![s] finiteFormula ∧
      IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected s) :
    ∃ finiteSets sorted sizes priority selected size,
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x carrier) ∧ Realize E ![s] finiteFormula) ∧
      (∀ s code, EdgeSpec E sorted s code ↔ E s finiteSets ∧ SortedCode E w carrierOrder s code) ∧
      Realize E ![sizes, finiteSets, w] (mapsTo 0 1 2) ∧
      (∀ s n, EdgeSpec E sizes s n ↔ E s finiteSets ∧ ∃ code graph,
        EdgeSpec E sorted s code ∧ OrderedPairSpec E code n graph) ∧
      WellOrderCode E finiteSets priority ∧ E selected finiteSets ∧
      IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected selected ∧
      EdgeSpec E sizes selected size ∧
      (∀ other, E other finiteSets → IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected other →
        ¬ EdgeSpec E priority other selected) ∧
      ∀ other smaller, E other finiteSets → IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected other →
        EdgeSpec E sizes other smaller → ¬ E smaller size := by
  obtain ⟨finiteSets, words, sorted, lengths, sizes, priority, finiteSpec, _, sortedInj, sortedSpec,
    _, lengthSpec, sizesMap, sizesSpec, priorityOrder, sizeFirst⟩ :=
    exists_sizeFirstFiniteSubsetOrder E model omegaSpec carrierWellOrder
  have sortedMap := ((realize_injection E ![sorted, finiteSets, words] 0 1 2).mp sortedInj).1
  have sizeMeaning (s n : M) : EdgeSpec E sizes s n ↔ E s finiteSets ∧ ∃ code graph,
      EdgeSpec E sorted s code ∧ OrderedPairSpec E code n graph := by
    rw [sizesSpec s n]
    constructor
    · rintro ⟨hs, code, sortedEdge, lengthEdge⟩
      obtain ⟨_, graph, pair⟩ := (lengthSpec code n).mp lengthEdge
      exact ⟨hs, code, graph, sortedEdge, pair⟩
    · rintro ⟨hs, code, graph, sortedEdge, pair⟩
      have codeIn := ((realize_mapsTo E ![sorted, finiteSets, words] 0 1 2).mp sortedMap).2 s code hs sortedEdge
      exact ⟨hs, code, sortedEdge, (lengthSpec code n).mpr ⟨codeIn, graph, pair⟩⟩
  have candidates : ∃ s, E s finiteSets ∧ IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected s := by
    obtain ⟨s, sub, finite, dependent⟩ := inhabited
    exact ⟨s, (finiteSpec s).mpr ⟨sub, finite⟩, dependent⟩
  obtain ⟨selected, ⟨selectedIn, dependent, first⟩, _⟩ :=
    exists_unique_least_dependentSubset E model priorityOrder candidates
  have sizesOn := ((realize_mapsTo E ![sizes, finiteSets, w] 0 1 2).mp sizesMap).1
  obtain ⟨size, sizeEdge, _⟩ := ((realize_functionOn E ![sizes, finiteSets] 0 1).mp sizesOn).2 selected selectedIn
  exact ⟨finiteSets, sorted, sizes, priority, selected, size, finiteSpec, sortedSpec, sizesMap, sizeMeaning,
    priorityOrder, selectedIn, dependent, sizeEdge, first,
    least_dependentSubset_no_smaller E sizeFirst selectedIn sizeEdge first⟩



theorem exists_least_dependent_pastBlockSubset (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (disjoint : ∀ i j bi bj c, E i previous → E j previous →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (originalMap : Realize E ![original, theta, vectors] (mapsTo 0 1 2))
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (obstruction : ∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) :
    ∃ selected projection projected family relation finiteSets sorted sizes priority chosen size,
      (∀ b, E b selected ↔ ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block) ∧
      LinearMapSpec E scalars vectors add action projection ∧
      (∀ vector graph support b, VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph →
        SupportSpec E basis scalarZero graph support → EdgeSpec E projection vector zero → E b selected → ¬ E b support) ∧
      Realize E ![projected, theta, vectors] (mapsTo 0 1 2) ∧
      (∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
        EdgeSpec E original i u ∧ EdgeSpec E projection u v) ∧
      (∀ v, E v family ↔ ∃ i, E i theta ∧ EdgeSpec E projected i v) ∧
      WellOrderCode E theta relation ∧
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x theta) ∧ Realize E ![s] finiteFormula) ∧
      (∀ s code, EdgeSpec E sorted s code ↔ E s finiteSets ∧ SortedCode E w relation s code) ∧
      Realize E ![sizes, finiteSets, w] (mapsTo 0 1 2) ∧
      (∀ s n, EdgeSpec E sizes s n ↔ E s finiteSets ∧ ∃ code graph,
        EdgeSpec E sorted s code ∧ OrderedPairSpec E code n graph) ∧
      WellOrderCode E finiteSets priority ∧ E chosen finiteSets ∧
      IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected chosen ∧
      EdgeSpec E sizes chosen size ∧
      (∀ other, E other finiteSets → IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected other →
        ¬ EdgeSpec E priority other chosen) ∧
      ∀ other smaller, E other finiteSets → IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected other →
        EdgeSpec E sizes other smaller → ¬ E smaller size := by
  obtain ⟨selected, projection, projected, family, selectedSpec, linear, _, kernelAvoids, projectedMap, projectedSpec, familySpec, dependent⟩ :=
    exists_dependent_pastBlockProjection E model omegaSpec field space setup basisSpec blocksOn blockFinite blockSub
      disjoint originalMap ordinalTheta obstruction
  have finiteWitness := finiteDependentSubset_of_indexedDependence E model omegaSpec projectedMap familySpec dependent
  obtain ⟨relation, relationOrder, _⟩ := exists_ordinalMembershipWellOrder E model ordinalTheta
  obtain ⟨finiteSets, sorted, sizes, priority, chosen, size, finiteSpec, sortedSpec, sizesMap, sizeMeaning,
    priorityOrder, chosenIn, chosenDependent, chosenSize, first, noSmaller⟩ :=
    exists_leastSize_dependentSubset E model omegaSpec relationOrder finiteWitness
  exact ⟨selected, projection, projected, family, relation, finiteSets, sorted, sizes, priority, chosen, size,
    selectedSpec, linear, kernelAvoids, projectedMap, projectedSpec, familySpec, relationOrder, finiteSpec, sortedSpec, sizesMap,
    sizeMeaning, priorityOrder, chosenIn, chosenDependent, chosenSize, first, noSmaller⟩







end OAI.PartitionConsistency.InternalLeastDependentSubset

end

/- InternalMinimalDependentDeletion · Frederico Cançado, CC BY 4.0. -/
section

/-! Deleting a point from a least-size dependent finite index set. -/

namespace OAI.PartitionConsistency.InternalMinimalDependentDeletion

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalFiniteRanges InternalFiniteOrdinalTypes InternalOmegaInduction
open InternalSortedFiniteSubsets InternalCardinalOperations InternalFiniteBijectionRemoval InternalFiniteTranspositions
open InternalOrdinalBounds InternalOrdinalOrder InternalFunctionVectorSpace InternalProjectionLinearity InternalPastBlockProjections InternalFunctionSpaces InternalBasisCoordinates
open InternalWordFold InternalWordInduction InternalLinearBasis InternalIndependentSubsets InternalOrdinalRecursion InternalLeastDependentSubset

variable {M : Type*} (E : M → M → Prop)

def differentPoint : Formula 2 := (Formula.equal 1 0).neg

/-- Removing one member of a finite subset decreases the size recorded by the
canonical increasing-enumeration graph. -/
theorem delete_member_decreases_size (model : Models E ZF)
    {w carrier carrierOrder finiteSets sorted sizes selected size point : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (finiteSpec : ∀ s, E s finiteSets ↔ (∀ x, E x s → E x carrier) ∧ Realize E ![s] finiteFormula)
    (sortedSpec : ∀ s code, EdgeSpec E sorted s code ↔ E s finiteSets ∧ SortedCode E w carrierOrder s code)
    (sizesMap : Realize E ![sizes, finiteSets, w] (mapsTo 0 1 2))
    (sizeSpec : ∀ s n, EdgeSpec E sizes s n ↔ E s finiteSets ∧ ∃ code graph,
      EdgeSpec E sorted s code ∧ OrderedPairSpec E code n graph)
    (selectedIn : E selected finiteSets) (sizeEdge : EdgeSpec E sizes selected size) (pointIn : E point selected) :
    ∃ reduced smaller, (∀ x, E x reduced ↔ E x selected ∧ x ≠ point) ∧
      E reduced finiteSets ∧ EdgeSpec E sizes reduced smaller ∧ E smaller size := by
  have sizeInfo := (realize_mapsTo E ![sizes, finiteSets, w] 0 1 2).mp sizesMap
  have sizeIn := sizeInfo.2 selected size selectedIn sizeEdge
  obtain ⟨_, code, codeGraph, sortedEdge, sizePair⟩ := (sizeSpec selected size).mp sizeEdge
  obtain ⟨_, n, forward, inverse, nIn, presentation, enumInj, enumSurj, _, codePair⟩ := (sortedSpec selected code).mp sortedEdge
  have sameN := (orderedPair_injective E codePair sizePair).1
  subst n
  rcases omega_zero_or_successor E model omegaSpec sizeIn with empty | ⟨pred, predIn, successor⟩
  · obtain ⟨i, hi, _⟩ := ((realize_surjection E ![inverse, size, selected] 0 1 2).mp enumSurj).2 point pointIn
    exact (empty i hi).elim
  obtain ⟨reduced, reducedRaw⟩ := (realize_separation E differentPoint).mp
    (model _ (IsZFAxiom.separation differentPoint)) ![point] selected
  have reducedSpec (x : M) : E x reduced ↔ E x selected ∧ x ≠ point := by
    simpa [differentPoint, Realize] using reducedRaw x
  have selectedData := (finiteSpec selected).mp selectedIn
  have reducedSub (x : M) (hx : E x reduced) : E x selected := ((reducedSpec x).mp hx).1
  have reducedIn : E reduced finiteSets := (finiteSpec reduced).mpr
    ⟨fun x hx => selectedData.1 x (reducedSub x hx), finite_of_subset E model selectedData.2 reducedSub⟩
  obtain ⟨smallerEnum, smallerInj, smallerSurj⟩ :=
    successor_bijection_remove E model successor enumInj enumSurj pointIn reducedSpec
  obtain ⟨smaller, smallerEdge, _⟩ := ((realize_functionOn E ![sizes, finiteSets] 0 1).mp sizeInfo.1).2 reduced reducedIn
  have smallerIn := sizeInfo.2 reduced smaller reducedIn smallerEdge
  obtain ⟨_, smallerCode, smallerGraph, smallerSorted, smallerPair⟩ := (sizeSpec reduced smaller).mp smallerEdge
  obtain ⟨_, k, kForward, kInverse, kIn, kPresentation, kInj, kSurj, _, kPair⟩ := (sortedSpec reduced smallerCode).mp smallerSorted
  have sameK := (orderedPair_injective E kPair smallerPair).1
  subst k
  obtain ⟨back, backInj, backSurj, _⟩ := exists_inverse_bijection E model kInj kSurj
  obtain ⟨bijection, bijInj, bijSurj⟩ := exists_composition_bijection E model smallerInj smallerSurj backInj backSurj
  have equal : pred = smaller := omega_bijection_eq E model omegaSpec predIn smallerIn bijInj bijSurj
  have before : E smaller size := equal ▸ (successor pred).mpr (.inr rfl)
  exact ⟨reduced, smaller, reducedSpec, reducedIn, smallerEdge, before⟩

/-- Every one-point deletion from a least-size dependent index set has an
injective restriction with independent image. -/
theorem leastDependent_deletion_independent (model : Models E ZF)
    {w carrier carrierOrder finiteSets sorted sizes selected size point scalars vectors scalarZero zero alphabet eval projected : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (finiteSpec : ∀ s, E s finiteSets ↔ (∀ x, E x s → E x carrier) ∧ Realize E ![s] finiteFormula)
    (sortedSpec : ∀ s code, EdgeSpec E sorted s code ↔ E s finiteSets ∧ SortedCode E w carrierOrder s code)
    (sizesMap : Realize E ![sizes, finiteSets, w] (mapsTo 0 1 2))
    (sizeSpec : ∀ s n, EdgeSpec E sizes s n ↔ E s finiteSets ∧ ∃ code graph,
      EdgeSpec E sorted s code ∧ OrderedPairSpec E code n graph)
    (selectedIn : E selected finiteSets) (sizeEdge : EdgeSpec E sizes selected size) (pointIn : E point selected)
    (projectedOn : Realize E ![projected, carrier] (functionOn 0 1))
    (noSmaller : ∀ other smaller, E other finiteSets →
      IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected other →
      EdgeSpec E sizes other smaller → ¬ E smaller size) :
    ∃ reduced restricted image,
      (∀ x, E x reduced ↔ E x selected ∧ x ≠ point) ∧
      History E projected reduced restricted ∧
      (∀ v, E v image ↔ ∃ i, E i reduced ∧ EdgeSpec E restricted i v) ∧
      Realize E ![restricted, reduced, vectors] (injection 0 1 2) ∧
      Independent E w scalars vectors image scalarZero zero alphabet eval := by
  classical
  obtain ⟨reduced, smaller, reducedSpec, reducedIn, smallerEdge, smallerBefore⟩ :=
    delete_member_decreases_size E model omegaSpec finiteSpec sortedSpec sizesMap sizeSpec selectedIn sizeEdge pointIn
  have notDependent : ¬ IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected reduced := by
    intro dependent
    exact noSmaller reduced smaller reducedIn dependent smallerEdge smallerBefore
  have reducedSub (x : M) (hx : E x reduced) : E x carrier :=
    ((finiteSpec selected).mp selectedIn).1 x ((reducedSpec x).mp hx).1
  obtain ⟨restricted, history, _⟩ := exists_history E model projectedOn reducedSub
  obtain ⟨image, imageSpec⟩ := exists_image E model history.1 (fun _ h => h)
  have independent : Realize E ![restricted, reduced, vectors] (injection 0 1 2) ∧
      Independent E w scalars vectors image scalarZero zero alphabet eval := by
    by_contra failure
    exact notDependent ⟨restricted, image, history, imageSpec, failure⟩
  exact ⟨reduced, restricted, image, reducedSpec, history, imageSpec, independent.1, independent.2⟩

/-- An indexed dependent restriction of a map into the vector carrier has
at least one index. -/
theorem indexedDependent_nonempty {w scalars vectors scalarZero zero alphabet eval projected carrier subset : M}
    (projectedMap : Realize E ![projected, carrier, vectors] (mapsTo 0 1 2))
    (sub : ∀ i, E i subset → E i carrier)
    (dependent : IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected subset) :
    ∃ i, E i subset := by
  classical
  by_contra empty
  obtain ⟨restricted, image, history, imageSpec, failure⟩ := dependent
  have imageEmpty (v : M) : ¬ E v image := by
    intro hv
    obtain ⟨i, hi, _⟩ := (imageSpec v).mp hv
    exact empty ⟨i, hi⟩
  have map : Realize E ![restricted, subset, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![restricted, subset, vectors] 0 1 2).mpr ⟨history.1, ?_⟩
    intro i v hi edge
    exact ((realize_mapsTo E ![projected, carrier, vectors] 0 1 2).mp projectedMap).2 i v
      (sub i hi) ((history.2 i v).mp edge).2
  have inj : Realize E ![restricted, subset, vectors] (injection 0 1 2) := by
    refine (realize_injection E ![restricted, subset, vectors] 0 1 2).mpr ⟨map, ?_⟩
    intro i j v hi _ _ _
    exact (empty ⟨i, hi⟩).elim
  have independent : Independent E w scalars vectors image scalarZero zero alphabet eval := by
    refine ⟨fun v hv => (imageEmpty v hv).elim, ?_⟩
    intro code coefficients combination _ i c edge
    obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
    have coeffOn := ((realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap).1
    have iIn := edge_mem_domain E coeffOn edge
    have tagInfo := (realize_mapsTo E ![tags, n, image] 0 1 2).mp
      ((realize_injection E ![tags, n, image] 0 1 2).mp tagsInj).1
    obtain ⟨v, tag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i iIn
    exact (imageEmpty v (tagInfo.2 i v iIn tag)).elim
  exact failure ⟨inj, independent⟩

/-- The least element of an ordinal subset, expressed as a first-order formula. -/
def firstIndex : Formula 2 := (Formula.mem 1 0).conj (.all ((Formula.mem 2 0).imp (Formula.mem 2 1).neg))

theorem realize_firstIndex (subset point : M) :
    Realize E (Fin.snoc ![subset] point) firstIndex ↔
      E point subset ∧ ∀ i, E i subset → ¬ E i point := by
  simp [firstIndex, Realize]

/-- Every nonempty internal subset of an ordinal has one uniquely defined
first index. -/
theorem existsUnique_firstIndex (model : Models E ZF) {theta subset : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (sub : ∀ i, E i subset → E i theta) (inhabited : ∃ i, E i subset) :
    ∃! point, Realize E (Fin.snoc ![subset] point) firstIndex := by
  obtain ⟨point, pointIn, minimal⟩ := foundation_minimal E model inhabited
  refine ⟨point, (realize_firstIndex E subset point).mpr ⟨pointIn, minimal⟩, ?_⟩
  intro other otherProof
  obtain ⟨otherIn, otherMinimal⟩ := (realize_firstIndex E subset other).mp otherProof
  have order := (realize_membershipLinear E ![theta] 0).mp ordinalTheta.2.1
  rcases order.2.2 other point (sub other otherIn) (sub point pointIn) with eq | before | after
  · exact eq
  · exact (minimal other otherIn before).elim
  · exact (otherMinimal point pointIn after).elim

/-- The least-size dependent index set has a uniquely defined first index. -/
theorem leastDependent_has_firstIndex (model : Models E ZF)
    {w scalars vectors scalarZero zero alphabet eval projected theta subset : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (projectedMap : Realize E ![projected, theta, vectors] (mapsTo 0 1 2))
    (sub : ∀ i, E i subset → E i theta)
    (dependent : IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected subset) :
    ∃! point, Realize E (Fin.snoc ![subset] point) firstIndex :=
  existsUnique_firstIndex E model ordinalTheta sub (indexedDependent_nonempty E projectedMap sub dependent)




theorem exists_minimal_pastBlockDependence (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (disjoint : ∀ i j bi bj c, E i previous → E j previous →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (originalMap : Realize E ![original, theta, vectors] (mapsTo 0 1 2))
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (obstruction : ∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) :
    ∃ selected projection projected chosen point reduced restricted image,
      (∀ b, E b selected ↔ ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block) ∧
      LinearMapSpec E scalars vectors add action projection ∧
      (∀ vector graph support b, VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph →
        SupportSpec E basis scalarZero graph support → EdgeSpec E projection vector zero → E b selected → ¬ E b support) ∧
      Realize E ![projected, theta, vectors] (mapsTo 0 1 2) ∧
      (∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
        EdgeSpec E original i u ∧ EdgeSpec E projection u v) ∧
      (∀ i, E i chosen → E i theta) ∧ Realize E ![chosen] finiteFormula ∧
      IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected chosen ∧
      Realize E (Fin.snoc ![chosen] point) firstIndex ∧
      (∀ x, E x reduced ↔ E x chosen ∧ x ≠ point) ∧
      History E projected reduced restricted ∧
      (∀ v, E v image ↔ ∃ i, E i reduced ∧ EdgeSpec E restricted i v) ∧
      Realize E ![restricted, reduced, vectors] (injection 0 1 2) ∧
      Independent E w scalars vectors image scalarZero zero alphabet eval := by
  obtain ⟨selected, projection, projected, family, relation, finiteSets, sorted, sizes, priority, chosen, size,
    selectedSpec, linear, kernelAvoids, projectedMap, projectedSpec, familySpec, relationOrder, finiteSpec, sortedSpec, sizesMap,
    sizeMeaning, priorityOrder, chosenIn, chosenDependent, chosenSize, first, noSmaller⟩ :=
    exists_least_dependent_pastBlockSubset E model omegaSpec field space setup basisSpec blocksOn blockFinite blockSub
      disjoint originalMap ordinalTheta obstruction
  have chosenData := (finiteSpec chosen).mp chosenIn
  obtain ⟨point, firstPoint, _⟩ := leastDependent_has_firstIndex E model ordinalTheta projectedMap chosenData.1 chosenDependent
  have pointIn := ((realize_firstIndex E chosen point).mp firstPoint).1
  have projectedOn := ((realize_mapsTo E ![projected, theta, vectors] 0 1 2).mp projectedMap).1
  obtain ⟨reduced, restricted, image, reducedSpec, history, imageSpec, restrictedInj, independent⟩ :=
    leastDependent_deletion_independent E model omegaSpec finiteSpec sortedSpec sizesMap sizeMeaning chosenIn chosenSize
      pointIn projectedOn noSmaller
  exact ⟨selected, projection, projected, chosen, point, reduced, restricted, image,
    selectedSpec, linear, kernelAvoids, projectedMap, projectedSpec, chosenData.1, chosenData.2, chosenDependent, firstPoint,
    reducedSpec, history, imageSpec, restrictedInj, independent⟩









end OAI.PartitionConsistency.InternalMinimalDependentDeletion

end

/- InternalFirstDependentFormula · Frederico Cançado, CC BY 4.0. -/
section

/-! Total first-order selection from a fixed well-order. -/

namespace OAI.PartitionConsistency.InternalFirstDependentFormula

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalLeastDependentSubset InternalFiniteSubsetSizeOrder InternalWellOrderCodes

variable {M : Type*} (E : M → M → Prop)

/-- Select the first candidate, or a fixed default when there is none. -/
def firstOrDefault {n : ℕ} (candidate : Formula (n + 1)) : Formula (n + 4) :=
  let domain : Fin (n + 4) := (Fin.last n).castSucc.castSucc.castSucc
  let priority : Fin (n + 4) := (Fin.last (n + 1)).castSucc.castSucc
  let fallback : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let selected : Fin (n + 4) := Fin.last (n + 3)
  let args : Fin (n + 1) → Fin (n + 4) :=
    Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc) selected
  let other : Fin (n + 5) := Fin.last (n + 4)
  let otherArgs : Fin (n + 1) → Fin (n + 5) :=
    Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc) other
  let candidateOther : Formula (n + 5) := rename otherArgs candidate
  let otherIn : Formula (n + 5) := Formula.mem other domain.castSucc
  let first : Formula (n + 4) := ((Formula.mem selected domain).conj (rename args candidate)).conj
    (.all ((otherIn.conj candidateOther).imp (edge priority.castSucc other selected.castSucc).neg))
  first.disj ((Formula.all (otherIn.imp candidateOther.neg)).conj (Formula.equal selected fallback))

/-- The formula expresses firstness and has an unambiguous fallback. -/
theorem realize_firstOrDefault {n : ℕ} (candidate : Formula (n + 1)) (params : Fin n → M)
    (domain priority fallback selected : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params domain) priority) fallback) selected) (firstOrDefault candidate) ↔
      (E selected domain ∧ Realize E (Fin.snoc params selected) candidate ∧
        ∀ other, E other domain → Realize E (Fin.snoc params other) candidate → ¬ EdgeSpec E priority other selected) ∨
      ((∀ other, E other domain → ¬ Realize E (Fin.snoc params other) candidate) ∧ selected = fallback) := by
  have envSelected :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params domain) priority) fallback) selected) ∘
        Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc) (Fin.last (n + 3)) =
      Fin.snoc params selected := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Function.comp_apply]
  have envOther (other : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params domain) priority) fallback) selected) other) ∘
        Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc) (Fin.last (n + 4)) =
      Fin.snoc params other := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Function.comp_apply]
  simp [firstOrDefault, Realize, realize_rename, envSelected, envOther, realize_edge, and_imp, and_assoc]

theorem existsUnique_firstOrDefault {n : ℕ} (model : Models E ZF)
    (candidate : Formula (n + 1)) (params : Fin n → M)
    {domain priority fallback : M} (order : WellOrderCode E domain priority) :
    ∃! selected, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params domain) priority) fallback) selected) (firstOrDefault candidate) := by
  classical
  by_cases inhabited : ∃ s, E s domain ∧ Realize E (Fin.snoc params s) candidate
  · obtain ⟨selected, first, unique⟩ := exists_unique_firstCandidate E model candidate params order inhabited
    refine ⟨selected, (realize_firstOrDefault E candidate params domain priority fallback selected).mpr (.inl first), ?_⟩
    intro other h
    rcases (realize_firstOrDefault E candidate params domain priority fallback other).mp h with firstOther | ⟨none, _⟩
    · exact unique other firstOther
    · exact (none selected first.1 first.2.1).elim
  · have none : ∀ other, E other domain → ¬ Realize E (Fin.snoc params other) candidate := by
      intro other hs dep
      exact inhabited ⟨other, hs, dep⟩
    refine ⟨fallback, (realize_firstOrDefault E candidate params domain priority fallback fallback).mpr (.inr ⟨none, rfl⟩), ?_⟩
    intro other h
    rcases (realize_firstOrDefault E candidate params domain priority fallback other).mp h with firstOther | ⟨_, eq⟩
    · exact (none other firstOther.1 firstOther.2.1).elim
    · exact eq

/-- With a dependent restriction available, the formula selects the first
dependent restriction in the supplied, fixed well-order. -/
theorem existsUnique_firstIndexedDependent (model : Models E ZF)
    {w scalars vectors scalarZero zero alphabet eval projected finiteSets priority fallback : M}
    (order : WellOrderCode E finiteSets priority)
    (inhabited : ∃ s, E s finiteSets ∧ IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected s) :
    ∃! selected,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] finiteSets) priority) fallback) selected)
        (firstOrDefault indexedDependent) ∧
      E selected finiteSets ∧ IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected selected ∧
      ∀ other, E other finiteSets → IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected other →
        ¬ EdgeSpec E priority other selected := by
  let params : Fin 8 → M := ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected]
  obtain ⟨selected, selectedFormula, unique⟩ :=
    existsUnique_firstOrDefault E model indexedDependent params order
  have semantics := (realize_firstOrDefault E indexedDependent params finiteSets priority fallback selected).mp selectedFormula
  have first : E selected finiteSets ∧ IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected selected ∧
      ∀ other, E other finiteSets → IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected other →
        ¬ EdgeSpec E priority other selected := by
    rcases semantics with ⟨hs, hd, minimal⟩ | ⟨none, _⟩
    · refine ⟨hs, (realize_indexedDependent E w scalars vectors scalarZero zero alphabet eval projected selected).mp hd, ?_⟩
      intro other ho dep
      exact minimal other ho ((realize_indexedDependent E w scalars vectors scalarZero zero alphabet eval projected other).mpr dep)
    · obtain ⟨s, hs, dep⟩ := inhabited
      exact (none s hs ((realize_indexedDependent E w scalars vectors scalarZero zero alphabet eval projected s).mpr dep)).elim
  refine ⟨selected, ⟨selectedFormula, first⟩, ?_⟩
  intro other h
  exact unique other h.1



/-- A dependent projected family supplies a candidate for the fixed-order
formula; no new order is selected at the stage. -/
theorem existsUnique_firstDependent_of_indexedDependence (model : Models E ZF)
    {w scalars vectors scalarZero zero alphabet eval projected carrier family finiteSets priority fallback : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (projectedMap : Realize E ![projected, carrier, vectors] (mapsTo 0 1 2))
    (familySpec : ∀ v, E v family ↔ ∃ i, E i carrier ∧ EdgeSpec E projected i v)
    (dependent : ¬ (Realize E ![projected, carrier, vectors] (injection 0 1 2) ∧
      InternalIndependentSubsets.Independent E w scalars vectors family scalarZero zero alphabet eval))
    (finiteSpec : ∀ s, E s finiteSets ↔ (∀ i, E i s → E i carrier) ∧ Realize E ![s] finiteFormula)
    (order : WellOrderCode E finiteSets priority) :
    ∃! selected,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] finiteSets) priority) fallback) selected)
        (firstOrDefault indexedDependent) ∧
      E selected finiteSets ∧ IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected selected ∧
      ∀ other, E other finiteSets → IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected other →
        ¬ EdgeSpec E priority other selected := by
  obtain ⟨s, sub, finite, dep⟩ := finiteDependentSubset_of_indexedDependence E model omegaSpec projectedMap familySpec dependent
  exact existsUnique_firstIndexedDependent E model order ⟨s, (finiteSpec s).mpr ⟨sub, finite⟩, dep⟩





end OAI.PartitionConsistency.InternalFirstDependentFormula

end

/- InternalBasisMaskSplit · Frederico Cançado, CC BY 4.0. -/
section

/-! Splitting a supported vector by complementary basis-coordinate masks. -/

namespace OAI.PartitionConsistency.InternalBasisMaskSplit

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalLinearSpan InternalBasisSpanSupport InternalBasisCoordinateAddition InternalBasisMaskLinearHelpers

variable {M : Type*} (E : M → M → Prop)

/-- The masks of a supported vector on a selected set and on the complement
within its support sum to the vector, and the omitted mask is spanned by the
complement. -/
theorem basisMasks_split_supported_vector (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap original originalGraph support
      selected outside projection remainderProjection : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ s, Realize E ![s] finiteFormula ∧ SupportSpec E basis scalarZero g s)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (projectionLinear : LinearMapSpec E scalars vectors add action projection)
    (projectionLaw : ∀ v result originalCoeffs masked, EdgeSpec E projection v result →
      EdgeSpec E coefficientMap v originalCoeffs → EdgeSpec E coefficientMap result masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b selected ∧ EdgeSpec E originalCoeffs b a) ∨ (¬ E b selected ∧ a = scalarZero)))
    (remainderLinear : LinearMapSpec E scalars vectors add action remainderProjection)
    (remainderLaw : ∀ v result originalCoeffs masked, EdgeSpec E remainderProjection v result →
      EdgeSpec E coefficientMap v originalCoeffs → EdgeSpec E coefficientMap result masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b outside ∧ EdgeSpec E originalCoeffs b a) ∨ (¬ E b outside ∧ a = scalarZero)))
    (originalIn : E original vectors) (originalEdge : EdgeSpec E coefficientMap original originalGraph)
    (supportSpec : SupportSpec E basis scalarZero originalGraph support)
    (outsideSpec : ∀ b, E b outside ↔ E b support ∧ ¬ E b selected) :
    ∃ projected projectedGraph remainder remainderGraph,
      E projected vectors ∧ E remainder vectors ∧ EdgeSpec E projection original projected ∧
      EdgeSpec E coefficientMap projected projectedGraph ∧ EdgeSpec E remainderProjection original remainder ∧
      EdgeSpec E coefficientMap remainder remainderGraph ∧ StepValue E add projected remainder original ∧
      Spanned E w scalars vectors outside zero alphabet eval remainder := by
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have coeffValues := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2
  have pInfo := (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionLinear.1
  have qInfo := (realize_mapsTo E ![remainderProjection, vectors, vectors] 0 1 2).mp remainderLinear.1
  obtain ⟨projected, pEdge, _⟩ := ((realize_functionOn E ![projection, vectors] 0 1).mp pInfo.1).2 original originalIn
  obtain ⟨remainder, qEdge, _⟩ := ((realize_functionOn E ![remainderProjection, vectors] 0 1).mp qInfo.1).2 original originalIn
  have projectedIn := pInfo.2 original projected originalIn pEdge
  have remainderIn := qInfo.2 original remainder originalIn qEdge
  obtain ⟨projectedGraph, pgEdge, _⟩ := coeffValues projected projectedIn
  obtain ⟨remainderGraph, rgEdge, _⟩ := coeffValues remainder remainderIn
  have pLaw := projectionLaw original projected originalGraph projectedGraph pEdge originalEdge pgEdge
  have qLaw := remainderLaw original remainder originalGraph remainderGraph qEdge originalEdge rgEdge
  have graphMap (v g : M) (vIn : E v vectors) (edge : EdgeSpec E coefficientMap v g) :
      Realize E ![g, basis, scalars] (mapsTo 0 1 2) := ((finiteSpec g).mp (coeffInfo.2 v g vIn edge)).1
  have originalMap := graphMap original originalGraph originalIn originalEdge
  have projectedMap := graphMap projected projectedGraph projectedIn pgEdge
  have remainderMap := graphMap remainder remainderGraph remainderIn rgEdge
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨sum, ⟨sumIn, sumStep⟩, _⟩ := existsUnique_stepValue E model addCart space.additiveGroup.2.2.1 projectedIn remainderIn
  obtain ⟨sumGraph, sumEdge, _⟩ := coeffValues sum sumIn
  have sumMap := graphMap sum sumGraph sumIn sumEdge
  have originalGraphSpec := ((coeffSpec original originalGraph).mp originalEdge).2
  have projectedGraphSpec := ((coeffSpec projected projectedGraph).mp pgEdge).2
  have remainderGraphSpec := ((coeffSpec remainder remainderGraph).mp rgEdge).2
  have sumGraphSpec := ((coeffSpec sum sumGraph).mp sumEdge).2
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have sumEquals : sum = original := by
    apply vectors_eq_of_coordinate_values E model omegaSpec field space setup basisSpec.1 sumGraphSpec originalGraphSpec sumMap originalMap
    intro b c a bIn cEdge aEdge
    obtain ⟨p, pCoeff, _⟩ := ((realize_functionOn E ![projectedGraph, basis] 0 1).mp
      ((realize_mapsTo E ![projectedGraph, basis, scalars] 0 1 2).mp projectedMap).1).2 b bIn
    obtain ⟨q, qCoeff, _⟩ := ((realize_functionOn E ![remainderGraph, basis] 0 1).mp
      ((realize_mapsTo E ![remainderGraph, basis, scalars] 0 1 2).mp remainderMap).1).2 b bIn
    have aIn := ((realize_mapsTo E ![originalGraph, basis, scalars] 0 1 2).mp originalMap).2 b a bIn aEdge
    have pIn := ((realize_mapsTo E ![projectedGraph, basis, scalars] 0 1 2).mp projectedMap).2 b p bIn pCoeff
    have qIn := ((realize_mapsTo E ![remainderGraph, basis, scalars] 0 1 2).mp remainderMap).2 b q bIn qCoeff
    have cIn := ((realize_mapsTo E ![sumGraph, basis, scalars] 0 1 2).mp sumMap).2 b c bIn cEdge
    have scalarStep := basisCoefficientGraph_add E model omegaSpec field space setup basisSpec projectedGraphSpec
      remainderGraphSpec sumGraphSpec sumStep bIn pCoeff qCoeff cEdge
    have pValue := mask_coordinate_value E originalMap pLaw bIn aEdge pCoeff
    have qValue := mask_coordinate_value E originalMap qLaw bIn aEdge qCoeff
    have expected : StepValue E scalarAdd p q a := by
      by_cases selectedB : E b selected
      · have outsideB : ¬ E b outside := fun h => ((outsideSpec b).mp h).2 selectedB
        have eqP := pValue.1 selectedB
        have eqQ := qValue.2 outsideB
        subst p
        subst q
        exact (scalarGroup.2.2.2.2.1 a aIn).2
      · have eqP := pValue.2 selectedB
        subst p
        by_cases supportB : E b support
        · have outsideB := (outsideSpec b).mpr ⟨supportB, selectedB⟩
          have eqQ := qValue.1 outsideB
          subst q
          exact (scalarGroup.2.2.2.2.1 a aIn).1
        · have outsideB : ¬ E b outside := fun h => supportB ((outsideSpec b).mp h).1
          have eqQ := qValue.2 outsideB
          have eqA : a = scalarZero := by
            by_contra ne
            exact supportB ((supportSpec b).mpr ⟨bIn, a, aEdge, ne⟩)
          subst q
          subst a
          exact (scalarGroup.2.2.2.2.1 scalarZero scalarGroup.1).1
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 pIn qIn
    exact (unique c ⟨cIn, scalarStep⟩).trans (unique a ⟨aIn, expected⟩).symm
  have remainderGraphIn := coeffInfo.2 remainder remainderGraph remainderIn rgEdge
  obtain ⟨_, remainderSupport, remainderFinite, remainderSupportSpec⟩ := (finiteSpec remainderGraph).mp remainderGraphIn
  have remainderSupportSub (b : M) (bSupport : E b remainderSupport) : E b outside := by
    obtain ⟨bIn, a, edge, ne⟩ := (remainderSupportSpec b).mp bSupport
    rcases ((qLaw b a).mp edge).2 with ⟨inOutside, _⟩ | ⟨_, eq⟩
    · exact inOutside
    · exact (ne eq).elim
  have remainderSpan := basisSupported_spanned E model omegaSpec field space setup basisSpec.1 remainderGraphSpec
    remainderMap remainderFinite remainderSupportSpec remainderSupportSub
  exact ⟨projected, projectedGraph, remainder, remainderGraph, projectedIn, remainderIn, pEdge, pgEdge, qEdge, rgEdge,
    sumEquals ▸ sumStep, remainderSpan⟩



end OAI.PartitionConsistency.InternalBasisMaskSplit

end

/- InternalLinearMapComposition · Frederico Cançado, CC BY 4.0. -/
section

/-! Composition of internal linear self-maps. -/

namespace OAI.PartitionConsistency.InternalLinearMapComposition

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalProjectionLinearity

variable {M : Type*} (E : M → M → Prop)

/-- The composition of two internal linear endomorphisms is linear. -/
theorem exists_composedLinearMap (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action first second : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (firstLinear : LinearMapSpec E scalars vectors add action first)
    (secondLinear : LinearMapSpec E scalars vectors add action second) :
    ∃ composed, LinearMapSpec E scalars vectors add action composed ∧
      ∀ x y, EdgeSpec E composed x y ↔ E x vectors ∧ ∃ middle,
        EdgeSpec E first x middle ∧ EdgeSpec E second middle y := by
  obtain ⟨composed, composedMap, edges⟩ := exists_composition E model firstLinear.1 secondLinear.1
  have firstInfo := (realize_mapsTo E ![first, vectors, vectors] 0 1 2).mp firstLinear.1
  have vectorCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  have actionValue (scalar x : M) (hs : E scalar scalars) (hx : E x vectors) :
      ∃ result, E result vectors ∧ StepValue E action scalar x result := by
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar x
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨scalar, x, hs, hx, ordered⟩
    have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
    obtain ⟨result, edge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 pair pairIn
    exact ⟨result, actionInfo.2 pair result pairIn edge, pair, ordered, edge⟩
  refine ⟨composed, ⟨composedMap, ?_, ?_⟩, edges⟩
  · intro x y z px py pz sum hx hy vectorSum ex ey ez projectedSum
    obtain ⟨_, ox, firstX, secondX⟩ := (edges x px).mp ex
    obtain ⟨_, oy, firstY, secondY⟩ := (edges y py).mp ey
    obtain ⟨_, oz, firstZ, secondZ⟩ := (edges z pz).mp ez
    have oxIn := firstInfo.2 x ox hx firstX
    have oyIn := firstInfo.2 y oy hy firstY
    obtain ⟨middleSum, ⟨_, middleStep⟩, _⟩ := existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 oxIn oyIn
    have same := firstLinear.2.1 x y z ox oy oz middleSum hx hy vectorSum firstX firstY firstZ middleStep
    subst oz
    exact secondLinear.2.1 ox oy middleSum px py pz sum oxIn oyIn middleStep secondX secondY secondZ projectedSum
  · intro scalar x z px pz scaled hs hx scale ex ez projectedScale
    obtain ⟨_, ox, firstX, secondX⟩ := (edges x px).mp ex
    obtain ⟨_, oz, firstZ, secondZ⟩ := (edges z pz).mp ez
    have oxIn := firstInfo.2 x ox hx firstX
    obtain ⟨middleScaled, _, middleStep⟩ := actionValue scalar ox hs oxIn
    have same := firstLinear.2.2 scalar x z ox oz middleScaled hs hx scale firstX firstZ middleStep
    subst oz
    exact secondLinear.2.2 scalar ox middleScaled px pz scaled hs oxIn middleStep secondX secondZ projectedScale



end OAI.PartitionConsistency.InternalLinearMapComposition

end

/- InternalSourceCompressionSpan · Frederico Cançado, CC BY 4.0. -/
section

/-! Source-style compression using a spanned omitted part. -/

namespace OAI.PartitionConsistency.InternalSourceCompressionSpan

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalProjectionLinearity InternalCompressedCharacters InternalLinearSpan
open InternalLinearSpanAnnihilation InternalLinearMapComposition InternalProjectedEigenCompression

variable {M : Type*} (E : M → M → Prop)

/-- A coordinate mask of a joint eigenvector is a compressed-character
witness when the omitted part lies in a span killed by every projected
operator. The no-incoming-edge-to-kernel step is expressed by `kills`. -/
theorem compressedCharacter_of_spanned_omission (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap projection d character
      original originalGraph projected projectedGraph remainder generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (projectionLinear : LinearMapSpec E scalars vectors add action projection)
    (projectionLaw : ∀ vector output originalCoeffs masked, EdgeSpec E projection vector output →
      EdgeSpec E coefficientMap vector originalCoeffs → EdgeSpec E coefficientMap output masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b d ∧ EdgeSpec E originalCoeffs b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (originalIn : E original vectors) (originalEdge : EdgeSpec E coefficientMap original originalGraph)
    (projectedIn : E projected vectors) (projectedEdge : EdgeSpec E coefficientMap projected projectedGraph)
    (projectionEdge : EdgeSpec E projection original projected)
    (remainderIn : E remainder vectors) (sum : StepValue E add projected remainder original)
    (remainderSpan : Spanned E w scalars vectors generating zero alphabet eval remainder)
    (generatingSub : ∀ b, E b generating → E b vectors)
    (selectedNonzero : ∃ b a, E b basis ∧ E b d ∧ EdgeSpec E originalGraph b a ∧ a ≠ scalarZero)
    (eigen : ∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op original output →
      (E i character → output = original) ∧ (¬ E i character → output = zero))
    (kills : ∀ i op b, E i indices → EdgeSpec E family i op → E b generating →
      ∀ out, EdgeSpec E op b out → EdgeSpec E projection out zero) :
    CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  have maskLaw := projectionLaw original projected originalGraph projectedGraph projectionEdge originalEdge projectedEdge
  obtain ⟨b, a, bIn, bSelected, coeff, nonzero⟩ := selectedNonzero
  have projectedNonzero := maskedVector_nonzero_of_coefficient E model omegaSpec field space setup basisSpec coeffSpec
    projectedEdge maskLaw bIn bSelected coeff nonzero
  apply compressedCharacter_of_projectedEigenvector E model omegaSpec field space setup basisSpec finiteSpec coeffMap
    coeffSpec familyLinear originalIn originalEdge projectedIn projectedNonzero projectedEdge maskLaw eigen
  intro i op maskedOut refOut maskedOutGraph refOutGraph b a c hi opEdge maskedOutEdge refOutEdge
    maskedGraphEdge refGraphEdge bSelected maskedCoeff refCoeff
  have opLinear := familyLinear i op hi opEdge
  obtain ⟨composed, composedLinear, composedSpec⟩ := exists_composedLinearMap E model space opLinear projectionLinear
  have composedKills (generator : M) (inGenerating : E generator generating) : EdgeSpec E composed generator zero := by
    have generatorIn := generatingSub generator inGenerating
    have opInfo := (realize_mapsTo E ![op, vectors, vectors] 0 1 2).mp opLinear.1
    obtain ⟨out, outEdge, _⟩ := ((realize_functionOn E ![op, vectors] 0 1).mp opInfo.1).2 generator generatorIn
    exact (composedSpec generator zero).mpr ⟨generatorIn, out, outEdge, kills i op generator hi opEdge inGenerating out outEdge⟩
  have maskedOutIn := ((coeffSpec maskedOut maskedOutGraph).mp maskedGraphEdge).1
  have refOutIn := ((coeffSpec refOut refOutGraph).mp refGraphEdge).1
  have projectionInfo := (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionLinear.1
  obtain ⟨maskedProjection, maskedProjectionEdge, _⟩ :=
    ((realize_functionOn E ![projection, vectors] 0 1).mp projectionInfo.1).2 maskedOut maskedOutIn
  obtain ⟨refProjection, refProjectionEdge, _⟩ :=
    ((realize_functionOn E ![projection, vectors] 0 1).mp projectionInfo.1).2 refOut refOutIn
  have maskedComposed := (composedSpec projected maskedProjection).mpr ⟨projectedIn, maskedOut, maskedOutEdge, maskedProjectionEdge⟩
  have refComposed := (composedSpec original refProjection).mpr ⟨originalIn, refOut, refOutEdge, refProjectionEdge⟩
  have same := linearMap_agrees_on_spanned_difference E model omegaSpec field space setup composedLinear composedKills
    projectedIn remainderIn sum remainderSpan refComposed maskedComposed
  subst refProjection
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have graphIn := coeffInfo.2 maskedOut maskedOutGraph maskedOutIn maskedGraphEdge
  have graphMap := ((finiteSpec maskedOutGraph).mp graphIn).1
  have bInBasis := edge_mem_domain E ((realize_mapsTo E ![maskedOutGraph, basis, scalars] 0 1 2).mp graphMap).1 maskedCoeff
  exact selectedCoefficients_eq_of_projection_equality E projectionLinear finiteSpec coeffMap projectionLaw
    maskedOutIn maskedGraphEdge refGraphEdge maskedProjectionEdge refProjectionEdge bInBasis bSelected maskedCoeff refCoeff



end OAI.PartitionConsistency.InternalSourceCompressionSpan

end

/- InternalSourceProjectionKernel · Frederico Cançado, CC BY 4.0. -/
section

/-! No incoming support edges force projected operators to kill omitted generators. -/

namespace OAI.PartitionConsistency.InternalSourceProjectionKernel

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalProjectedEigenCompression InternalLinearSpan InternalSourceCompressionSpan InternalCompressedCharacters

variable {M : Type*} (E : M → M → Prop)

/-- If nonzero coordinates of an operator image give graph edges, and no
edge enters the selected set from the omitted generators, the selected
coordinate projection kills every omitted generator image. -/
theorem projected_operator_kills_omitted (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap projection d generating supports edges : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (projectionLinear : LinearMapSpec E scalars vectors add action projection)
    (projectionLaw : ∀ vector output original masked, EdgeSpec E projection vector output →
      EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap output masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b d ∧ EdgeSpec E original b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (generatingSub : ∀ b, E b generating → E b vectors)
    (supportsOn : Realize E ![supports, vectors] (functionOn 0 1))
    (supportsSpec : ∀ vector support, EdgeSpec E supports vector support ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph support)
    (edgeOfSupport : ∀ i op b out support c, E i indices → EdgeSpec E family i op → E b generating →
      EdgeSpec E op b out → EdgeSpec E supports out support → E c support → E c d → EdgeSpec E edges b c)
    (noIncoming : ∀ b c, E b generating → E c d → ¬ EdgeSpec E edges b c) :
    ∀ i op b, E i indices → EdgeSpec E family i op → E b generating →
      ∀ out, EdgeSpec E op b out → EdgeSpec E projection out zero := by
  intro i op b hi opEdge bIn out opOutput
  have bVector := generatingSub b bIn
  have opInfo := (realize_mapsTo E ![op, vectors, vectors] 0 1 2).mp (familyLinear i op hi opEdge).1
  have outIn := opInfo.2 b out bVector opOutput
  obtain ⟨support, supportEdge, _⟩ := ((realize_functionOn E ![supports, vectors] 0 1).mp supportsOn).2 out outIn
  obtain ⟨_, graph, graphEdge, supportSpec⟩ := (supportsSpec out support).mp supportEdge
  have disjoint (c : M) (cIn : E c support) : ¬ E c d := by
    intro cSelected
    exact noIncoming b c bIn cSelected (edgeOfSupport i op b out support c hi opEdge bIn opOutput supportEdge cIn cSelected)
  have projectionInfo := (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionLinear.1
  obtain ⟨result, resultEdge, _⟩ := ((realize_functionOn E ![projection, vectors] 0 1).mp projectionInfo.1).2 out outIn
  have resultZero := mask_kills_of_disjoint_support E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    projectionLinear projectionLaw outIn graphEdge supportSpec disjoint resultEdge
  exact resultZero ▸ resultEdge

theorem compressedCharacter_of_noIncoming_with_spanned_omission (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap projection d character
      original originalGraph projected projectedGraph remainder generating supports edges : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (projectionLinear : LinearMapSpec E scalars vectors add action projection)
    (projectionLaw : ∀ vector output originalCoeffs masked, EdgeSpec E projection vector output →
      EdgeSpec E coefficientMap vector originalCoeffs → EdgeSpec E coefficientMap output masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b d ∧ EdgeSpec E originalCoeffs b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (originalIn : E original vectors) (originalEdge : EdgeSpec E coefficientMap original originalGraph)
    (projectedIn : E projected vectors) (projectedEdge : EdgeSpec E coefficientMap projected projectedGraph)
    (projectionEdge : EdgeSpec E projection original projected)
    (remainderIn : E remainder vectors) (sum : StepValue E add projected remainder original)
    (remainderSpan : Spanned E w scalars vectors generating zero alphabet eval remainder)
    (generatingSub : ∀ b, E b generating → E b vectors)
    (selectedNonzero : ∃ b a, E b basis ∧ E b d ∧ EdgeSpec E originalGraph b a ∧ a ≠ scalarZero)
    (eigen : ∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op original output →
      (E i character → output = original) ∧ (¬ E i character → output = zero))
    (supportsOn : Realize E ![supports, vectors] (functionOn 0 1))
    (supportsSpec : ∀ vector support, EdgeSpec E supports vector support ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph support)
    (edgeOfSupport : ∀ i op b out support c, E i indices → EdgeSpec E family i op → E b generating →
      EdgeSpec E op b out → EdgeSpec E supports out support → E c support → E c d → EdgeSpec E edges b c)
    (noIncoming : ∀ b c, E b generating → E c d → ¬ EdgeSpec E edges b c) :
    CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  have kills := projected_operator_kills_omitted E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    projectionLinear projectionLaw familyLinear generatingSub supportsOn supportsSpec edgeOfSupport noIncoming
  exact compressedCharacter_of_spanned_omission E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    projectionLinear projectionLaw familyLinear originalIn originalEdge projectedIn projectedEdge projectionEdge
    remainderIn sum remainderSpan generatingSub selectedNonzero eigen kills





end OAI.PartitionConsistency.InternalSourceProjectionKernel

end

/- InternalSourceCompressionComplete · Frederico Cançado, CC BY 4.0. -/
section

/-! Source-component compression with the omitted part constructed internally. -/

namespace OAI.PartitionConsistency.InternalSourceCompressionComplete

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalBasisLinearProjection InternalPointwiseOperations InternalBasisMaskSplit
open InternalSourceProjectionKernel InternalCompressedCharacters InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

/-- A nonempty selected part of an eigenvector's basis support yields its
compressed character when no support edge enters that part from the omitted
support. Both coordinate masks and the omitted finite-span remainder are
constructed inside the model. -/
theorem compressedCharacter_of_noIncoming (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap supports edges
      original originalGraph support selected character : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ s, Realize E ![s] finiteFormula ∧ SupportSpec E basis scalarZero g s)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (originalIn : E original vectors) (originalEdge : EdgeSpec E coefficientMap original originalGraph)
    (supportSpec : SupportSpec E basis scalarZero originalGraph support)
    (selectedSub : ∀ b, E b selected → E b support) (selectedHas : ∃ b, E b selected)
    (eigen : ∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op original output →
      (E i character → output = original) ∧ (¬ E i character → output = zero))
    (supportsOn : Realize E ![supports, vectors] (functionOn 0 1))
    (supportsSpec : ∀ vector s, EdgeSpec E supports vector s ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph s)
    (edgeOfSupport : ∀ i op b out s c, E i indices → EdgeSpec E family i op →
      E b support → ¬ E b selected → EdgeSpec E op b out → EdgeSpec E supports out s →
      E c s → E c selected → EdgeSpec E edges b c)
    (noIncoming : ∀ b c, E b support → ¬ E b selected → E c selected → ¬ EdgeSpec E edges b c) :
    CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap selected character := by
  let outsideFormula : Formula 2 := (Formula.mem 1 0).neg
  obtain ⟨outside, outsideRaw⟩ := (realize_separation E outsideFormula).mp
    (model _ (IsZFAxiom.separation outsideFormula)) ![selected] support
  have outsideSpec (b : M) : E b outside ↔ E b support ∧ ¬ E b selected := by
    simpa [outsideFormula, Realize] using outsideRaw b
  have coeffOn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap).1
  obtain ⟨_, pCoeff, projection, _, pInj, pCoeffSpec, projectionLinear, projectionLaw, _⟩ :=
    exists_basisLinearProjection E model omegaSpec field space setup basisSpec (selected := selected)
  have pOn := ((realize_mapsTo E ![pCoeff, vectors, _] 0 1 2).mp
    ((realize_injection E ![pCoeff, vectors, _] 0 1 2).mp pInj).1).1
  have pSame : pCoeff = coefficientMap := graph_eq_of_edges E model pOn coeffOn
    (fun v g => (pCoeffSpec v g).trans (coeffSpec v g).symm)
  subst pCoeff
  obtain ⟨_, qCoeff, remainderProjection, _, qInj, qCoeffSpec, remainderLinear, remainderLaw, _⟩ :=
    exists_basisLinearProjection E model omegaSpec field space setup basisSpec (selected := outside)
  have qOn := ((realize_mapsTo E ![qCoeff, vectors, _] 0 1 2).mp
    ((realize_injection E ![qCoeff, vectors, _] 0 1 2).mp qInj).1).1
  have qSame : qCoeff = coefficientMap := graph_eq_of_edges E model qOn coeffOn
    (fun v g => (qCoeffSpec v g).trans (coeffSpec v g).symm)
  subst qCoeff
  obtain ⟨projected, projectedGraph, remainder, remainderGraph, projectedIn, remainderIn, projectionEdge,
    projectedEdge, _, _, sum, remainderSpan⟩ :=
      basisMasks_split_supported_vector E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
        projectionLinear projectionLaw remainderLinear remainderLaw originalIn originalEdge supportSpec outsideSpec
  have outsideSub (b : M) (bIn : E b outside) : E b vectors :=
    basisSpec.1 b ((supportSpec b).mp ((outsideSpec b).mp bIn).1).1
  obtain ⟨center, centerIn⟩ := selectedHas
  obtain ⟨centerBasis, a, coefficient, nonzero⟩ := (supportSpec center).mp (selectedSub center centerIn)
  have selectedNonzero : ∃ b a, E b basis ∧ E b selected ∧ EdgeSpec E originalGraph b a ∧ a ≠ scalarZero :=
    ⟨center, a, centerBasis, centerIn, coefficient, nonzero⟩
  have supportEdge (i op b out s c : M) (hi : E i indices) (opEdge : EdgeSpec E family i op)
      (bIn : E b outside) (outEdge : EdgeSpec E op b out) (supportEdge : EdgeSpec E supports out s)
      (cIn : E c s) (cSelected : E c selected) : EdgeSpec E edges b c :=
    edgeOfSupport i op b out s c hi opEdge ((outsideSpec b).mp bIn).1 ((outsideSpec b).mp bIn).2
      outEdge supportEdge cIn cSelected
  have noIncomingOutside (b c : M) (bIn : E b outside) (cIn : E c selected) : ¬ EdgeSpec E edges b c :=
    noIncoming b c ((outsideSpec b).mp bIn).1 ((outsideSpec b).mp bIn).2 cIn
  exact compressedCharacter_of_noIncoming_with_spanned_omission E model omegaSpec field space setup basisSpec finiteSpec
    coeffMap coeffSpec projectionLinear projectionLaw familyLinear originalIn originalEdge projectedIn projectedEdge
    projectionEdge remainderIn sum remainderSpan outsideSub selectedNonzero eigen supportsOn supportsSpec supportEdge noIncomingOutside



end OAI.PartitionConsistency.InternalSourceCompressionComplete

end

/- InternalSupportAdjacency · Frederico Cançado, CC BY 4.0. -/
section

/-! The directed graph induced by labeled support transitions on a subset. -/

namespace OAI.PartitionConsistency.InternalSupportAdjacency

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def supportEdgeMember : Formula 3 :=
  .ex (.ex (.ex (.ex (.ex ((orderedPair 2 3 4).conj ((Formula.mem 5 0).conj
    ((orderedPair 6 5 3).conj ((edge 1 6 7).conj (Formula.mem 4 7)))))))))

theorem realize_supportEdgeMember (labels transitions pair : M) :
    Realize E (Fin.snoc ![labels, transitions] pair) supportEdgeMember ↔
      ∃ x y label input out, OrderedPairSpec E pair x y ∧ E label labels ∧
        OrderedPairSpec E input label x ∧ EdgeSpec E transitions input out ∧ E y out := by
  simp [supportEdgeMember, Realize, realize_orderedPair, realize_edge]

/-- Restrict the union of all labeled transition edges to a vertex set. -/
theorem exists_supportAdjacency (model : Models E ZF) (vertices labels transitions : M) :
    ∃ edges, ∀ x y, EdgeSpec E edges x y ↔ E x vertices ∧ E y vertices ∧
      ∃ label input out, E label labels ∧ OrderedPairSpec E input label x ∧
        EdgeSpec E transitions input out ∧ E y out := by
  obtain ⟨square, squareSpec⟩ := exists_cartesian E model vertices vertices
  obtain ⟨edges, raw⟩ := (realize_separation E supportEdgeMember).mp
    (model _ (IsZFAxiom.separation supportEdgeMember)) ![labels, transitions] square
  have member (pair : M) : E pair edges ↔ E pair square ∧
      ∃ x y label input out, OrderedPairSpec E pair x y ∧ E label labels ∧
        OrderedPairSpec E input label x ∧ EdgeSpec E transitions input out ∧ E y out :=
    (raw pair).trans (and_congr_right fun _ => realize_supportEdgeMember E labels transitions pair)
  refine ⟨edges, fun x y => ?_⟩
  constructor
  · rintro ⟨p, hp, pair⟩
    obtain ⟨squareIn, u, v, label, input, out, otherPair, labelIn, inputPair, transition, outIn⟩ := (member p).mp hp
    obtain ⟨eqX, eqY⟩ := orderedPair_injective E otherPair pair
    subst u
    subst v
    obtain ⟨u, v, uIn, vIn, cartPair⟩ := ((realize_cartesian E ![square, vertices, vertices] 0 1 2).mp squareSpec p).mp squareIn
    obtain ⟨eqU, eqV⟩ := orderedPair_injective E cartPair pair
    subst u
    subst v
    exact ⟨uIn, vIn, label, input, out, labelIn, inputPair, transition, outIn⟩
  · rintro ⟨xIn, yIn, label, input, out, labelIn, inputPair, transition, outIn⟩
    obtain ⟨p, pair⟩ := orderedPair_exists E model x y
    exact ⟨p, (member p).mpr ⟨((realize_cartesian E ![square, vertices, vertices] 0 1 2).mp squareSpec p).mpr
      ⟨x, y, xIn, yIn, pair⟩, x, y, label, input, out, pair, labelIn, inputPair, transition, outIn⟩, pair⟩



end OAI.PartitionConsistency.InternalSupportAdjacency

end

/- InternalFiniteGraphReachability · Frederico Cançado, CC BY 4.0. -/
section

/-! Internal graph reachability as membership in every closed subset. -/

namespace OAI.PartitionConsistency.InternalFiniteGraphReachability

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- The least reachability relation, defined by closed subsets of the vertex set. -/
def Reach (vertices edges start finish : M) : Prop :=
  E start vertices ∧ E finish vertices ∧ ∀ closed,
    (∀ x, E x closed → E x vertices) → E start closed →
    (∀ x y, E x closed → E y vertices → EdgeSpec E edges x y → E y closed) → E finish closed

def graphReach {n : ℕ} (vertices edges start finish : Fin n) : Formula n :=
  let closed : Formula 5 := .all (.all ((Formula.mem 5 4).imp ((Formula.mem 6 0).imp
    ((edge 1 5 6).imp (Formula.mem 6 4)))))
  let body : Formula 4 := (Formula.mem 2 0).conj ((Formula.mem 3 0).conj
    (.all ((subset 4 0).imp ((Formula.mem 2 4).imp (closed.imp (Formula.mem 3 4))))))
  rename ![vertices, edges, start, finish] body

theorem realize_graphReach {n : ℕ} (env : Fin n → M) (vertices edges start finish : Fin n) :
    Realize E env (graphReach vertices edges start finish) ↔ Reach E (env vertices) (env edges) (env start) (env finish) := by
  simp [graphReach, Reach, Realize, realize_rename, realize_subset, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred]

/-- Reflexivity, adjacency and transitivity hold in every ZF model. -/
theorem reach_refl {vertices edges x : M} (hx : E x vertices) : Reach E vertices edges x x := by
  exact ⟨hx, hx, fun _ _ member _ => member⟩

theorem reach_edge {vertices edges x y : M} (hx : E x vertices) (hy : E y vertices)
    (edge : EdgeSpec E edges x y) : Reach E vertices edges x y := by
  exact ⟨hx, hy, fun _ _ member closed => closed x y member hy edge⟩

theorem reach_trans {vertices edges x y z : M}
    (xy : Reach E vertices edges x y) (yz : Reach E vertices edges y z) : Reach E vertices edges x z := by
  refine ⟨xy.1, yz.2.1, ?_⟩
  intro closed sub xIn closedStep
  exact yz.2.2 closed sub (xy.2.2 closed sub xIn closedStep) closedStep

def reachPair : Formula 3 :=
  .ex (.ex ((orderedPair 2 3 4).conj (graphReach 0 1 3 4)))

private theorem realize_reachPair (vertices edges pair : M) :
    Realize E (Fin.snoc ![vertices, edges] pair) reachPair ↔
      ∃ start finish, OrderedPairSpec E pair start finish ∧ Reach E vertices edges start finish := by
  simp [reachPair, Realize, realize_orderedPair, realize_graphReach]

/-- Separation collects reachability into one internal binary relation. -/
theorem exists_reachGraph (model : Models E ZF) (vertices edges : M) :
    ∃ reach, ∀ x y, EdgeSpec E reach x y ↔ Reach E vertices edges x y := by
  obtain ⟨square, squareSpec⟩ := exists_cartesian E model vertices vertices
  obtain ⟨reach, spec⟩ := (realize_separation E reachPair).mp
    (model _ (IsZFAxiom.separation reachPair)) ![vertices, edges] square
  have member (p : M) : E p reach ↔ E p square ∧
      ∃ x y, OrderedPairSpec E p x y ∧ Reach E vertices edges x y :=
    (spec p).trans (and_congr_right fun _ => realize_reachPair E vertices edges p)
  refine ⟨reach, fun x y => ?_⟩
  constructor
  · rintro ⟨p, hp, pair⟩
    obtain ⟨_, u, v, pair', reachUV⟩ := (member p).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' pair
    exact reachUV
  · intro h
    obtain ⟨p, pair⟩ := orderedPair_exists E model x y
    exact ⟨p, (member p).mpr ⟨((realize_cartesian E ![square, vertices, vertices] 0 1 2).mp squareSpec p).mpr
      ⟨x, y, h.1, h.2.1, pair⟩, x, y, pair, h⟩, pair⟩

/-- A source-component vertex can reach every vertex that reaches it. -/
def SourceVertex (vertices edges x : M) : Prop :=
  E x vertices ∧ ∀ y, E y vertices → Reach E vertices edges y x → Reach E vertices edges x y

def sourceVertex {n : ℕ} (vertices edges x : Fin n) : Formula n :=
  rename ![vertices, edges, x] ((Formula.mem 2 0).conj
    (.all ((Formula.mem 3 0).imp ((graphReach 0 1 3 2).imp (graphReach 0 1 2 3)))) : Formula 3)

theorem realize_sourceVertex {n : ℕ} (env : Fin n → M) (vertices edges x : Fin n) :
    Realize E env (sourceVertex vertices edges x) ↔ SourceVertex E (env vertices) (env edges) (env x) := by
  simp [sourceVertex, SourceVertex, Realize, realize_rename, realize_graphReach, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred]

/-- Source-component membership is stable along predecessors of a source. -/
theorem source_of_reach {vertices edges u v : M} (source : SourceVertex E vertices edges v)
    (uIn : E u vertices) (uv : Reach E vertices edges u v) : SourceVertex E vertices edges u := by
  refine ⟨uIn, ?_⟩
  intro z zIn zu
  exact reach_trans E uv (source.2 z zIn (reach_trans E zu uv))

/-- A predecessor of a source component is reachable back from it. -/
theorem source_predecessor {vertices edges u v z : M} (source : SourceVertex E vertices edges v)
    (uIn : E u vertices) (zIn : E z vertices) (zu : EdgeSpec E edges z u)
    (uv : Reach E vertices edges u v) : Reach E vertices edges z v ∧ Reach E vertices edges v z := by
  have zv := reach_trans E (reach_edge E zIn uIn zu) uv
  exact ⟨zv, source.2 z zIn zv⟩

/-- Separation forms the union of all source strongly connected components. -/
theorem exists_sourceVertices (model : Models E ZF) (vertices edges : M) :
    ∃ source, ∀ x, E x source ↔ SourceVertex E vertices edges x := by
  obtain ⟨source, spec⟩ := (realize_separation E (sourceVertex 0 1 2)).mp
    (model _ (IsZFAxiom.separation (sourceVertex 0 1 2))) ![vertices, edges] vertices
  refine ⟨source, fun x => (spec x).trans ?_⟩
  have meaning : Realize E (Fin.snoc ![vertices, edges] x) (sourceVertex 0 1 2) ↔ SourceVertex E vertices edges x :=
    realize_sourceVertex E (Fin.snoc ![vertices, edges] x) 0 1 2
  rw [meaning]
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩











end OAI.PartitionConsistency.InternalFiniteGraphReachability

end

/- InternalFiniteGraphAncestors · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniform finite-ordinal codes for graph ancestor sets. -/

namespace OAI.PartitionConsistency.InternalFiniteGraphAncestors

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def ancestorIndex : Formula 4 :=
  .ex ((edge 0 3 4).conj (edge 1 4 2))

private theorem realize_ancestorIndex (enumeration reach vertex i : M) :
    Realize E (Fin.snoc ![enumeration, reach, vertex] i) ancestorIndex ↔
      ∃ x, EdgeSpec E enumeration i x ∧ EdgeSpec E reach x vertex := by
  simp [ancestorIndex, Realize, realize_edge]

def ancestorValue : Formula 5 :=
  .all ((Formula.mem 5 4).iff ((Formula.mem 5 2).conj
    (rename ![0, 1, 3, 5] ancestorIndex)))

private theorem realize_ancestorValue (enumeration reach n vertex code : M) :
    Realize E (Fin.snoc (Fin.snoc ![enumeration, reach, n] vertex) code) ancestorValue ↔
      ∀ i, E i code ↔ E i n ∧ ∃ x, EdgeSpec E enumeration i x ∧ EdgeSpec E reach x vertex := by
  have env (i : M) : ![enumeration, reach, n, vertex, code, i] ∘ ![0, 1, 3, 5] =
      Fin.snoc ![enumeration, reach, vertex] i := by
    funext k; fin_cases k <;> rfl
  have atIndex (i : M) : Realize E ![enumeration, reach, vertex, i] ancestorIndex ↔
      ∃ x, EdgeSpec E enumeration i x ∧ EdgeSpec E reach x vertex := by
    simpa [Fin.snoc, Fin.castLT, Fin.castPred] using realize_ancestorIndex E enumeration reach vertex i
  simp [ancestorValue, Realize, realize_rename, env, atIndex, Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- Replacement collects, for every vertex, the set of ordinal indices of
vertices that reach it. -/
theorem exists_ancestorCodeGraph (model : Models E ZF) (vertices n enumeration reach : M) :
    ∃ codes, Realize E ![codes, vertices] (functionOn 0 1) ∧
      ∀ vertex code, EdgeSpec E codes vertex code ↔ E vertex vertices ∧ ∀ i,
        E i code ↔ E i n ∧ ∃ x, EdgeSpec E enumeration i x ∧ EdgeSpec E reach x vertex := by
  have total (vertex : M) (_ : E vertex vertices) : ∃! code,
      Realize E (Fin.snoc (Fin.snoc ![enumeration, reach, n] vertex) code) ancestorValue := by
    obtain ⟨code, spec⟩ := (realize_separation E ancestorIndex).mp
      (model _ (IsZFAxiom.separation ancestorIndex)) ![enumeration, reach, vertex] n
    have codeSpec (i : M) : E i code ↔ E i n ∧ ∃ x, EdgeSpec E enumeration i x ∧ EdgeSpec E reach x vertex :=
      (spec i).trans (and_congr_right fun _ => realize_ancestorIndex E enumeration reach vertex i)
    refine ⟨code, (realize_ancestorValue E enumeration reach n vertex code).mpr codeSpec, ?_⟩
    intro other h
    have otherSpec := (realize_ancestorValue E enumeration reach n vertex other).mp h
    exact model_extensionality E model fun i => (otherSpec i).trans (codeSpec i).symm
  obtain ⟨codes, on, edges⟩ := exists_functionGraph E model ancestorValue ![enumeration, reach, n] vertices total
  exact ⟨codes, on, fun vertex code => (realize_edge E ![codes, vertex, code] 0 1 2).symm.trans
    ((edges vertex code).trans (and_congr_right fun _ => realize_ancestorValue E enumeration reach n vertex code))⟩



end OAI.PartitionConsistency.InternalFiniteGraphAncestors

end

/- InternalFiniteGraphSource · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite directed graphs have source strongly connected components. -/

namespace OAI.PartitionConsistency.InternalFiniteGraphSource

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalFiniteSets InternalFiniteRanges InternalFiniteGraphReachability InternalFiniteGraphAncestors
open InternalOrdinalBounds InternalOmegaBounds InternalSubsetLexOrder InternalFiniteLinearOrder

variable {M : Type*} (E : M → M → Prop)

/-- Any internally finite nonempty directed graph has a source-component
vertex. No choice of a graph vertex or component is needed in the model. -/
theorem finite_graph_has_source (model : Models E ZF) {vertices edges : M}
    (finite : Realize E ![vertices] finiteFormula) (inhabited : ∃ v, E v vertices) :
    ∃ v, SourceVertex E vertices edges v := by
  obtain ⟨w, omegaSpec, n, nIn, enumeration, enumerationInj, enumerationSurj⟩ :=
    (realize_finiteFormula E vertices).mp finite
  have ordN := ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) nIn
  have enumMap := (realize_mapsTo E ![enumeration, n, vertices] 0 1 2).mp
    ((realize_injection E ![enumeration, n, vertices] 0 1 2).mp enumerationInj).1
  have enumValues := ((realize_functionOn E ![enumeration, n] 0 1).mp enumMap.1).2
  have enumOnto := (realize_surjection E ![enumeration, n, vertices] 0 1 2).mp enumerationSurj
  obtain ⟨reach, reachSpec⟩ := exists_reachGraph E model vertices edges
  obtain ⟨codes, codesOn, codesSpec⟩ := exists_ancestorCodeGraph E model vertices n enumeration reach
  have codeValues := ((realize_functionOn E ![codes, vertices] 0 1).mp codesOn).2
  obtain ⟨image, imageSpec⟩ := exists_image E model codesOn (fun _ h => h)
  have imageFinite : Realize E ![image] finiteFormula :=
    finite_image_of_finite_domain E model codesOn finite (fun code => imageSpec code)
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model n
  have imageSub (code : M) (inImage : E code image) : E code power := by
    obtain ⟨v, hv, edge⟩ := (imageSpec code).mp inImage
    exact (powerSpec code).mpr fun i hi => (((codesSpec v code).mp edge).2 i).mp hi |>.1
  obtain ⟨lex, linear, lexSpec⟩ := exists_subsetLexOrder E model ordN powerSpec
  obtain ⟨v0, v0In⟩ := inhabited
  obtain ⟨code0, code0Edge, _⟩ := codeValues v0 v0In
  have imageHas : ∃ code, E code image := ⟨code0, (imageSpec code0).mpr ⟨v0, v0In, code0Edge⟩⟩
  obtain ⟨least, ⟨leastIn, minimal⟩, _⟩ := finite_set_has_unique_least E model imageFinite imageSub linear imageHas
  obtain ⟨v, vIn, vCode⟩ := (imageSpec least).mp leastIn
  refine ⟨v, vIn, ?_⟩
  intro u uIn uv
  by_contra notVU
  obtain ⟨other, uCode, _⟩ := codeValues u uIn
  have otherIn := (imageSpec other).mpr ⟨u, uIn, uCode⟩
  have otherSubLeast (i : M) (hi : E i other) : E i least := by
    obtain ⟨inN, x, xi, xu⟩ := (((codesSpec u other).mp uCode).2 i).mp hi
    have xv := reach_trans E ((reachSpec x u).mp xu) uv
    exact (((codesSpec v least).mp vCode).2 i).mpr ⟨inN, x, xi, (reachSpec x v).mpr xv⟩
  obtain ⟨vIndex, vIndexIn, vIndexEdge⟩ := enumOnto.2 v vIn
  have indexLeast : E vIndex least := (((codesSpec v least).mp vCode).2 vIndex).mpr
    ⟨vIndexIn, v, vIndexEdge, (reachSpec v v).mpr (reach_refl E vIn)⟩
  have indexNotOther : ¬ E vIndex other := by
    intro indexOther
    obtain ⟨_, x, xEdge, xu⟩ := (((codesSpec u other).mp uCode).2 vIndex).mp indexOther
    obtain ⟨_, _, unique⟩ := enumValues vIndex vIndexIn
    have same := (unique x xEdge).trans (unique v vIndexEdge).symm
    subst x
    exact notVU ((reachSpec v u).mp xu)
  have different : other ≠ least := by
    intro same
    exact indexNotOther (same.symm ▸ indexLeast)
  have otherSub := (powerSpec other).mp (imageSub other otherIn)
  have leastSub := (powerSpec least).mp (imageSub least leastIn)
  obtain ⟨i, _, difference, before⟩ := least_disagreement E model ordN otherSub leastSub different
  have leastOnly : E i least ∧ ¬ E i other := by
    rcases difference with ⟨inOther, notLeast⟩ | h
    · exact (notLeast (otherSubLeast i inOther)).elim
    · exact h
  have lower : EdgeSpec E lex other least := (lexSpec other least (imageSub other otherIn) (imageSub least leastIn)).mpr
    ⟨i, leastOnly.1, leastOnly.2, before⟩
  rcases minimal other otherIn with equal | higher
  · exact different equal
  · exact linear.1 other (imageSub other otherIn)
      (linear.2.1 other least other (imageSub other otherIn) (imageSub least leastIn) (imageSub other otherIn) lower higher)

def componentMember : Formula 4 :=
  (graphReach 0 1 2 3).conj (graphReach 0 1 3 2)

private theorem realize_componentMember (vertices edges center x : M) :
    Realize E (Fin.snoc ![vertices, edges, center] x) componentMember ↔
      Reach E vertices edges center x ∧ Reach E vertices edges x center := by
  simp [componentMember, Realize, realize_graphReach]

/-- The union of source components is a canonical nonempty finite block.
Each of its points lies in a finite component closed under incoming edges
from the original vertex set. -/
theorem exists_sourceBlock (model : Models E ZF) {vertices edges : M}
    (finite : Realize E ![vertices] finiteFormula) (inhabited : ∃ v, E v vertices) :
    ∃ block, Realize E ![block] finiteFormula ∧ (∃ v, E v block) ∧
      (∀ v, E v block ↔ SourceVertex E vertices edges v) ∧
      ∀ center, E center block → ∃ component,
        Realize E ![component] finiteFormula ∧
        (∀ x, E x component ↔ E x vertices ∧ Reach E vertices edges center x ∧ Reach E vertices edges x center) ∧
        E center component ∧ (∀ x, E x component → E x block) ∧
        (∀ x, E x component → Reach E vertices edges center x) ∧
        (∀ u x, E u vertices → E x component → EdgeSpec E edges u x → E u component) := by
  obtain ⟨block, blockSpec⟩ := exists_sourceVertices E model vertices edges
  have blockFinite := finite_of_subset E model finite fun x hx => ((blockSpec x).mp hx).1
  obtain ⟨v, sourceV⟩ := finite_graph_has_source E model finite inhabited
  refine ⟨block, blockFinite, ⟨v, (blockSpec v).mpr sourceV⟩, blockSpec, ?_⟩
  intro center centerIn
  have source := (blockSpec center).mp centerIn
  obtain ⟨component, componentRaw⟩ := (realize_separation E componentMember).mp
    (model _ (IsZFAxiom.separation componentMember)) ![vertices, edges, center] vertices
  have componentSpec (x : M) : E x component ↔ E x vertices ∧
      Reach E vertices edges center x ∧ Reach E vertices edges x center :=
    (componentRaw x).trans (and_congr_right fun _ => realize_componentMember E vertices edges center x)
  have centerComponent := (componentSpec center).mpr ⟨source.1, reach_refl E source.1, reach_refl E source.1⟩
  refine ⟨component, finite_of_subset E model finite (fun x hx => ((componentSpec x).mp hx).1),
    componentSpec, centerComponent, ?_, ?_, ?_⟩
  · intro x inComponent
    obtain ⟨xIn, _, xc⟩ := (componentSpec x).mp inComponent
    exact (blockSpec x).mpr (source_of_reach E source xIn xc)
  · intro x inComponent
    exact ((componentSpec x).mp inComponent).2.1
  · intro u x uIn xIn edge
    obtain ⟨xVertex, _, xc⟩ := (componentSpec x).mp xIn
    obtain ⟨uc, cu⟩ := source_predecessor E source xVertex uIn edge xc
    exact (componentSpec u).mpr ⟨uIn, cu, uc⟩




end OAI.PartitionConsistency.InternalFiniteGraphSource

end

/- InternalGraphReachWordPath · Frederico Cançado, CC BY 4.0. -/
section

/-! A finite-graph reachability witness yields a finite labeled word path. -/

namespace OAI.PartitionConsistency.InternalGraphReachWordPath

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalFiniteSets InternalWordCodes InternalWordOperations InternalWordFold InternalWordFoldLaws
open InternalFiniteGraphReachability InternalPointReachabilitySystem

variable {M : Type*} (E : M → M → Prop)

def WordReach (w labels action states initial target : M) : Prop :=
  ∃ code output, WordFold E w labels action states initial code output ∧ E target output

def wordReach {n : ℕ} (w labels action states initial target : Fin n) : Formula n :=
  rename ![w, labels, action, states, initial, target]
    (.ex (.ex ((wordFold 0 1 2 3 4 6 7).conj (Formula.mem 5 7))) : Formula 6)

theorem realize_wordReach {n : ℕ} (env : Fin n → M) (w labels action states initial target : Fin n) :
    Realize E env (wordReach w labels action states initial target) ↔
      WordReach E (env w) (env labels) (env action) (env states) (env initial) (env target) := by
  simp [wordReach, WordReach, Realize, realize_wordFold, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

private theorem fold_is_word {w labels action states initial code output : M}
    (fold : WordFold E w labels action states initial code output) :
    Realize E ![w, labels, code] (wordCode 0 1 2) := by
  obtain ⟨n, graph, trace, run, codePair, _⟩ := fold
  obtain ⟨n', graph', k, nIn, runPair, wordMap, runSpec⟩ := run
  obtain ⟨sameN, sameGraph⟩ := orderedPair_injective E runPair codePair
  subst n'
  subst graph'
  exact (realize_wordCode E ![w, labels, code] 0 1 2).mpr ⟨n, nIn, graph, wordMap, codePair⟩

/-- If every graph edge is supplied by a labeled transition, graph reachability
implies reachability by a finite word of transition labels. -/
theorem graphReach_has_word (model : Models E ZF)
    {w labels points transitions vertices edges center target : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (system : PointReachabilitySystem E w labels points transitions)
    (verticesSub : ∀ x, E x vertices → E x points)
    (edgeLabels : ∀ x y, E x vertices → E y vertices → EdgeSpec E edges x y →
      ∃ label pair out, E label labels ∧ OrderedPairSpec E pair label x ∧ EdgeSpec E transitions pair out ∧ E y out)
    (reachable : Reach E vertices edges center target) :
    ∃ singleton code output, EdgeSpec E system.singletons center singleton ∧ E code system.words ∧
      WordFold E w labels system.action system.finiteSets singleton code output ∧ E target output := by
  have centerIn := reachable.1
  have singletonInfo := (realize_mapsTo E ![system.singletons, points, system.finiteSets] 0 1 2).mp system.singletonMap
  obtain ⟨singleton, singletonEdge, _⟩ :=
    ((realize_functionOn E ![system.singletons, points] 0 1).mp singletonInfo.1).2 center (verticesSub center centerIn)
  have singletonIn := singletonInfo.2 center singleton (verticesSub center centerIn) singletonEdge
  let pathFormula : Formula 6 := wordReach 0 1 2 3 4 5
  obtain ⟨pathSet, pathRaw⟩ := (realize_separation E pathFormula).mp
    (model _ (IsZFAxiom.separation pathFormula)) ![w, labels, system.action, system.finiteSets, singleton] vertices
  have pathSpec (x : M) : E x pathSet ↔ E x vertices ∧ WordReach E w labels system.action system.finiteSets singleton x :=
    (pathRaw x).trans (and_congr_right fun _ => realize_wordReach E
      (Fin.snoc ![w, labels, system.action, system.finiteSets, singleton] x) 0 1 2 3 4 5)
  obtain ⟨zero, zeroIn, zeroEmpty⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.1
  obtain ⟨emptyGraph, emptyRealize⟩ := model emptySet IsZFAxiom.emptySet
  have graphEmpty := (realize_empty E ![emptyGraph] 0).mp emptyRealize
  have emptyOn : Realize E ![emptyGraph, zero] (functionOn 0 1) :=
    (realize_functionOn E ![emptyGraph, zero] 0 1).mpr
      ⟨fun p hp => (graphEmpty p hp).elim, fun i hi => (zeroEmpty i hi).elim⟩
  have emptyMap : Realize E ![emptyGraph, zero, labels] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![emptyGraph, zero, labels] 0 1 2).mpr
      ⟨emptyOn, fun i x hi _ => (zeroEmpty i hi).elim⟩
  obtain ⟨emptyCode, emptyPair⟩ := orderedPair_exists E model zero emptyGraph
  have emptyWord := (realize_wordCode E ![w, labels, emptyCode] 0 1 2).mpr ⟨zero, zeroIn, emptyGraph, emptyMap, emptyPair⟩
  obtain ⟨emptyOut, ⟨_, emptyFoldRaw⟩, _⟩ :=
    existsUnique_wordFold E model omegaSpec system.actionCart system.actionMap singletonIn emptyWord
  have emptyFold := (realize_wordFold E ![w, labels, system.action, system.finiteSets, singleton, emptyCode, emptyOut] 0 1 2 3 4 5 6).mp emptyFoldRaw
  have emptyResult : emptyOut = singleton := wordFold_empty_value E zeroEmpty emptyPair emptyFold
  have centerSingleton := ((system.singletonEdges center singleton).mp singletonEdge).2 center |>.mpr rfl
  have centerPath : E center pathSet := (pathSpec center).mpr ⟨centerIn, emptyCode, emptyOut, emptyFold, emptyResult.symm ▸ centerSingleton⟩
  have pathSub (x : M) (hx : E x pathSet) : E x vertices := ((pathSpec x).mp hx).1
  have closed (x y : M) (xPath : E x pathSet) (yIn : E y vertices) (xy : EdgeSpec E edges x y) : E y pathSet := by
    obtain ⟨xIn, code, output, fold, xOutput⟩ := (pathSpec x).mp xPath
    obtain ⟨label, pair, transition, labelIn, pairSpec, transitionEdge, yTransition⟩ := edgeLabels x y xIn yIn xy
    have word := fold_is_word E fold
    obtain ⟨oldLen, oldGraph, next, nextGraph, appended, oldPair, _, _, nextSpec, _, appendPair, appendMap, appendedWord, appendEdges⟩ :=
      append_wordCode E model omegaSpec word labelIn
    have appendedRel : Realize E ![code, label, appended] (wordAppend 0 1 2) :=
      (realize_wordAppend E ![code, label, appended] 0 1 2).mpr
        ⟨oldLen, oldGraph, next, nextGraph, oldPair, nextSpec, appendPair,
          ((realize_mapsTo E ![nextGraph, next, labels] 0 1 2).mp appendMap).1, appendEdges⟩
    obtain ⟨nextOutput, ⟨_, nextFoldRaw⟩, _⟩ :=
      existsUnique_wordFold E model omegaSpec system.actionCart system.actionMap singletonIn appendedWord
    have nextFold := (realize_wordFold E ![w, labels, system.action, system.finiteSets, singleton, appended, nextOutput] 0 1 2 3 4 5 6).mp nextFoldRaw
    have step := wordFold_append_value E model omegaSpec system.actionCart system.actionMap singletonIn appendedRel fold nextFold
    have yNext := ((system.actionSpec output label nextOutput).mp step).2.2 y |>.mpr
      ⟨x, pair, transition, xOutput, pairSpec, transitionEdge, yTransition⟩
    exact (pathSpec y).mpr ⟨yIn, appended, nextOutput, nextFold, yNext⟩
  have targetPath := reachable.2.2 pathSet pathSub centerPath closed
  obtain ⟨_, code, output, fold, targetIn⟩ := (pathSpec target).mp targetPath
  have codeIn := ((realize_wordCodesSet E ![system.words, w, labels] 0 1 2).mp system.wordsSpec code).mpr
    (fold_is_word E fold)
  exact ⟨singleton, code, output, singletonEdge, codeIn, fold, targetIn⟩




end OAI.PartitionConsistency.InternalGraphReachWordPath

end

/- InternalFiniteWordPathFamily · Frederico Cançado, CC BY 4.0. -/
section

/-! Assemble finitely many word paths into one finite word family. -/

namespace OAI.PartitionConsistency.InternalFiniteWordPathFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalFiniteSets InternalFiniteChoice InternalFiniteRanges InternalFiniteOrdinalTypes InternalWordFold
open InternalPointReachabilitySystem

variable {M : Type*} (E : M → M → Prop)

def chosenWord : Formula 8 :=
  .ex (.ex ((edge 0 6 8).conj ((wordFold 1 2 3 4 5 7 9).conj (Formula.mem 8 9))))

private theorem realize_chosenWord (enumeration w labels action states singleton i code : M) :
    Realize E (Fin.snoc (Fin.snoc ![enumeration, w, labels, action, states, singleton] i) code) chosenWord ↔
      ∃ x output, EdgeSpec E enumeration i x ∧ WordFold E w labels action states singleton code output ∧ E x output := by
  simp [chosenWord, Realize, realize_edge, realize_wordFold]

/-- If each member of an internally finite set is reached by some finite
word, one internally finite word family reaches every member. -/
theorem finite_word_paths_have_family (model : Models E ZF)
    {w labels points transitions center singleton component : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (system : PointReachabilitySystem E w labels points transitions)
    (singletonEdge : EdgeSpec E system.singletons center singleton)
    (componentFinite : Realize E ![component] finiteFormula)
    (paths : ∀ x, E x component → ∃ code output, E code system.words ∧
      WordFold E w labels system.action system.finiteSets singleton code output ∧ E x output) :
    ∃ family pair reached, E family system.wordFamilies ∧ OrderedPairSpec E pair center family ∧
      EdgeSpec E system.pointReach pair reached ∧ ∀ x, E x component → E x reached := by
  obtain ⟨w', hw', n, hn, enumeration, enumInj, enumSurj⟩ := (realize_finiteFormula E component).mp componentFinite
  have sameOmega := omega_unique E model hw' omegaSpec
  subst w'
  have enumMap := (realize_mapsTo E ![enumeration, n, component] 0 1 2).mp
    ((realize_injection E ![enumeration, n, component] 0 1 2).mp enumInj).1
  have enumValues := ((realize_functionOn E ![enumeration, n] 0 1).mp enumMap.1).2
  have enumOnto := (realize_surjection E ![enumeration, n, component] 0 1 2).mp enumSurj
  have candidates (i : M) (hi : E i n) : ∃ code, E code system.words ∧
      Realize E (Fin.snoc (Fin.snoc ![enumeration, w, labels, system.action, system.finiteSets, singleton] i) code) chosenWord := by
    obtain ⟨x, xEdge, _⟩ := enumValues i hi
    have xIn := enumMap.2 i x hi xEdge
    obtain ⟨code, output, codeIn, fold, xOut⟩ := paths x xIn
    exact ⟨code, codeIn, (realize_chosenWord E enumeration w labels system.action system.finiteSets singleton i code).mpr
      ⟨x, output, xEdge, fold, xOut⟩⟩
  obtain ⟨choiceGraph, choiceOn, choiceSpec⟩ := exists_bounded_finiteChoiceGraph E model omegaSpec hn chosenWord
    ![enumeration, w, labels, system.action, system.finiteSets, singleton] candidates
  obtain ⟨inverse, inverseInj, inverseSurj, _⟩ := exists_inverse_bijection E model enumInj enumSurj
  have inverseMap := (realize_mapsTo E ![inverse, component, n] 0 1 2).mp
    ((realize_injection E ![inverse, component, n] 0 1 2).mp inverseInj).1
  have inverseOnto := (realize_surjection E ![inverse, component, n] 0 1 2).mp inverseSurj
  have nFinite : Realize E ![n] finiteFormula := finite_image_of_finite_domain E model inverseMap.1 componentFinite (fun i =>
    ⟨inverseOnto.2 i, fun ⟨x, hx, edge⟩ => inverseMap.2 x i hx edge⟩)
  obtain ⟨family, familySpec⟩ := exists_image E model choiceOn (fun _ h => h)
  have familyFinite := finite_image_of_finite_domain E model choiceOn nFinite (fun code => familySpec code)
  have familySub (code : M) (codeIn : E code family) : E code system.words := by
    obtain ⟨i, hi, edge⟩ := (familySpec code).mp codeIn
    exact (choiceSpec i code hi edge).1
  have familyIn := (system.wordFamilySpec family).mpr ⟨familySub, familyFinite⟩
  have centerIn := ((system.singletonEdges center singleton).mp singletonEdge).1
  obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model center family
  have pairIn := ((realize_cartesian E ![system.pointInputs, points, system.wordFamilies] 0 1 2).mp system.pointCart pair).mpr
    ⟨center, family, centerIn, familyIn, pairSpec⟩
  have pointMap := (realize_mapsTo E ![system.pointReach, system.pointInputs, system.finiteSets] 0 1 2).mp system.pointMap
  obtain ⟨reached, reachEdge, _⟩ := ((realize_functionOn E ![system.pointReach, system.pointInputs] 0 1).mp pointMap.1).2 pair pairIn
  obtain ⟨_, center', family', singleton', reachInput, pairSpec', singletonEdge', inputSpec, reachValue⟩ :=
    (system.pointEdges pair reached).mp reachEdge
  obtain ⟨eqCenter, eqFamily⟩ := orderedPair_injective E pairSpec' pairSpec
  subst center'
  subst family'
  have singletonOn := ((realize_mapsTo E ![system.singletons, points, system.finiteSets] 0 1 2).mp system.singletonMap).1
  obtain ⟨_, _, singletonUnique⟩ := ((realize_functionOn E ![system.singletons, points] 0 1).mp singletonOn).2 center centerIn
  have eqSingleton := (singletonUnique singleton' singletonEdge').trans (singletonUnique singleton singletonEdge).symm
  subst singleton'
  obtain ⟨_, source, family', reachPair, reachedSpec⟩ := (system.reachEdges reachInput reached).mp reachValue
  obtain ⟨eqSource, eqFamily'⟩ := orderedPair_injective E reachPair inputSpec
  subst source
  subst family'
  refine ⟨family, pair, reached, familyIn, pairSpec, reachEdge, ?_⟩
  intro x xIn
  obtain ⟨i, hi, enumEdge⟩ := enumOnto.2 x xIn
  obtain ⟨code, choiceEdge, _⟩ := ((realize_functionOn E ![choiceGraph, n] 0 1).mp choiceOn).2 i hi
  have chosen := (realize_chosenWord E enumeration w labels system.action system.finiteSets singleton i code).mp
    ((choiceSpec i code hi choiceEdge).2)
  obtain ⟨x', output, enumEdge', fold, xOut⟩ := chosen
  obtain ⟨_, _, enumUnique⟩ := enumValues i hi
  have eqX := (enumUnique x' enumEdge').trans (enumUnique x enumEdge).symm
  subst x'
  have codeIn := (choiceSpec i code hi choiceEdge).1
  have codeFamily := (familySpec code).mpr ⟨i, hi, choiceEdge⟩
  obtain ⟨evalInput, evalPair⟩ := orderedPair_exists E model singleton code
  have singletonMap := (realize_mapsTo E ![system.singletons, points, system.finiteSets] 0 1 2).mp system.singletonMap
  have singletonIn := singletonMap.2 center singleton centerIn singletonEdge
  have evalIn := ((realize_cartesian E ![system.evalInputs, system.finiteSets, system.words] 0 1 2).mp system.evalCart evalInput).mpr
    ⟨singleton, code, singletonIn, codeIn, evalPair⟩
  have evalEdge := (system.evalEdges evalInput output).mpr ⟨evalIn, singleton, code, evalPair, fold⟩
  exact (reachedSpec x).mpr ⟨code, evalInput, output, codeFamily, evalPair, evalEdge, xOut⟩



end OAI.PartitionConsistency.InternalFiniteWordPathFamily

end

/- InternalSourceBlockWordFamilies · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite source components lie inside finite word-family reachability sets. -/

namespace OAI.PartitionConsistency.InternalSourceBlockWordFamilies

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalWordFold InternalPointReachabilitySystem InternalFiniteGraphReachability
open InternalFiniteGraphSource InternalGraphReachWordPath InternalFiniteWordPathFamily

variable {M : Type*} (E : M → M → Prop)

/-- A finite set of vertices reachable from one center by labeled edges is
contained in the output for a single internally finite family of words. -/
theorem finite_graph_reach_has_wordFamily (model : Models E ZF)
    {w labels points transitions vertices edges center component : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (system : PointReachabilitySystem E w labels points transitions)
    (verticesSub : ∀ x, E x vertices → E x points)
    (edgeLabels : ∀ x y, E x vertices → E y vertices → EdgeSpec E edges x y →
      ∃ label pair out, E label labels ∧ OrderedPairSpec E pair label x ∧ EdgeSpec E transitions pair out ∧ E y out)
    (centerIn : E center vertices) (componentFinite : Realize E ![component] finiteFormula)
    (reachable : ∀ x, E x component → Reach E vertices edges center x) :
    ∃ family pair reached, E family system.wordFamilies ∧ OrderedPairSpec E pair center family ∧
      EdgeSpec E system.pointReach pair reached ∧ ∀ x, E x component → E x reached := by
  have singletonMap := (realize_mapsTo E ![system.singletons, points, system.finiteSets] 0 1 2).mp system.singletonMap
  have singletonValues := ((realize_functionOn E ![system.singletons, points] 0 1).mp singletonMap.1).2
  obtain ⟨singleton, singletonEdge, unique⟩ := singletonValues center (verticesSub center centerIn)
  apply finite_word_paths_have_family E model omegaSpec system singletonEdge componentFinite
  intro x xIn
  obtain ⟨other, code, output, otherEdge, codeIn, fold, xOutput⟩ :=
    graphReach_has_word E model omegaSpec system verticesSub edgeLabels (reachable x xIn)
  have same := (unique other otherEdge).trans (unique singleton singletonEdge).symm
  subst other
  exact ⟨code, output, codeIn, fold, xOutput⟩

/-- Every point of the finite source block has a finite, nonempty source
component contained in one finite word-family reachable set. -/
theorem exists_sourceBlock_with_wordFamilies (model : Models E ZF)
    {w labels points transitions vertices edges : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (system : PointReachabilitySystem E w labels points transitions)
    (verticesSub : ∀ x, E x vertices → E x points)
    (edgeLabels : ∀ x y, E x vertices → E y vertices → EdgeSpec E edges x y →
      ∃ label pair out, E label labels ∧ OrderedPairSpec E pair label x ∧ EdgeSpec E transitions pair out ∧ E y out)
    (finite : Realize E ![vertices] finiteFormula) (inhabited : ∃ v, E v vertices) :
    ∃ block, Realize E ![block] finiteFormula ∧ (∃ v, E v block) ∧
      (∀ v, E v block ↔ SourceVertex E vertices edges v) ∧
      ∀ center, E center block → ∃ component family pair reached,
        Realize E ![component] finiteFormula ∧ E center component ∧
        (∀ x, E x component → E x block) ∧
        (∀ u x, E u vertices → E x component → EdgeSpec E edges u x → E u component) ∧
        E family system.wordFamilies ∧ OrderedPairSpec E pair center family ∧
        EdgeSpec E system.pointReach pair reached ∧ ∀ x, E x component → E x reached := by
  obtain ⟨block, blockFinite, blockHas, blockSpec, components⟩ := exists_sourceBlock E model finite inhabited
  refine ⟨block, blockFinite, blockHas, blockSpec, ?_⟩
  intro center centerIn
  obtain ⟨component, componentFinite, componentSpec, centerComp, subBlock, reach, incoming⟩ := components center centerIn
  have centerVertex := ((blockSpec center).mp centerIn).1
  obtain ⟨family, pair, reached, familyIn, pairSpec, reachEdge, subReached⟩ :=
    finite_graph_reach_has_wordFamily E model omegaSpec system verticesSub edgeLabels centerVertex componentFinite reach
  exact ⟨component, family, pair, reached, componentFinite, centerComp, subBlock, incoming,
    familyIn, pairSpec, reachEdge, subReached⟩




end OAI.PartitionConsistency.InternalSourceBlockWordFamilies

end

/- InternalSourceCharacterBlock · Frederico Cançado, CC BY 4.0. -/
section

/-! Source blocks of joint eigenvectors yield compressed-character witnesses. -/

namespace OAI.PartitionConsistency.InternalSourceCharacterBlock

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalCompressedCharacters InternalPointReachabilitySystem InternalFiniteGraphReachability
open InternalSourceBlockWordFamilies InternalSupportAdjacency InternalSourceCompressionComplete InternalFiniteSets
open InternalBasisCoefficientGraph InternalCombinationCodeUnique

variable {M : Type*} (E : M → M → Prop)

/-- A represented nonzero vector has a point in its basis support. -/
theorem basisSupport_nonempty_of_nonzero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval vector graph support : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (graphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (supportSpec : SupportSpec E basis scalarZero graph support) (nonzero : vector ≠ zero) :
    ∃ b, E b support := by
  classical
  by_contra empty
  have allZero (b a : M) (edge : EdgeSpec E graph b a) : a = scalarZero := by
    by_contra ne
    have graphOn := (show ∃ code, CombinationGraph E w scalars basis scalarZero alphabet code graph ∧
      WordFold E w alphabet eval vectors zero code vector from graphSpec)
    obtain ⟨code, combGraph, fold⟩ := graphOn
    obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩ := combGraph
    have bIn := InternalWordInduction.edge_mem_domain E assignment.1 edge
    exact empty ⟨b, (supportSpec b).mpr ⟨bIn, a, edge, ne⟩⟩
  obtain ⟨code, combGraph, fold⟩ := graphSpec
  obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩ := combGraph
  have combination : Combination E w scalars basis alphabet code coefficients :=
    ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩
  have tagsMap := ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  exact nonzero ((basis_fold_zero_iff_coefficientAssignment_zero E model omegaSpec field space setup basisSpec
    combination fold coeffMap tagsMap assignment).mpr allZero)



/-- A joint eigenvector with nonempty finite basis support has a canonical
nonempty finite source block. Each point of that block lies in a finite
source component whose compression realizes the character and which is
covered by a finite family of label words. -/
theorem exists_sourceCharacterBlock (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap supports pairSpace transitions
      original originalGraph support character : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ s, Realize E ![s] finiteFormula ∧ SupportSpec E basis scalarZero g s)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (originalIn : E original vectors) (originalEdge : EdgeSpec E coefficientMap original originalGraph)
    (supportSpec : SupportSpec E basis scalarZero originalGraph support)
    (originalNonzero : original ≠ zero)
    (eigen : ∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op original output →
      (E i character → output = original) ∧ (¬ E i character → output = zero))
    (supportsOn : Realize E ![supports, vectors] (functionOn 0 1))
    (supportsSpec : ∀ vector s, EdgeSpec E supports vector s ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph s)
    (pairCart : Realize E ![pairSpace, indices, basis] (cartesian 0 1 2))
    (transitionSpec : ∀ pair s, EdgeSpec E transitions pair s ↔ E pair pairSpace ∧ ∃ i b op vector,
      OrderedPairSpec E pair i b ∧ EdgeSpec E family i op ∧ EdgeSpec E op b vector ∧ EdgeSpec E supports vector s)
    (system : PointReachabilitySystem E w indices basis transitions) :
    ∃ edges block, (∀ x y, EdgeSpec E edges x y ↔ E x support ∧ E y support ∧
      ∃ label input out, E label indices ∧ OrderedPairSpec E input label x ∧
        EdgeSpec E transitions input out ∧ E y out) ∧
      Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
      (∀ b, E b block ↔ SourceVertex E support edges b) ∧
      ∀ center, E center block → ∃ component familyWords pair reached,
        Realize E ![component] finiteFormula ∧ E center component ∧ (∀ b, E b component → E b block) ∧
        E familyWords system.wordFamilies ∧ OrderedPairSpec E pair center familyWords ∧
        EdgeSpec E system.pointReach pair reached ∧ (∀ b, E b component → E b reached) ∧
        CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap component character := by
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have originalGraphIn := coeffInfo.2 original originalGraph originalIn originalEdge
  obtain ⟨_, finiteSupport, finiteSupportProof, finiteSupportSpec⟩ := (finiteSpec originalGraph).mp originalGraphIn
  have sameSupport : finiteSupport = support := model_extensionality E model fun b =>
    (finiteSupportSpec b).trans (supportSpec b).symm
  have supportFinite : Realize E ![support] finiteFormula := sameSupport ▸ finiteSupportProof
  have supportHas := basisSupport_nonempty_of_nonzero E model omegaSpec field space setup basisSpec
    ((coeffSpec original originalGraph).mp originalEdge).2 supportSpec originalNonzero
  have supportSub (b : M) (hb : E b support) : E b basis := ((supportSpec b).mp hb).1
  obtain ⟨edges, edgeSpec⟩ := exists_supportAdjacency E model support indices transitions
  have edgeLabels (x y : M) (hx : E x support) (hy : E y support) (edge : EdgeSpec E edges x y) :
      ∃ label pair out, E label indices ∧ OrderedPairSpec E pair label x ∧ EdgeSpec E transitions pair out ∧ E y out :=
    ((edgeSpec x y).mp edge).2.2
  obtain ⟨block, blockFinite, blockHas, blockSpec, components⟩ :=
    exists_sourceBlock_with_wordFamilies E model omegaSpec system supportSub edgeLabels supportFinite supportHas
  refine ⟨edges, block, edgeSpec, blockFinite, blockHas, blockSpec, ?_⟩
  intro center centerBlock
  obtain ⟨component, familyWords, pair, reached, componentFinite, centerIn, componentBlock, incoming,
    wordsIn, pairSpec, reachEdge, reachedSub⟩ := components center centerBlock
  have componentSub (b : M) (inComponent : E b component) : E b support :=
    ((blockSpec b).mp (componentBlock b inComponent)).1
  have noIncoming (b c : M) (bSupport : E b support) (bOutside : ¬ E b component)
      (cSelected : E c component) : ¬ EdgeSpec E edges b c := by
    intro edge
    exact bOutside (incoming b c bSupport cSelected edge)
  have edgeOfSupport (i op b out s c : M) (hi : E i indices) (opEdge : EdgeSpec E family i op)
      (bSupport : E b support) (bOutside : ¬ E b component) (outEdge : EdgeSpec E op b out)
      (supportEdge : EdgeSpec E supports out s) (cSupport : E c s) (cSelected : E c component) :
      EdgeSpec E edges b c := by
    obtain ⟨input, inputPair⟩ := orderedPair_exists E model i b
    have inputIn := ((realize_cartesian E ![pairSpace, indices, basis] 0 1 2).mp pairCart input).mpr
      ⟨i, b, hi, supportSub b bSupport, inputPair⟩
    have transition := (transitionSpec input s).mpr ⟨inputIn, i, b, op, out, inputPair, opEdge, outEdge, supportEdge⟩
    exact (edgeSpec b c).mpr ⟨bSupport, componentSub c cSelected, i, input, s, hi, inputPair, transition, cSupport⟩
  have compressed := compressedCharacter_of_noIncoming E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    familyLinear originalIn originalEdge supportSpec componentSub ⟨center, centerIn⟩ eigen supportsOn supportsSpec edgeOfSupport noIncoming
  exact ⟨component, familyWords, pair, reached, componentFinite, centerIn, componentBlock,
    wordsIn, pairSpec, reachEdge, reachedSub, compressed⟩



end OAI.PartitionConsistency.InternalSourceCharacterBlock

end

/- InternalLinearKernelDependence · Frederico Cançado, CC BY 4.0. -/
section

/-! Nontrivial kernels from dependent images of independent families. -/

namespace OAI.PartitionConsistency.InternalLinearKernelDependence

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalZeroWordFold InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets
open InternalLinearSpan InternalSubspaceCosets InternalProjectionLinearity InternalLinearMapZero InternalInjectiveLinearImage
open InternalCoordinateTags InternalBasisCoordinates InternalPastBlockProjections InternalGeneratorCombination
open InternalFunctionSpaces InternalProjectedEigenCompression InternalSourceCharacterBlock InternalProjectedLabelFibers
open InternalLinearMapFold InternalLinearSpanAnnihilation

variable {M : Type*} (E : M → M → Prop)

/-- A linear map with no nonzero kernel vector in a span is injective on
that span. -/
theorem linear_injectiveOnSpan_of_trivialKernel (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (trivial : ∀ x, Spanned E w scalars vectors generating zero alphabet eval x → EdgeSpec E operator x zero → x = zero) :
    ∀ x y image, Spanned E w scalars vectors generating zero alphabet eval x →
      Spanned E w scalars vectors generating zero alphabet eval y → EdgeSpec E operator x image →
      EdgeSpec E operator y image → x = y := by
  intro x y image xSpan ySpan xEdge yEdge
  obtain ⟨span, subspace, spanSpec⟩ := exists_linearSpanSubspace E model omegaSpec field space setup generatingSub
  have xCopy := xSpan
  have yCopy := ySpan
  obtain ⟨_, _, _, xFold⟩ := xCopy
  obtain ⟨_, _, _, yFold⟩ := yCopy
  have xIn := wordFold_result_mem E xFold
  have yIn := wordFold_result_mem E yFold
  have xSub := (spanSpec x).mpr ⟨xIn, xSpan⟩
  have ySub := (spanSpec y).mpr ⟨yIn, ySpan⟩
  obtain ⟨negative, negativeSub, yNegative, negativeY⟩ := subspace.inverseClosed y ySub
  have negativeIn := subspace.subset negative negativeSub
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨difference, ⟨differenceIn, differenceStep⟩, _⟩ :=
    existsUnique_stepValue E model cart space.additiveGroup.2.2.1 xIn negativeIn
  have differenceSub := subspace.addClosed x negative difference xSub negativeSub differenceStep
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  have imageIn := opInfo.2 x image xIn xEdge
  obtain ⟨negativeImage, negativeEdge, _⟩ :=
    ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 negative negativeIn
  have negativeImageIn := opInfo.2 negative negativeImage negativeIn negativeEdge
  obtain ⟨differenceImage, differenceEdge, _⟩ :=
    ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 difference differenceIn
  obtain ⟨sum, ⟨_, sumStep⟩, _⟩ :=
    existsUnique_stepValue E model cart space.additiveGroup.2.2.1 imageIn negativeImageIn
  have zeroImage := linearMap_zero E model field space linear
  have sumZero := linear.2.1 y negative zero image negativeImage zero sum yIn negativeIn yNegative
    yEdge negativeEdge zeroImage sumStep
  subst sum
  have differenceZero := linear.2.1 x negative difference image negativeImage differenceImage zero xIn negativeIn
    differenceStep xEdge negativeEdge differenceEdge sumStep
  subst differenceImage
  have differenceEq := trivial difference ((spanSpec difference).mp differenceSub).2 differenceEdge
  subst difference
  have result := space.additiveGroup.2.2.2.1 x negative y zero zero y x xIn negativeIn yIn
    differenceStep negativeY (space.additiveGroup.2.2.2.2.1 y yIn).1 (space.additiveGroup.2.2.2.2.1 x xIn).2
  exact result.symm

/-- If the indexed image of an independent family fails indexed independence,
a nonzero vector in the original span lies in the linear map's kernel. -/
theorem nonzero_kernel_of_dependent_indexed_image (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator theta original projected family : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (projectedMap : Realize E ![projected, theta, vectors] (mapsTo 0 1 2))
    (projectedSpec : ∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
      EdgeSpec E original i u ∧ EdgeSpec E operator u v)
    (familySpec : ∀ v, E v family ↔ ∃ i, E i theta ∧ EdgeSpec E projected i v)
    (dependent : ¬ (Realize E ![projected, theta, vectors] (injection 0 1 2) ∧
      Independent E w scalars vectors family scalarZero zero alphabet eval)) :
    ∃ x, Spanned E w scalars vectors generating zero alphabet eval x ∧ x ≠ zero ∧ EdgeSpec E operator x zero := by
  classical
  by_contra noKernel
  have trivial (x : M) (spanned : Spanned E w scalars vectors generating zero alphabet eval x)
      (edge : EdgeSpec E operator x zero) : x = zero := by
    by_contra ne
    exact noKernel ⟨x, spanned, ne, edge⟩
  have injective := linear_injectiveOnSpan_of_trivialKernel E model omegaSpec field space setup independent.1 linear trivial
  have generatorSpan (v : M) (hv : E v generating) : Spanned E w scalars vectors generating zero alphabet eval v := by
    obtain ⟨_, ⟨code, graph, fold⟩, _, _, _⟩ :=
      generator_has_oneHotCoefficients E model omegaSpec field space setup independent.1 hv
    obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, _⟩ := graph
    exact ⟨code, coefficients, ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩, fold⟩
  obtain ⟨image, imageSpec, imageIndependent⟩ :=
    independent_image_of_injective_on_span E model omegaSpec field space setup independent linear injective
  have sameImage : image = family := model_extensionality E model fun v => by
    rw [imageSpec v, familySpec v]
    constructor
    · rintro ⟨u, hu, uv⟩
      obtain ⟨i, hi, iu⟩ := (generatingSpec u).mp hu
      exact ⟨i, hi, (projectedSpec i v).mpr ⟨hi, u, iu, uv⟩⟩
    · rintro ⟨i, hi, iv⟩
      obtain ⟨_, u, iu, uv⟩ := (projectedSpec i v).mp iv
      exact ⟨u, (generatingSpec u).mpr ⟨i, hi, iu⟩, uv⟩
  have familyIndependent : Independent E w scalars vectors family scalarZero zero alphabet eval := sameImage ▸ imageIndependent
  have originalInfo := (realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj
  have projectedInj : Realize E ![projected, theta, vectors] (injection 0 1 2) := by
    refine (realize_injection E ![projected, theta, vectors] 0 1 2).mpr ⟨projectedMap, ?_⟩
    intro i j value hi hj iv jv
    obtain ⟨_, u, iu, uv⟩ := (projectedSpec i value).mp iv
    obtain ⟨_, v, jv', vv⟩ := (projectedSpec j value).mp jv
    have uIn := (generatingSpec u).mpr ⟨i, hi, iu⟩
    have vIn := (generatingSpec v).mpr ⟨j, hj, jv'⟩
    have equal := injective u v value (generatorSpan u uIn) (generatorSpan v vIn) uv vv
    subst v
    exact originalInfo.2 i j u hi hj iu jv'
  exact dependent ⟨projectedInj, familyIndependent⟩

/-- A linear map fixing the generators fixes every vector in their span. -/
theorem linearMap_fixes_span (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (fixes : ∀ b, E b generating → EdgeSpec E operator b b)
    (spanned : Spanned E w scalars vectors generating zero alphabet eval vector) :
    EdgeSpec E operator vector vector := by
  obtain ⟨code, coefficients, combination, fold⟩ := spanned
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
  have wordOn := ((realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap).1
  have tagsMap := ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  apply linearMap_preserves_alignedFold E model omegaSpec field space setup linear pair pair fold fold
  intro i la lb hi ea eb
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordOn).2 i hi
  have same : lb = la := (unique lb eb).trans (unique la ea).symm
  subst lb
  obtain ⟨scalar, b, letter, _, tag, termEdge, termPair⟩ := terms i hi
  have sameLetter : letter = la := (unique letter termEdge).trans (unique la ea).symm
  subst letter
  have bIn := ((realize_mapsTo E ![tags, n, generating] 0 1 2).mp tagsMap).2 i b hi tag
  exact ⟨scalar, b, b, termPair, termPair, fixes b bIn⟩

/-- A linear family acting by a fixed 0–1 character on generators acts by
the same character on their whole finite span. -/
theorem bitEigen_on_span (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval indices family character vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (eigenGenerators : ∀ i op b, E i indices → EdgeSpec E family i op → E b generating →
      (E i character → EdgeSpec E op b b) ∧ (¬ E i character → EdgeSpec E op b zero))
    (spanned : Spanned E w scalars vectors generating zero alphabet eval vector) :
    ∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op vector output →
      (E i character → output = vector) ∧ (¬ E i character → output = zero) := by
  intro i op output hi edge outputEdge
  have linear := familyLinear i op hi edge
  have vectorIn : E vector vectors := by
    obtain ⟨_, _, _, fold⟩ := spanned
    exact wordFold_result_mem E fold
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![op, vectors] 0 1).mp
    ((realize_mapsTo E ![op, vectors, vectors] 0 1 2).mp linear.1).1).2 vector vectorIn
  constructor
  · intro charIn
    have fixed := linearMap_fixes_span E model omegaSpec field space setup linear
      (fun b hb => (eigenGenerators i op b hi edge hb).1 charIn) spanned
    exact (unique output outputEdge).trans (unique vector fixed).symm
  · intro charOut
    exact linearMap_kills_span E model omegaSpec field space setup linear
      (fun b hb => (eigenGenerators i op b hi edge hb).2 charOut) spanned outputEdge




/-- Given the ordinal nonembedding, an independent original family has a
nonzero spanned vector whose finite basis support misses every earlier block. -/
theorem exists_nonzero_vector_avoiding_pastBlocks (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (disjoint : ∀ i j bi bj c, E i previous → E j previous →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (obstruction : ∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) :
    ∃ vector graph support,
      Spanned E w scalars vectors generating zero alphabet eval vector ∧ vector ≠ zero ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph ∧
      SupportSpec E basis scalarZero graph support ∧ Realize E ![support] finiteFormula ∧
      (∃ b, E b support) ∧
      ∀ j block b, E j previous → EdgeSpec E blocks j block → E b block → ¬ E b support := by
  have originalMap := ((realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj).1
  obtain ⟨selected, finiteSpace, coefficientMap, projection, projected, family, selectedSpec, finiteSpec,
    coeffMap, coeffSpec, linear, law, projectedMap, projectedSpec, familySpec, covered⟩ :=
    exists_pastBlockProjectedFamily E model omegaSpec field space setup basisSpec blocksOn originalMap
  have dependent := no_indexed_independence_of_labelRank_obstruction E model omegaSpec field space setup
    basisSpec finiteSpec coeffMap coeffSpec blocksOn blockFinite blockSub familySpec disjoint covered ordinalTheta obstruction
  obtain ⟨vector, vectorSpan, nonzero, vectorKernel⟩ :=
    nonzero_kernel_of_dependent_indexed_image E model omegaSpec field space setup independent linear originalInj
      generatingSpec projectedMap projectedSpec familySpec dependent
  have vectorIn : E vector vectors := by
    obtain ⟨_, _, _, fold⟩ := vectorSpan
    exact wordFold_result_mem E fold
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have coeffValues := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2
  obtain ⟨graph, graphEdge, _⟩ := coeffValues vector vectorIn
  obtain ⟨zeroGraph, zeroGraphEdge, _⟩ := coeffValues zero space.additiveGroup.1
  have graphSpec := ((coeffSpec vector graph).mp graphEdge).2
  have zeroGraphSpec := ((coeffSpec zero zeroGraph).mp zeroGraphEdge).2
  have graphIn := coeffInfo.2 vector graph vectorIn graphEdge
  obtain ⟨_, support, supportFinite, supportSpec⟩ := (finiteSpec graph).mp graphIn
  have supportNonempty := basisSupport_nonempty_of_nonzero E model omegaSpec field space setup basisSpec graphSpec supportSpec nonzero
  refine ⟨vector, graph, support, vectorSpan, nonzero, graphSpec, supportSpec, supportFinite, supportNonempty, ?_⟩
  intro j block b hj blockEdge inBlock inSupport
  have selectedB := (selectedSpec b).mpr ⟨j, block, hj, blockEdge, inBlock⟩
  obtain ⟨bBasis, a, coefficient, nonzeroCoefficient⟩ := (supportSpec b).mp inSupport
  have maskedEdge := (law vector zero graph zeroGraph vectorKernel graphEdge zeroGraphEdge b a).mpr
    ⟨bBasis, .inl ⟨selectedB, coefficient⟩⟩
  exact nonzeroCoefficient (zeroVector_coefficient_zero E model omegaSpec field space setup basisSpec zeroGraphSpec maskedEdge)

theorem exists_nonzero_bitEigenvector_avoiding_pastBlocks (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original generating indices family character : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (disjoint : ∀ i j bi bj c, E i previous → E j previous →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (obstruction : ∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (eigenGenerators : ∀ i op b, E i indices → EdgeSpec E family i op → E b generating →
      (E i character → EdgeSpec E op b b) ∧ (¬ E i character → EdgeSpec E op b zero)) :
    ∃ vector graph support,
      Spanned E w scalars vectors generating zero alphabet eval vector ∧ vector ≠ zero ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph ∧
      SupportSpec E basis scalarZero graph support ∧ Realize E ![support] finiteFormula ∧
      (∃ b, E b support) ∧
      (∀ j block b, E j previous → EdgeSpec E blocks j block → E b block → ¬ E b support) ∧
      ∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op vector output →
        (E i character → output = vector) ∧ (¬ E i character → output = zero) := by
  obtain ⟨vector, graph, support, span, nonzero, graphSpec, supportSpec, finite, nonempty, avoids⟩ :=
    exists_nonzero_vector_avoiding_pastBlocks E model omegaSpec field space setup basisSpec blocksOn blockFinite
      blockSub disjoint originalInj generatingSpec independent ordinalTheta obstruction
  exact ⟨vector, graph, support, span, nonzero, graphSpec, supportSpec, finite, nonempty, avoids,
    bitEigen_on_span E model omegaSpec field space setup familyLinear eigenGenerators span⟩









end OAI.PartitionConsistency.InternalLinearKernelDependence

end

/- InternalIndependentImageKernel · Frederico Cançado, CC BY 4.0. -/
section

/-! Independent images force a trivial kernel on the generators' span. -/

namespace OAI.PartitionConsistency.InternalIndependentImageKernel

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalLinearBasis InternalFunctionVectorSpace InternalLinearSpan
open InternalIndependentSubsets InternalProjectionLinearity InternalLinearMapLetters InternalBasisNonzero
open InternalOrdinalRecursion InternalCoordinateTags InternalBasisCoordinates InternalIndependentSpanCoordinates InternalBasisSpanSupport InternalFunctionSpaces
open InternalIndependentCoefficientLaws InternalScalarVectorCancellation InternalZeroWordFold InternalLinearMapZero
open InternalBasisCoordinateUniqueness InternalCombinationCodeUnique InternalSubspaceCosets InternalLinearKernelDependence InternalLeastDependentSubset InternalFiniteRankFormula

variable {M : Type*} (E : M → M → Prop)

/-- If a linear map is injective on a generating set and its image is
independent, the map has no nonzero kernel vector in the generators' span. -/
theorem kernel_zero_of_independent_image (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator restricted image vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (restrictedInj : Realize E ![restricted, generating, image] (injection 0 1 2))
    (restrictedSpec : ∀ v u, EdgeSpec E restricted v u ↔ E v generating ∧ EdgeSpec E operator v u)
    (imageIndependent : Independent E w scalars vectors image scalarZero zero alphabet eval)
    (span : Spanned E w scalars vectors generating zero alphabet eval vector)
    (kernel : EdgeSpec E operator vector zero) : vector = zero := by
  have spanCopy := span
  obtain ⟨code, coefficients, combination, fold⟩ := spanCopy
  have combinationCopy := combination
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combinationCopy
  have tagsInfo := (realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj
  have restrictionInfo := (realize_injection E ![restricted, generating, image] 0 1 2).mp restrictedInj
  obtain ⟨mappedTags, mappedTagsMap, mappedTagsSpec⟩ := exists_composition E model tagsInfo.1 restrictionInfo.1
  have mappedTagsInj : Realize E ![mappedTags, n, image] (injection 0 1 2) := by
    refine (realize_injection E ![mappedTags, n, image] 0 1 2).mpr ⟨mappedTagsMap, ?_⟩
    intro i j u hi hj ei ej
    obtain ⟨_, vi, tagI, viEdge⟩ := (mappedTagsSpec i u).mp ei
    obtain ⟨_, vj, tagJ, vjEdge⟩ := (mappedTagsSpec j u).mp ej
    have tagsMap := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp tagsInfo.1
    have viIn := tagsMap.2 i vi hi tagI
    have vjIn := tagsMap.2 j vj hj tagJ
    have same := restrictionInfo.2 vi vj u viIn vjIn viEdge vjEdge
    subst vj
    exact tagsInfo.2 i j vi hi hj tagI tagJ
  obtain ⟨mappedWord, mappedCode, mappedWordMap, mappedPair, aligned, mappedFold⟩ :=
    exists_mappedCombinationFold E model omegaSpec hn field space setup linear wordMap pair fold kernel
  have mappedTerms (i : M) (hi : E i n) : ∃ scalar u letter, EdgeSpec E coefficients i scalar ∧
      EdgeSpec E mappedTags i u ∧ EdgeSpec E mappedWord i letter ∧ OrderedPairSpec E letter scalar u := by
    obtain ⟨scalar, v, oldLetter, coeffEdge, tagEdge, oldEdge, oldPair⟩ := terms i hi
    obtain ⟨letter, letterEdge, _⟩ := ((realize_functionOn E ![mappedWord, n] 0 1).mp
      ((realize_mapsTo E ![mappedWord, n, alphabet] 0 1 2).mp mappedWordMap).1).2 i hi
    obtain ⟨scalar', v', u, oldPair', newPair, opEdge⟩ := aligned i oldLetter letter hi oldEdge letterEdge
    obtain ⟨sameScalar, sameVector⟩ := orderedPair_injective E oldPair' oldPair
    subst scalar'
    subst v'
    have vIn := ((realize_mapsTo E ![tags, n, generating] 0 1 2).mp tagsInfo.1).2 i v hi tagEdge
    have restrictedEdge := (restrictedSpec v u).mpr ⟨vIn, opEdge⟩
    exact ⟨scalar, u, letter, coeffEdge, (mappedTagsSpec i u).mpr ⟨hi, v, tagEdge, restrictedEdge⟩,
      letterEdge, newPair⟩
  have imageCombination : Combination E w scalars image alphabet mappedCode coefficients :=
    ⟨n, mappedTags, mappedWord, hn, coeffMap, mappedTagsInj, mappedWordMap, mappedPair, mappedTerms⟩
  apply combination_allZero_value E model omegaSpec field space setup combination fold
  intro i a edge
  exact imageIndependent.2 mappedCode coefficients imageCombination mappedFold i a edge

/-- Transport the independent projected family on an index subset back to
the corresponding original generators, retaining the actual operator graph. -/
theorem exists_restrictedGeneratorProjection (model : Models E ZF)
    {theta reduced vectors original operator projected restricted image : M}
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (reducedSub : ∀ i, E i reduced → E i theta)
    (projectedSpec : ∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
      EdgeSpec E original i u ∧ EdgeSpec E operator u v)
    (history : History E projected reduced restricted)
    (restrictedInj : Realize E ![restricted, reduced, image] (injection 0 1 2)) :
    ∃ generating map,
      (∀ v, E v generating ↔ ∃ i, E i reduced ∧ EdgeSpec E original i v) ∧
      Realize E ![map, generating, image] (injection 0 1 2) ∧
      ∀ v u, EdgeSpec E map v u ↔ E v generating ∧ EdgeSpec E operator v u := by
  have originalInfo := (realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj
  have originalMap := (realize_mapsTo E ![original, theta, vectors] 0 1 2).mp originalInfo.1
  obtain ⟨originalRestricted, originalOn, originalSpec⟩ := exists_graphRestriction E model originalMap.1 reducedSub
  have originalRestrictedMap : Realize E ![originalRestricted, reduced, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![originalRestricted, reduced, vectors] 0 1 2).mpr ⟨originalOn, ?_⟩
    intro i v hi edge
    exact originalMap.2 i v (reducedSub i hi) ((originalSpec i v).mp edge).2
  have originalRestrictedInj : Realize E ![originalRestricted, reduced, vectors] (injection 0 1 2) := by
    refine (realize_injection E ![originalRestricted, reduced, vectors] 0 1 2).mpr ⟨originalRestrictedMap, ?_⟩
    intro i j v hi hj iv jv
    exact originalInfo.2 i j v (reducedSub i hi) (reducedSub j hj) ((originalSpec i v).mp iv).2 ((originalSpec j v).mp jv).2
  obtain ⟨generating, inverse, generatingRaw, inverseInj, inverseSpec⟩ :=
    exists_injectionImageInverse E model originalRestrictedInj
  have generatingSpec (v : M) : E v generating ↔ ∃ i, E i reduced ∧ EdgeSpec E original i v := by
    rw [generatingRaw v]
    constructor
    · rintro ⟨i, hi, edge⟩
      exact ⟨i, hi, ((originalSpec i v).mp edge).2⟩
    · rintro ⟨i, hi, edge⟩
      exact ⟨i, hi, (originalSpec i v).mpr ⟨hi, edge⟩⟩
  have inverseMap := ((realize_injection E ![inverse, generating, reduced] 0 1 2).mp inverseInj).1
  have restrictedMap := ((realize_injection E ![restricted, reduced, image] 0 1 2).mp restrictedInj).1
  obtain ⟨map, mapMap, mapEdges⟩ := exists_composition E model inverseMap restrictedMap
  have mapInj' : Realize E ![map, generating, image] (injection 0 1 2) := by
    refine (realize_injection E ![map, generating, image] 0 1 2).mpr ⟨mapMap, ?_⟩
    intro v z u hv hz vu zu
    obtain ⟨_, i, vi, iu⟩ := (mapEdges v u).mp vu
    obtain ⟨_, j, zj, ju⟩ := (mapEdges z u).mp zu
    have inverseInfo := (realize_injection E ![inverse, generating, reduced] 0 1 2).mp inverseInj
    have restrictedInfo := (realize_injection E ![restricted, reduced, image] 0 1 2).mp restrictedInj
    have inverseMapInfo := (realize_mapsTo E ![inverse, generating, reduced] 0 1 2).mp inverseInfo.1
    have iIn := inverseMapInfo.2 v i hv vi
    have jIn := inverseMapInfo.2 z j hz zj
    have same := restrictedInfo.2 i j u iIn jIn iu ju
    subst j
    exact inverseInfo.2 v z i hv hz vi zj
  refine ⟨generating, map, generatingSpec, mapInj', ?_⟩
  intro v u
  rw [mapEdges]
  constructor
  · rintro ⟨vIn, i, vi, iu⟩
    obtain ⟨_, iIn, restrictedOriginal⟩ := (inverseSpec v i).mp vi
    have originalEdge := ((originalSpec i v).mp restrictedOriginal).2
    have projectedEdge := ((history.2 i u).mp iu).2
    obtain ⟨_, other, io, otherOp⟩ := (projectedSpec i u).mp projectedEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![original, theta] 0 1).mp originalMap.1).2 i (reducedSub i iIn)
    have same := (unique other io).trans (unique v originalEdge).symm
    exact ⟨vIn, same ▸ otherOp⟩
  · rintro ⟨vIn, opEdge⟩
    obtain ⟨i, iIn, originalEdge⟩ := (generatingSpec v).mp vIn
    have inverseEdge := (inverseSpec v i).mpr ⟨vIn, iIn, (originalSpec i v).mpr ⟨iIn, originalEdge⟩⟩
    have projectedEdge := (projectedSpec i u).mpr ⟨reducedSub i iIn, v, originalEdge, opEdge⟩
    exact ⟨vIn, i, inverseEdge, (history.2 i u).mpr ⟨iIn, projectedEdge⟩⟩

/-- In a nonzero kernel vector on a minimally dependent indexed family,
the coefficient at the deleted pivot generator is nonzero. -/
theorem kernel_pivotCoefficient_ne_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      theta chosen point reduced original operator projected restricted image generating
      alphabet evalProduct eval vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (chosenSub : ∀ i, E i chosen → E i theta) (pointIn : E point chosen)
    (reducedSpec : ∀ i, E i reduced ↔ E i chosen ∧ i ≠ point)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (projectedSpec : ∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
      EdgeSpec E original i u ∧ EdgeSpec E operator u v)
    (history : History E projected reduced restricted)
    (restrictedInj : Realize E ![restricted, reduced, image] (injection 0 1 2))
    (imageIndependent : Independent E w scalars vectors image scalarZero zero alphabet eval)
    (span : Spanned E w scalars vectors generating zero alphabet eval vector)
    (nonzero : vector ≠ zero) (kernel : EdgeSpec E operator vector zero) :
    ∃ pivot graph coefficient, EdgeSpec E original point pivot ∧
      VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph ∧
      EdgeSpec E graph pivot coefficient ∧ E coefficient scalars ∧ coefficient ≠ scalarZero := by
  classical
  have originalInfo := (realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj
  have originalMap := (realize_mapsTo E ![original, theta, vectors] 0 1 2).mp originalInfo.1
  obtain ⟨pivot, pivotEdge, pivotUnique⟩ := ((realize_functionOn E ![original, theta] 0 1).mp originalMap.1).2
    point (chosenSub point pointIn)
  have pivotIn : E pivot generating := (generatingSpec pivot).mpr ⟨point, pointIn, pivotEdge⟩
  obtain ⟨graph, ⟨graphSpec, graphMap, support, supportFinite, supportSpec⟩, _⟩ :=
    existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent span
  have graphInfo := (realize_mapsTo E ![graph, generating, scalars] 0 1 2).mp graphMap
  obtain ⟨coefficient, coeffEdge, _⟩ := ((realize_functionOn E ![graph, generating] 0 1).mp graphInfo.1).2 pivot pivotIn
  have coefficientIn := graphInfo.2 pivot coefficient pivotIn coeffEdge
  have reducedSub (i : M) (hi : E i reduced) : E i theta := chosenSub i ((reducedSpec i).mp hi).1
  obtain ⟨other, restrictedOperator, otherSpec, opInj, opSpec⟩ :=
    exists_restrictedGeneratorProjection E model originalInj reducedSub projectedSpec history restrictedInj
  have pivotNonzero : coefficient ≠ scalarZero := by
    intro coefficientZero
    have supportSub (b : M) (hb : E b support) : E b other := by
      obtain ⟨bIn, a, bEdge, aNonzero⟩ := (supportSpec b).mp hb
      obtain ⟨i, iChosen, originalEdge⟩ := (generatingSpec b).mp bIn
      by_cases iPoint : i = point
      · subst i
        have same := (pivotUnique b originalEdge).trans (pivotUnique pivot pivotEdge).symm
        subst b
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graph, generating] 0 1).mp graphInfo.1).2 pivot pivotIn
        have aEq := (unique a bEdge).trans (unique coefficient coeffEdge).symm
        exact (aNonzero (aEq.trans coefficientZero)).elim
      · exact (otherSpec b).mpr ⟨i, (reducedSpec i).mpr ⟨iChosen, iPoint⟩, originalEdge⟩
    have otherSpan := basisSupported_spanned E model omegaSpec field space setup independent.1 graphSpec graphMap
      supportFinite supportSpec supportSub
    exact nonzero (kernel_zero_of_independent_image E model omegaSpec field space setup linear opInj opSpec
      imageIndependent otherSpan kernel)
  exact ⟨pivot, graph, coefficient, pivotEdge, graphSpec, coeffEdge, coefficientIn, pivotNonzero⟩

/-- Every coefficient graph of a nonzero kernel vector has nonzero value
at the chosen pivot. -/
theorem kernel_pivotCoefficient_ne_zero_of_graph (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      theta chosen point reduced original operator projected restricted image generating
      alphabet evalProduct eval vector pivot graph coefficient : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (chosenSub : ∀ i, E i chosen → E i theta) (pointIn : E point chosen)
    (reducedSpec : ∀ i, E i reduced ↔ E i chosen ∧ i ≠ point)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (projectedSpec : ∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
      EdgeSpec E original i u ∧ EdgeSpec E operator u v)
    (history : History E projected reduced restricted)
    (restrictedInj : Realize E ![restricted, reduced, image] (injection 0 1 2))
    (imageIndependent : Independent E w scalars vectors image scalarZero zero alphabet eval)
    (span : Spanned E w scalars vectors generating zero alphabet eval vector)
    (nonzero : vector ≠ zero) (kernel : EdgeSpec E operator vector zero)
    (pivotEdge : EdgeSpec E original point pivot)
    (graphSpec : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph)
    (coefficientEdge : EdgeSpec E graph pivot coefficient) : coefficient ≠ scalarZero := by
  obtain ⟨otherPivot, otherGraph, otherCoeff, otherPivotEdge, otherSpec, otherEdge, _, nonzeroCoeff⟩ :=
    kernel_pivotCoefficient_ne_zero E model omegaSpec field space setup chosenSub pointIn reducedSpec originalInj
      generatingSpec independent linear projectedSpec history restrictedInj imageIndependent span nonzero kernel
  have originalOn := ((realize_mapsTo E ![original, theta, vectors] 0 1 2).mp
    ((realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj).1).1
  obtain ⟨_, _, pivotUnique⟩ := ((realize_functionOn E ![original, theta] 0 1).mp originalOn).2 point (chosenSub point pointIn)
  have samePivot := (pivotUnique otherPivot otherPivotEdge).trans (pivotUnique pivot pivotEdge).symm
  subst otherPivot
  obtain ⟨code, graphComb, graphFold⟩ := graphSpec
  obtain ⟨otherCode, otherComb, otherFold⟩ := otherSpec
  have sameGraph := basisCombinationGraph_unique_of_independent E model omegaSpec field space setup independent.1 independent.2
    otherComb graphComb otherFold graphFold
  subst otherGraph
  obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩ := graphComb
  have graphOn := assignment.1
  have pivotIn := (generatingSpec pivot).mpr ⟨point, pointIn, pivotEdge⟩
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graph, generating] 0 1).mp graphOn).2 pivot pivotIn
  have sameCoefficient := (unique otherCoeff otherEdge).trans (unique coefficient coefficientEdge).symm
  exact sameCoefficient ▸ nonzeroCoeff



/-- A nonzero kernel vector with a nonzero coordinate can be scaled so that
that coordinate is one, while remaining nonzero and in the kernel. -/
theorem normalize_kernel_at_coordinate (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator vector pivot graph coefficient : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (span : Spanned E w scalars vectors generating zero alphabet eval vector)
    (vectorNonzero : vector ≠ zero) (kernel : EdgeSpec E operator vector zero)
    (pivotIn : E pivot generating)
    (graphSpec : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph)
    (coefficientEdge : EdgeSpec E graph pivot coefficient)
    (coefficientIn : E coefficient scalars) (coefficientNonzero : coefficient ≠ scalarZero) :
    ∃ normalized normalizedGraph,
      Spanned E w scalars vectors generating zero alphabet eval normalized ∧ normalized ≠ zero ∧
      EdgeSpec E operator normalized zero ∧
      VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval normalized normalizedGraph ∧
      EdgeSpec E normalizedGraph pivot one := by
  have spanCopy := span
  obtain ⟨_, _, _, fold⟩ := spanCopy
  have vectorIn := wordFold_result_mem E fold
  obtain ⟨inverse, inverseIn, inverseStep⟩ := field.inverse coefficient coefficientIn coefficientNonzero
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have inverseNonzero : inverse ≠ scalarZero := by
    intro equal
    subst inverse
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap coefficientIn field.scalarLaws.addGroup.1
    have oneEqZero := (unique one ⟨field.scalarLaws.oneIn, inverseStep⟩).trans
      (unique scalarZero ⟨field.scalarLaws.addGroup.1, field.scalarLaws.zeroAbsorbs coefficient coefficientIn⟩).symm
    exact field.distinct oneEqZero.symm
  have actionValue (a x : M) (aIn : E a scalars) (xIn : E x vectors) :
      ∃ y, E y vectors ∧ StepValue E action a x y := by
    obtain ⟨p, pair⟩ := orderedPair_exists E model a x
    have pIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart p).mpr ⟨a, x, aIn, xIn, pair⟩
    have info := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
    obtain ⟨y, edge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp info.1).2 p pIn
    exact ⟨y, info.2 p y pIn edge, p, pair, edge⟩
  obtain ⟨normalized, normalizedIn, scale⟩ := actionValue inverse vector inverseIn vectorIn
  have normalizedSpan := spanned_scale E model omegaSpec field space setup independent.1 inverseIn span scale
  have normalizedNonzero : normalized ≠ zero := by
    intro equal
    subst normalized
    exact vectorNonzero (nonzero_scalar_action_eq_zero E model field space inverseIn inverseNonzero vectorIn scale)
  obtain ⟨zeroValue, _, zeroScale⟩ := actionValue inverse zero inverseIn space.additiveGroup.1
  have zeroEq := scalar_action_zero E model field space inverseIn zeroScale
  subst zeroValue
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  obtain ⟨normalizedImage, normalizedEdge, _⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2
    normalized normalizedIn
  have imageEq := linear.2.2 inverse vector normalized zero normalizedImage zero inverseIn vectorIn scale kernel normalizedEdge zeroScale
  subst normalizedImage
  obtain ⟨normalizedGraph, ⟨normalizedSpec, normalizedMap, _⟩, _⟩ :=
    existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent normalizedSpan
  have normInfo := (realize_mapsTo E ![normalizedGraph, generating, scalars] 0 1 2).mp normalizedMap
  obtain ⟨result, resultEdge, _⟩ := ((realize_functionOn E ![normalizedGraph, generating] 0 1).mp normInfo.1).2 pivot pivotIn
  have scaledCoeff := independentCoefficientGraph_scale E model omegaSpec field space setup independent.1 independent.2
    inverseIn pivotIn graphSpec normalizedSpec scale coefficientEdge resultEdge
  have oneEq := field.mulComm coefficient inverse one result coefficientIn inverseIn inverseStep scaledCoeff
  subst result
  exact ⟨normalized, normalizedGraph, normalizedSpan, normalizedNonzero, normalizedEdge, normalizedSpec, resultEdge⟩

theorem normalized_kernel_unique (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      theta chosen point reduced original operator projected restricted image generating
      alphabet evalProduct eval x y pivot graphX graphY : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (chosenSub : ∀ i, E i chosen → E i theta) (pointIn : E point chosen)
    (reducedSpec : ∀ i, E i reduced ↔ E i chosen ∧ i ≠ point)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (projectedSpec : ∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
      EdgeSpec E original i u ∧ EdgeSpec E operator u v)
    (history : History E projected reduced restricted)
    (restrictedInj : Realize E ![restricted, reduced, image] (injection 0 1 2))
    (imageIndependent : Independent E w scalars vectors image scalarZero zero alphabet eval)
    (xSpan : Spanned E w scalars vectors generating zero alphabet eval x)
    (ySpan : Spanned E w scalars vectors generating zero alphabet eval y)
    (xKernel : EdgeSpec E operator x zero) (yKernel : EdgeSpec E operator y zero)
    (pivotEdge : EdgeSpec E original point pivot)
    (xGraph : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval x graphX)
    (yGraph : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval y graphY)
    (xOne : EdgeSpec E graphX pivot one) (yOne : EdgeSpec E graphY pivot one) : x = y := by
  classical
  obtain ⟨spanSet, subspace, spanSpec⟩ := exists_linearSpanSubspace E model omegaSpec field space setup independent.1
  have xSpanCopy := xSpan
  have ySpanCopy := ySpan
  obtain ⟨_, _, _, xFold⟩ := xSpanCopy
  obtain ⟨_, _, _, yFold⟩ := ySpanCopy
  have xIn := wordFold_result_mem E xFold
  have yIn := wordFold_result_mem E yFold
  have xSub := (spanSpec x).mpr ⟨xIn, xSpan⟩
  have ySub := (spanSpec y).mpr ⟨yIn, ySpan⟩
  obtain ⟨negative, negativeSub, yNegative, negativeY⟩ := subspace.inverseClosed y ySub
  have negativeIn := subspace.subset negative negativeSub
  have vectorCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨difference, ⟨differenceIn, differenceStep⟩, _⟩ :=
    existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 xIn negativeIn
  have differenceSub := subspace.addClosed x negative difference xSub negativeSub differenceStep
  have differenceSpan := ((spanSpec difference).mp differenceSub).2
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  obtain ⟨negativeImage, negativeEdge, _⟩ :=
    ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 negative negativeIn
  have negativeImageIn := opInfo.2 negative negativeImage negativeIn negativeEdge
  have zeroEdge := linearMap_zero E model field space linear
  have negativeImageEq := linear.2.1 y negative zero zero negativeImage zero negativeImage yIn negativeIn yNegative
    yKernel negativeEdge zeroEdge (space.additiveGroup.2.2.2.2.1 negativeImage negativeImageIn).1
  subst negativeImage
  obtain ⟨differenceImage, differenceEdge, _⟩ :=
    ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 difference differenceIn
  have differenceImageEq := linear.2.1 x negative difference zero zero differenceImage zero xIn negativeIn
    differenceStep xKernel negativeEdge differenceEdge (space.additiveGroup.2.2.2.2.1 zero space.additiveGroup.1).1
  subst differenceImage
  obtain ⟨right, ⟨_, rightStep⟩, _⟩ :=
    existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 differenceIn yIn
  have rightEq := space.additiveGroup.2.2.2.1 x negative y difference zero right x xIn negativeIn yIn
    differenceStep negativeY rightStep (space.additiveGroup.2.2.2.2.1 x xIn).2
  subst right
  obtain ⟨differenceGraph, ⟨differenceSpec, differenceMap, _⟩, _⟩ :=
    existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent differenceSpan
  have pivotIn := (generatingSpec pivot).mpr ⟨point, pointIn, pivotEdge⟩
  have graphInfo := (realize_mapsTo E ![differenceGraph, generating, scalars] 0 1 2).mp differenceMap
  obtain ⟨c, cEdge, _⟩ := ((realize_functionOn E ![differenceGraph, generating] 0 1).mp graphInfo.1).2 pivot pivotIn
  have cIn := graphInfo.2 pivot c pivotIn cEdge
  have coefficientSum := independentCoefficientGraph_add E model omegaSpec field space setup independent.1 independent.2
    differenceSpec yGraph xGraph rightStep pivotIn cEdge yOne xOne
  obtain ⟨negativeOne, negativeOneIn, oneNegative, _⟩ := field.scalarLaws.addGroup.2.2.2.2.2 one field.scalarLaws.oneIn
  have coeffZeroEq := field.scalarLaws.addGroup.2.2.2.1 c one negativeOne one scalarZero scalarZero c cIn
    field.scalarLaws.oneIn negativeOneIn coefficientSum oneNegative oneNegative
    (field.scalarLaws.addGroup.2.2.2.2.1 c cIn).2
  have cZero : c = scalarZero := coeffZeroEq.symm
  have differenceZero : difference = zero := by
    by_contra nonzero
    have coefficientNonzero := kernel_pivotCoefficient_ne_zero_of_graph E model omegaSpec field space setup
      chosenSub pointIn reducedSpec originalInj generatingSpec independent linear projectedSpec history restrictedInj
      imageIndependent differenceSpan nonzero differenceEdge pivotEdge differenceSpec cEdge
    exact coefficientNonzero cZero
  subst difference
  have equal := space.additiveGroup.2.2.2.1 x negative y zero zero y x xIn negativeIn yIn
    differenceStep negativeY (space.additiveGroup.2.2.2.2.1 y yIn).1 (space.additiveGroup.2.2.2.2.1 x xIn).2
  exact equal.symm



theorem existsUnique_normalized_kernel_of_minimal (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      theta chosen point reduced original operator projected restricted image generating
      alphabet evalProduct eval pivot : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (chosenSub : ∀ i, E i chosen → E i theta) (pointIn : E point chosen)
    (reducedSpec : ∀ i, E i reduced ↔ E i chosen ∧ i ≠ point)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (projectedSpec : ∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
      EdgeSpec E original i u ∧ EdgeSpec E operator u v)
    (history : History E projected reduced restricted)
    (restrictedInj : Realize E ![restricted, reduced, image] (injection 0 1 2))
    (imageIndependent : Independent E w scalars vectors image scalarZero zero alphabet eval)
    (dependent : IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected chosen)
    (pivotEdge : EdgeSpec E original point pivot) :
    ∃! vector, Spanned E w scalars vectors generating zero alphabet eval vector ∧
      EdgeSpec E operator vector zero ∧ ∃ graph,
        VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph ∧
        EdgeSpec E graph pivot one := by
  obtain ⟨projectedChosen, projectedImage, chosenHistory, chosenImage, chosenFailure⟩ := dependent
  have originalInfo := (realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj
  have originalMap := (realize_mapsTo E ![original, theta, vectors] 0 1 2).mp originalInfo.1
  obtain ⟨originalChosen, originalChosenOn, originalChosenEdges⟩ :=
    exists_graphRestriction E model originalMap.1 chosenSub
  have originalChosenMap : Realize E ![originalChosen, chosen, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![originalChosen, chosen, vectors] 0 1 2).mpr ⟨originalChosenOn, ?_⟩
    intro i v hi edge
    exact originalMap.2 i v (chosenSub i hi) ((originalChosenEdges i v).mp edge).2
  have originalChosenInj : Realize E ![originalChosen, chosen, vectors] (injection 0 1 2) := by
    refine (realize_injection E ![originalChosen, chosen, vectors] 0 1 2).mpr ⟨originalChosenMap, ?_⟩
    intro i j v hi hj iv jv
    exact originalInfo.2 i j v (chosenSub i hi) (chosenSub j hj)
      ((originalChosenEdges i v).mp iv).2 ((originalChosenEdges j v).mp jv).2
  have chosenGenerating (v : M) : E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E originalChosen i v := by
    rw [generatingSpec v]
    constructor
    · rintro ⟨i, hi, edge⟩
      exact ⟨i, hi, (originalChosenEdges i v).mpr ⟨hi, edge⟩⟩
    · rintro ⟨i, hi, edge⟩
      exact ⟨i, hi, ((originalChosenEdges i v).mp edge).2⟩
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  have projectedChosenMap : Realize E ![projectedChosen, chosen, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![projectedChosen, chosen, vectors] 0 1 2).mpr ⟨chosenHistory.1, ?_⟩
    intro i v hi edge
    obtain ⟨_, u, iu, uv⟩ := (projectedSpec i v).mp ((chosenHistory.2 i v).mp edge).2
    exact opInfo.2 u v (originalMap.2 i u (chosenSub i hi) iu) uv
  have projectedChosenSpec (i v : M) : EdgeSpec E projectedChosen i v ↔ E i chosen ∧ ∃ u,
      EdgeSpec E originalChosen i u ∧ EdgeSpec E operator u v := by
    rw [chosenHistory.2 i v]
    constructor
    · rintro ⟨hi, edge⟩
      obtain ⟨_, u, iu, uv⟩ := (projectedSpec i v).mp edge
      exact ⟨hi, u, (originalChosenEdges i u).mpr ⟨hi, iu⟩, uv⟩
    · rintro ⟨hi, u, iu, uv⟩
      exact ⟨hi, (projectedSpec i v).mpr ⟨chosenSub i hi, u, ((originalChosenEdges i u).mp iu).2, uv⟩⟩
  obtain ⟨kernelVector, kernelSpan, kernelNonzero, kernelEdge⟩ :=
    nonzero_kernel_of_dependent_indexed_image E model omegaSpec field space setup independent linear originalChosenInj
      chosenGenerating projectedChosenMap projectedChosenSpec chosenImage chosenFailure
  obtain ⟨otherPivot, graph, coefficient, otherPivotEdge, graphSpec, coefficientEdge, coefficientIn, coefficientNonzero⟩ :=
    kernel_pivotCoefficient_ne_zero E model omegaSpec field space setup chosenSub pointIn reducedSpec originalInj
      generatingSpec independent linear projectedSpec history restrictedInj imageIndependent kernelSpan kernelNonzero kernelEdge
  obtain ⟨_, _, pivotUnique⟩ := ((realize_functionOn E ![original, theta] 0 1).mp originalMap.1).2 point (chosenSub point pointIn)
  have samePivot := (pivotUnique otherPivot otherPivotEdge).trans (pivotUnique pivot pivotEdge).symm
  subst otherPivot
  have pivotIn := (generatingSpec pivot).mpr ⟨point, pointIn, pivotEdge⟩
  obtain ⟨normalized, normalizedGraph, normalizedSpan, normalizedNonzero, normalizedKernel, normalizedSpec, normalizedOne⟩ :=
    normalize_kernel_at_coordinate E model omegaSpec field space setup independent linear kernelSpan kernelNonzero kernelEdge
      pivotIn graphSpec coefficientEdge coefficientIn coefficientNonzero
  refine ⟨normalized, ⟨normalizedSpan, normalizedKernel, normalizedGraph, normalizedSpec, normalizedOne⟩, ?_⟩
  rintro other ⟨otherSpan, otherKernel, otherGraph, otherSpec, otherOne⟩
  exact normalized_kernel_unique E model omegaSpec field space setup chosenSub pointIn reducedSpec originalInj
    generatingSpec independent linear projectedSpec history restrictedInj imageIndependent otherSpan normalizedSpan
    otherKernel normalizedKernel pivotEdge otherSpec normalizedSpec otherOne normalizedOne

/-- First-order description of a kernel vector whose pivot coefficient is one. -/
def normalizedKernel : Formula 12 :=
  (spannedFormula 0 1 2 3 5 7 8 11).conj ((edge 9 11 5).conj
    (.ex ((rename ![0, 1, 2, 3, 4, 5, 7, 8, 11, 12] vectorCoefficientGraph).conj (edge 12 10 6))))

theorem realize_normalizedKernel (w scalars vectors generating scalarZero zero one alphabet eval operator pivot vector : M) :
    Realize E (Fin.snoc ![w, scalars, vectors, generating, scalarZero, zero, one, alphabet, eval, operator, pivot] vector)
      normalizedKernel ↔ Spanned E w scalars vectors generating zero alphabet eval vector ∧
      EdgeSpec E operator vector zero ∧ ∃ graph,
        VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph ∧
        EdgeSpec E graph pivot one := by
  have env (graph : M) :
      Fin.snoc (Fin.snoc ![w, scalars, vectors, generating, scalarZero, zero, one, alphabet, eval, operator, pivot] vector) graph ∘
        ![0, 1, 2, 3, 4, 5, 7, 8, 11, 12] =
      ![w, scalars, vectors, generating, scalarZero, zero, alphabet, eval, vector, graph] := by
    funext i; fin_cases i <;> rfl
  simp only [normalizedKernel, Realize, realize_spannedFormula, realize_edge, realize_rename, env,
    realize_vectorCoefficientGraph]
  simp



theorem existsUnique_normalizedKernelFormula (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      theta chosen point reduced original operator projected restricted image generating
      alphabet evalProduct eval pivot : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (chosenSub : ∀ i, E i chosen → E i theta) (pointIn : E point chosen)
    (reducedSpec : ∀ i, E i reduced ↔ E i chosen ∧ i ≠ point)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (generatingSpec : ∀ v, E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (projectedSpec : ∀ i v, EdgeSpec E projected i v ↔ E i theta ∧ ∃ u,
      EdgeSpec E original i u ∧ EdgeSpec E operator u v)
    (history : History E projected reduced restricted)
    (restrictedInj : Realize E ![restricted, reduced, image] (injection 0 1 2))
    (imageIndependent : Independent E w scalars vectors image scalarZero zero alphabet eval)
    (dependent : IndexedDependent E w scalars vectors scalarZero zero alphabet eval projected chosen)
    (pivotEdge : EdgeSpec E original point pivot) :
    ∃! vector, Realize E (Fin.snoc ![w, scalars, vectors, generating, scalarZero, zero, one,
      alphabet, eval, operator, pivot] vector) normalizedKernel := by
  have result := existsUnique_normalized_kernel_of_minimal E model omegaSpec field space setup chosenSub pointIn reducedSpec
    originalInj generatingSpec independent linear projectedSpec history restrictedInj imageIndependent dependent pivotEdge
  simpa only [realize_normalizedKernel] using result













end OAI.PartitionConsistency.InternalIndependentImageKernel

end
