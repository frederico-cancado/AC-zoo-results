import InternalFiniteSubsetSizeOrder
import InternalOrdinalRecursion
import InternalIndependentFormula
import InternalPowerSets
import InternalCoordinateTags
import InternalFiniteRanges
import InternalPastBlockProjections
import InternalFiberOrdinalRanks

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

#print axioms finiteDependentSubset_of_not_injective

#print axioms finiteDependentSubset_of_collision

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

#print axioms finiteDependentSubset_of_dependent_image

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

#print axioms finiteDependentSubset_of_indexedDependence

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

#print axioms exists_ordinalMembershipWellOrder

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

#print axioms exists_leastSize_dependentSubset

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

#print axioms exists_least_dependent_pastBlockSubset

#print axioms realize_indexedDependent
#print axioms exists_unique_least_dependentSubset
#print axioms least_dependentSubset_no_smaller

end OAI.PartitionConsistency.InternalLeastDependentSubset
