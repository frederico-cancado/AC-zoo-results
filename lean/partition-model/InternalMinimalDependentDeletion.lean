import InternalLeastDependentSubset
import InternalFiniteBijectionRemoval
import InternalFiniteTranspositions

/-! Deleting a point from a least-size dependent finite index set. -/

namespace OAI.PartitionConsistency.InternalMinimalDependentDeletion

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalFiniteRanges InternalFiniteOrdinalTypes InternalOmegaInduction
open InternalSortedFiniteSubsets InternalCardinalOperations InternalFiniteBijectionRemoval InternalFiniteTranspositions
open InternalOrdinalBounds InternalOrdinalOrder InternalFunctionVectorSpace InternalProjectionLinearity InternalPastBlockProjections InternalFunctionSpaces InternalBasisCoordinates
open InternalWordFold InternalWordInduction InternalLinearBasis InternalIndependentSubsets InternalOrdinalRecursion InternalLeastDependentSubset

variable {M : Type*} (E : M → M → Prop)

private def differentPoint : Formula 2 := (Formula.equal 1 0).neg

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

#print axioms existsUnique_firstIndex
#print axioms leastDependent_has_firstIndex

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

#print axioms exists_minimal_pastBlockDependence

#print axioms indexedDependent_nonempty

#print axioms leastDependent_deletion_independent

#print axioms delete_member_decreases_size

end OAI.PartitionConsistency.InternalMinimalDependentDeletion
