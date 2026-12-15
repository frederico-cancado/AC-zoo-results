import InternalUniformCoordinateVectors

/-! Internal finite words of single-coordinate functions. -/

namespace OAI.PartitionConsistency.InternalSingleCoordinateWords

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
  InternalWordFold InternalUniformCoordinateVectors

variable {M : Type*} (E : M → M → Prop)

private def coordinateWordEntry : Formula 5 :=
  .ex (.ex ((edge 0 3 5).conj ((edge 1 3 6).conj (stepValue 2 5 6 4))))

private theorem realize_coordinateWordEntry (tags coefficients family i vector : M) :
    Realize E (Fin.snoc (Fin.snoc ![tags, coefficients, family] i) vector) coordinateWordEntry ↔
      ∃ index value, EdgeSpec E tags i index ∧ EdgeSpec E coefficients i value ∧
        StepValue E family index value vector := by
  simp only [coordinateWordEntry, Realize, realize_edge, realize_stepValue]
  rfl

/-- A finite list of indices and values gives an internal word of their
single-coordinate functions. -/
theorem exists_singleCoordinateWord (model : Models E ZF)
    {n domain values zero vectors product family tags coefficients : M}
    (productSpec : Realize E ![product, domain, values] (cartesian 0 1 2))
    (familyMap : Realize E ![family, product, vectors] (mapsTo 0 1 2))
    (familySpec : ∀ index value vector, E index domain → E value values →
      (StepValue E family index value vector ↔ Realize E ![vector, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
          ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero))))
    (tagsMap : Realize E ![tags, n, domain] (mapsTo 0 1 2))
    (coefficientsMap : Realize E ![coefficients, n, values] (mapsTo 0 1 2)) :
    ∃ word, Realize E ![word, n, vectors] (mapsTo 0 1 2) ∧
      ∀ i vector, E i n → EdgeSpec E word i vector →
        ∃ index value, EdgeSpec E tags i index ∧ EdgeSpec E coefficients i value ∧
          ∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
            ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero)) := by
  have tagInfo := (realize_mapsTo E ![tags, n, domain] 0 1 2).mp tagsMap
  have coefInfo := (realize_mapsTo E ![coefficients, n, values] 0 1 2).mp coefficientsMap
  have tagOn := (realize_functionOn E ![tags, n] 0 1).mp tagInfo.1
  have coefOn := (realize_functionOn E ![coefficients, n] 0 1).mp coefInfo.1
  have total (i : M) (hi : E i n) : ∃! vector,
      Realize E (Fin.snoc (Fin.snoc ![tags, coefficients, family] i) vector) coordinateWordEntry := by
    obtain ⟨index, ei, uniqueI⟩ := tagOn.2 i hi
    obtain ⟨value, ev, uniqueV⟩ := coefOn.2 i hi
    have indexIn := tagInfo.2 i index hi ei
    have valueIn := coefInfo.2 i value hi ev
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model index value
    have pairIn := ((realize_cartesian E ![product, domain, values] 0 1 2).mp productSpec pair).mpr
      ⟨index, value, indexIn, valueIn, pairSpec⟩
    have familyInfo := (realize_mapsTo E ![family, product, vectors] 0 1 2).mp familyMap
    obtain ⟨vector, vectorEdge, unique⟩ := ((realize_functionOn E ![family, product] 0 1).mp familyInfo.1).2 pair pairIn
    have step : StepValue E family index value vector := ⟨pair, pairSpec, vectorEdge⟩
    refine ⟨vector, (realize_coordinateWordEntry E tags coefficients family i vector).mpr ⟨index, value, ei, ev, step⟩, ?_⟩
    intro other otherSpec
    obtain ⟨index', value', ei', ev', otherPair, otherPairSpec, otherEdge⟩ :=
      (realize_coordinateWordEntry E tags coefficients family i other).mp otherSpec
    have eqI := (uniqueI index' ei').trans (uniqueI index ei).symm
    have eqV := (uniqueV value' ev').trans (uniqueV value ev).symm
    subst index'
    subst value'
    have samePair := orderedPair_unique E model otherPairSpec pairSpec
    subst otherPair
    exact (unique other otherEdge).trans (unique vector vectorEdge).symm
  obtain ⟨word, wordOn, wordEdges⟩ := exists_functionGraph E model coordinateWordEntry ![tags, coefficients, family] n total
  have meaning (i vector : M) : EdgeSpec E word i vector ↔ E i n ∧
      ∃ index value, EdgeSpec E tags i index ∧ EdgeSpec E coefficients i value ∧ StepValue E family index value vector :=
    (realize_edge E ![word, i, vector] 0 1 2).symm.trans
      ((wordEdges i vector).trans (and_congr_right fun _ => realize_coordinateWordEntry E tags coefficients family i vector))
  have wordMap : Realize E ![word, n, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![word, n, vectors] 0 1 2).mpr ⟨wordOn, ?_⟩
    intro i vector hi edge
    obtain ⟨_, index, value, ei, ev, pair, pairSpec, step⟩ := (meaning i vector).mp edge
    have pairIn := ((realize_cartesian E ![product, domain, values] 0 1 2).mp productSpec pair).mpr
      ⟨index, value, tagInfo.2 i index hi ei, coefInfo.2 i value hi ev, pairSpec⟩
    exact ((realize_mapsTo E ![family, product, vectors] 0 1 2).mp familyMap).2 pair vector pairIn step
  refine ⟨word, wordMap, ?_⟩
  intro i vector hi edge
  obtain ⟨_, index, value, ei, ev, step⟩ := (meaning i vector).mp edge
  exact ⟨index, value, ei, ev,
    ((familySpec index value vector (tagInfo.2 i index hi ei) (coefInfo.2 i value hi ev)).mp step).2⟩

end OAI.PartitionConsistency.InternalSingleCoordinateWords
