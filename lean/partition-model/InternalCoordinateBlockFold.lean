import InternalOneHotFold
import InternalAdditiveFunctional
import InternalCoordinateEvaluation
import InternalBlockIndicators

/-! Coordinate-unit folds over finite blocks give their indicator functions. -/

namespace OAI.PartitionConsistency.InternalCoordinateBlockFold

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionSpaces
open InternalPointwiseLaws InternalPointwiseOperations InternalCoordinateEvaluation InternalBlockIndicators InternalPrefixTracker
open InternalFiniteIndexedFold InternalAlignedWordFolds InternalAdditiveFunctional InternalOneHotFold InternalZeroWordFold

variable {M : Type*} (E : M → M → Prop)

/-- Evaluation at a coordinate is additive for a pointwise internal sum. -/
theorem coordinateEvaluation_additive (model : Models E ZF)
    {domain scalars scalarSquare add zero vectors vectorAdd target evaluation : M}
    (targetIn : E target domain) (scalarGroup : GroupTable E scalars scalarSquare add zero)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (evalMap : Realize E ![evaluation, vectors, scalars] (mapsTo 0 1 2))
    (evalEdges : ∀ v a, EdgeSpec E evaluation v a ↔ E v vectors ∧ EdgeSpec E v target a) :
    AdditiveFunctional E vectors scalars vectorAdd add evaluation := by
  refine ⟨evalMap, ?_⟩
  intro f g fg a b c sum hf hg fgStep fa gb fgc sumStep
  have eval := (realize_mapsTo E ![evaluation, vectors, scalars] 0 1 2).mp evalMap
  have fa' := ((evalEdges f a).mp fa).2
  have gb' := ((evalEdges g b).mp gb).2
  have fgc' := ((evalEdges fg c).mp fgc).2
  have actual := pointwise_value E pointwise hf hg fgStep targetIn fa' gb' fgc'
  have cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have aIn := eval.2 f a hf fa
  have bIn := eval.2 g b hg gb
  have cIn := eval.2 fg c ((evalEdges fg c).mp fgc).1 fgc
  have sumIn : E sum scalars := by
    obtain ⟨pair, pairSpec, pairEdge⟩ := sumStep
    have pairIn := ((realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mp cart pair).mpr
      ⟨a, b, aIn, bIn, pairSpec⟩
    exact ((realize_mapsTo E ![add, scalarSquare, scalars] 0 1 2).mp scalarGroup.2.2.1).2 pair sum pairIn pairEdge
  obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart scalarGroup.2.2.1 aIn bIn
  exact (unique c ⟨cIn, actual⟩).trans (unique sum ⟨sumIn, sumStep⟩).symm

/-- A finite sum of distinct coordinate units is the indicator of its index
set. It is independent of the enumeration used to construct the fold. -/
theorem coordinateBlockFold_is_indicator (model : Models E ZF)
    {w domain block scalars scalarSquare add zero one vectors vectorSquare vectorAdd zeroVector units result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (scalarGroup : GroupTable E scalars scalarSquare add zero)
    (oneIn : E one scalars) (vectorGroup : GroupTable E vectors vectorSquare vectorAdd zeroVector)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (subset : ∀ c, E c block → E c domain)
    (unitValues : ∀ c unit, EdgeSpec E units c unit → ∀ target a,
      EdgeSpec E unit target a ↔ E target domain ∧
        ((target = c ∧ a = one) ∨ (target ≠ c ∧ a = zero)))
    (fold : FiniteIndexedFold E w vectors vectorAdd zeroVector block units result) :
    IndicatorSpec E domain zero one block result := by
  classical
  have resultIn : E result vectors := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, wordFold⟩ := fold
    exact wordFold_result_mem E wordFold
  have resultMap := (realize_mapsTo E ![result, domain, scalars] 0 1 2).mp ((full result).mp resultIn)
  have forward (target value : M) (resultEdge : EdgeSpec E result target value) :
      E target domain ∧ ((E target block ∧ value = one) ∨ (¬ E target block ∧ value = zero)) := by
    have targetIn := edge_mem_domain E resultMap.1 resultEdge
    obtain ⟨n, tags, vectorLetters, vectorCode, hn, tagInj, tagSurj, vectorMap, vectorEdges, vectorPair, vectorFold⟩ := fold
    have tagsInjDomain := injection_of_codomain_subset E tagInj subset
    obtain ⟨evaluation, evalMap, evalEdges⟩ := exists_coordinateEvaluation E model targetIn (fun f hf => (full f).mp hf)
    have evalAdditive := coordinateEvaluation_additive E model targetIn scalarGroup pointwise evalMap evalEdges
    obtain ⟨scalarLetters, scalarMap, scalarEdges⟩ := exists_composition E model vectorMap evalMap
    obtain ⟨scalarCode, scalarPair⟩ := orderedPair_exists E model n scalarLetters
    have scalarCodeSpec := (realize_wordCode E ![w, scalars, scalarCode] 0 1 2).mpr
      ⟨n, hn, scalarLetters, scalarMap, scalarPair⟩
    have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
    obtain ⟨scalarResult, ⟨_, scalarFold⟩, _⟩ :=
      existsUnique_wordFold E model omegaSpec scalarCart scalarGroup.2.2.1 scalarGroup.1 scalarCodeSpec
    have scalarFold' : WordFold E w scalars add scalars zero scalarCode scalarResult :=
      (realize_wordFold E ![w, scalars, add, scalars, zero, scalarCode, scalarResult] 0 1 2 3 4 5 6).mp scalarFold
    have vectorFunction := ((realize_mapsTo E ![vectorLetters, n, vectors] 0 1 2).mp vectorMap).1
    have aligned (i u a : M) (hi : E i n) (eu : EdgeSpec E vectorLetters i u)
        (ea : EdgeSpec E scalarLetters i a) : EdgeSpec E evaluation u a := by
      obtain ⟨_, u', eu', ev⟩ := (scalarEdges i a).mp ea
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vectorLetters, n] 0 1).mp vectorFunction).2 i hi
      have eq := (unique u' eu').trans (unique u eu).symm
      exact eq ▸ ev
    have evaluated := wordFold_operationHom E model omegaSpec vectorPair scalarPair vectorFold scalarFold'
      aligned (additiveFunctional_zero E model vectorGroup scalarGroup evalAdditive) (by
        intro x y x' y' z z' hx hy _ _ ex ey vx sx
        exact additiveFunctional_operationImage E vectorGroup evalAdditive hx hy ex ey vx sx)
    have sameValue : scalarResult = value := by
      have evResult := (evalEdges result value).mpr ⟨resultIn, resultEdge⟩
      have graph := ((realize_mapsTo E ![evaluation, vectors, scalars] 0 1 2).mp evalMap).1
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![evaluation, vectors] 0 1).mp graph).2 result resultIn
      exact (unique scalarResult evaluated).trans (unique value evResult).symm
    have letterValue (i tag a : M) (hi : E i n) (tagEdge : EdgeSpec E tags i tag)
        (scalarEdge : EdgeSpec E scalarLetters i a) :
        (tag = target → a = one) ∧ (tag ≠ target → a = zero) := by
      obtain ⟨_, unit, vectorEdge, evalEdge⟩ := (scalarEdges i a).mp scalarEdge
      obtain ⟨_, tag', tagEdge', unitEdge⟩ := (vectorEdges i unit).mp vectorEdge
      have tagGraph := ((realize_mapsTo E ![tags, n, block] 0 1 2).mp
        ((realize_injection E ![tags, n, block] 0 1 2).mp tagInj).1).1
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagGraph).2 i hi
      have tagEq := (unique tag' tagEdge').trans (unique tag tagEdge).symm
      subst tag'
      have unitAt := ((unitValues tag unit unitEdge target a).mp ((evalEdges unit a).mp evalEdge).2).2
      constructor
      · intro eq
        rcases unitAt with h | h
        · exact h.2
        · exact (h.1 eq.symm).elim
      · intro ne
        rcases unitAt with h | h
        · exact (ne h.1.symm).elim
        · exact h.2
    have computed := oneHotFold_value E model omegaSpec hn scalarGroup oneIn tagsInjDomain scalarMap scalarPair letterValue scalarFold'
    have tagRange : HasTag E tags target n ↔ E target block := by
      constructor
      · rintro ⟨i, hi, edge⟩
        exact ((realize_mapsTo E ![tags, n, block] 0 1 2).mp
          ((realize_injection E ![tags, n, block] 0 1 2).mp tagInj).1).2 i target hi edge
      · intro targetBlock
        obtain ⟨i, hi, edge⟩ := ((realize_surjection E ![tags, n, block] 0 1 2).mp tagSurj).2 target targetBlock
        exact ⟨i, hi, edge⟩
    by_cases inBlock : E target block
    · exact ⟨targetIn, .inl ⟨inBlock, sameValue.symm.trans (computed.1 (tagRange.mpr inBlock))⟩⟩
    · exact ⟨targetIn, .inr ⟨inBlock, sameValue.symm.trans (computed.2 (fun h => inBlock (tagRange.mp h)))⟩⟩
  refine ⟨resultMap.1, fun target value => ⟨forward target value, ?_⟩⟩
  rintro ⟨targetIn, wanted⟩
  obtain ⟨actual, actualEdge, _⟩ := ((realize_functionOn E ![result, domain] 0 1).mp resultMap.1).2 target targetIn
  have actualIndicator := forward target actual actualEdge
  rcases actualIndicator.2 with ⟨h, ea⟩ | ⟨h, ea⟩ <;> rcases wanted with ⟨h', ev⟩ | ⟨h', ev⟩
  · exact (ea.trans ev.symm) ▸ actualEdge
  · exact (h' h).elim
  · exact (h h').elim
  · exact (ea.trans ev.symm) ▸ actualEdge

/-- For an internally finite block, the fold of its coordinate units exists
and is its indicator, without selecting an element of the block. -/
theorem exists_coordinateBlockFold (model : Models E ZF)
    {w domain block scalars scalarSquare add zero one vectors vectorSquare vectorAdd zeroVector units : M}
    (omegaSpec : Realize E ![w] (omega 0)) (scalarGroup : GroupTable E scalars scalarSquare add zero)
    (oneIn : E one scalars) (vectorGroup : GroupTable E vectors vectorSquare vectorAdd zeroVector)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (finite : Realize E ![block] finiteFormula) (subset : ∀ c, E c block → E c domain)
    (unitsMap : Realize E ![units, domain, vectors] (mapsTo 0 1 2))
    (unitValues : ∀ c unit, EdgeSpec E units c unit → ∀ target a,
      EdgeSpec E unit target a ↔ E target domain ∧
        ((target = c ∧ a = one) ∨ (target ≠ c ∧ a = zero))) :
    ∃ restricted indicator, Realize E ![restricted, block, vectors] (mapsTo 0 1 2) ∧
      (∀ c unit, EdgeSpec E restricted c unit ↔ E c block ∧ EdgeSpec E units c unit) ∧
      IndicatorSpec E domain zero one block indicator ∧
      FiniteIndexedFold E w vectors vectorAdd zeroVector block restricted indicator := by
  have unitsInfo := (realize_mapsTo E ![units, domain, vectors] 0 1 2).mp unitsMap
  obtain ⟨restricted, graph, edges⟩ := exists_graphRestriction E model unitsInfo.1 subset
  have maps : Realize E ![restricted, block, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, block, vectors] 0 1 2).mpr
      ⟨graph, fun c unit hc edge => unitsInfo.2 c unit (subset c hc) ((edges c unit).mp edge).2⟩
  obtain ⟨indicator, _, fold⟩ := exists_finiteIndexedFold E model omegaSpec vectorGroup finite maps
  have values (c unit : M) (edge : EdgeSpec E restricted c unit) :=
    unitValues c unit ((edges c unit).mp edge).2
  exact ⟨restricted, indicator, maps, edges,
    coordinateBlockFold_is_indicator E model omegaSpec scalarGroup oneIn vectorGroup full pointwise subset values fold, fold⟩

/-- A supplied additive functional that sends the block indicator to one
induces normalized scalar weights on that block, with no point selection. -/
theorem exists_normalizedBlockWeights (model : Models E ZF)
    {w domain block scalars scalarSquare add zero one vectors vectorSquare vectorAdd zeroVector units hom : M}
    (omegaSpec : Realize E ![w] (omega 0)) (scalarGroup : GroupTable E scalars scalarSquare add zero)
    (oneIn : E one scalars) (vectorGroup : GroupTable E vectors vectorSquare vectorAdd zeroVector)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (finite : Realize E ![block] finiteFormula) (subset : ∀ c, E c block → E c domain)
    (unitsMap : Realize E ![units, domain, vectors] (mapsTo 0 1 2))
    (unitValues : ∀ c unit, EdgeSpec E units c unit → ∀ target a,
      EdgeSpec E unit target a ↔ E target domain ∧
        ((target = c ∧ a = one) ∨ (target ≠ c ∧ a = zero)))
    (functional : AdditiveFunctional E vectors scalars vectorAdd add hom)
    (indicatorOne : ∀ indicator, IndicatorSpec E domain zero one block indicator → EdgeSpec E hom indicator one) :
    ∃ restricted indicator weights, Realize E ![restricted, block, vectors] (mapsTo 0 1 2) ∧
      (∀ c unit, EdgeSpec E restricted c unit ↔ E c block ∧ EdgeSpec E units c unit) ∧
      IndicatorSpec E domain zero one block indicator ∧
      Realize E ![weights, block, scalars] (mapsTo 0 1 2) ∧
      (∀ c a, EdgeSpec E weights c a ↔ E c block ∧ ∃ unit,
        EdgeSpec E restricted c unit ∧ EdgeSpec E hom unit a) ∧
      FiniteIndexedFold E w scalars add zero block weights one := by
  obtain ⟨restricted, indicator, restrictedMap, restrictedEdges, indicatorSpec, vectorFold⟩ :=
    exists_coordinateBlockFold E model omegaSpec scalarGroup oneIn vectorGroup full pointwise finite subset unitsMap unitValues
  obtain ⟨weights, weightsMap, weightsEdges, scalarFold⟩ :=
    additiveFunctional_normalizes_fold E model omegaSpec vectorGroup scalarGroup functional restrictedMap vectorFold
      (indicatorOne indicator indicatorSpec)
  exact ⟨restricted, indicator, weights, restrictedMap, restrictedEdges, indicatorSpec, weightsMap, weightsEdges, scalarFold⟩

/-- One global weight graph, obtained by composing the coordinate-unit map
with the functional, has normalized restrictions on every supplied finite block. -/
theorem exists_globalWeights_with_normalizedBlocks (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add zero one vectors vectorSquare vectorAdd zeroVector units hom : M}
    (omegaSpec : Realize E ![w] (omega 0)) (scalarGroup : GroupTable E scalars scalarSquare add zero)
    (oneIn : E one scalars) (vectorGroup : GroupTable E vectors vectorSquare vectorAdd zeroVector)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (unitsMap : Realize E ![units, domain, vectors] (mapsTo 0 1 2))
    (unitValues : ∀ c unit, EdgeSpec E units c unit → ∀ target a,
      EdgeSpec E unit target a ↔ E target domain ∧
        ((target = c ∧ a = one) ∨ (target ≠ c ∧ a = zero)))
    (functional : AdditiveFunctional E vectors scalars vectorAdd add hom)
    (indicatorOne : ∀ i block indicator, E i indices → EdgeSpec E blocks i block →
      IndicatorSpec E domain zero one block indicator → EdgeSpec E hom indicator one) :
    ∃ weights, Realize E ![weights, domain, scalars] (mapsTo 0 1 2) ∧
      (∀ c a, EdgeSpec E weights c a ↔ E c domain ∧ ∃ unit,
        EdgeSpec E units c unit ∧ EdgeSpec E hom unit a) ∧
      ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ restricted,
        Realize E ![restricted, block] (functionOn 0 1) ∧
        (∀ c a, EdgeSpec E restricted c a ↔ E c block ∧ EdgeSpec E weights c a) ∧
        FiniteIndexedFold E w scalars add zero block restricted one := by
  obtain ⟨weights, weightsMap, weightsEdges⟩ := exists_composition E model unitsMap functional.1
  refine ⟨weights, weightsMap, weightsEdges, ?_⟩
  intro i block hi blockEdge
  have subset : ∀ c, E c block → E c domain := fun c hc => blocksSubset i block c hi blockEdge hc
  obtain ⟨restrictedUnits, indicator, localWeights, _, unitEdges, indicatorSpec,
    localMap, localEdges, normalized⟩ := exists_normalizedBlockWeights E model omegaSpec scalarGroup oneIn
      vectorGroup full pointwise (blocksFinite i block hi blockEdge) subset unitsMap unitValues functional
      (fun indicator h => indicatorOne i block indicator hi blockEdge h)
  have weightsInfo := (realize_mapsTo E ![weights, domain, scalars] 0 1 2).mp weightsMap
  obtain ⟨restricted, restrictedGraph, restrictedEdges⟩ := exists_graphRestriction E model weightsInfo.1 subset
  have localGraph := ((realize_mapsTo E ![localWeights, block, scalars] 0 1 2).mp localMap).1
  have rEdges (c a : M) : EdgeSpec E restricted c a ↔ E c block ∧ EdgeSpec E weights c a := by
    simpa using restrictedEdges c a
  have same : localWeights = restricted := graph_eq_of_edges E model localGraph restrictedGraph (by
    intro c a
    rw [localEdges c a, rEdges c a, weightsEdges c a]
    constructor
    · rintro ⟨hc, unit, hu, ha⟩
      exact ⟨hc, subset c hc, unit, ((unitEdges c unit).mp hu).2, ha⟩
    · rintro ⟨hc, _, unit, hu, ha⟩
      exact ⟨hc, unit, (unitEdges c unit).mpr ⟨hc, hu⟩, ha⟩)
  subst localWeights
  exact ⟨restricted, restrictedGraph, rEdges, normalized⟩

#print axioms exists_globalWeights_with_normalizedBlocks

#print axioms exists_normalizedBlockWeights

#print axioms exists_coordinateBlockFold

#print axioms coordinateBlockFold_is_indicator

end OAI.PartitionConsistency.InternalCoordinateBlockFold
