import InternalEnumerationSelector

/-!
# Internal families of proper partial enumerations

Section 4 of Frederico Cançado's fixed-field bases preprint takes a section
of the map forgetting a fresh target value. Separation forms both the
partial-enumeration set and the set of pairs. Replacement constructs their
projection as an actual graph inside an arbitrary model of ZF.
-/

namespace OAI.PartitionConsistency.InternalPartialEnumeration

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets InternalSetOperations InternalPowerSets
open InternalWordInduction InternalEnumerationSelector InternalHartogs

variable {M : Type*} (E : M → M → Prop)

/-- The domain of an internal function is uniquely determined by its graph. -/
theorem graph_domain_unique (model : Models E ZF) {graph a b : M}
    (onA : Realize E ![graph, a] (functionOn 0 1))
    (onB : Realize E ![graph, b] (functionOn 0 1)) : a = b := by
  have aValues := ((realize_functionOn E ![graph, a] 0 1).mp onA).2
  have bValues := ((realize_functionOn E ![graph, b] 0 1).mp onB).2
  apply model_extensionality E model
  intro x
  constructor
  · intro hx
    obtain ⟨y, edge, _⟩ := aValues x hx
    exact edge_mem_domain E onB edge
  · intro hx
    obtain ⟨y, edge, _⟩ := bValues x hx
    exact edge_mem_domain E onA edge

private def properHistory : Formula 3 :=
  .ex ((Formula.mem 3 1).conj (rename ![0, 1, 1, 3, 2] properFormula))

private theorem realize_properHistory (target bound history : M) :
    Realize E (Fin.snoc ![target, bound] history) properHistory ↔
      ∃ index, E index bound ∧ Proper E target index history := by
  have env (index : M) : Fin.snoc (Fin.snoc ![target, bound] history) index ∘
      ![0, 1, 1, 3, 2] = ![target, bound, bound, index, history] := by
    funext i
    fin_cases i <;> rfl
  simp only [properHistory, Realize, realize_rename, env, realize_properFormula]
  rfl

/-- All proper partial enumerations indexed below the bound form an internal set. -/
theorem exists_properHistories (model : Models E ZF) {target bound : M}
    (ord : Realize E ![bound] (ordinal 0)) :
    ∃ histories, ∀ history, E history histories ↔
      ∃ index, E index bound ∧ Proper E target index history := by
  obtain ⟨product, hProduct⟩ := exists_cartesian E model bound target
  obtain ⟨power, hPower⟩ := exists_powerSet E model product
  obtain ⟨histories, hHistories⟩ := (realize_separation E properHistory).mp
    (model _ (IsZFAxiom.separation properHistory)) ![target, bound] power
  refine ⟨histories, fun history => (hHistories history).trans ?_⟩
  rw [realize_properHistory]
  constructor
  · exact And.right
  · rintro ⟨index, hi, proper⟩
    refine ⟨(hPower history).mpr ?_, index, hi, proper⟩
    intro pair pairIn
    have inj := (realize_injection E ![history, index, target] 0 1 2).mp proper.1
    have maps := (realize_mapsTo E ![history, index, target] 0 1 2).mp inj.1
    obtain ⟨j, hj, y, pairSpec⟩ := ((realize_functionOn E ![history, index] 0 1).mp maps.1).1 pair pairIn
    have jy : EdgeSpec E history j y := ⟨pair, pairIn, pairSpec⟩
    exact ((realize_cartesian E ![product, bound, target] 0 1 2).mp hProduct pair).mpr
      ⟨j, y, ordinal_transitive E ord hi hj, maps.2 j y hj jy, pairSpec⟩

/-- A value is eligible when it is outside the range of a proper partial
enumeration of the target. -/
def Eligible (target bound history value : M) : Prop :=
  ∃ index, E index bound ∧ Proper E target index history ∧ E value target ∧
    ∀ j, E j index → ¬ EdgeSpec E history j value

private def eligibleFormula : Formula 4 :=
  .ex ((Formula.mem 4 1).conj ((rename ![0, 1, 1, 4, 2] properFormula).conj
    ((Formula.mem 3 0).conj (.all ((Formula.mem 5 4).imp (edge 2 5 3).neg)))))

private theorem realize_eligibleFormula (target bound history value : M) :
    Realize E (Fin.snoc (Fin.snoc ![target, bound] history) value) eligibleFormula ↔
      Eligible E target bound history value := by
  have env (index : M) : Fin.snoc (Fin.snoc (Fin.snoc ![target, bound] history) value) index ∘
      ![0, 1, 1, 4, 2] = ![target, bound, bound, index, history] := by
    funext i
    fin_cases i <;> rfl
  simp only [eligibleFormula, Eligible, Realize, realize_rename, env, realize_properFormula, realize_edge]
  rfl

private def eligiblePair : Formula 3 :=
  .ex (.ex ((orderedPair 2 3 4).conj (rename ![0, 1, 3, 4] eligibleFormula)))

private theorem realize_eligiblePair (target bound pair : M) :
    Realize E (Fin.snoc ![target, bound] pair) eligiblePair ↔
      ∃ history value, OrderedPairSpec E pair history value ∧ Eligible E target bound history value := by
  have env (history value : M) :
      Fin.snoc (Fin.snoc (Fin.snoc ![target, bound] pair) history) value ∘
        ![0, 1, 3, 4] = Fin.snoc (Fin.snoc ![target, bound] history) value := by
    funext i
    fin_cases i <;> rfl
  simp only [eligiblePair, Realize, realize_orderedPair, realize_rename, env, realize_eligibleFormula]
  rfl

/-- The set of pairs of partial enumerations and fresh values has exactly
the bounded eligible members. -/
theorem exists_eligiblePairs (model : Models E ZF) {target bound histories : M}
    (historiesSpec : ∀ history, E history histories ↔
      ∃ index, E index bound ∧ Proper E target index history) :
    ∃ pairs, ∀ pair, E pair pairs ↔
      ∃ history value, E history histories ∧ E value target ∧
        OrderedPairSpec E pair history value ∧ Eligible E target bound history value := by
  obtain ⟨product, hProduct⟩ := exists_cartesian E model histories target
  obtain ⟨pairs, hPairs⟩ := (realize_separation E eligiblePair).mp
    (model _ (IsZFAxiom.separation eligiblePair)) ![target, bound] product
  refine ⟨pairs, fun pair => (hPairs pair).trans ?_⟩
  rw [realize_eligiblePair]
  constructor
  · rintro ⟨_, history, value, pairSpec, eligible⟩
    obtain ⟨index, inBound, proper, inTarget, fresh⟩ := eligible
    exact ⟨history, value, (historiesSpec history).mpr ⟨index, inBound, proper⟩,
      inTarget, pairSpec, index, inBound, proper, inTarget, fresh⟩
  · rintro ⟨history, value, inHistories, inTarget, pairSpec, eligible⟩
    exact ⟨((realize_cartesian E ![product, histories, target] 0 1 2).mp hProduct pair).mpr
      ⟨history, value, inHistories, inTarget, pairSpec⟩, history, value, pairSpec, eligible⟩

private def firstCoordinate : Formula 2 := .ex (orderedPair 0 1 2)

private theorem realize_firstCoordinate (pair history : M) :
    Realize E (Fin.snoc (Fin.snoc Fin.elim0 pair) history) firstCoordinate ↔
      ∃ value, OrderedPairSpec E pair history value := by
  simp only [firstCoordinate, Realize, realize_orderedPair]
  rfl

/-- Forgetting the fresh value is an internal surjection onto the family of
proper partial enumerations. -/
theorem exists_forgetSurjection (model : Models E ZF) {target bound histories pairs : M}
    (historiesSpec : ∀ history, E history histories ↔
      ∃ index, E index bound ∧ Proper E target index history)
    (pairsSpec : ∀ pair, E pair pairs ↔
      ∃ history value, E history histories ∧ E value target ∧
        OrderedPairSpec E pair history value ∧ Eligible E target bound history value) :
    ∃ projection, Realize E ![projection, pairs, histories] (surjection 0 1 2) ∧
      ∀ pair history, EdgeSpec E projection pair history ↔
        E pair pairs ∧ ∃ value, OrderedPairSpec E pair history value := by
  have total (pair : M) (inPairs : E pair pairs) :
      ∃! history, Realize E (Fin.snoc (Fin.snoc Fin.elim0 pair) history) firstCoordinate := by
    obtain ⟨history, value, _, _, pairSpec, _⟩ := (pairsSpec pair).mp inPairs
    refine ⟨history, (realize_firstCoordinate E pair history).mpr ⟨value, pairSpec⟩, ?_⟩
    rintro other h
    obtain ⟨otherValue, otherPair⟩ := (realize_firstCoordinate E pair other).mp h
    exact (orderedPair_injective E otherPair pairSpec).1
  obtain ⟨projection, graph, edges⟩ := exists_functionGraph E model firstCoordinate Fin.elim0 pairs total
  have spec (pair history : M) : EdgeSpec E projection pair history ↔
      E pair pairs ∧ ∃ value, OrderedPairSpec E pair history value :=
    ((realize_edge E ![projection, pair, history] 0 1 2).symm.trans (edges pair history)).trans
      (and_congr_right fun _ => realize_firstCoordinate E pair history)
  refine ⟨projection, (realize_surjection E ![projection, pairs, histories] 0 1 2).mpr ⟨?_, ?_⟩, spec⟩
  · refine (realize_mapsTo E ![projection, pairs, histories] 0 1 2).mpr ⟨graph, fun pair history _ h => ?_⟩
    obtain ⟨inPairs, value, pairSpec⟩ := (spec pair history).mp h
    obtain ⟨h', value', inH, _, pairSpec', _⟩ := (pairsSpec pair).mp inPairs
    have eq := (orderedPair_injective E pairSpec pairSpec').1
    exact eq.symm ▸ inH
  · intro history inH
    obtain ⟨index, inBound, proper⟩ := (historiesSpec history).mp inH
    obtain ⟨value, inTarget, fresh⟩ := proper.2
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model history value
    have eligible : Eligible E target bound history value := ⟨index, inBound, proper, inTarget, fresh⟩
    have inPairs := (pairsSpec pair).mpr ⟨history, value, inH, inTarget, pairSpec, eligible⟩
    exact ⟨pair, inPairs, (spec pair history).mpr ⟨inPairs, value, pairSpec⟩⟩

private def chosenSecond : Formula 3 :=
  .ex ((edge 0 1 3).conj (orderedPair 3 1 2))

private theorem realize_chosenSecond (sectionGraph history value : M) :
    Realize E (Fin.snoc (Fin.snoc ![sectionGraph] history) value) chosenSecond ↔
      ∃ pair, EdgeSpec E sectionGraph history pair ∧ OrderedPairSpec E pair history value := by
  simp only [chosenSecond, Realize, realize_edge, realize_orderedPair]
  rfl

/-- A section of the forgetful surjection produces the selector used by the
ordinal recursion. No simultaneous external choice is used. -/
theorem exists_selector_of_section (model : Models E ZF) {target bound histories pairs projection sectionGraph : M}
    (historiesSpec : ∀ history, E history histories ↔
      ∃ index, E index bound ∧ Proper E target index history)
    (pairsSpec : ∀ pair, E pair pairs ↔
      ∃ history value, E history histories ∧ E value target ∧
        OrderedPairSpec E pair history value ∧ Eligible E target bound history value)
    (projectionSpec : ∀ pair history, EdgeSpec E projection pair history ↔
      E pair pairs ∧ ∃ value, OrderedPairSpec E pair history value)
    (sectionMap : Realize E ![sectionGraph, histories, pairs] (mapsTo 0 1 2))
    (rightInverse : ∀ history pair, E history histories → EdgeSpec E sectionGraph history pair →
      EdgeSpec E projection pair history) :
    ∃ selector, Selector E target bound selector := by
  have sectionMaps := (realize_mapsTo E ![sectionGraph, histories, pairs] 0 1 2).mp sectionMap
  have sectionValues := ((realize_functionOn E ![sectionGraph, histories] 0 1).mp sectionMaps.1).2
  have total (history : M) (inHistories : E history histories) :
      ∃! value, Realize E (Fin.snoc (Fin.snoc ![sectionGraph] history) value) chosenSecond := by
    obtain ⟨pair, edge, onlyPair⟩ := sectionValues history inHistories
    obtain ⟨_, value, pairSpec⟩ := (projectionSpec pair history).mp (rightInverse history pair inHistories edge)
    refine ⟨value, (realize_chosenSecond E sectionGraph history value).mpr ⟨pair, edge, pairSpec⟩, ?_⟩
    intro other h
    obtain ⟨otherPair, otherEdge, otherSpec⟩ := (realize_chosenSecond E sectionGraph history other).mp h
    have same := onlyPair otherPair otherEdge
    subst otherPair
    exact (orderedPair_injective E otherSpec pairSpec).2
  obtain ⟨selector, graph, edges⟩ := exists_functionGraph E model chosenSecond ![sectionGraph] histories total
  have spec (history value : M) : EdgeSpec E selector history value ↔
      E history histories ∧ ∃ pair, EdgeSpec E sectionGraph history pair ∧ OrderedPairSpec E pair history value :=
    ((realize_edge E ![selector, history, value] 0 1 2).symm.trans (edges history value)).trans
      (and_congr_right fun _ => realize_chosenSecond E sectionGraph history value)
  refine ⟨selector, fun index history inBound proper => ?_⟩
  have inHistories := (historiesSpec history).mpr ⟨index, inBound, proper⟩
  constructor
  · exact ((realize_functionOn E ![selector, histories] 0 1).mp graph).2 history inHistories
  · intro value edge
    obtain ⟨_, pair, sectionEdge, pairSpec⟩ := (spec history value).mp edge
    have pairIn := sectionMaps.2 history pair inHistories sectionEdge
    obtain ⟨h', value', _, _, pairSpec', index', bound', proper', target', fresh'⟩ :=
      (pairsSpec pair).mp pairIn
    obtain ⟨sameHistory, sameValue⟩ := orderedPair_injective E pairSpec' pairSpec
    subst h'
    subst value'
    have onIndex := ((realize_mapsTo E ![history, index, target] 0 1 2).mp
      ((realize_injection E ![history, index, target] 0 1 2).mp proper.1).1).1
    have onIndex' := ((realize_mapsTo E ![history, index', target] 0 1 2).mp
      ((realize_injection E ![history, index', target] 0 1 2).mp proper'.1).1).1
    have sameIndex := graph_domain_unique E model onIndex' onIndex
    change index' = index at sameIndex
    subst index'
    exact ⟨target', fresh'⟩

/-- If the canonical map forgetting the fresh point has an internal section,
then the target is well-orderable. -/
theorem wellorderable_of_forgetSection (model : Models E ZF) (target : M)
    (sectionExists : ∀ bound histories pairs projection,
      Realize E ![bound] (ordinal 0) →
      (∀ history, E history histories ↔ ∃ index, E index bound ∧ Proper E target index history) →
      (∀ pair, E pair pairs ↔ ∃ history value, E history histories ∧ E value target ∧
        OrderedPairSpec E pair history value ∧ Eligible E target bound history value) →
      Realize E ![projection, pairs, histories] (surjection 0 1 2) →
      (∀ pair history, EdgeSpec E projection pair history ↔
        E pair pairs ∧ ∃ value, OrderedPairSpec E pair history value) →
      ∃ sectionGraph, Realize E ![sectionGraph, histories, pairs] (mapsTo 0 1 2) ∧
        ∀ history pair, E history histories → EdgeSpec E sectionGraph history pair →
          EdgeSpec E projection pair history) :
    Realize E ![target] (wellorderable 0) := by
  obtain ⟨bound, hartogs, _⟩ := existsUnique_hartogs E model target
  obtain ⟨histories, historiesSpec⟩ := exists_properHistories E model hartogs.1
  obtain ⟨pairs, pairsSpec⟩ := exists_eligiblePairs E model historiesSpec
  obtain ⟨projection, surjection, projectionSpec⟩ := exists_forgetSurjection E model historiesSpec pairsSpec
  obtain ⟨sectionGraph, sectionMap, inverse⟩ :=
    sectionExists bound histories pairs projection hartogs.1 historiesSpec pairsSpec surjection projectionSpec
  obtain ⟨selector, selects⟩ :=
    exists_selector_of_section E model historiesSpec pairsSpec projectionSpec sectionMap inverse
  exact wellorderable_of_selector E model hartogs selects

end OAI.PartitionConsistency.InternalPartialEnumeration
