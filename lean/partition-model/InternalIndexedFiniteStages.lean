import InternalFiniteStagePriority
import InternalPointReachabilitySystem

/-! Reindex finite stages by an ordinal when their parameter set is well-ordered. -/

namespace OAI.PartitionConsistency.InternalIndexedFiniteStages

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteStagePriority InternalWellOrderCodes

variable {M : Type*} (E : M → M → Prop)

private def indexedValue : Formula 5 :=
  .ex (.ex ((edge 0 3 5).conj ((orderedPair 6 2 5).conj (edge 1 6 4))))

private theorem realize_indexedValue (enumeration stages point index result : M) :
    Realize E (Fin.snoc (Fin.snoc ![enumeration, stages, point] index) result) indexedValue ↔
      ∃ parameter pair, EdgeSpec E enumeration index parameter ∧ OrderedPairSpec E pair point parameter ∧
        EdgeSpec E stages pair result := by
  simp [indexedValue, Realize, realize_edge, realize_orderedPair]

/-- An ordinal enumeration of stage parameters induces ordinal-indexed finite
stages for each point; this does not assume or establish character coverage. -/
theorem exists_indexedFiniteStages (model : Models E ZF)
    {points parameters inputs stages theta enumeration point : M}
    (cart : Realize E ![inputs, points, parameters] (cartesian 0 1 2))
    (stagesOn : Realize E ![stages, inputs] (functionOn 0 1))
    (finite : ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula)
    (enumMap : Realize E ![enumeration, theta, parameters] (mapsTo 0 1 2))
    (pointIn : E point points) :
    ∃ indexed, Realize E ![indexed, theta] (functionOn 0 1) ∧
      (∀ i result, EdgeSpec E indexed i result ↔ E i theta ∧ ∃ parameter pair,
        EdgeSpec E enumeration i parameter ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair result) ∧
      ∀ i result, EdgeSpec E indexed i result → Realize E ![result] finiteFormula := by
  have em := (realize_mapsTo E ![enumeration, theta, parameters] 0 1 2).mp enumMap
  have total (i : M) (hi : E i theta) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![enumeration, stages, point] i) result) indexedValue := by
    obtain ⟨parameter, paramEdge, paramUnique⟩ := ((realize_functionOn E ![enumeration, theta] 0 1).mp em.1).2 i hi
    have paramIn := em.2 i parameter hi paramEdge
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model point parameter
    have pairIn := (realize_cartesian E ![inputs, points, parameters] 0 1 2).mp cart pair |>.mpr
      ⟨point, parameter, pointIn, paramIn, pairSpec⟩
    obtain ⟨result, stageEdge, stageUnique⟩ := ((realize_functionOn E ![stages, inputs] 0 1).mp stagesOn).2 pair pairIn
    refine ⟨result, (realize_indexedValue E enumeration stages point i result).mpr ⟨parameter, pair, paramEdge, pairSpec, stageEdge⟩, ?_⟩
    intro other h
    obtain ⟨otherParam, otherPair, otherParamEdge, otherPairSpec, otherStageEdge⟩ :=
      (realize_indexedValue E enumeration stages point i other).mp h
    have eqParam := paramUnique otherParam otherParamEdge
    subst otherParam
    have eqPair := orderedPair_unique E model otherPairSpec pairSpec
    subst otherPair
    exact stageUnique other otherStageEdge
  obtain ⟨indexed, indexedOn, raw⟩ := exists_functionGraph E model indexedValue ![enumeration, stages, point] theta total
  have edges (i result : M) : EdgeSpec E indexed i result ↔ E i theta ∧ ∃ parameter pair,
      EdgeSpec E enumeration i parameter ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair result :=
    (realize_edge E ![indexed, i, result] 0 1 2).symm.trans
      ((raw i result).trans (and_congr_right fun _ => realize_indexedValue E enumeration stages point i result))
  refine ⟨indexed, indexedOn, edges, ?_⟩
  intro i result edge
  obtain ⟨_, parameter, pair, _, _, stageEdge⟩ := (edges i result).mp edge
  exact finite pair result stageEdge

/-- An ordinal enumeration and finite stages yield a priority order whenever
all eligible characters occur in a stage and a linear tie-breaker is supplied. -/
theorem exists_priority_of_indexedStages (model : Models E ZF)
    {points parameters inputs stages theta enumeration point eligible tie : M}
    (cart : Realize E ![inputs, points, parameters] (cartesian 0 1 2))
    (stagesOn : Realize E ![stages, inputs] (functionOn 0 1))
    (finite : ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula)
    (ordinal : Realize E ![theta] (ordinal 0))
    (enumSurj : Realize E ![enumeration, theta, parameters] (surjection 0 1 2))
    (pointIn : E point points)
    (covered : ∀ x, E x eligible → ∃ parameter pair stage, E parameter parameters ∧
      OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧ E x stage)
    (tieOrder : InternalFiniteLinearOrder.LinearOn E tie eligible) :
    ∃ indexed first priority, Realize E ![indexed, theta] (functionOn 0 1) ∧
      Realize E ![first, eligible, theta] (mapsTo 0 1 2) ∧ WellOrderCode E eligible priority := by
  have em := (realize_surjection E ![enumeration, theta, parameters] 0 1 2).mp enumSurj
  obtain ⟨indexed, on, edges, finiteIndexed⟩ := exists_indexedFiniteStages E model cart stagesOn finite em.1 pointIn
  have indexedCovered (x : M) (hx : E x eligible) : ∃ i stage, E i theta ∧ EdgeSpec E indexed i stage ∧ E x stage := by
    obtain ⟨parameter, pair, stage, paramIn, pairSpec, stageEdge, member⟩ := covered x hx
    obtain ⟨i, hi, edge⟩ := em.2 parameter paramIn
    exact ⟨i, stage, hi, (edges i stage).mpr ⟨hi, parameter, pair, edge, pairSpec, stageEdge⟩, member⟩
  obtain ⟨first, priority, maps, priorityOrder, _, _⟩ :=
    exists_priority_of_finiteStages E model ordinal on (fun i stage _ edge => finiteIndexed i stage edge) indexedCovered tieOrder
  exact ⟨indexed, first, priority, on, maps, priorityOrder⟩

/-- A well-order of the stage parameters can be converted into the ordinal
indexing needed by the finite-stage priority construction. -/
theorem exists_priority_of_wellOrderedStages (model : Models E ZF)
    {points parameters inputs stages point eligible tie parameterOrder : M}
    (cart : Realize E ![inputs, points, parameters] (cartesian 0 1 2))
    (stagesOn : Realize E ![stages, inputs] (functionOn 0 1))
    (finite : ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula)
    (paramOrder : WellOrderCode E parameters parameterOrder)
    (pointIn : E point points)
    (covered : ∀ x, E x eligible → ∃ parameter pair stage, E parameter parameters ∧
      OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧ E x stage)
    (tieOrder : InternalFiniteLinearOrder.LinearOn E tie eligible) :
    ∃ priority, WellOrderCode E eligible priority := by
  obtain ⟨theta, forward, presentation⟩ := exists_ordinalPresentation E model paramOrder
  obtain ⟨enumeration, _, enumSurj, _⟩ := exists_inverse_bijection E model presentation.injection presentation.surjection
  obtain ⟨_, _, priority, _, _, priorityOrder⟩ :=
    exists_priority_of_indexedStages E model cart stagesOn finite presentation.ordinal enumSurj pointIn covered tieOrder
  exact ⟨priority, priorityOrder⟩

#print axioms exists_priority_of_wellOrderedStages
#print axioms exists_priority_of_indexedStages

#print axioms exists_indexedFiniteStages

end OAI.PartitionConsistency.InternalIndexedFiniteStages
