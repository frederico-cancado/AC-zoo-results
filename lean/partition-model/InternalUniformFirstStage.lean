import InternalUniformIndexedStages
import InternalFiniteStagePriority

/-! Uniform graphs of first successful ordinal stages. -/

namespace OAI.PartitionConsistency.InternalUniformFirstStage

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteStagePriority InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

private def firstGraphValue : Formula 5 :=
  .ex (.ex ((edge 0 3 5).conj ((edge 1 3 6).conj ((functionOn 4 5).conj
    (.all (.all ((edge 4 7 8).iff ((Formula.mem 7 5).conj
      (rename ![6, 2, 7, 8] firstStage)))))))))

private theorem realize_firstGraphValue (eligibles indexedGraphs theta point first : M) :
    Realize E (Fin.snoc (Fin.snoc ![eligibles, indexedGraphs, theta] point) first) firstGraphValue ↔
      ∃ eligible indexed, EdgeSpec E eligibles point eligible ∧ EdgeSpec E indexedGraphs point indexed ∧
        Realize E ![first, eligible] (functionOn 0 1) ∧ ∀ x i, EdgeSpec E first x i ↔ E x eligible ∧
          Realize E (Fin.snoc (Fin.snoc ![indexed, theta] x) i) firstStage := by
  have env (eligible indexed x i : M) :
      ![eligibles, indexedGraphs, theta, point, first, eligible, indexed, x, i] ∘ ![6, 2, 7, 8] =
        Fin.snoc (Fin.snoc ![indexed, theta] x) i := by
    funext k; fin_cases k <;> rfl
  simp [firstGraphValue, Realize, realize_rename, realize_edge, realize_functionOn, env,
    Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- A definable family of finite stages and their covered eligible sets has a
single internal graph assigning each point its first-stage graph. -/
theorem exists_uniformFirstStageGraphs (model : Models E ZF)
    {points eligibles indexedGraphs theta : M}
    (ordinal : Realize E ![theta] (ordinal 0))
    (eligibleOn : Realize E ![eligibles, points] (functionOn 0 1))
    (indexedOn : Realize E ![indexedGraphs, points] (functionOn 0 1))
    (stageOn : ∀ point indexed, EdgeSpec E indexedGraphs point indexed →
      Realize E ![indexed, theta] (functionOn 0 1))
    (stageFinite : ∀ point indexed i stage, EdgeSpec E indexedGraphs point indexed → E i theta →
      EdgeSpec E indexed i stage → Realize E ![stage] finiteFormula)
    (covered : ∀ point eligible indexed x, E point points → EdgeSpec E eligibles point eligible →
      EdgeSpec E indexedGraphs point indexed → E x eligible →
      ∃ i stage, E i theta ∧ EdgeSpec E indexed i stage ∧ E x stage) :
    ∃ firstGraphs, Realize E ![firstGraphs, points] (functionOn 0 1) ∧
      ∀ point first, EdgeSpec E firstGraphs point first ↔ E point points ∧ ∃ eligible indexed,
        EdgeSpec E eligibles point eligible ∧ EdgeSpec E indexedGraphs point indexed ∧
        Realize E ![first, eligible] (functionOn 0 1) ∧ ∀ x i, EdgeSpec E first x i ↔ E x eligible ∧
          Realize E (Fin.snoc (Fin.snoc ![indexed, theta] x) i) firstStage := by
  have eligibleValues := ((realize_functionOn E ![eligibles, points] 0 1).mp eligibleOn).2
  have indexedValues := ((realize_functionOn E ![indexedGraphs, points] 0 1).mp indexedOn).2
  have total (point : M) (pointIn : E point points) : ∃! first,
      Realize E (Fin.snoc (Fin.snoc ![eligibles, indexedGraphs, theta] point) first) firstGraphValue := by
    obtain ⟨eligible, eligibleEdge, eligibleUnique⟩ := eligibleValues point pointIn
    obtain ⟨indexed, indexedEdge, indexedUnique⟩ := indexedValues point pointIn
    obtain ⟨first, maps, spec, _⟩ := exists_firstStageGraph E model ordinal (stageOn point indexed indexedEdge)
      (fun i stage hi edge => stageFinite point indexed i stage indexedEdge hi edge)
      (fun x hx => covered point eligible indexed x pointIn eligibleEdge indexedEdge hx)
    have on := ((realize_mapsTo E ![first, eligible, theta] 0 1 2).mp maps).1
    refine ⟨first, (realize_firstGraphValue E eligibles indexedGraphs theta point first).mpr
      ⟨eligible, indexed, eligibleEdge, indexedEdge, on, spec⟩, ?_⟩
    intro other h
    obtain ⟨eligible', indexed', eligEdge', indexEdge', otherOn, otherSpec⟩ :=
      (realize_firstGraphValue E eligibles indexedGraphs theta point other).mp h
    have eqEligible := eligibleUnique eligible' eligEdge'
    have eqIndexed := indexedUnique indexed' indexEdge'
    subst eligible'
    subst indexed'
    apply graph_eq_of_edges E model otherOn on
    intro x i
    exact (otherSpec x i).trans (spec x i).symm
  obtain ⟨firstGraphs, on, edges⟩ := exists_functionGraph E model firstGraphValue
    ![eligibles, indexedGraphs, theta] points total
  exact ⟨firstGraphs, on, fun point first => (realize_edge E ![firstGraphs, point, first] 0 1 2).symm.trans
    ((edges point first).trans (and_congr_right fun _ => realize_firstGraphValue E eligibles indexedGraphs theta point first))⟩

/-- Any graph with the first-stage specification has finite fibers and maps
into the stage ordinal. -/
theorem firstStageGraph_maps_and_finiteFibers (model : Models E ZF)
    {eligible theta indexed first : M}
    (ordinal : Realize E ![theta] (ordinal 0))
    (stages : Realize E ![indexed, theta] (functionOn 0 1))
    (stageFinite : ∀ i stage, E i theta → EdgeSpec E indexed i stage → Realize E ![stage] finiteFormula)
    (covered : ∀ x, E x eligible → ∃ i stage, E i theta ∧ EdgeSpec E indexed i stage ∧ E x stage)
    (firstOn : Realize E ![first, eligible] (functionOn 0 1))
    (firstSpec : ∀ x i, EdgeSpec E first x i ↔ E x eligible ∧
      Realize E (Fin.snoc (Fin.snoc ![indexed, theta] x) i) firstStage) :
    Realize E ![first, eligible, theta] (mapsTo 0 1 2) ∧
      ∀ i, E i theta → ∃ fiber, Realize E ![fiber] finiteFormula ∧
        ∀ x, E x fiber ↔ E x eligible ∧ EdgeSpec E first x i := by
  obtain ⟨canonical, maps, spec, fibers⟩ := exists_firstStageGraph E model ordinal stages stageFinite covered
  have canonicalOn := ((realize_mapsTo E ![canonical, eligible, theta] 0 1 2).mp maps).1
  have same := graph_eq_of_edges E model firstOn canonicalOn fun x i => (firstSpec x i).trans (spec x i).symm
  exact same.symm ▸ ⟨maps, fibers⟩

#print axioms firstStageGraph_maps_and_finiteFibers
#print axioms exists_uniformFirstStageGraphs

end OAI.PartitionConsistency.InternalUniformFirstStage
