import InternalUniformStageEligibility
import InternalIndexedFiniteStages
import InternalPointwiseOperations

/-! A uniform graph of ordinal-indexed stage graphs for all points. -/

namespace OAI.PartitionConsistency.InternalUniformIndexedStages

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalIndexedFiniteStages InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

private def stageGraphValue : Formula 5 :=
  (functionOn 4 2).conj (.all (.all ((edge 4 5 6).iff ((Formula.mem 5 2).conj
    (rename ![0, 1, 3, 5, 6] indexedValue)))))

private theorem realize_stageGraphValue (enumeration stages theta point indexed : M) :
    Realize E (Fin.snoc (Fin.snoc ![enumeration, stages, theta] point) indexed) stageGraphValue ↔
      Realize E ![indexed, theta] (functionOn 0 1) ∧ ∀ i result, EdgeSpec E indexed i result ↔ E i theta ∧ ∃ parameter pair,
        EdgeSpec E enumeration i parameter ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair result := by
  have env (i result : M) :
      ![enumeration, stages, theta, point, indexed, i, result] ∘ ![0, 1, 3, 5, 6] =
        Fin.snoc (Fin.snoc ![enumeration, stages, point] i) result := by
    funext k; fin_cases k <;> rfl
  have atIndex (i result : M) : Realize E ![enumeration, stages, point, i, result] indexedValue ↔
      ∃ parameter pair, EdgeSpec E enumeration i parameter ∧ OrderedPairSpec E pair point parameter ∧
        EdgeSpec E stages pair result := by
    simpa [Fin.snoc, Fin.castLT, Fin.castPred] using realize_indexedValue E enumeration stages point i result
  simp [stageGraphValue, Realize, realize_rename, realize_edge, realize_functionOn, env, atIndex,
    Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- Replacement collects the canonical ordinal-indexed stage graph at each
point, for a supplied map from the ordinal to stage parameters. -/
theorem exists_uniformIndexedStages (model : Models E ZF)
    {points parameters inputs stages theta enumeration : M}
    (cart : Realize E ![inputs, points, parameters] (cartesian 0 1 2))
    (stagesOn : Realize E ![stages, inputs] (functionOn 0 1))
    (finite : ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula)
    (enumMap : Realize E ![enumeration, theta, parameters] (mapsTo 0 1 2)) :
    ∃ graphs, Realize E ![graphs, points] (functionOn 0 1) ∧
      ∀ point indexed, EdgeSpec E graphs point indexed ↔ E point points ∧
        Realize E ![indexed, theta] (functionOn 0 1) ∧ ∀ i result,
        EdgeSpec E indexed i result ↔ E i theta ∧ ∃ parameter pair,
          EdgeSpec E enumeration i parameter ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair result := by
  have total (point : M) (pointIn : E point points) : ∃! indexed,
      Realize E (Fin.snoc (Fin.snoc ![enumeration, stages, theta] point) indexed) stageGraphValue := by
    obtain ⟨indexed, on, spec, _⟩ := exists_indexedFiniteStages E model cart stagesOn finite enumMap pointIn
    refine ⟨indexed, (realize_stageGraphValue E enumeration stages theta point indexed).mpr ⟨on, spec⟩, ?_⟩
    intro other h
    obtain ⟨otherOn, otherSpec⟩ := (realize_stageGraphValue E enumeration stages theta point other).mp h
    apply graph_eq_of_edges E model otherOn on
    intro i value
    exact (otherSpec i value).trans (spec i value).symm
  obtain ⟨graphs, on, edges⟩ := exists_functionGraph E model stageGraphValue ![enumeration, stages, theta] points total
  exact ⟨graphs, on, fun point indexed => (realize_edge E ![graphs, point, indexed] 0 1 2).symm.trans
    ((edges point indexed).trans (and_congr_right fun _ => realize_stageGraphValue E enumeration stages theta point indexed))⟩

#print axioms exists_uniformIndexedStages

end OAI.PartitionConsistency.InternalUniformIndexedStages
