import InternalIndependentStageCapture
import InternalOrdinalOrder

/-! Least-stage owners for ordinal-indexed internal families. -/

namespace OAI.PartitionConsistency.InternalIndependentStageOwners

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalOrdinalBounds InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

private def stageContains : Formula 4 :=
  (Formula.mem 3 1).conj (.ex ((edge 0 3 4).conj (Formula.mem 2 4)))

private theorem realize_stageContains (stages bound x index : M) :
    Realize E (Fin.snoc (Fin.snoc ![stages, bound] x) index) stageContains ↔
      E index bound ∧ ∃ stage, EdgeSpec E stages index stage ∧ E x stage := by
  simp only [stageContains, Realize, realize_edge]
  rfl

private def leastStage : Formula 4 := stageContains.conj
  (.all (((Formula.mem 4 1).conj (.ex ((edge 0 4 5).conj (Formula.mem 2 5)))).imp
    (Formula.mem 4 3).neg))

private theorem realize_leastStage (stages bound x index : M) :
    Realize E (Fin.snoc (Fin.snoc ![stages, bound] x) index) leastStage ↔
      (E index bound ∧ ∃ stage, EdgeSpec E stages index stage ∧ E x stage) ∧
      ∀ earlier, E earlier bound → (∃ stage, EdgeSpec E stages earlier stage ∧ E x stage) →
        ¬ E earlier index := by
  simp [leastStage, stageContains, Realize, realize_edge, and_imp]

set_option maxHeartbeats 400000 in
/-- If every element of an internal family appears at some ordinal-indexed
stage, Replacement constructs the internal graph assigning its least stage. -/
theorem exists_least_stage_owner (model : Models E ZF) {bound stages family : M}
    (boundOrd : Realize E ![bound] (ordinal 0))
    (covered : ∀ x, E x family → ∃ index stage, E index bound ∧
      EdgeSpec E stages index stage ∧ E x stage) :
    ∃ owners, Realize E ![owners, family, bound] (mapsTo 0 1 2) ∧
      ∀ x index, EdgeSpec E owners x index → E x family ∧ E index bound ∧
        (∃ stage, EdgeSpec E stages index stage ∧ E x stage) ∧
        ∀ earlier, E earlier bound → (∃ stage, EdgeSpec E stages earlier stage ∧ E x stage) →
          ¬ E earlier index := by
  have total (x : M) (hx : E x family) :
      ∃! index, Realize E (Fin.snoc (Fin.snoc ![stages, bound] x) index) leastStage := by
    have env : ![stages, bound, x] = Fin.snoc ![stages, bound] x := by
      funext i
      fin_cases i <;> rfl
    have stageMeaning (a : M) : Realize E (Fin.snoc ![stages, bound, x] a) stageContains ↔
        E a bound ∧ ∃ stage, EdgeSpec E stages a stage ∧ E x stage := by
      rw [env]
      exact realize_stageContains E stages bound x a
    obtain ⟨index, stage, hi, edge, member⟩ := covered x hx
    have witness : ∃ a, Realize E ![a] (ordinal 0) ∧
        Realize E (Fin.snoc ![stages, bound, x] a) stageContains :=
      ⟨index, ordinal_of_mem E model boundOrd hi,
        (stageMeaning index).mpr ⟨hi, stage, edge, member⟩⟩
    obtain ⟨least, ⟨ordLeast, hLeast, minimal⟩, unique⟩ :=
      existsUnique_leastOrdinal (n := 3) E model stageContains ![stages, bound, x] witness
    have meaning := (stageMeaning least).mp hLeast
    refine ⟨least, (realize_leastStage E stages bound x least).mpr ⟨meaning, ?_⟩, ?_⟩
    · intro earlier earlierIn earlierStage
      exact minimal earlier (ordinal_of_mem E model boundOrd earlierIn)
        ((stageMeaning earlier).mpr ⟨earlierIn, earlierStage⟩)
    · intro other hOther
      obtain ⟨hOther, minOther⟩ := (realize_leastStage E stages bound x other).mp hOther
      apply unique other
      refine ⟨ordinal_of_mem E model boundOrd hOther.1,
        (stageMeaning other).mpr hOther, ?_⟩
      intro earlier _ hEarlier
      have hm := (stageMeaning earlier).mp hEarlier
      exact minOther earlier hm.1 hm.2
  obtain ⟨owners, graph, edges⟩ := exists_functionGraph E model leastStage ![stages, bound] family total
  have property (x index : M) (edge : EdgeSpec E owners x index) :
      E x family ∧ (E index bound ∧ ∃ stage, EdgeSpec E stages index stage ∧ E x stage) ∧
      ∀ earlier, E earlier bound → (∃ stage, EdgeSpec E stages earlier stage ∧ E x stage) →
        ¬ E earlier index := by
    have h := (edges x index).mp ((realize_edge E ![owners, x, index] 0 1 2).mpr edge)
    exact ⟨h.1, (realize_leastStage E stages bound x index).mp h.2⟩
  refine ⟨owners, (realize_mapsTo E ![owners, family, bound] 0 1 2).mpr
    ⟨graph, fun x index _ edge => (property x index edge).2.1.1⟩, ?_⟩
  intro x index edge
  obtain ⟨hx, ⟨hi, stage⟩, minimum⟩ := property x index edge
  exact ⟨hx, hi, stage, minimum⟩

end OAI.PartitionConsistency.InternalIndependentStageOwners
