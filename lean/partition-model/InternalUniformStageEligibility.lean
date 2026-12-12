import InternalCharacterPriority

/-! Uniform internal graph of the stage-defined eligible character sets. -/

namespace OAI.PartitionConsistency.InternalUniformStageEligibility

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalCharacterPriority

variable {M : Type*} (E : M → M → Prop)

private def eligibleSetValue : Formula 5 :=
  .all ((Formula.mem 5 4).iff ((Formula.mem 5 2).conj
    (rename ![0, 3, 1, 5] eligibleAtPoint)))

private theorem realize_eligibleSetValue (stages parameters characters point result : M) :
    Realize E (Fin.snoc (Fin.snoc ![stages, parameters, characters] point) result) eligibleSetValue ↔
      ∀ character, E character result ↔ E character characters ∧
        ∃ parameter pair stage, E parameter parameters ∧ OrderedPairSpec E pair point parameter ∧
          EdgeSpec E stages pair stage ∧ E character stage := by
  have env (character : M) :
      ![stages, parameters, characters, point, result, character] ∘ ![0, 3, 1, 5] =
        Fin.snoc ![stages, point, parameters] character := by
    funext i; fin_cases i <;> rfl
  have atChar (character : M) : Realize E ![stages, point, parameters, character] eligibleAtPoint ↔
      ∃ parameter pair stage, E parameter parameters ∧ OrderedPairSpec E pair point parameter ∧
        EdgeSpec E stages pair stage ∧ E character stage := by
    simpa [Fin.snoc, Fin.castLT, Fin.castPred] using realize_eligibleAtPoint E stages point parameters character
  simp [eligibleSetValue, Realize, realize_rename, env, atChar,
    Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- One internal graph assigns each point its set of characters appearing
in one of its stages, intersected with the given character universe. -/
theorem exists_stageEligibleGraph (model : Models E ZF) (points stages parameters characters : M) :
    ∃ graph, Realize E ![graph, points] (functionOn 0 1) ∧
      ∀ point eligible, EdgeSpec E graph point eligible ↔ E point points ∧ ∀ character,
        E character eligible ↔ E character characters ∧
          ∃ parameter pair stage, E parameter parameters ∧ OrderedPairSpec E pair point parameter ∧
            EdgeSpec E stages pair stage ∧ E character stage := by
  have total (point : M) (_ : E point points) : ∃! eligible,
      Realize E (Fin.snoc (Fin.snoc ![stages, parameters, characters] point) eligible) eligibleSetValue := by
    obtain ⟨eligible, spec⟩ := exists_stageEligibleSet E model stages point parameters characters
    refine ⟨eligible, (realize_eligibleSetValue E stages parameters characters point eligible).mpr spec, ?_⟩
    intro other h
    have otherSpec := (realize_eligibleSetValue E stages parameters characters point other).mp h
    exact model_extensionality E model fun character => (otherSpec character).trans (spec character).symm
  obtain ⟨graph, on, edges⟩ := exists_functionGraph E model eligibleSetValue ![stages, parameters, characters] points total
  exact ⟨graph, on, fun point eligible => (realize_edge E ![graph, point, eligible] 0 1 2).symm.trans
    ((edges point eligible).trans (and_congr_right fun _ => realize_eligibleSetValue E stages parameters characters point eligible))⟩

#print axioms exists_stageEligibleGraph

end OAI.PartitionConsistency.InternalUniformStageEligibility
