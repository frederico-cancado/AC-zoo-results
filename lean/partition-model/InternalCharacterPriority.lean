import InternalIndexedFiniteStages
import InternalSubsetLexOrder

/-! Priority from finite stages for characters coded by subsets of an ordinal. -/

namespace OAI.PartitionConsistency.InternalCharacterPriority

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalIndexedFiniteStages InternalWellOrderCodes InternalSubsetLexOrder
open InternalPowerSets InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- Eligible subsets of an ordinal admit a priority well-order when they are
covered by finite stages over a well-ordered parameter set. -/
theorem exists_characterPriority (model : Models E ZF)
    {points parameters inputs stages point eligible kappa parameterOrder : M}
    (cart : Realize E ![inputs, points, parameters] (cartesian 0 1 2))
    (stagesOn : Realize E ![stages, inputs] (functionOn 0 1))
    (finite : ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula)
    (paramOrder : WellOrderCode E parameters parameterOrder)
    (pointIn : E point points)
    (covered : ∀ x, E x eligible → ∃ parameter pair stage, E parameter parameters ∧
      OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧ E x stage)
    (ordinal : Realize E ![kappa] (ordinal 0))
    (characterSub : ∀ x, E x eligible → ∀ i, E i x → E i kappa) :
    ∃ priority, WellOrderCode E eligible priority := by
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model kappa
  have sub (x : M) (hx : E x eligible) : E x power := (powerSpec x).mpr (characterSub x hx)
  obtain ⟨embedding, embeddingInj⟩ := exists_inclusion_injection E model sub
  obtain ⟨tie, tieOrder⟩ := exists_order_of_subsetEmbedding E model ordinal powerSpec embeddingInj
  exact exists_priority_of_wellOrderedStages E model cart stagesOn finite paramOrder pointIn covered tieOrder

private def eligibleAtPoint : Formula 4 :=
  .ex (.ex (.ex ((Formula.mem 4 2).conj ((orderedPair 5 1 4).conj
    ((edge 0 5 6).conj (Formula.mem 3 6))))))

private theorem realize_eligibleAtPoint (stages point parameters character : M) :
    Realize E (Fin.snoc ![stages, point, parameters] character) eligibleAtPoint ↔
      ∃ parameter pair stage, E parameter parameters ∧ OrderedPairSpec E pair point parameter ∧
        EdgeSpec E stages pair stage ∧ E character stage := by
  simp [eligibleAtPoint, Realize, realize_edge, realize_orderedPair]

/-- Separation forms exactly the characters in the supplied universe which
occur in some finite stage at the given point. -/
theorem exists_stageEligibleSet (model : Models E ZF)
    (stages point parameters characters : M) :
    ∃ eligible, ∀ character, E character eligible ↔ E character characters ∧
      ∃ parameter pair stage, E parameter parameters ∧ OrderedPairSpec E pair point parameter ∧
        EdgeSpec E stages pair stage ∧ E character stage := by
  obtain ⟨eligible, spec⟩ := (realize_separation E eligibleAtPoint).mp
    (model _ (IsZFAxiom.separation eligibleAtPoint)) ![stages, point, parameters] characters
  exact ⟨eligible, fun character => (spec character).trans
    (and_congr_right fun _ => realize_eligibleAtPoint E stages point parameters character)⟩

/-- The stage-defined eligible set is well-orderable under a supplied
well-order of the stage parameters. -/
theorem exists_priority_for_stageEligibleSet (model : Models E ZF)
    {points parameters inputs stages point characters kappa parameterOrder : M}
    (cart : Realize E ![inputs, points, parameters] (cartesian 0 1 2))
    (stagesOn : Realize E ![stages, inputs] (functionOn 0 1))
    (finite : ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula)
    (paramOrder : WellOrderCode E parameters parameterOrder)
    (pointIn : E point points)
    (ordinal : Realize E ![kappa] (ordinal 0))
    (characterSub : ∀ x, E x characters → ∀ i, E i x → E i kappa) :
    ∃ eligible priority, WellOrderCode E eligible priority ∧
      ∀ character, E character eligible ↔ E character characters ∧
        ∃ parameter pair stage, E parameter parameters ∧ OrderedPairSpec E pair point parameter ∧
          EdgeSpec E stages pair stage ∧ E character stage := by
  obtain ⟨eligible, spec⟩ := exists_stageEligibleSet E model stages point parameters characters
  obtain ⟨priority, priorityOrder⟩ := exists_characterPriority E model cart stagesOn finite paramOrder pointIn
    (fun x hx => ((spec x).mp hx).2) ordinal (fun x hx => characterSub x ((spec x).mp hx).1)
  exact ⟨eligible, priority, priorityOrder, spec⟩

#print axioms exists_stageEligibleSet
#print axioms exists_priority_for_stageEligibleSet
#print axioms exists_characterPriority

end OAI.PartitionConsistency.InternalCharacterPriority
