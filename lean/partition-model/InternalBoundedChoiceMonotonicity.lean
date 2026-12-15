import InternalBoundedChoiceEquivalence

/-! Monotonicity of bounded selection and bounded ordinal choice. -/

namespace OAI.PartitionConsistency.InternalBoundedChoiceMonotonicity

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalCoverSelections InternalBoundedOrdinalChoice InternalBoundedSelectionEquivalence

variable {M : Type*} (E : M → M → Prop)

/-- A subchoice bounded by a set injecting into a larger bound is itself
bounded by the larger set; the injection witnesses remain individual. -/
theorem boundedMultipleSelection_mono (model : Models E ZF) {small large f : M}
    (boundInjection : Realize E ![f, small, large] (injection 0 1 2))
    (selection : BoundedMultipleSelection E small) : BoundedMultipleSelection E large := by
  intro family nonempty
  obtain ⟨chosen, graph, chosenSpec⟩ := selection family nonempty
  refine ⟨chosen, graph, ?_⟩
  intro row sub rowIn edge
  obtain ⟨subNonempty, subRow, inject, inj⟩ := chosenSpec row sub rowIn edge
  obtain ⟨composed, composedInj⟩ := exists_composition_injection E model inj boundInjection
  exact ⟨subNonempty, subRow, composed, composedInj⟩

/-- Ordinal choice for a larger bound implies ordinal choice for a smaller
bound that injects into it. -/
theorem boundedOrdinalChoice_of_larger (model : Models E ZF) {small large f : M}
    (boundInjection : Realize E ![f, small, large] (injection 0 1 2))
    (choice : BoundedOrdinalChoice E large) : BoundedOrdinalChoice E small := by
  intro eta ord family nonempty bounded
  apply choice eta ord family nonempty
  intro i row hi edge
  obtain ⟨inject, inj⟩ := bounded i row hi edge
  exact exists_composition_injection E model inj boundInjection

/-- The first-order assertion that bounded multiple selection weakens along
an injection between the bounds. -/
def multipleSelectionMonotone : Sentence :=
  .all (.all (((.ex (injection 2 0 1) : Formula 2)).imp ((multipleSelection 0).imp (multipleSelection 1))))

/-- The encoded monotonicity holds in every model of ZF. -/
theorem realize_multipleSelectionMonotone (model : Models E ZF) :
    Realize E Fin.elim0 multipleSelectionMonotone := by
  intro small large injectionWitness smallSelection
  obtain ⟨f, inj⟩ := injectionWitness
  have inj' : Realize E ![f, small, large] (injection 0 1 2) := by
    apply (realize_injection E ![f, small, large] 0 1 2).mpr
    have info := (realize_injection E (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 small) large) f) 2 0 1).mp inj
    simpa [Fin.snoc, Fin.castPred, Fin.castLT] using info
  have smallMeaning : BoundedMultipleSelection E small := by
    have info := (realize_multipleSelection E (Fin.snoc (Fin.snoc Fin.elim0 small) large) 0).mp smallSelection
    simpa [Fin.snoc, Fin.castPred, Fin.castLT] using info
  have largeMeaning := boundedMultipleSelection_mono E model inj' smallMeaning
  apply (realize_multipleSelection E (Fin.snoc (Fin.snoc Fin.elim0 small) large) 1).mpr
  simpa [Fin.snoc, Fin.castPred, Fin.castLT] using largeMeaning

/-- First-order completeness yields a finite ZF derivation of the encoded
monotonicity principle. -/
theorem derives_multipleSelectionMonotone :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 multipleSelectionMonotone) := by
  classical
  let sentence := multipleSelectionMonotone
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_multipleSelectionMonotone member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalBoundedChoiceMonotonicity
