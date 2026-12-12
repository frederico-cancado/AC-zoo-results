import InternalFiniteOrdinalTypes
import InternalFiniteBoundImpliesFinite

/-! Converting a forbidden successor injection into a finite cardinal bound. -/

namespace OAI.PartitionConsistency.InternalFiniteCardinalBound

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteOrdinalTypes InternalFiniteBoundImpliesFinite InternalOrdinalOrder InternalOmegaBounds

variable {M : Type*} (E : M → M → Prop)

/-- If a finite set is enumerated by m, then a set into which successor(m)
does not inject itself injects into the m-element set. -/
theorem finite_target_injects_of_no_successor (model : Models E ZF)
    {w m successor target source coordEnum : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hm : E m w) (succ : SuccessorSpec E successor m)
    (coordInj : Realize E ![coordEnum, m, target] (injection 0 1 2))
    (noLarge : ¬ ∃ f, Realize E ![f, successor, source] (injection 0 1 2)) :
    ∃ embedding, Realize E ![embedding, source, target] (injection 0 1 2) := by
  have successorIn : E successor w := by
    obtain ⟨other, otherIn, otherSucc⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 m hm
    have same : successor = other := model_extensionality E model fun x => (succ x).trans (otherSucc x).symm
    exact same.symm ▸ otherIn
  have sourceFinite := finite_of_no_finite_injection E model omegaSpec successorIn noLarge
  obtain ⟨w', hw', size, sizeIn, enumeration, enumInj, enumSurj⟩ := (realize_finiteFormula E source).mp sourceFinite
  have omegaEq := omega_unique E model hw' omegaSpec
  subst w'
  have ordW := omega_is_ordinal E model omegaSpec
  have ordM := InternalOrdinalBounds.ordinal_of_mem E model ordW hm
  have ordSize := InternalOrdinalBounds.ordinal_of_mem E model ordW sizeIn
  have sizeSub : ∀ x, E x size → E x m := by
    rcases ordinal_trichotomy E model ordM ordSize with equal | mBefore | sizeBefore
    · intro x hx
      exact equal ▸ hx
    · have successorSub : ∀ x, E x successor → E x size := by
        intro x hx
        rcases (succ x).mp hx with before | equal
        · exact ordinal_transitive E ordSize mBefore before
        · exact equal.symm ▸ mBefore
      obtain ⟨inclusion, inclusionInj⟩ := exists_inclusion_injection E model successorSub
      obtain ⟨large, largeInj⟩ := exists_composition_injection E model inclusionInj enumInj
      exact (noLarge ⟨large, largeInj⟩).elim
    · exact fun x hx => ordinal_transitive E ordM sizeBefore hx
  obtain ⟨inclusion, inclusionInj⟩ := exists_inclusion_injection E model sizeSub
  obtain ⟨inverse, inverseInj, _, _⟩ := exists_inverse_bijection E model enumInj enumSurj
  obtain ⟨toM, toMInj⟩ := exists_composition_injection E model inverseInj inclusionInj
  exact exists_composition_injection E model toMInj coordInj

#print axioms finite_target_injects_of_no_successor

end OAI.PartitionConsistency.InternalFiniteCardinalBound
