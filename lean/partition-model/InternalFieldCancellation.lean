import InternalFields

/-! Cancellation consequences of the internal field table. -/

namespace OAI.PartitionConsistency.InternalFieldCancellation

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFields

variable {M : Type*} (E : M → M → Prop)

/-- A nonzero scalar cannot annihilate another nonzero scalar. -/
theorem nonzero_mul_eq_zero (model : Models E ZF)
    {scalars square add mul zero one a b : M}
    (field : FieldTable E scalars square add mul zero one)
    (aIn : E a scalars) (bIn : E b scalars) (aNe : a ≠ zero)
    (product : StepValue E mul a b zero) : b = zero := by
  obtain ⟨inv, invIn, inverse⟩ := field.inverse a aIn aNe
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨reverse, ⟨_, reverseStep⟩, _⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap invIn aIn
  have same := field.mulComm a inv one reverse aIn invIn inverse reverseStep
  have reverseInverse : StepValue E mul inv a one := same.symm ▸ reverseStep
  exact field.scalarLaws.mulAssoc inv a b one zero b zero invIn aIn bIn reverseInverse product
    (field.scalarLaws.mulUnit b bIn) (field.scalarLaws.zeroAbsorbs inv invIn)

#print axioms nonzero_mul_eq_zero

end OAI.PartitionConsistency.InternalFieldCancellation
