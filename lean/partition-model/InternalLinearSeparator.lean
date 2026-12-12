import InternalLinearComplement
import InternalLinearMapComposition
import InternalLinearMapZero

/-! Separating two zero-one eigenvectors of an internal linear map. -/

namespace OAI.PartitionConsistency.InternalLinearSeparator

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalProjectionLinearity InternalLinearComplement InternalLinearMapComposition InternalLinearMapZero

variable {M : Type*} (E : M → M → Prop)

/-- Opposite zero-one eigenvalues yield a linear map that fixes the first
vector and kills the second. -/
theorem opposite_eigenvectors_separated (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action operator first second : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (firstIn : E first vectors) (secondIn : E second vectors)
    (opposite : (EdgeSpec E operator first first ∧ EdgeSpec E operator second zero) ∨
      (EdgeSpec E operator first zero ∧ EdgeSpec E operator second second)) :
    ∃ separator, LinearMapSpec E scalars vectors add action separator ∧
      EdgeSpec E separator first first ∧ EdgeSpec E separator second zero := by
  rcases opposite with direct | reverse
  · exact ⟨operator, linear, direct.1, direct.2⟩
  · obtain ⟨complement, complementLinear, equation⟩ := exists_linearComplement E model space linear
    have info := (realize_mapsTo E ![complement, vectors, vectors] 0 1 2).mp complementLinear.1
    obtain ⟨a, ea, _⟩ := ((realize_functionOn E ![complement, vectors] 0 1).mp info.1).2 first firstIn
    obtain ⟨b, eb, _⟩ := ((realize_functionOn E ![complement, vectors] 0 1).mp info.1).2 second secondIn
    have eaEq := (complement_swaps_zero_and_fixed E model space complementLinear.1 equation firstIn ea).2 reverse.1
    have ebEq := (complement_swaps_zero_and_fixed E model space complementLinear.1 equation secondIn eb).1 reverse.2
    exact ⟨complement, complementLinear, eaEq ▸ ea, ebEq ▸ eb⟩

/-- An additional separator can be composed with an existing isolator when
it fixes or kills each previously isolated vector. -/
theorem extend_isolator (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      oldSeparator newSeparator target newlyKilled oldSet : M}
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (oldLinear : LinearMapSpec E scalars vectors add action oldSeparator)
    (newLinear : LinearMapSpec E scalars vectors add action newSeparator)
    (targetIn : E target vectors) (newlyIn : E newlyKilled vectors)
    (oldFixed : EdgeSpec E oldSeparator target target) (newFixed : EdgeSpec E newSeparator target target)
    (newKilled : EdgeSpec E newSeparator newlyKilled zero)
    (oldSetSub : ∀ v, E v oldSet → E v vectors)
    (oldKills : ∀ v, E v oldSet → EdgeSpec E oldSeparator v zero)
    (newStable : ∀ v, E v oldSet → EdgeSpec E newSeparator v v ∨ EdgeSpec E newSeparator v zero) :
    ∃ combined, LinearMapSpec E scalars vectors add action combined ∧
      EdgeSpec E combined target target ∧ EdgeSpec E combined newlyKilled zero ∧
      ∀ v, E v oldSet → EdgeSpec E combined v zero := by
  obtain ⟨combined, combinedLinear, edges⟩ := exists_composedLinearMap E model space newLinear oldLinear
  have oldZero := linearMap_zero E model field space oldLinear
  refine ⟨combined, combinedLinear, (edges target target).mpr ⟨targetIn, target, newFixed, oldFixed⟩,
    (edges newlyKilled zero).mpr ⟨newlyIn, zero, newKilled, oldZero⟩, ?_⟩
  intro v hv
  rcases newStable v hv with fixed | killed
  · exact (edges v zero).mpr ⟨oldSetSub v hv, v, fixed, oldKills v hv⟩
  · exact (edges v zero).mpr ⟨oldSetSub v hv, zero, killed, oldZero⟩

#print axioms opposite_eigenvectors_separated
#print axioms extend_isolator

end OAI.PartitionConsistency.InternalLinearSeparator
