import InternalTranspositionInduction
import InternalWordFoldLaws
import InternalBasisNonzero

/-! Appending or reordering an inserted zero preserves an internal group fold. -/

namespace OAI.PartitionConsistency.InternalZeroInsertion

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordFold InternalWordFoldLaws InternalGroupTable
open InternalZeroWordFold InternalEnumerationReordering InternalTranspositionInduction

variable {M : Type*} (E : M → M → Prop)

/-- Appending the group identity to an internal word leaves its fold unchanged. -/
theorem wordFold_append_identity (model : Models E ZF)
    {w carrier square op zero before after x y : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (append : Realize E ![before, zero, after] (wordAppend 0 1 2))
    (beforeFold : WordFold E w carrier op carrier zero before x)
    (afterFold : WordFold E w carrier op carrier zero after y) : x = y := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have step := wordFold_append_value E model omegaSpec cart group.2.2.1 group.1 append beforeFold afterFold
  have xIn := wordFold_result_mem E beforeFold
  have yIn := wordFold_result_mem E afterFold
  obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart group.2.2.1 xIn group.1
  exact (unique x ⟨xIn, (group.2.2.2.2.1 x xIn).2⟩).trans (unique y ⟨yIn, step⟩).symm

/-- Inserting the identity anywhere, described by appending it and then
reordering the longer word, leaves the fold unchanged. -/
theorem wordFold_reordered_append_identity (model : Models E ZF)
    {w carrier square op zero before appended after x y z : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (append : Realize E ![before, zero, appended] (wordAppend 0 1 2))
    (reorder : WordReordering E w carrier appended after)
    (beforeFold : WordFold E w carrier op carrier zero before x)
    (appendedFold : WordFold E w carrier op carrier zero appended y)
    (afterFold : WordFold E w carrier op carrier zero after z) : x = z := by
  exact (wordFold_append_identity E model omegaSpec group append beforeFold appendedFold).trans
    (wordFold_reordering_invariant E model omegaSpec group comm appended after y z reorder appendedFold afterFold)

/-- Appending a basis term with zero coefficient preserves the value of
an encoded linear-combination fold. -/
theorem combinationFold_append_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval before letter after vector x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : InternalFunctionVectorSpace.VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : InternalLinearBasis.CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (letterPair : OrderedPairSpec E letter scalarZero vector)
    (vectorIn : E vector vectors)
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (beforeFold : WordFold E w alphabet eval vectors zero before x)
    (afterFold : WordFold E w alphabet eval vectors zero after y) : x = y := by
  have transition := wordFold_append_value E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1
    append beforeFold afterFold
  obtain ⟨_, _, scalar', vector', scaled, pair', scale, sum⟩ := (setup.2.2.2 x letter y).mp transition
  obtain ⟨eqScalar, eqVector⟩ := orderedPair_injective E pair' letterPair
  subst scalar'
  subst vector'
  have scaledZero := InternalBasisNonzero.zeroScalar_action E model field space vectorIn scale
  subst scaled
  have xIn := wordFold_result_mem E beforeFold
  have yIn := wordFold_result_mem E afterFold
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 xIn space.additiveGroup.1
  exact (unique x ⟨xIn, (space.additiveGroup.2.2.2.2.1 x xIn).2⟩).trans (unique y ⟨yIn, sum⟩).symm

#print axioms combinationFold_append_zero

#print axioms wordFold_append_identity
#print axioms wordFold_reordered_append_identity

end OAI.PartitionConsistency.InternalZeroInsertion
