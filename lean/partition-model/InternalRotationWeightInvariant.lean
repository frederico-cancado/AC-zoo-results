import InternalWordRotations
import InternalGroupEvaluationProduct

/-! Evaluating a rotated word in an abelian group preserves its total weight. -/
namespace OAI.PartitionConsistency.InternalRotationWeightInvariant

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordFold InternalWordConcatenation InternalWordMonoid
  InternalGroupTable InternalGroupEvaluationProduct InternalWordRotations

variable {M : Type*} (E : M → M → Prop)

/-- The product of a word's letter weights is unchanged by cyclic rotation,
when the target group is commutative. This applies to any internal ZF model. -/
theorem wordRotation_preserves_abelianWeight (model : Models E ZF)
    {w alphabet words product action values carrier square op unit source result sourceValue resultValue : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op unit)
    (comm : ∀ a b ab ba, E a carrier → E b carrier →
      StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (letters : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (cart : Realize E ![product, carrier, alphabet] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ s a t, StepValue E action s a t ↔
      E s carrier ∧ E a alphabet ∧ ∃ v, EdgeSpec E values a v ∧ StepValue E op s v t)
    (rotation : WordRotation E w alphabet words source result)
    (sourceFold : WordFold E w alphabet action carrier unit source sourceValue)
    (resultFold : WordFold E w alphabet action carrier unit result resultValue) : sourceValue = resultValue := by
  obtain ⟨left, right, leftIn, rightIn, sourceConcat, resultConcat⟩ := rotation
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  obtain ⟨leftValue, ⟨_, leftRaw⟩, _⟩ :=
    existsUnique_wordFold E model omegaSpec cart actionMap group.1 ((codes left).mp leftIn)
  obtain ⟨rightValue, ⟨_, rightRaw⟩, _⟩ :=
    existsUnique_wordFold E model omegaSpec cart actionMap group.1 ((codes right).mp rightIn)
  have leftFold := (realize_wordFold E _ 0 1 2 3 4 5 6).mp leftRaw
  have rightFold := (realize_wordFold E _ 0 1 2 3 4 5 6).mp rightRaw
  have sourceProduct := wordFold_group_concat E model omegaSpec wordsSpec group letters cart actionMap actionStep
    leftIn rightIn leftFold sourceConcat rightFold sourceFold
  have resultProduct := wordFold_group_concat E model omegaSpec wordsSpec group letters cart actionMap actionStep
    rightIn leftIn rightFold resultConcat leftFold resultFold
  exact comm leftValue rightValue sourceValue resultValue (wordFold_mem E leftFold) (wordFold_mem E rightFold)
    sourceProduct resultProduct

end OAI.PartitionConsistency.InternalRotationWeightInvariant
