import InternalWordRotations
import InternalGroupEvaluationProduct
import InternalGroupInnerHom

/-! Every cyclic rotation evaluates to a conjugate in any group. -/
namespace OAI.PartitionConsistency.InternalRotationConjugacy

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordFold InternalWordConcatenation InternalWordMonoid
  InternalGroupTable InternalGroupBridge InternalGroupConjugation InternalGroupInnerHom
  InternalGroupEvaluationProduct InternalWordRotations

variable {M : Type*} (E : M → M → Prop)

/-- A factor-swap rotation evaluates to a conjugate of the original word.
The conjugating element is the value of the second factor. -/
theorem wordRotation_evaluates_to_conjugate (model : Models E ZF)
    {w alphabet words product action values carrier square op unit source result sourceValue resultValue : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op unit)
    (letters : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (cart : Realize E ![product, carrier, alphabet] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ s a t, StepValue E action s a t ↔
      E s carrier ∧ E a alphabet ∧ ∃ v, EdgeSpec E values a v ∧ StepValue E op s v t)
    (rotation : WordRotation E w alphabet words source result)
    (sourceFold : WordFold E w alphabet action carrier unit source sourceValue)
    (resultFold : WordFold E w alphabet action carrier unit result resultValue) :
    ∃ conjugator, E conjugator carrier ∧ Conjugates E carrier op unit sourceValue conjugator resultValue := by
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
  let := groupStructure E model group
  let l : Carrier E (carrier := carrier) := ⟨leftValue, wordFold_mem E leftFold⟩
  let r : Carrier E (carrier := carrier) := ⟨rightValue, wordFold_mem E rightFold⟩
  let s : Carrier E (carrier := carrier) := ⟨sourceValue, wordFold_mem E sourceFold⟩
  let t : Carrier E (carrier := carrier) := ⟨resultValue, wordFold_mem E resultFold⟩
  have sourceEq : l * r = s := (group_mul_spec E model group l r s).mp sourceProduct
  have resultEq : r * l = t := (group_mul_spec E model group r l t).mp resultProduct
  have conjugateEq : t = r * s * r⁻¹ := by
    rw [← resultEq, ← sourceEq]
    group
  exact ⟨rightValue, r.property, (conjugates_iff_group E model group r s t).mpr conjugateEq⟩

end OAI.PartitionConsistency.InternalRotationConjugacy
