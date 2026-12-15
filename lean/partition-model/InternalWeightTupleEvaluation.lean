import InternalPointwiseWordMap
import InternalMappedGroupFold
import InternalRotationWeightInvariant

/-! A weight tuple folds to the source word's group-valued evaluation. -/
namespace OAI.PartitionConsistency.InternalWeightTupleEvaluation

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordFold InternalWordMonoid InternalGroupTable
  InternalPointwiseWordMap InternalMappedGroupFold InternalWordRotations InternalRotationWeightInvariant

variable {M : Type*} (E : M → M → Prop)

/-- Pointwise letter weights sum (or multiply) to the same value as the
source word's evaluation through the supplied letter-value action. -/
theorem tupleFold_eq_wordWeight (model : Models E ZF)
    {w alphabet values carrier square op zero action source tuple sourceValue tupleValue : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ value, EdgeSpec E values letter value ∧ StepValue E op state value result)
    (mapped : PointwiseWordMap E w alphabet carrier values source tuple)
    (sourceFold : WordFold E w alphabet action carrier zero source sourceValue)
    (tupleFold : WordFold E w carrier op carrier zero tuple tupleValue) : sourceValue = tupleValue := by
  obtain ⟨len, sourceGraph, tupleGraph, _, sourcePair, tuplePair, sourceMap, _, mappedEdges⟩ := mapped
  have sourceOn := ((realize_mapsTo E ![sourceGraph, len, alphabet] 0 1 2).mp sourceMap).1
  have aligned (i letter value : M) (iIn : E i len) (sourceEdge : EdgeSpec E sourceGraph i letter)
      (tupleEdge : EdgeSpec E tupleGraph i value) : EdgeSpec E values letter value := by
    obtain ⟨_, other, otherEdge, valueEdge⟩ := (mappedEdges i value).mp tupleEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![sourceGraph, len] 0 1).mp sourceOn).2 i iIn
    have equal := (unique other otherEdge).trans (unique letter sourceEdge).symm
    exact equal ▸ valueEdge
  exact mappedFold_eq_groupFold E model omegaSpec group valuesMap actionStep sourcePair tuplePair aligned sourceFold tupleFold

/-- Every mapped rotation tuple has the same total weight as the source word
when weights lie in a commutative group. -/
theorem rotationTupleFold_eq_sourceWeight (model : Models E ZF)
    {w alphabet words product action values carrier square op zero source rotation tuple sourceValue rotationValue tupleValue : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier →
      StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (cart : Realize E ![product, carrier, alphabet] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ value, EdgeSpec E values letter value ∧ StepValue E op state value result)
    (rotates : WordRotation E w alphabet words source rotation)
    (mapped : PointwiseWordMap E w alphabet carrier values rotation tuple)
    (sourceFold : WordFold E w alphabet action carrier zero source sourceValue)
    (rotationFold : WordFold E w alphabet action carrier zero rotation rotationValue)
    (tupleFold : WordFold E w carrier op carrier zero tuple tupleValue) : sourceValue = tupleValue := by
  have rotationEq := wordRotation_preserves_abelianWeight E model omegaSpec wordsSpec group comm valuesMap
    cart actionMap actionStep rotates sourceFold rotationFold
  exact rotationEq.trans (tupleFold_eq_wordWeight E model omegaSpec group valuesMap actionStep mapped rotationFold tupleFold)

end OAI.PartitionConsistency.InternalWeightTupleEvaluation
