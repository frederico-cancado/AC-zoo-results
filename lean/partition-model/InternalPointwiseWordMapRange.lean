import InternalPointwiseWordMap
import InternalWordRotations

/-! Pointwise word mapping transports occurrences and rotation ranges. -/
namespace OAI.PartitionConsistency.InternalPointwiseWordMapRange

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordConcatenationRange InternalWordRotations InternalPointwiseWordMap

variable {M : Type*} (E : M → M → Prop)

/-- The letters occurring in a mapped word are exactly the values of the
mapping on letters occurring in the source word. -/
theorem pointwiseWordMap_occurs {w alphabet target values source result value : M}
    (mapped : PointwiseWordMap E w alphabet target values source result) :
    WordOccurs E result value ↔ ∃ letter, WordOccurs E source letter ∧ EdgeSpec E values letter value := by
  obtain ⟨len, sourceGraph, resultGraph, _, sourcePair, resultPair, _, _, mappedEdges⟩ := mapped
  constructor
  · rintro ⟨otherLen, otherGraph, i, pair, iIn, edge⟩
    obtain ⟨sameLen, sameGraph⟩ := orderedPair_injective E pair resultPair
    subst otherLen
    subst otherGraph
    obtain ⟨_, letter, sourceEdge, valueEdge⟩ := (mappedEdges i value).mp edge
    exact ⟨letter, ⟨len, sourceGraph, i, sourcePair, iIn, sourceEdge⟩, valueEdge⟩
  · rintro ⟨letter, ⟨otherLen, otherGraph, i, pair, iIn, sourceEdge⟩, valueEdge⟩
    obtain ⟨sameLen, sameGraph⟩ := orderedPair_injective E pair sourcePair
    subst otherLen
    subst otherGraph
    exact ⟨len, resultGraph, i, resultPair, iIn, (mappedEdges i value).mpr ⟨iIn, letter, sourceEdge, valueEdge⟩⟩

/-- Mapping letters pointwise gives each rotation the same set of values as
the mapped source word. -/
theorem mappedRotation_preserves_occurs (model : Models E ZF)
    {w alphabet target values words source rotation sourceImage rotationImage : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (rotates : WordRotation E w alphabet words source rotation)
    (sourceMap : PointwiseWordMap E w alphabet target values source sourceImage)
    (rotationMap : PointwiseWordMap E w alphabet target values rotation rotationImage) (value : M) :
    WordOccurs E rotationImage value ↔ WordOccurs E sourceImage value := by
  rw [pointwiseWordMap_occurs E rotationMap, pointwiseWordMap_occurs E sourceMap]
  exact exists_congr fun letter => and_congr (rotation_preserves_occurs E model omegaSpec rotates letter) Iff.rfl

end OAI.PartitionConsistency.InternalPointwiseWordMapRange
