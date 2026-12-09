import HomogeneousInputs
import InternalAntichains
import InternalCopiedPart
import InternalDisjointUnion
import InternalEmbeddingOrdinals
import InternalGraphOperations
import InternalGraphs
import InternalIndexedBijection
import InternalLexicographicOrder
import InternalNormalFormParts
import InternalOrdinalBounds
import InternalOrdinalChoice
import InternalOrdinalOrder
import InternalSetOperations
import InternalSliceCandidates
import InternalSliceInjections
import InternalSlices
import InternalWellorderedPart
import InternalWordCodes

/--
info: 'OAI.PartitionConsistency.ConcreteSystem.consistent_homogeneousTarget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.ConcreteSystem.consistent_homogeneousTarget

/-- info: 'OAI.PartitionConsistency.InternalGraphs.orderedPair_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalGraphs.orderedPair_injective

/--
info: 'OAI.PartitionConsistency.InternalGraphs.exists_functionGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalGraphs.exists_functionGraph

/-- info: 'OAI.PartitionConsistency.InternalAntichains.exists_omega' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalAntichains.exists_omega

/--
info: 'OAI.PartitionConsistency.InternalAntichains.antichainsFinite_of_finiteBasis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalAntichains.antichainsFinite_of_finiteBasis

/-- info: 'OAI.PartitionConsistency.InternalSlices.exists_sliceFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalSlices.exists_sliceFamily

/--
info: 'OAI.PartitionConsistency.InternalSlices.existsUnique_firstHit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalSlices.existsUnique_firstHit

/--
info: 'OAI.PartitionConsistency.InternalSlices.exists_bijectionToSlice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalSlices.exists_bijectionToSlice

/--
info: 'OAI.PartitionConsistency.InternalSetOperations.exists_cartesian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalSetOperations.exists_cartesian

/--
info: 'OAI.PartitionConsistency.InternalSetOperations.graph_mem_cartesianPowerSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalSetOperations.graph_mem_cartesianPowerSet

/--
info: 'OAI.PartitionConsistency.InternalSliceCandidates.exists_sliceBijectionGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalSliceCandidates.exists_sliceBijectionGraph

/--
info: 'OAI.PartitionConsistency.InternalOrdinalOrder.ordinal_trichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalOrdinalOrder.ordinal_trichotomy

/--
info: 'OAI.PartitionConsistency.InternalOrdinalOrder.existsUnique_leastOrdinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalOrdinalOrder.existsUnique_leastOrdinal

/--
info: 'OAI.PartitionConsistency.InternalCopiedPart.exists_copiedPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalCopiedPart.exists_copiedPart

/--
info: 'OAI.PartitionConsistency.InternalDisjointUnion.exists_disjointUnion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalDisjointUnion.exists_disjointUnion

/--
info: 'OAI.PartitionConsistency.InternalEmbeddingOrdinals.exists_sliceOrdinalGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalEmbeddingOrdinals.exists_sliceOrdinalGraph

/--
info: 'OAI.PartitionConsistency.InternalGraphOperations.exists_inverse_bijection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalGraphOperations.exists_inverse_bijection

/--
info: 'OAI.PartitionConsistency.InternalIndexedBijection.exists_indexedBijection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalIndexedBijection.exists_indexedBijection

/--
info: 'OAI.PartitionConsistency.InternalOrdinalBounds.exists_ordinalBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalOrdinalBounds.exists_ordinalBound

/--
info: 'OAI.PartitionConsistency.InternalSliceInjections.exists_boundedSliceInjectionGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalSliceInjections.exists_boundedSliceInjectionGraph

/--
info: 'OAI.PartitionConsistency.InternalLexicographicOrder.exists_lexMinimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalLexicographicOrder.exists_lexMinimum

/--
info: 'OAI.PartitionConsistency.InternalLexicographicOrder.lex_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalLexicographicOrder.lex_linear

/--
info: 'OAI.PartitionConsistency.InternalLexicographicOrder.internal_wellOrder_induction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalLexicographicOrder.internal_wellOrder_induction

/--
info: 'OAI.PartitionConsistency.InternalNormalFormParts.exists_normalFormParts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalNormalFormParts.exists_normalFormParts

/--
info: 'OAI.PartitionConsistency.InternalWordCodes.realize_finiteWordsExist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalWordCodes.realize_finiteWordsExist

/--
info: 'OAI.PartitionConsistency.InternalWordCodes.derives_finiteWordsExist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms OAI.PartitionConsistency.InternalWordCodes.derives_finiteWordsExist
