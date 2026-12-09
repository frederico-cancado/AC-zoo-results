import HomogeneousInputs
import InternalAntichains
import InternalGraphs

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
