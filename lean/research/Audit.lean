import BottomProjection
import CoherentTorsorGraph
import CosetTorsorDiagrams
import EquivariantDescent
import EquivariantGraphBonds
import FiniteBasis
import FiniteChoiceFromTorsors
import FiniteCosetCompactness
import FiniteTorsors
import FixedFieldBlockAllocation
import FixedFieldRetractionSection
import HartogsEnumeration
import NormalFormSlices
import PowerSetRootBounds
import StableTorsorImages

/-- info: 'ACZoo.FiniteTorsors.GroupSystem.lift_graph_from_bottom' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.GroupSystem.lift_graph_from_bottom

/-- info: 'ACZoo.FiniteTorsors.TorsorSystem.SignedPerm.groupSystem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.TorsorSystem.SignedPerm.groupSystem

/-- info: 'ACZoo.FiniteTorsors.TorsorSystem.pointGraph_of_projection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.TorsorSystem.pointGraph_of_projection

/-- info: 'ACZoo.FiniteTorsors.TorsorSystem.graphProjection_of_graphCompactness' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.TorsorSystem.graphProjection_of_graphCompactness

/-- info: 'ACZoo.FiniteTorsors.TorsorSystem.graphProjection_iff_graphCompactness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.TorsorSystem.graphProjection_iff_graphCompactness

/-- info: 'ACZoo.FiniteTorsors.FiniteChoice.finite_choiceGraph_of_graphProjection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.FiniteChoice.finite_choiceGraph_of_graphProjection

/-- info: 'ACZoo.FiniteTorsors.TorsorSystem.twoOrbitBond_eq_iff_kernelOrbit' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.TorsorSystem.twoOrbitBond_eq_iff_kernelOrbit

/-- info: 'ACZoo.FiniteTorsors.TorsorSystem.descends' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.TorsorSystem.descends

/-- info: 'ACZoo.FiniteTorsors.TorsorSystem.exists_swapGraph' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.TorsorSystem.exists_swapGraph

/-- info: 'ACZoo.FiniteTorsors.FiniteChoice.enumerationSystem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.FiniteChoice.enumerationSystem

/-- info: 'ACZoo.FiniteTorsors.FiniteChoice.finite_choice_of_torsor_compactness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.FiniteChoice.finite_choice_of_torsor_compactness

/-- info: 'ACZoo.FiniteTorsors.GroupSystem.projection_graph_of_torsor_compactness' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.GroupSystem.projection_graph_of_torsor_compactness

/-- info: 'ACZoo.FiniteTorsors.GroupSystem.projection_of_torsor_compactness' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.GroupSystem.projection_of_torsor_compactness

/-- info: 'ACZoo.FixedFieldBlockAllocation.Proposals.allocation_of_no_injective_graph' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ACZoo.FixedFieldBlockAllocation.Proposals.allocation_of_no_injective_graph

/-- info: 'ACZoo.FixedFieldBlockAllocation.Proposals.allocation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ACZoo.FixedFieldBlockAllocation.Proposals.allocation

/-- info: 'ACZoo.FixedFieldRetractionSection.section_graph' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ACZoo.FixedFieldRetractionSection.section_graph

/-- info: 'ACZoo.FixedFieldBases.hartogs_initialSegment' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.FixedFieldBases.hartogs_initialSegment

/-- info: 'ACZoo.FixedFieldBases.wellOrder_from_separatedCodes' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.FixedFieldBases.wellOrder_from_separatedCodes

/-- info: 'ACZoo.NormalFormSlices.slice_surjectiveGraph' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.NormalFormSlices.slice_surjectiveGraph

/-- info: 'ACZoo.NormalFormSlices.slice_normalForm' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.NormalFormSlices.slice_normalForm

/-- info: 'ACZoo.NormalFormSlices.remainder_wellOrdered' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.NormalFormSlices.remainder_wellOrdered

/-- info: 'ACZoo.FiniteTorsors.FiniteDiagram.exists_stable_image_stage' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.FiniteDiagram.exists_stable_image_stage

/-- info: 'ACZoo.FiniteTorsors.FiniteDiagram.stable_restrict_surjective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.FiniteDiagram.stable_restrict_surjective

/-- info: 'ACZoo.FiniteTorsors.FiniteTorsorDiagram.stabilize' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.FiniteTorsorDiagram.stabilize

/-- info: 'ACZoo.FiniteTorsors.FiniteTorsorDiagram.assignmentGraph_of_graphCompactness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.FiniteTorsorDiagram.assignmentGraph_of_graphCompactness

/-- info: 'ACZoo.FiniteTorsors.CosetDiagram.torsorDiagram' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.CosetDiagram.torsorDiagram

/-- info: 'ACZoo.FiniteTorsors.CosetDiagram.assignmentGraph_of_graphCompactness' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.CosetDiagram.assignmentGraph_of_graphCompactness

/-- info: 'ACZoo.FiniteTorsors.GroupData.heapClosed_of_rightCoset' does not depend on any axioms -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.GroupData.heapClosed_of_rightCoset

/-- info: 'ACZoo.FiniteTorsors.CosetConstraint.hasAssignmentGraph_of_graphCompactness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.CosetConstraint.hasAssignmentGraph_of_graphCompactness

/-- info: 'ACZoo.FiniteTorsors.CosetDiagram.stableGroupEmbedding_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ACZoo.FiniteTorsors.CosetDiagram.stableGroupEmbedding_injective

/-- info: 'ACZoo.FiniteTorsors.CosetConstraint.hasAssignmentGraph_of_powerSubgroupCompactness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ACZoo.FiniteTorsors.CosetConstraint.hasAssignmentGraph_of_powerSubgroupCompactness
