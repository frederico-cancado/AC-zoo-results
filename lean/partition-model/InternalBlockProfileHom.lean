import InternalBlockProfileKernel
import InternalPointwiseLaws

/-! The internal block-profile map is a group homomorphism. -/

namespace OAI.PartitionConsistency.InternalBlockProfileHom

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalWordInduction
  InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty
  InternalFunctionSpaces InternalPointwiseLaws InternalPointwiseOperations InternalBlockProfiles InternalBlockProfileKernel

variable {M : Type*} (E : M → M → Prop)

/-- A map whose coordinates are group homomorphisms is a group homomorphism
into the pointwise finite-support group. -/
theorem blockProfileMap_is_hom (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne genMap blocks byBlock assignments homGraph homFamily kernel
      target targetSquare targetOp targetOne finiteSpace finiteSquare finiteOp finiteZero profiles : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (finiteGroup : GroupTable E finiteSpace finiteSquare finiteOp finiteZero)
    (pointwise : PointwiseSpec E blocks target finiteSpace targetOp finiteOp)
    (zeroSpec : ∀ x y, EdgeSpec E finiteZero x y ↔ E x blocks ∧ y = targetOne)
    (byBlockOn : Realize E ![byBlock, blocks] (functionOn 0 1))
    (assignmentSpec : ∀ assignment, E assignment assignments ↔
      ∃ block, E block blocks ∧ EdgeSpec E byBlock block assignment)
    (homOn : Realize E ![homGraph, assignments] (functionOn 0 1))
    (homSpec : ∀ assignment hom, EdgeSpec E homGraph assignment hom ↔ E assignment assignments ∧
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom ∧
        ExtendsGeneratorMap E genMap assignment hom)
    (familySpec : ∀ hom, E hom homFamily ↔
      ∃ assignment, E assignment assignments ∧ EdgeSpec E homGraph assignment hom)
    (kernelSpec : ∀ x, E x kernel ↔ E x source ∧ ∀ hom, E hom homFamily → EdgeSpec E hom x targetOne)
    (profileMaps : Realize E ![profiles, source, finiteSpace] (mapsTo 0 1 2))
    (profileSpec : ∀ x profile, EdgeSpec E profiles x profile ↔ E x source ∧
      ProfileSpec E blocks byBlock homGraph x profile) :
    GroupHomomorphism E source finiteSpace sourceOp finiteOp sourceOne finiteZero profiles := by
  have byBlockData := (realize_functionOn E ![byBlock, blocks] 0 1).mp byBlockOn
  have homData := (realize_functionOn E ![homGraph, assignments] 0 1).mp homOn
  have profilesInfo := (realize_mapsTo E ![profiles, source, finiteSpace] 0 1 2).mp profileMaps
  have profilesOn := (realize_functionOn E ![profiles, source] 0 1).mp profilesInfo.1
  have zeroOn := ((realize_mapsTo E ![finiteZero, blocks, target] 0 1 2).mp
    (pointwise.1 finiteZero finiteGroup.1)).1
  have oneKernel : E sourceOne kernel := (kernelSpec sourceOne).mpr ⟨sourceGroup.1, by
    intro hom homIn
    obtain ⟨assignment, _, edge⟩ := (familySpec hom).mp homIn
    exact ((homSpec assignment hom).mp edge).2.1.2.1⟩
  obtain ⟨unitProfile, unitEdge, _⟩ := profilesOn.2 sourceOne sourceGroup.1
  have unitData := ((profileSpec sourceOne unitProfile).mp unitEdge).2
  have unitEq := (kernel_iff_zeroProfile E model byBlockOn assignmentSpec homOn homSpec familySpec
    kernelSpec zeroOn zeroSpec sourceGroup.1 unitData).mp oneKernel
  change unitProfile = finiteZero at unitEq
  have unitProfileEdge : EdgeSpec E profiles sourceOne finiteZero := unitEq ▸ unitEdge
  refine ⟨profileMaps, unitProfileEdge, ?_⟩
  intro a b c pa pb pc sourceStep edgeA edgeB edgeC
  have aIn := ((profileSpec a pa).mp edgeA).1
  have bIn := ((profileSpec b pb).mp edgeB).1
  have cIn := ((profileSpec c pc).mp edgeC).1
  have paSpec := ((profileSpec a pa).mp edgeA).2
  have pbSpec := ((profileSpec b pb).mp edgeB).2
  have pcSpec := ((profileSpec c pc).mp edgeC).2
  have paIn := profilesInfo.2 a pa aIn edgeA
  have pbIn := profilesInfo.2 b pb bIn edgeB
  have pcIn := profilesInfo.2 c pc cIn edgeC
  have finiteCart : Realize E ![finiteSquare, finiteSpace, finiteSpace] (cartesian 0 1 2) :=
    (realize_cartesian E ![finiteSquare, finiteSpace, finiteSpace] 0 1 2).mpr
      ((realize_cartesian E ![finiteSquare, finiteSpace] 0 1 1).mp finiteGroup.2.1)
  obtain ⟨out, ⟨outIn, outStep⟩, _⟩ :=
    existsUnique_stepValue E model finiteCart finiteGroup.2.2.1 paIn pbIn
  have outOn := ((realize_mapsTo E ![out, blocks, target] 0 1 2).mp (pointwise.1 out outIn)).1
  have targetCart : Realize E ![targetSquare, target, target] (cartesian 0 1 2) :=
    (realize_cartesian E ![targetSquare, target, target] 0 1 2).mpr
      ((realize_cartesian E ![targetSquare, target] 0 1 1).mp targetGroup.2.1)
  have equal : pc = out := by
    apply graph_eq_of_edges E model pcSpec.1 outOn
    intro block value
    by_cases blockIn : E block blocks
    · obtain ⟨assignment, assignmentEdge, _⟩ := byBlockData.2 block blockIn
      have assignmentIn := (assignmentSpec assignment).mpr ⟨block, blockIn, assignmentEdge⟩
      obtain ⟨hom, homEdge, _⟩ := homData.2 assignment assignmentIn
      have h := ((homSpec assignment hom).mp homEdge).2.1
      have hMap := (realize_mapsTo E ![hom, source, target] 0 1 2).mp h.1
      have hOn := (realize_functionOn E ![hom, source] 0 1).mp hMap.1
      obtain ⟨av, avEdge, _⟩ := hOn.2 a aIn
      obtain ⟨bv, bvEdge, _⟩ := hOn.2 b bIn
      obtain ⟨cv, cvEdge, _⟩ := hOn.2 c cIn
      have paEdge := (paSpec.2 block av).mpr ⟨blockIn, assignment, hom, assignmentEdge, homEdge, avEdge⟩
      have pbEdge := (pbSpec.2 block bv).mpr ⟨blockIn, assignment, hom, assignmentEdge, homEdge, bvEdge⟩
      have pcEdge := (pcSpec.2 block cv).mpr ⟨blockIn, assignment, hom, assignmentEdge, homEdge, cvEdge⟩
      obtain ⟨ov, ovEdge, ovUnique⟩ := ((realize_functionOn E ![out, blocks] 0 1).mp outOn).2 block blockIn
      have outProduct := pointwise_value E pointwise paIn pbIn outStep blockIn paEdge pbEdge ovEdge
      have homProduct := h.2.2 a b c av bv cv sourceStep avEdge bvEdge cvEdge
      have avIn := hMap.2 a av aIn avEdge
      have bvIn := hMap.2 b bv bIn bvEdge
      have cvIn := hMap.2 c cv cIn cvEdge
      have ovIn := ((realize_mapsTo E ![out, blocks, target] 0 1 2).mp (pointwise.1 out outIn)).2 block ov blockIn ovEdge
      obtain ⟨_, _, resultUnique⟩ := existsUnique_stepValue E model targetCart targetGroup.2.2.1 avIn bvIn
      have outEq := (resultUnique ov ⟨ovIn, outProduct⟩).trans (resultUnique cv ⟨cvIn, homProduct⟩).symm
      obtain ⟨_, _, pcUnique⟩ := ((realize_functionOn E ![pc, blocks] 0 1).mp pcSpec.1).2 block blockIn
      constructor
      · intro edge
        have eq := (pcUnique value edge).trans (pcUnique cv pcEdge).symm
        exact (eq.trans outEq.symm).symm ▸ ovEdge
      · intro edge
        have eq := (ovUnique value edge).trans (ovUnique ov ovEdge).symm
        exact (eq.trans outEq).symm ▸ pcEdge
    · constructor <;> intro edge
      · exact (blockIn (edge_mem_domain E pcSpec.1 edge)).elim
      · exact (blockIn (edge_mem_domain E outOn edge)).elim
  exact equal.symm ▸ outStep

end OAI.PartitionConsistency.InternalBlockProfileHom
