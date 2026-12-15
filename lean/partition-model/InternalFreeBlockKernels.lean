import InternalGroupHomKernel
import InternalBlockIndicators

/-!
# Free-group kernels of block-coordinate assignments

This constructs the common kernel for block indicator homomorphisms in any
model of ZF, without choosing elements from the blocks. It supplies the group
and marker setup, not the free-kernel-basis or choice-extraction argument.
-/

namespace OAI.PartitionConsistency.InternalFreeBlockKernels

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty
  InternalGroupHomKernel InternalBlockIndicators InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- All indicator functions for an internal set of blocks can be assembled in
one internal family, without choosing a point from any block. -/
theorem exists_blockAssignments (model : Models E ZF)
    {generators blocks target targetOne weight : M}
    (oneIn : E targetOne target) (weightIn : E weight target) :
    ∃ byBlock assignments,
      Realize E ![byBlock, blocks] (functionOn 0 1) ∧
      (∀ block assignment, EdgeSpec E byBlock block assignment ↔ E block blocks ∧
        IndicatorSpec E generators targetOne weight block assignment) ∧
      (∀ assignment, E assignment assignments ↔
        ∃ block, E block blocks ∧ EdgeSpec E byBlock block assignment) ∧
      ∀ assignment, E assignment assignments → Realize E ![assignment, generators, target] (mapsTo 0 1 2) := by
  have total (block : M) (_ : E block blocks) :
      ∃! assignment, Realize E (Fin.snoc (Fin.snoc ![generators, targetOne, weight] block) assignment) indicatorSpec := by
    obtain ⟨assignment, _, spec⟩ := exists_indicator E model oneIn weightIn
      (domain := generators) (selected := block)
    refine ⟨assignment, (realize_indicatorSpec E generators targetOne weight block assignment).mpr spec, ?_⟩
    intro other h
    have otherSpec := (realize_indicatorSpec E generators targetOne weight block other).mp h
    exact graph_eq_of_edges E model otherSpec.1 spec.1 fun x y => (otherSpec.2 x y).trans (spec.2 x y).symm
  obtain ⟨byBlock, on, edges⟩ := exists_functionGraph E model indicatorSpec ![generators, targetOne, weight] blocks total
  have blockSpec (block assignment : M) : EdgeSpec E byBlock block assignment ↔
      E block blocks ∧ IndicatorSpec E generators targetOne weight block assignment :=
    (realize_edge E ![byBlock, block, assignment] 0 1 2).symm.trans
      ((edges block assignment).trans (and_congr_right fun _ =>
        realize_indicatorSpec E generators targetOne weight block assignment))
  obtain ⟨assignments, familySpec⟩ := exists_image E model on (fun _ h => h)
  refine ⟨byBlock, assignments, on, blockSpec, familySpec, ?_⟩
  intro assignment h
  obtain ⟨block, _, edge⟩ := (familySpec assignment).mp h
  have indicator := ((blockSpec block assignment).mp edge).2
  apply (realize_mapsTo E ![assignment, generators, target] 0 1 2).mpr
  refine ⟨indicator.1, ?_⟩
  intro x y _ val
  rcases ((indicator.2 x y).mp val).2 with ⟨_, eq⟩ | ⟨_, eq⟩
  · exact eq.symm ▸ weightIn
  · exact eq.symm ▸ oneIn

/-- Block-coordinate homomorphisms on an internal free group have a common
internal normal kernel. A generator outside every block lies in the kernel;
a generator in a block lies outside it when the target value is nonidentity. -/
theorem exists_freeBlockKernel (model : Models E ZF)
    {generators blocks target targetSquare targetOp targetOne weight : M}
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (weightIn : E weight target) (weightDistinct : weight ≠ targetOne) :
    ∃ source sourceSquare sourceOp sourceOne genMap kernel kernelSquare kernelOp,
      GroupTable E source sourceSquare sourceOp sourceOne ∧
      Realize E ![genMap, generators, source] (injection 0 1 2) ∧
      (∀ carrier targetSquare' targetOp' unit assignment,
        Realize E ![carrier, targetSquare', targetOp', unit] (groupTable 0 1 2 3) →
        Realize E ![assignment, generators, carrier] (mapsTo 0 1 2) →
        ∃! hom, GroupHomomorphism E source carrier sourceOp targetOp' sourceOne unit hom ∧
          ExtendsGeneratorMap E genMap assignment hom) ∧
      GroupTable E kernel kernelSquare kernelOp sourceOne ∧
      (∀ x, E x kernel → E x source) ∧
      (∃ byBlock assignments homGraph homFamily,
        Realize E ![byBlock, blocks] (functionOn 0 1) ∧
        (∀ block assignment, EdgeSpec E byBlock block assignment ↔ E block blocks ∧
          IndicatorSpec E generators targetOne weight block assignment) ∧
        (∀ assignment, E assignment assignments ↔
          ∃ block, E block blocks ∧ EdgeSpec E byBlock block assignment) ∧
        Realize E ![homGraph, assignments] (functionOn 0 1) ∧
        (∀ assignment hom, EdgeSpec E homGraph assignment hom ↔ E assignment assignments ∧
          GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom ∧
            ExtendsGeneratorMap E genMap assignment hom) ∧
        (∀ hom, E hom homFamily ↔
          ∃ assignment, E assignment assignments ∧ EdgeSpec E homGraph assignment hom) ∧
        ∀ x, E x kernel ↔ E x source ∧ ∀ hom, E hom homFamily → EdgeSpec E hom x targetOne) ∧
      (∀ a b c, StepValue E kernelOp a b c → StepValue E sourceOp a b c) ∧
      (∀ a b c, E a kernel → E b kernel → StepValue E sourceOp a b c → StepValue E kernelOp a b c) ∧
      (∀ g inv k intermediate conjugate, E g source → E inv source → E k kernel →
        StepValue E sourceOp g inv sourceOne → StepValue E sourceOp g k intermediate →
        StepValue E sourceOp intermediate inv conjugate → E conjugate kernel) ∧
      (∀ marker word, E marker generators → (∀ block, E block blocks → ¬ E marker block) →
        EdgeSpec E genMap marker word → E word kernel) ∧
      ∀ block generator word, E block blocks → E generator generators → E generator block →
        EdgeSpec E genMap generator word → ¬ E word kernel := by
  obtain ⟨byBlock, assignments, byBlockOn, blockSpec, assignmentSpec, maps⟩ :=
    exists_blockAssignments E model targetGroup.1 weightIn (generators := generators) (blocks := blocks)
  obtain ⟨source, sourceSquare, sourceOp, sourceOne, genMap, homGraph, homFamily, kernel, kernelSquare,
    kernelOp, sourceGroup, genInj, universal, homOn, homSpec, homFamilySpec, kernelSpec, kernelGroup, forward,
    backward, normal⟩ := freeGroup_commonKernel_of_assignments E model targetGroup maps
  refine ⟨source, sourceSquare, sourceOp, sourceOne, genMap, kernel, kernelSquare, kernelOp,
    sourceGroup, genInj, universal, kernelGroup, (fun x hx => ((kernelSpec x).mp hx).1),
    ⟨byBlock, assignments, homGraph, homFamily, byBlockOn, blockSpec, assignmentSpec, homOn, homSpec,
      homFamilySpec, kernelSpec⟩, forward, backward, normal, ?_, ?_⟩
  · intro marker word markerIn outside genEdge
    have genMaps := ((realize_injection E ![genMap, generators, source] 0 1 2).mp genInj).1
    have wordIn := ((realize_mapsTo E ![genMap, generators, source] 0 1 2).mp genMaps).2
      marker word markerIn genEdge
    apply (kernelSpec word).mpr
    refine ⟨wordIn, ?_⟩
    intro hom homIn
    obtain ⟨assignment, assignmentIn, homEdge⟩ := (homFamilySpec hom).mp homIn
    obtain ⟨block, blockIn, blockEdge⟩ := (assignmentSpec assignment).mp assignmentIn
    have indicator := ((blockSpec block assignment).mp blockEdge).2
    have assigned := (indicator.2 marker targetOne).mpr ⟨markerIn, .inr ⟨outside block blockIn, rfl⟩⟩
    exact ((homSpec assignment hom).mp homEdge).2.2 marker word targetOne genEdge assigned
  · intro block generator word blockIn generatorIn inBlock genEdge wordKernel
    obtain ⟨assignment, assignmentEdge, _⟩ :=
      ((realize_functionOn E ![byBlock, blocks] 0 1).mp byBlockOn).2 block blockIn
    have indicator := ((blockSpec block assignment).mp assignmentEdge).2
    have assignmentIn := (assignmentSpec assignment).mpr ⟨block, blockIn, assignmentEdge⟩
    obtain ⟨hom, homEdge, _⟩ := ((realize_functionOn E ![homGraph, assignments] 0 1).mp homOn).2
      assignment assignmentIn
    have homIn := (homFamilySpec hom).mpr ⟨assignment, assignmentIn, homEdge⟩
    have homData := ((homSpec assignment hom).mp homEdge).2
    have assigned := (indicator.2 generator weight).mpr ⟨generatorIn, .inl ⟨inBlock, rfl⟩⟩
    have imageWeight := homData.2 generator word weight genEdge assigned
    have imageOne := ((kernelSpec word).mp wordKernel).2 hom homIn
    have on := ((realize_mapsTo E ![hom, source, target] 0 1 2).mp homData.1.1).1
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![hom, source] 0 1).mp on).2 word ((kernelSpec word).mp wordKernel).1
    exact weightDistinct ((unique weight imageWeight).trans (unique targetOne imageOne).symm)

end OAI.PartitionConsistency.InternalFreeBlockKernels
