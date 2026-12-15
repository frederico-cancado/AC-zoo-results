import InternalGroupHomKernel
import InternalBlockIndicators
import InternalFreeBlockKernels

/-! Uniform internal families of block-coordinate homomorphisms for a
supplied internal free-group presentation. -/

namespace OAI.PartitionConsistency.InternalUniformBlockHoms

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty
  InternalGroupHomKernel InternalBlockIndicators InternalFreeBlockKernels

variable {M : Type*} (E : M → M → Prop)

/-- The actual block assignments, their unique homomorphism extensions, and
their common normal kernel can all be assembled internally. -/
theorem exists_uniformBlockHoms (model : Models E ZF)
    {generators blocks source sourceSquare sourceOp sourceOne genMap target targetSquare targetOp targetOne weight : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (universal : ∀ carrier square op unit assignment,
      Realize E ![carrier, square, op, unit] (groupTable 0 1 2 3) →
      Realize E ![assignment, generators, carrier] (mapsTo 0 1 2) →
      ∃! hom, GroupHomomorphism E source carrier sourceOp op sourceOne unit hom ∧
        ExtendsGeneratorMap E genMap assignment hom)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne) (weightIn : E weight target) :
    ∃ byBlock assignments homGraph homFamily kernel kernelSquare kernelOp,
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
      (∀ x, E x kernel ↔ E x source ∧ ∀ hom, E hom homFamily → EdgeSpec E hom x targetOne) ∧
      GroupTable E kernel kernelSquare kernelOp sourceOne ∧
      (∀ x y z, StepValue E kernelOp x y z → StepValue E sourceOp x y z) ∧
      (∀ x y z, E x kernel → E y kernel → StepValue E sourceOp x y z → StepValue E kernelOp x y z) ∧
      ∀ g inv k intermediate conjugate, E g source → E inv source → E k kernel →
        StepValue E sourceOp g inv sourceOne → StepValue E sourceOp g k intermediate →
        StepValue E sourceOp intermediate inv conjugate → E conjugate kernel := by
  obtain ⟨byBlock, assignments, byBlockOn, blockSpec, assignmentSpec, assignmentsMap⟩ :=
    exists_blockAssignments E model targetGroup.1 weightIn (generators := generators) (blocks := blocks)
  have targetFormula := (realize_groupTable E ![target, targetSquare, targetOp, targetOne] 0 1 2 3).mpr targetGroup
  let params : Fin 9 → M := ![generators, source, sourceOp, sourceOne, genMap, target, targetSquare, targetOp, targetOne]
  have total (assignment : M) (hAssignment : E assignment assignments) :
      ∃! hom, Realize E (Fin.snoc (Fin.snoc params assignment) hom) freeExtensionFormula := by
    obtain ⟨hom, spec, unique⟩ := universal target targetSquare targetOp targetOne assignment
      targetFormula (assignmentsMap assignment hAssignment)
    refine ⟨hom, ?_, ?_⟩
    · exact (realize_freeExtensionFormula E _ _ _ _ _ _ _ _ _ assignment hom).mpr spec
    · intro other h
      exact unique other ((realize_freeExtensionFormula E _ _ _ _ _ _ _ _ _ assignment other).mp h)
  obtain ⟨homGraph, graphOn, edges⟩ := exists_functionGraph E model freeExtensionFormula params assignments total
  have graphSpec (assignment hom : M) : EdgeSpec E homGraph assignment hom ↔
      E assignment assignments ∧ GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom ∧
        ExtendsGeneratorMap E genMap assignment hom :=
    (realize_edge E ![homGraph, assignment, hom] 0 1 2).symm.trans
      ((edges assignment hom).trans (and_congr_right fun _ =>
        realize_freeExtensionFormula E _ _ _ _ _ _ _ _ _ assignment hom))
  obtain ⟨homFamily, familySpec⟩ := exists_image E model graphOn (fun _ h => h)
  have familyHoms (hom : M) (hh : E hom homFamily) :
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom := by
    obtain ⟨assignment, _, edge⟩ := (familySpec hom).mp hh
    exact ((graphSpec assignment hom).mp edge).2.1
  obtain ⟨kernel, kernelSquare, kernelOp, kernelSpec, kernelGroup, forward, backward⟩ :=
    commonKernel_has_group E model sourceGroup targetGroup familyHoms
  refine ⟨byBlock, assignments, homGraph, homFamily, kernel, kernelSquare, kernelOp,
    byBlockOn, blockSpec, assignmentSpec, graphOn, graphSpec, familySpec, kernelSpec,
    kernelGroup, forward, backward, ?_⟩
  intro g inv k intermediate conjugate hg hi hk gi gk conjugation
  exact commonKernel_is_normal E model sourceGroup targetGroup familyHoms kernelSpec hg hi hk gi gk conjugation

end OAI.PartitionConsistency.InternalUniformBlockHoms
