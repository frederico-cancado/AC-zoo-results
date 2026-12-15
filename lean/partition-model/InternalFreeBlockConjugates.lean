import InternalFreeBlockKernels
import InternalGroupConjugation
import InternalTwoField

/-! Uniform conjugates of a marker in a free block-coordinate kernel. -/

namespace OAI.PartitionConsistency.InternalFreeBlockConjugates

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty
  InternalGroupConjugation InternalFreeBlockKernels

variable {M : Type*} (E : M → M → Prop)

/-- Given an internal marker outside all blocks, construct the free group,
its block-coordinate kernel, and a uniform internal graph of all conjugates of
the marker, each lying in the kernel. This does not assert the kernel is free
or extract a choice function. -/
theorem exists_freeBlockKernel_with_conjugates (model : Models E ZF)
    {generators blocks marker target targetSquare targetOp targetOne weight : M}
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (weightIn : E weight target) (weightDistinct : weight ≠ targetOne)
    (markerIn : E marker generators) (outside : ∀ block, E block blocks → ¬ E marker block) :
    ∃ source sourceSquare sourceOp sourceOne genMap kernel kernelSquare kernelOp markerWord conjugates,
      GroupTable E source sourceSquare sourceOp sourceOne ∧
      Realize E ![genMap, generators, source] (injection 0 1 2) ∧
      (∀ carrier targetSquare' targetOp' unit assignment,
        Realize E ![carrier, targetSquare', targetOp', unit] (groupTable 0 1 2 3) →
        Realize E ![assignment, generators, carrier] (mapsTo 0 1 2) →
        ∃! hom, GroupHomomorphism E source carrier sourceOp targetOp' sourceOne unit hom ∧
          ExtendsGeneratorMap E genMap assignment hom) ∧
      GroupTable E kernel kernelSquare kernelOp sourceOne ∧
      (∀ x, E x kernel → E x source) ∧
      EdgeSpec E genMap marker markerWord ∧ E markerWord kernel ∧
      Realize E ![conjugates, source, kernel] (mapsTo 0 1 2) ∧
      (∀ g result, EdgeSpec E conjugates g result ↔ E g source ∧
        Conjugates E source sourceOp sourceOne markerWord g result) ∧
      ∀ block generator word, E block blocks → E generator generators → E generator block →
        EdgeSpec E genMap generator word → ¬ E word kernel := by
  obtain ⟨source, sourceSquare, sourceOp, sourceOne, genMap, kernel, kernelSquare, kernelOp,
    sourceGroup, genInj, universal, kernelGroup, kernelSub, _, _, _, normal, markerProperty, blockProperty⟩ :=
    exists_freeBlockKernel E model targetGroup weightIn weightDistinct
      (generators := generators) (blocks := blocks)
  have genMaps := ((realize_injection E ![genMap, generators, source] 0 1 2).mp genInj).1
  have genOn := ((realize_mapsTo E ![genMap, generators, source] 0 1 2).mp genMaps).1
  obtain ⟨markerWord, markerEdge, _⟩ :=
    ((realize_functionOn E ![genMap, generators] 0 1).mp genOn).2 marker markerIn
  have markerKernel := markerProperty marker markerWord markerIn outside markerEdge
  obtain ⟨conjugates, maps, spec⟩ :=
    exists_conjugationGraph E model sourceGroup markerKernel kernelSub normal
  exact ⟨source, sourceSquare, sourceOp, sourceOne, genMap, kernel, kernelSquare, kernelOp,
    markerWord, conjugates, sourceGroup, genInj, universal, kernelGroup, kernelSub, markerEdge, markerKernel,
    maps, spec, blockProperty⟩

/-- Every ZF model has the block-kernel and conjugate setup using its
internally constructed two-element additive group. This finite target provides
nonvacuity; it does not replace the integer-valued weights of the source proof. -/
theorem exists_freeBlockKernel_with_conjugates_in_ZF (model : Models E ZF)
    {generators blocks marker : M}
    (markerIn : E marker generators) (outside : ∀ block, E block blocks → ¬ E marker block) :
    ∃ source sourceSquare sourceOp sourceOne genMap kernel kernelSquare kernelOp markerWord conjugates,
      GroupTable E source sourceSquare sourceOp sourceOne ∧
      Realize E ![genMap, generators, source] (injection 0 1 2) ∧
      (∀ carrier targetSquare' targetOp' unit assignment,
        Realize E ![carrier, targetSquare', targetOp', unit] (groupTable 0 1 2 3) →
        Realize E ![assignment, generators, carrier] (mapsTo 0 1 2) →
        ∃! hom, GroupHomomorphism E source carrier sourceOp targetOp' sourceOne unit hom ∧
          ExtendsGeneratorMap E genMap assignment hom) ∧
      GroupTable E kernel kernelSquare kernelOp sourceOne ∧
      (∀ x, E x kernel → E x source) ∧
      EdgeSpec E genMap marker markerWord ∧ E markerWord kernel ∧
      Realize E ![conjugates, source, kernel] (mapsTo 0 1 2) ∧
      (∀ g result, EdgeSpec E conjugates g result ↔ E g source ∧
        Conjugates E source sourceOp sourceOne markerWord g result) ∧
      ∀ block generator word, E block blocks → E generator generators → E generator block →
        EdgeSpec E genMap generator word → ¬ E word kernel := by
  obtain ⟨scalars, square, add, mul, zero, one, field, _⟩ :=
    InternalTwoField.exists_twoField E model
  exact exists_freeBlockKernel_with_conjugates E model field.scalarLaws.addGroup
    field.scalarLaws.oneIn (Ne.symm field.distinct) markerIn outside

end OAI.PartitionConsistency.InternalFreeBlockConjugates
