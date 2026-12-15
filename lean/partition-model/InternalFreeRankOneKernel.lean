import InternalFreeMarkerWeight
import InternalGroupConjugation
import InternalFreeRankOneCentral
import InternalConjugateWeight

/-!
# Rank-one coordinate target and marker weight for free block kernels

The target is internally free on a singleton, the usual group-theoretic
presentation of an infinite cyclic group. Identifying that presentation with
an internal development of integer arithmetic is not claimed here.
-/

namespace OAI.PartitionConsistency.InternalFreeRankOneKernel

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty
  InternalBlockIndicators InternalFreeRankOne InternalFreeBlockKernels InternalFreeMarkerWeight
  InternalGroupConjugation InternalFreeRankOneCentral InternalConjugateWeight

variable {M : Type*} (E : M → M → Prop)

/-- In every ZF model, a family of blocks and an outside marker admit the
free-rank-one block-coordinate and marker-weight setup, with the original
internal block maps and common kernel explicitly retained. -/
theorem exists_rankOneBlockKernel_with_markerWeight (model : Models E ZF)
    {generators blocks marker : M}
    (markerIn : E marker generators) (outside : ∀ block, E block blocks → ¬ E marker block) :
    ∃ singleton singletonGenerator target targetSquare targetOp targetOne targetGen weight
      source sourceSquare sourceOp sourceOne genMap kernel kernelSquare kernelOp markerWord markerHom conjugates,
      (∀ x, E x singleton ↔ x = singletonGenerator) ∧
      GroupTable E target targetSquare targetOp targetOne ∧
      Realize E ![targetGen, singleton, target] (injection 0 1 2) ∧
      (∀ carrier square op unit assignment,
        Realize E ![carrier, square, op, unit] (groupTable 0 1 2 3) →
        Realize E ![assignment, singleton, carrier] (mapsTo 0 1 2) →
        ∃! hom, GroupHomomorphism E target carrier targetOp op targetOne unit hom ∧
          ExtendsGeneratorMap E targetGen assignment hom) ∧
      EdgeSpec E targetGen singletonGenerator weight ∧ E weight target ∧ weight ≠ targetOne ∧
      (∀ x y left right, E x target → E y target → StepValue E targetOp x y left →
        StepValue E targetOp y x right → left = right) ∧
      GroupTable E source sourceSquare sourceOp sourceOne ∧
      Realize E ![genMap, generators, source] (injection 0 1 2) ∧
      (∀ carrier square op unit assignment,
        Realize E ![carrier, square, op, unit] (groupTable 0 1 2 3) →
        Realize E ![assignment, generators, carrier] (mapsTo 0 1 2) →
        ∃! hom, GroupHomomorphism E source carrier sourceOp op sourceOne unit hom ∧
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
      EdgeSpec E genMap marker markerWord ∧ E markerWord kernel ∧
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne markerHom ∧
      EdgeSpec E markerHom markerWord weight ∧
      (∀ g word, E g generators → g ≠ marker → EdgeSpec E genMap g word →
        EdgeSpec E markerHom word targetOne) ∧
      Realize E ![conjugates, source, kernel] (mapsTo 0 1 2) ∧
      (∀ g result, EdgeSpec E conjugates g result ↔ E g source ∧
        Conjugates E source sourceOp sourceOne markerWord g result) ∧
      (∀ g result, EdgeSpec E conjugates g result → EdgeSpec E markerHom result weight) ∧
      ∀ block generator word, E block blocks → E generator generators → E generator block →
        EdgeSpec E genMap generator word → ¬ E word kernel := by
  obtain ⟨singleton, singletonGenerator, target, targetSquare, targetOp, targetOne, targetGen, weight,
    single, targetGroup, targetInj, targetUniversal, weightEdge, weightIn, weightDistinct⟩ :=
    exists_freeRankOneGroup E model
  obtain ⟨source, sourceSquare, sourceOp, sourceOne, genMap, kernel, kernelSquare, kernelOp,
    sourceGroup, genInj, universal, kernelGroup, kernelSub, kernelDescription, forward, backward,
    normal, markerProperty, blockProperty⟩ :=
    exists_freeBlockKernel E model targetGroup weightIn weightDistinct
      (generators := generators) (blocks := blocks)
  obtain ⟨markerWord, markerHom, markerEdge, markerHomSpec, weightValue, others⟩ :=
    exists_markerWeightHom E model markerIn genInj universal targetGroup weightIn
  have markerKernel := markerProperty marker markerWord markerIn outside markerEdge
  obtain ⟨conjugates, conjugateMaps, conjugateSpec⟩ :=
    exists_conjugationGraph E model sourceGroup markerKernel kernelSub normal
  have commutative := rankOneGroup_commutative E model single targetGroup targetInj targetUniversal weightEdge weightIn
  have central := rankOne_generator_central E model single targetGroup targetInj targetUniversal weightEdge weightIn
  have conjugateWeight (g result : M) (edge : EdgeSpec E conjugates g result) : EdgeSpec E markerHom result weight := by
    have h := (conjugateSpec g result).mp edge
    exact hom_conjugates_have_central_value E model sourceGroup targetGroup markerHomSpec
      (kernelSub markerWord markerKernel) weightIn weightValue central h.1 h.2
  exact ⟨singleton, singletonGenerator, target, targetSquare, targetOp, targetOne, targetGen, weight,
    source, sourceSquare, sourceOp, sourceOne, genMap, kernel, kernelSquare, kernelOp, markerWord, markerHom,
    conjugates, single, targetGroup, targetInj, targetUniversal, weightEdge, weightIn, weightDistinct, commutative,
    sourceGroup, genInj, universal, kernelGroup, kernelSub, kernelDescription, markerEdge, markerKernel,
    markerHomSpec, weightValue, others, conjugateMaps, conjugateSpec, conjugateWeight, blockProperty⟩

end OAI.PartitionConsistency.InternalFreeRankOneKernel
