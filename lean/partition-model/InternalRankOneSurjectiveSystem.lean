import InternalRankOneDirectSumSystem
import InternalBlockDirectSumSurjectivity

/-! A surjective block-coordinate map in the internal rank-one system. -/

namespace OAI.PartitionConsistency.InternalRankOneSurjectiveSystem

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalFunctionSpaces InternalPointwiseLaws
  InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalBlockIndicators
  InternalFreeRankOne InternalFreeRankOneCentral InternalFreeMarkerWeight InternalGroupConjugation
  InternalConjugateWeight InternalFreeBlockFiniteSupport InternalBlockProfiles InternalBlockDirectSumHom
  InternalRankOneDirectSumSystem InternalBlockDirectSumSurjectivity

variable {M : Type*} (E : M → M → Prop)

/-- The rank-one block system has an onto finite-support coordinate map when
all blocks contain generators. -/
theorem exists_surjectiveRankOneDirectSumSystem (model : Models E ZF)
    {w generators blocks marker : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (nonempty : ∀ block, E block blocks → ∃ generator, E generator generators ∧ E generator block)
    (disjoint : ∀ a b x, E a blocks → E b blocks → E x a → E x b → a = b)
    (markerIn : E marker generators) (outside : ∀ block, E block blocks → ¬ E marker block) :
    ∃ singleton singletonGenerator target targetSquare targetOp targetOne targetGen weight
      source sourceSquare sourceOp sourceOne genMap byBlock assignments homGraph homFamily
      kernel kernelSquare kernelOp finiteSpace finiteSquare finiteOp finiteZero profiles markerWord markerHom conjugates,
      (∀ x, E x singleton ↔ x = singletonGenerator) ∧
      GroupTable E target targetSquare targetOp targetOne ∧
      Realize E ![targetGen, singleton, target] (injection 0 1 2) ∧
      (∀ carrier square op unit assignment,
        Realize E ![carrier, square, op, unit] (groupTable 0 1 2 3) →
        Realize E ![assignment, singleton, carrier] (mapsTo 0 1 2) →
        ∃! hom, GroupHomomorphism E target carrier targetOp op targetOne unit hom ∧
          ExtendsGeneratorMap E targetGen assignment hom) ∧
      EdgeSpec E targetGen singletonGenerator weight ∧ E weight target ∧ weight ≠ targetOne ∧
      GroupTable E source sourceSquare sourceOp sourceOne ∧
      Realize E ![genMap, generators, source] (injection 0 1 2) ∧
      (∀ carrier square op unit assignment,
        Realize E ![carrier, square, op, unit] (groupTable 0 1 2 3) →
        Realize E ![assignment, generators, carrier] (mapsTo 0 1 2) →
        ∃! hom, GroupHomomorphism E source carrier sourceOp op sourceOne unit hom ∧
          ExtendsGeneratorMap E genMap assignment hom) ∧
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
      GroupTable E finiteSpace finiteSquare finiteOp finiteZero ∧
      (∀ f, E f finiteSpace ↔ Realize E ![f, blocks, target] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E blocks targetOne f support) ∧
      (∀ x y, EdgeSpec E finiteZero x y ↔ E x blocks ∧ y = targetOne) ∧
      PointwiseSpec E blocks target finiteSpace targetOp finiteOp ∧
      GroupHomomorphism E source finiteSpace sourceOp finiteOp sourceOne finiteZero profiles ∧
      (∀ code profile, EdgeSpec E profiles code profile ↔ E code source ∧
        ProfileSpec E blocks byBlock homGraph code profile) ∧
      (∀ vector, E vector finiteSpace → ∃ preimage, E preimage source ∧ EdgeSpec E profiles preimage vector) ∧
      (∀ code profile, E code source → EdgeSpec E profiles code profile →
        (E code kernel ↔ profile = finiteZero)) ∧
      EdgeSpec E genMap marker markerWord ∧ E markerWord kernel ∧
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne markerHom ∧
      EdgeSpec E markerHom markerWord weight ∧
      (∀ g word, E g generators → g ≠ marker → EdgeSpec E genMap g word →
        EdgeSpec E markerHom word targetOne) ∧
      Realize E ![conjugates, source, kernel] (mapsTo 0 1 2) ∧
      (∀ g result, EdgeSpec E conjugates g result ↔ E g source ∧
        Conjugates E source sourceOp sourceOne markerWord g result) ∧
      ∀ g result, EdgeSpec E conjugates g result → EdgeSpec E markerHom result weight := by
  obtain ⟨singleton, singletonGenerator, target, targetSquare, targetOp, targetOne, targetGen, weight,
    source, sourceSquare, sourceOp, sourceOne, genMap, byBlock, assignments, homGraph, homFamily,
    kernel, kernelSquare, kernelOp, finiteSpace, finiteSquare, finiteOp, finiteZero, profiles, markerWord,
    markerHom, conjugates, single, targetGroup, targetInj, targetUniversal, weightEdge, weightIn, weightDistinct,
    sourceGroup, genInj, universal, byBlockOn, blockSpec, assignmentSpec, homOn, homSpec, familySpec, kernelSpec,
    kernelGroup, finiteGroup, finiteSpec, zeroSpec, pointwise, profileHom, profileSpec, kernelEquiv,
    markerEdge, markerKernel, markerHomSpec, weightValue, others, conjugateMaps, conjugateSpec, conjugateWeight⟩ :=
      exists_rankOneDirectSumSystem E model disjoint markerIn outside
  have surjective := blockCoordinateHom_surjective E model omegaSpec single targetGroup
    ((realize_injection E ![targetGen, singleton, target] 0 1 2).mp targetInj).1 weightEdge targetUniversal
    sourceGroup ((realize_injection E ![genMap, generators, source] 0 1 2).mp genInj).1
    byBlockOn blockSpec assignmentSpec homOn homSpec finiteGroup finiteSpec zeroSpec pointwise profileHom profileSpec
    disjoint nonempty
  exact ⟨singleton, singletonGenerator, target, targetSquare, targetOp, targetOne, targetGen, weight,
    source, sourceSquare, sourceOp, sourceOne, genMap, byBlock, assignments, homGraph, homFamily,
    kernel, kernelSquare, kernelOp, finiteSpace, finiteSquare, finiteOp, finiteZero, profiles, markerWord,
    markerHom, conjugates, single, targetGroup, targetInj, targetUniversal, weightEdge, weightIn, weightDistinct,
    sourceGroup, genInj, universal, byBlockOn, blockSpec, assignmentSpec, homOn, homSpec, familySpec, kernelSpec,
    kernelGroup, finiteGroup, finiteSpec, zeroSpec, pointwise, profileHom, profileSpec, surjective, kernelEquiv,
    markerEdge, markerKernel, markerHomSpec, weightValue, others, conjugateMaps, conjugateSpec, conjugateWeight⟩

end OAI.PartitionConsistency.InternalRankOneSurjectiveSystem
