import InternalFreeBlockFiniteSupport
import InternalFreeRankOneCentral
import InternalFreeMarkerWeight
import InternalConjugateWeight
import InternalBlockDirectSumHom

/-!
# Rank-one block-coordinate direct-sum system

The internal free group, finite-support coordinate homomorphism, its kernel,
and the marker-weight map are assembled in the same ZF model. Surjectivity of
the coordinate map and the subsequent free-basis choice extraction are not
asserted here.
-/

namespace OAI.PartitionConsistency.InternalRankOneDirectSumSystem

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalFunctionSpaces InternalPointwiseLaws
  InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalBlockIndicators
  InternalFreeRankOne InternalFreeRankOneCentral InternalFreeMarkerWeight InternalGroupConjugation
  InternalConjugateWeight InternalFreeBlockFiniteSupport InternalBlockProfiles InternalBlockDirectSumHom

variable {M : Type*} (E : M → M → Prop)

/-- Pairwise disjoint internal blocks with an outside marker yield a free
group with a homomorphism into the finite-support group on the blocks, its
common kernel, and a rank-one marker-weight homomorphism. -/
theorem exists_rankOneDirectSumSystem (model : Models E ZF)
    {generators blocks marker : M}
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
    single, targetGroup, targetInj, targetUniversal, weightEdge, weightIn, weightDistinct⟩ :=
    exists_freeRankOneGroup E model
  obtain ⟨source, sourceSquare, sourceOp, sourceOne, genMap, byBlock, assignments, homGraph, homFamily,
    kernel, kernelSquare, kernelOp, sourceGroup, genInj, universal, byBlockOn, blockSpec, assignmentSpec,
    homOn, homSpec, familySpec, kernelSpec, kernelGroup, forward, backward, normal, finiteSupport⟩ :=
    exists_freeBlockSystem_with_finiteSupports E model disjoint targetGroup weightIn (generators := generators)
  obtain ⟨finiteSpace, finiteSquare, finiteOp, finiteZero, profiles, finiteGroup, finiteSpec, zeroSpec,
    pointwise, profileHom, profileSpec, kernelEquiv⟩ := exists_blockDirectSumHom E model sourceGroup targetGroup
      byBlockOn assignmentSpec homOn homSpec familySpec kernelSpec finiteSupport
  obtain ⟨markerWord, markerHom, markerEdge, markerHomSpec, weightValue, others⟩ :=
    exists_markerWeightHom E model markerIn genInj universal targetGroup weightIn
  have markerSource : E markerWord source := by
    have maps := ((realize_injection E ![genMap, generators, source] 0 1 2).mp genInj).1
    exact ((realize_mapsTo E ![genMap, generators, source] 0 1 2).mp maps).2 marker markerWord markerIn markerEdge
  have markerKernel : E markerWord kernel := by
    apply (kernelSpec markerWord).mpr
    refine ⟨markerSource, ?_⟩
    intro hom homIn
    obtain ⟨assignment, _, homEdge⟩ := (familySpec hom).mp homIn
    obtain ⟨block, blockIn, blockEdge⟩ := (assignmentSpec assignment).mp ((homSpec assignment hom).mp homEdge).1
    have indicator := ((blockSpec block assignment).mp blockEdge).2
    have assigned := (indicator.2 marker targetOne).mpr ⟨markerIn, .inr ⟨outside block blockIn, rfl⟩⟩
    exact ((homSpec assignment hom).mp homEdge).2.2 marker markerWord targetOne markerEdge assigned
  have kernelSub (x : M) (hx : E x kernel) : E x source := ((kernelSpec x).mp hx).1
  obtain ⟨conjugates, conjugateMaps, conjugateSpec⟩ :=
    exists_conjugationGraph E model sourceGroup markerKernel kernelSub normal
  have central := rankOne_generator_central E model single targetGroup targetInj targetUniversal weightEdge weightIn
  have conjugateWeight (g result : M) (edge : EdgeSpec E conjugates g result) : EdgeSpec E markerHom result weight := by
    have h := (conjugateSpec g result).mp edge
    exact hom_conjugates_have_central_value E model sourceGroup targetGroup markerHomSpec
      markerSource weightIn weightValue central h.1 h.2
  exact ⟨singleton, singletonGenerator, target, targetSquare, targetOp, targetOne, targetGen, weight,
    source, sourceSquare, sourceOp, sourceOne, genMap, byBlock, assignments, homGraph, homFamily,
    kernel, kernelSquare, kernelOp, finiteSpace, finiteSquare, finiteOp, finiteZero, profiles, markerWord,
    markerHom, conjugates, single, targetGroup, targetInj, targetUniversal, weightEdge, weightIn, weightDistinct,
    sourceGroup, genInj, universal, byBlockOn, blockSpec, assignmentSpec, homOn, homSpec, familySpec, kernelSpec,
    kernelGroup, finiteGroup, finiteSpec, zeroSpec, pointwise, profileHom, profileSpec, kernelEquiv,
    markerEdge, markerKernel, markerHomSpec, weightValue, others, conjugateMaps, conjugateSpec, conjugateWeight⟩

end OAI.PartitionConsistency.InternalRankOneDirectSumSystem
