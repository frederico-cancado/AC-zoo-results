import InternalRankOneKernelOrbitSystem
import InternalBlockMarkerClassFamily

/-! The block-indexed marker class system for the Nielsen–Schreier argument. -/

namespace OAI.PartitionConsistency.InternalRankOneBlockMarkerSystem

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalFunctionSpaces InternalPointwiseLaws
  InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalBlockIndicators
  InternalGroupConjugation InternalBlockProfiles InternalRankOneKernelOrbitSystem
  InternalBlockMarkerClassFamily

variable {M : Type*} (E : M → M → Prop)

/-- Nonempty disjoint blocks yield a free-group coordinate system and an
internal family of the weight-one marker kernel orbits indexed by the blocks. -/
theorem exists_rankOneBlockMarkerSystem (model : Models E ZF)
    {w generators blocks marker : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (nonempty : ∀ block, E block blocks → ∃ generator, E generator generators ∧ E generator block)
    (disjoint : ∀ a b x, E a blocks → E b blocks → E x a → E x b → a = b)
    (markerIn : E marker generators) (outside : ∀ block, E block blocks → ¬ E marker block) :
    ∃ singleton singletonGenerator target targetSquare targetOp targetOne targetGen weight
      source sourceSquare sourceOp sourceOne genMap byBlock assignments homGraph homFamily
      kernel kernelSquare kernelOp finiteSpace finiteSquare finiteOp finiteZero profiles markerWord markerHom conjugates orbitFamily units blockClasses,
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
      (∀ g result, EdgeSpec E conjugates g result → EdgeSpec E markerHom result weight) ∧
      Realize E ![orbitFamily, finiteSpace] (functionOn 0 1) ∧
      (∀ profile markerClass, EdgeSpec E orbitFamily profile markerClass ↔ E profile finiteSpace ∧
        ∀ q, E q markerClass ↔ E q kernel ∧
          ∃ g, E g source ∧ EdgeSpec E profiles g profile ∧ EdgeSpec E conjugates g q) ∧
      (∀ profile markerClass, EdgeSpec E orbitFamily profile markerClass → ∃ representative,
        E representative markerClass ∧ ∀ q, E q markerClass ↔ E q kernel ∧
          ∃ k, E k kernel ∧ Conjugates E source sourceOp sourceOne representative k q) ∧
      (∀ profile markerClass q, EdgeSpec E orbitFamily profile markerClass → E q markerClass →
        EdgeSpec E markerHom q weight) ∧
      Realize E ![units, blocks, finiteSpace] (injection 0 1 2) ∧
      (∀ block unit, EdgeSpec E units block unit ↔ E block blocks ∧
        Realize E ![unit, blocks] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E unit x y ↔ E x blocks ∧
          ((x = block ∧ y = weight) ∨ (x ≠ block ∧ y = targetOne))) ∧
      Realize E ![blockClasses, blocks] (functionOn 0 1) ∧
      (∀ block markerClass, EdgeSpec E blockClasses block markerClass ↔ E block blocks ∧
        ∃ unit, EdgeSpec E units block unit ∧ EdgeSpec E orbitFamily unit markerClass) ∧
      ∀ block markerClass, EdgeSpec E blockClasses block markerClass → ∃ unit representative,
        EdgeSpec E units block unit ∧ E representative markerClass ∧
        (∀ q, E q markerClass ↔ E q kernel ∧
          ∃ g, E g source ∧ EdgeSpec E profiles g unit ∧ EdgeSpec E conjugates g q) ∧
        (∀ q, E q markerClass ↔ E q kernel ∧
          ∃ k, E k kernel ∧ Conjugates E source sourceOp sourceOne representative k q) ∧
        ∀ q, E q markerClass → EdgeSpec E markerHom q weight := by
  obtain ⟨singleton, singletonGenerator, target, targetSquare, targetOp, targetOne, targetGen, weight,
    source, sourceSquare, sourceOp, sourceOne, genMap, byBlock, assignments, homGraph, homFamily,
    kernel, kernelSquare, kernelOp, finiteSpace, finiteSquare, finiteOp, finiteZero, profiles, markerWord,
    markerHom, conjugates, orbitFamily, single, targetGroup, targetInj, targetUniversal, weightEdge, weightIn, weightDistinct,
    sourceGroup, genInj, universal, byBlockOn, blockSpec, assignmentSpec, homOn, homSpec, familySpec, kernelSpec,
    kernelGroup, finiteGroup, finiteSpec, zeroSpec, pointwise, profileHom, profileSpec, surjective, kernelEquiv,
    markerEdge, markerKernel, markerHomSpec, weightValue, others, conjugateMaps, conjugateSpec, conjugateWeight,
    orbitOn, orbitSpec, orbitProperty, weightProperty⟩ :=
      exists_rankOneUniformKernelOrbitSystem E model omegaSpec nonempty disjoint markerIn outside
  obtain ⟨units, blockClasses, unitsInj, unitSpec, blockOn, blockClassSpec, blockProperty⟩ :=
    exists_blockMarkerClassFamily E model targetGroup.1 weightIn weightDistinct finiteSpec
      orbitOn orbitSpec orbitProperty weightProperty
  exact ⟨singleton, singletonGenerator, target, targetSquare, targetOp, targetOne, targetGen, weight,
    source, sourceSquare, sourceOp, sourceOne, genMap, byBlock, assignments, homGraph, homFamily,
    kernel, kernelSquare, kernelOp, finiteSpace, finiteSquare, finiteOp, finiteZero, profiles, markerWord,
    markerHom, conjugates, orbitFamily, units, blockClasses, single, targetGroup, targetInj, targetUniversal,
    weightEdge, weightIn, weightDistinct, sourceGroup, genInj, universal, byBlockOn, blockSpec, assignmentSpec,
    homOn, homSpec, familySpec, kernelSpec, kernelGroup, finiteGroup, finiteSpec, zeroSpec, pointwise, profileHom,
    profileSpec, surjective, kernelEquiv, markerEdge, markerKernel, markerHomSpec, weightValue, others, conjugateMaps,
    conjugateSpec, conjugateWeight, orbitOn, orbitSpec, orbitProperty, weightProperty, unitsInj, unitSpec, blockOn,
    blockClassSpec, blockProperty⟩

end OAI.PartitionConsistency.InternalRankOneBlockMarkerSystem
