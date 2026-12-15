import InternalFreeBlockPresentation
import InternalRankOneBlockMarkerSystem
import InternalBlockDirectSumSurjectivity

/-! Block-marker system with the source signed-word presentation retained. -/

namespace OAI.PartitionConsistency.InternalPresentedBlockMarkerSystem

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordFold InternalWordReduction InternalReducedWords InternalReducedProduct
  InternalWordGenerators InternalGroupTable InternalFunctionSpaces InternalPointwiseLaws InternalFiniteOrdinalTypes
  InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalBlockIndicators InternalSignedWordReduction
  InternalFreeRankOne InternalFreeRankOneCentral InternalFreeMarkerWeight InternalGroupConjugation
  InternalConjugateWeight InternalBlockProfiles InternalBlockDirectSumHom InternalBlockDirectSumSurjectivity
  InternalUniformFiberMarkerClasses InternalBlockMarkerClassFamily InternalFreeBlockPresentation

variable {M : Type*} (E : M → M → Prop)

/-- The block-indexed marker system exists with its actual source signed-word
presentation and reduction table, ready for internal word decoding. -/
theorem exists_presentedRankOneBlockMarkerSystem (model : Models E ZF)
    {w generators blocks marker : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (nonempty : ∀ block, E block blocks → ∃ generator, E generator generators ∧ E generator block)
    (disjoint : ∀ a b x, E a blocks → E b blocks → E x a → E x b → a = b)
    (markerIn : E marker generators) (outside : ∀ block, E block blocks → ¬ E marker block) :
    ∃ singleton singletonGenerator target targetSquare targetOp targetOne targetGen weight
      alphabet inverse words pos neg signs source sourceSquare sourceOp sourceOne genMap byBlock assignments homGraph homFamily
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
      pos ≠ neg ∧ PairSpec E signs pos neg ∧
      Realize E ![alphabet, signs, generators] (cartesian 0 1 2) ∧
      Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2) ∧
      (∀ p q, EdgeSpec E inverse p q ↔ E p alphabet ∧ Opposite E pos neg p q) ∧
      Realize E ![words, w, alphabet] (wordCodesSet 0 1 2) ∧
      EmptyWord E w alphabet sourceOne ∧ (∀ x, E x source ↔ WordReduced E w alphabet inverse x) ∧
      (∀ a b c, StepValue E sourceOp a b c → ReducedProduct E w alphabet words inverse a b c) ∧
      (∀ x y, EdgeSpec E genMap x y ↔ E x generators ∧
        Realize E ![pos, sourceOne, x, y] (generatorWord 0 1 2 3)) ∧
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
    single, targetGroup, targetInj, targetUniversal, weightEdge, weightIn, weightDistinct⟩ :=
    exists_freeRankOneGroup E model
  obtain ⟨alphabet, inverse, w', words, pos, neg, signs, source, sourceSquare, sourceOp, sourceOne,
    genMap, byBlock, assignments, homGraph, homFamily, kernel, kernelSquare, kernelOp,
    distinct, tags, alphabetCart, inverseMap, inverseSpec, omegaSpec', wordsSpec, empty, reducedMembers,
    sourceProduct, genSpec, sourceGroup, genInj, universal, byBlockOn, blockSpec, assignmentSpec,
    homOn, homSpec, familySpec, kernelSpec, kernelGroup, forward, backward, normal, finiteSupport⟩ :=
      exists_freeBlockPresentation_with_finiteSupports E model disjoint targetGroup weightIn (generators := generators)
  have sameOmega := omega_unique E model omegaSpec' omegaSpec
  subst w'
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
  have surjective := blockCoordinateHom_surjective E model omegaSpec single targetGroup
    ((realize_injection E ![targetGen, singleton, target] 0 1 2).mp targetInj).1 weightEdge targetUniversal
    sourceGroup ((realize_injection E ![genMap, generators, source] 0 1 2).mp genInj).1
    byBlockOn blockSpec assignmentSpec homOn homSpec finiteGroup finiteSpec zeroSpec pointwise profileHom profileSpec
    disjoint nonempty
  have kernelProfile (x : M) : E x kernel ↔ E x source ∧ EdgeSpec E profiles x finiteZero := by
    constructor
    · intro kernelIn
      have xIn := ((kernelSpec x).mp kernelIn).1
      have info := (realize_mapsTo E ![profiles, source, finiteSpace] 0 1 2).mp profileHom.1
      obtain ⟨out, edge, _⟩ := ((realize_functionOn E ![profiles, source] 0 1).mp info.1).2 x xIn
      have eq := (kernelEquiv x out xIn edge).mp kernelIn
      exact ⟨xIn, eq ▸ edge⟩
    · rintro ⟨xIn, edge⟩
      exact (kernelEquiv x finiteZero xIn edge).mpr rfl
  obtain ⟨orbitFamily, orbitOn, orbitSpec, orbitProperty⟩ :=
    exists_uniformFiberKernelOrbits E model sourceGroup finiteGroup profileHom kernelProfile surjective
      markerSource conjugateMaps conjugateSpec
  have weightProperty (profile markerClass q : M) (edge : EdgeSpec E orbitFamily profile markerClass)
      (qIn : E q markerClass) : EdgeSpec E markerHom q weight := by
    obtain ⟨_, classSpec⟩ := (orbitSpec profile markerClass).mp edge
    obtain ⟨_, g, _, _, conjugateEdge⟩ := (classSpec q).mp qIn
    exact conjugateWeight g q conjugateEdge
  obtain ⟨units, blockClasses, unitsInj, unitSpec, blockOn, blockClassSpec, blockProperty⟩ :=
    exists_blockMarkerClassFamily E model targetGroup.1 weightIn weightDistinct finiteSpec
      orbitOn orbitSpec orbitProperty weightProperty
  exact ⟨singleton, singletonGenerator, target, targetSquare, targetOp, targetOne, targetGen, weight,
    alphabet, inverse, words, pos, neg, signs, source, sourceSquare, sourceOp, sourceOne, genMap,
    byBlock, assignments, homGraph, homFamily, kernel, kernelSquare, kernelOp, finiteSpace, finiteSquare,
    finiteOp, finiteZero, profiles, markerWord, markerHom, conjugates, orbitFamily, units, blockClasses,
    single, targetGroup, targetInj, targetUniversal, weightEdge, weightIn, weightDistinct,
    distinct, tags, alphabetCart, inverseMap, inverseSpec, wordsSpec, empty, reducedMembers, sourceProduct, genSpec,
    sourceGroup, genInj, universal, byBlockOn, blockSpec, assignmentSpec, homOn, homSpec, familySpec, kernelSpec,
    kernelGroup, finiteGroup, finiteSpec, zeroSpec, pointwise, profileHom, profileSpec, surjective, kernelEquiv,
    markerEdge, markerKernel, markerHomSpec, weightValue, others, conjugateMaps, conjugateSpec, conjugateWeight,
    orbitOn, orbitSpec, orbitProperty, weightProperty, unitsInj, unitSpec, blockOn, blockClassSpec, blockProperty⟩

end OAI.PartitionConsistency.InternalPresentedBlockMarkerSystem
