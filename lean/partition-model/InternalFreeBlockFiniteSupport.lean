import InternalFreePresentation
import InternalUniformBlockHoms
import InternalBlockHomSupport

/-!
# Finite block-coordinate support in internal free groups

The free group, its block-coordinate homomorphisms, and their common kernel
are internal to any ZF model. Every reduced word has identity coordinates
outside a finite internal set of pairwise disjoint blocks.
-/

namespace OAI.PartitionConsistency.InternalFreeBlockFiniteSupport

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalSignedWordReduction InternalBlockIndicators
  InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalFreePresentation
  InternalUniformBlockHoms InternalBlockHomSupport

variable {M : Type*} (E : M → M → Prop)

/-- A free-group block-coordinate system and its normal kernel exist with
finite coordinate support for every group element in an arbitrary ZF model. -/
theorem exists_freeBlockSystem_with_finiteSupports (model : Models E ZF)
    {generators blocks target targetSquare targetOp targetOne weight : M}
    (disjoint : ∀ a b x, E a blocks → E b blocks → E x a → E x b → a = b)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne) (weightIn : E weight target) :
    ∃ source sourceSquare sourceOp sourceOne genMap byBlock assignments homGraph homFamily kernel kernelSquare kernelOp,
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
      (∀ x y z, StepValue E kernelOp x y z → StepValue E sourceOp x y z) ∧
      (∀ x y z, E x kernel → E y kernel → StepValue E sourceOp x y z → StepValue E kernelOp x y z) ∧
      (∀ g inv k intermediate conjugate, E g source → E inv source → E k kernel →
        StepValue E sourceOp g inv sourceOne → StepValue E sourceOp g k intermediate →
        StepValue E sourceOp intermediate inv conjugate → E conjugate kernel) ∧
      ∀ code, E code source → ∃ touched, Realize E ![touched] finiteFormula ∧
        ∀ block assignment hom, E block blocks → ¬ E block touched →
          EdgeSpec E byBlock block assignment → EdgeSpec E homGraph assignment hom → EdgeSpec E hom code targetOne := by
  obtain ⟨alphabet, inverse, w, words, source, sourceSquare, sourceOp, sourceOne, pos, neg, signs, genMap,
    distinct, tags, alphabetCart, inverseMap, inverseSpec, omegaSpec, wordsSpec, empty, reducedMembers,
    groupRaw, sourceProduct, genSpec, genInj, universal⟩ := exists_freeGroup_with_signedPresentation E model generators
  have sourceGroup := (realize_groupTable E ![source, sourceSquare, sourceOp, sourceOne] 0 1 2 3).mp groupRaw
  have signed : SignedAlphabet E alphabet inverse generators :=
    ⟨pos, neg, signs, distinct, tags, alphabetCart, inverseMap, inverseSpec⟩
  have symmetric (a b : M) (h : EdgeSpec E inverse a b) : EdgeSpec E inverse b a :=
    (signedInverse_involutive E signed h).1
  obtain ⟨byBlock, assignments, homGraph, homFamily, kernel, kernelSquare, kernelOp,
    byBlockOn, blockSpec, assignmentSpec, homOn, homSpec, familySpec, kernelSpec, kernelGroup,
    forward, backward, normal⟩ := exists_uniformBlockHoms E model sourceGroup universal targetGroup weightIn
      (blocks := blocks)
  refine ⟨source, sourceSquare, sourceOp, sourceOne, genMap, byBlock, assignments, homGraph, homFamily,
    kernel, kernelSquare, kernelOp, sourceGroup, genInj, universal, byBlockOn, blockSpec, assignmentSpec,
    homOn, homSpec, familySpec, kernelSpec, kernelGroup, forward, backward, normal, ?_⟩
  intro code codeIn
  obtain ⟨touched, finite, outside⟩ := reducedWord_has_finiteBlockHomSupport E model
    omegaSpec wordsSpec distinct tags alphabetCart inverseMap inverseSpec symmetric empty reducedMembers
    sourceProduct genSpec universal disjoint targetGroup weightIn codeIn
  refine ⟨touched, finite, ?_⟩
  intro block assignment hom blockIn notTouched assignmentEdge homEdge
  have indicator := ((blockSpec block assignment).mp assignmentEdge).2
  have homData := (homSpec assignment hom).mp homEdge
  exact outside block blockIn notTouched assignment indicator hom homData.2.1 homData.2.2

end OAI.PartitionConsistency.InternalFreeBlockFiniteSupport
