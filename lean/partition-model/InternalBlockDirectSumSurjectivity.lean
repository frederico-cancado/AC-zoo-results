import InternalFiniteSupportGroupDecomposition
import InternalBlockSingleLift

/-! Surjectivity of the block-coordinate map for nonempty disjoint blocks. -/

namespace OAI.PartitionConsistency.InternalBlockDirectSumSurjectivity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalFunctionSpaces InternalPointwiseLaws InternalPointwiseOperations
  InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalBlockIndicators InternalBlockProfiles
  InternalBlockSingleLift InternalFiniteSupportGroupDecomposition

variable {M : Type*} (E : M → M → Prop)

/-- The block-coordinate homomorphism is onto when every block contains a
generator. The proof uses only finite choice inside each model of ZF. -/
theorem blockCoordinateHom_surjective (model : Models E ZF)
    {w singleton singletonGenerator target targetSquare targetOp targetOne targetGen weight
      source sourceSquare sourceOp sourceOne genMap generators blocks byBlock assignments homGraph
      finiteSpace finiteSquare finiteOp finiteZero profiles : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (single : ∀ x, E x singleton ↔ x = singletonGenerator)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (targetGenMaps : Realize E ![targetGen, singleton, target] (mapsTo 0 1 2))
    (targetGenEdge : EdgeSpec E targetGen singletonGenerator weight)
    (targetUniversal : ∀ carrier square op unit assignment,
      Realize E ![carrier, square, op, unit] (groupTable 0 1 2 3) →
      Realize E ![assignment, singleton, carrier] (mapsTo 0 1 2) →
      ∃! hom, GroupHomomorphism E target carrier targetOp op targetOne unit hom ∧
        ExtendsGeneratorMap E targetGen assignment hom)
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (genMaps : Realize E ![genMap, generators, source] (mapsTo 0 1 2))
    (byBlockOn : Realize E ![byBlock, blocks] (functionOn 0 1))
    (blockSpec : ∀ d assignment, EdgeSpec E byBlock d assignment ↔ E d blocks ∧
      IndicatorSpec E generators targetOne weight d assignment)
    (assignmentSpec : ∀ assignment, E assignment assignments ↔
      ∃ d, E d blocks ∧ EdgeSpec E byBlock d assignment)
    (homOn : Realize E ![homGraph, assignments] (functionOn 0 1))
    (homSpec : ∀ assignment hom, EdgeSpec E homGraph assignment hom ↔ E assignment assignments ∧
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom ∧
        ExtendsGeneratorMap E genMap assignment hom)
    (finiteGroup : GroupTable E finiteSpace finiteSquare finiteOp finiteZero)
    (finiteSpec : ∀ f, E f finiteSpace ↔ Realize E ![f, blocks, target] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E blocks targetOne f support)
    (zeroSpec : ∀ x y, EdgeSpec E finiteZero x y ↔ E x blocks ∧ y = targetOne)
    (pointwise : PointwiseSpec E blocks target finiteSpace targetOp finiteOp)
    (profilesHom : GroupHomomorphism E source finiteSpace sourceOp finiteOp sourceOne finiteZero profiles)
    (profilesSpec : ∀ x profile, EdgeSpec E profiles x profile ↔ E x source ∧
      ProfileSpec E blocks byBlock homGraph x profile)
    (disjoint : ∀ a b x, E a blocks → E b blocks → E x a → E x b → a = b)
    (nonempty : ∀ block, E block blocks → ∃ generator, E generator generators ∧ E generator block) :
    ∀ vector, E vector finiteSpace → ∃ preimage, E preimage source ∧ EdgeSpec E profiles preimage vector := by
  apply finiteSupportGroup_surjective_of_singleCoordinates E model omegaSpec targetGroup finiteGroup sourceGroup
    profilesHom finiteSpec pointwise zeroSpec
  intro block value letter blockIn valueIn letterIn letterSpec
  obtain ⟨lifted, profile, liftedIn, profileEdge, profileValues⟩ :=
    singleCoordinate_has_lift_of_nonempty_block E model single targetGroup targetGenMaps targetGenEdge targetUniversal
      sourceGroup genMaps byBlockOn blockSpec assignmentSpec homOn homSpec profilesHom.1 profilesSpec
      disjoint blockIn (nonempty block blockIn) valueIn
  have profileIn := ((realize_mapsTo E ![profiles, source, finiteSpace] 0 1 2).mp profilesHom.1).2
    lifted profile liftedIn profileEdge
  have profileOn := ((realize_mapsTo E ![profile, blocks, target] 0 1 2).mp ((finiteSpec profile).mp profileIn).1).1
  have letterOn := ((realize_mapsTo E ![letter, blocks, target] 0 1 2).mp ((finiteSpec letter).mp letterIn).1).1
  have same : profile = letter := graph_eq_of_edges E model profileOn letterOn (fun x y =>
    (profileValues x y).trans (letterSpec x y).symm)
  exact ⟨lifted, liftedIn, same ▸ profileEdge⟩

end OAI.PartitionConsistency.InternalBlockDirectSumSurjectivity
