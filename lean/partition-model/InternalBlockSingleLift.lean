import InternalBlockCoordinateLift
import InternalBlockProfiles

/-! Every single-coordinate profile has a lift from a nonempty block. -/

namespace OAI.PartitionConsistency.InternalBlockSingleLift

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalBlockIndicators
  InternalBlockCoordinateLift InternalBlockProfiles

variable {M : Type*} (E : M → M → Prop)

/-- If an internal block contains a generator, any single-coordinate target
profile at that block is the image of an internal source-group element. -/
theorem singleCoordinate_has_lift (model : Models E ZF)
    {singleton singletonGenerator target targetSquare targetOp targetOne targetGen weight
      source sourceSquare sourceOp sourceOne genMap generators blocks byBlock assignments homGraph
      finiteSpace profiles block generator value : M}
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
    (profilesMap : Realize E ![profiles, source, finiteSpace] (mapsTo 0 1 2))
    (profilesSpec : ∀ x profile, EdgeSpec E profiles x profile ↔ E x source ∧
      ProfileSpec E blocks byBlock homGraph x profile)
    (disjoint : ∀ a b x, E a blocks → E b blocks → E x a → E x b → a = b)
    (blockIn : E block blocks) (generatorIn : E generator generators) (member : E generator block)
    (valueIn : E value target) :
    ∃ lifted profile, E lifted source ∧ EdgeSpec E profiles lifted profile ∧
      ∀ d y, EdgeSpec E profile d y ↔ E d blocks ∧
        ((d = block ∧ y = value) ∨ (d ≠ block ∧ y = targetOne)) := by
  classical
  have genInfo := (realize_mapsTo E ![genMap, generators, source] 0 1 2).mp genMaps
  obtain ⟨word, genEdge, _⟩ := ((realize_functionOn E ![genMap, generators] 0 1).mp genInfo.1).2
    generator generatorIn
  obtain ⟨lift, liftHom, _, coordinates⟩ := exists_singleBlockLift E model single targetGroup targetGenMaps
    targetGenEdge targetUniversal sourceGroup genMaps blockSpec (fun ass hom edge => ((homSpec ass hom).mp edge).2)
    disjoint blockIn generatorIn member genEdge
  have liftInfo := (realize_mapsTo E ![lift, target, source] 0 1 2).mp liftHom.1
  obtain ⟨lifted, liftEdge, _⟩ := ((realize_functionOn E ![lift, target] 0 1).mp liftInfo.1).2 value valueIn
  have liftedIn := liftInfo.2 value lifted valueIn liftEdge
  have profilesInfo := (realize_mapsTo E ![profiles, source, finiteSpace] 0 1 2).mp profilesMap
  obtain ⟨profile, profileEdge, _⟩ := ((realize_functionOn E ![profiles, source] 0 1).mp profilesInfo.1).2 lifted liftedIn
  have profileData := ((profilesSpec lifted profile).mp profileEdge).2
  have byBlockData := (realize_functionOn E ![byBlock, blocks] 0 1).mp byBlockOn
  have homData := (realize_functionOn E ![homGraph, assignments] 0 1).mp homOn
  refine ⟨lifted, profile, liftedIn, profileEdge, ?_⟩
  intro d y
  by_cases dIn : E d blocks
  · obtain ⟨assignment, assignmentEdge, _⟩ := byBlockData.2 d dIn
    have assignmentIn := (assignmentSpec assignment).mpr ⟨d, dIn, assignmentEdge⟩
    obtain ⟨hom, homEdge, _⟩ := homData.2 assignment assignmentIn
    have coordinate := coordinates d assignment hom dIn assignmentEdge homEdge
    have profileOn := (realize_functionOn E ![profile, blocks] 0 1).mp profileData.1
    obtain ⟨_, _, unique⟩ := profileOn.2 d dIn
    by_cases eq : d = block
    · have coordEdge := coordinate.1 value lifted valueIn liftEdge eq
      have profileValue := (profileData.2 d value).mpr ⟨dIn, assignment, hom, assignmentEdge, homEdge, coordEdge⟩
      constructor
      · intro edge
        exact ⟨dIn, .inl ⟨eq, (unique y edge).trans (unique value profileValue).symm⟩⟩
      · rintro ⟨_, ⟨_, same⟩ | ⟨ne, _⟩⟩
        · exact same.symm ▸ profileValue
        · exact (ne eq).elim
    · have coordEdge := coordinate.2 value lifted valueIn liftEdge eq
      have profileValue := (profileData.2 d targetOne).mpr ⟨dIn, assignment, hom, assignmentEdge, homEdge, coordEdge⟩
      constructor
      · intro edge
        exact ⟨dIn, .inr ⟨eq, (unique y edge).trans (unique targetOne profileValue).symm⟩⟩
      · rintro ⟨_, ⟨same, _⟩ | ⟨_, same⟩⟩
        · exact (eq same).elim
        · exact same.symm ▸ profileValue
  · constructor
    · intro edge
      exact (dIn (InternalWordInduction.edge_mem_domain E profileData.1 edge)).elim
    · intro h
      exact (dIn h.1).elim

/-- A nonempty block supplies its own generator for each individual lift; no
choice function for the family of blocks is assumed. -/
theorem singleCoordinate_has_lift_of_nonempty_block (model : Models E ZF)
    {singleton singletonGenerator target targetSquare targetOp targetOne targetGen weight
      source sourceSquare sourceOp sourceOne genMap generators blocks byBlock assignments homGraph
      finiteSpace profiles block value : M}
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
    (profilesMap : Realize E ![profiles, source, finiteSpace] (mapsTo 0 1 2))
    (profilesSpec : ∀ x profile, EdgeSpec E profiles x profile ↔ E x source ∧
      ProfileSpec E blocks byBlock homGraph x profile)
    (disjoint : ∀ a b x, E a blocks → E b blocks → E x a → E x b → a = b)
    (blockIn : E block blocks)
    (blockHasGenerator : ∃ generator, E generator generators ∧ E generator block)
    (valueIn : E value target) :
    ∃ lifted profile, E lifted source ∧ EdgeSpec E profiles lifted profile ∧
      ∀ d y, EdgeSpec E profile d y ↔ E d blocks ∧
        ((d = block ∧ y = value) ∨ (d ≠ block ∧ y = targetOne)) := by
  obtain ⟨generator, generatorIn, member⟩ := blockHasGenerator
  exact singleCoordinate_has_lift E model single targetGroup targetGenMaps targetGenEdge targetUniversal
    sourceGroup genMaps byBlockOn blockSpec assignmentSpec homOn homSpec profilesMap profilesSpec
    disjoint blockIn generatorIn member valueIn

end OAI.PartitionConsistency.InternalBlockSingleLift
