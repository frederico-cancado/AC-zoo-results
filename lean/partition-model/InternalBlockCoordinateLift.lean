import InternalGroupHomComposition
import InternalBlockIndicators

/-! Individual coordinate lifts from an internal rank-one free group. -/

namespace OAI.PartitionConsistency.InternalBlockCoordinateLift

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalBlockIndicators
  InternalGroupHomComposition

variable {M : Type*} (E : M → M → Prop)

/-- A chosen generator in one block induces an internal rank-one group
homomorphism lifting that coordinate and vanishing in all other disjoint blocks.
The choice of the generator is an explicit hypothesis. -/
theorem exists_singleBlockLift (model : Models E ZF)
    {singleton singletonGenerator target targetSquare targetOp targetOne targetGen weight
      source sourceSquare sourceOp sourceOne genMap generators blocks byBlock homGraph block generator word : M}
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
    (blockSpec : ∀ d assignment, EdgeSpec E byBlock d assignment ↔ E d blocks ∧
      IndicatorSpec E generators targetOne weight d assignment)
    (homSpec : ∀ assignment hom, EdgeSpec E homGraph assignment hom →
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom ∧
        ExtendsGeneratorMap E genMap assignment hom)
    (disjoint : ∀ a b x, E a blocks → E b blocks → E x a → E x b → a = b)
    (blockIn : E block blocks) (generatorIn : E generator generators) (member : E generator block)
    (genEdge : EdgeSpec E genMap generator word) :
    ∃ lift, GroupHomomorphism E target source targetOp sourceOp targetOne sourceOne lift ∧
      EdgeSpec E lift weight word ∧
      ∀ d assignment hom, E d blocks → EdgeSpec E byBlock d assignment → EdgeSpec E homGraph assignment hom →
        (∀ value lifted, E value target → EdgeSpec E lift value lifted → d = block → EdgeSpec E hom lifted value) ∧
        (∀ value lifted, E value target → EdgeSpec E lift value lifted → d ≠ block → EdgeSpec E hom lifted targetOne) := by
  have wordIn := ((realize_mapsTo E ![genMap, generators, source] 0 1 2).mp genMaps).2
    generator word generatorIn genEdge
  let constantValue : Formula 3 := Formula.equal 2 0
  have total (x : M) (_ : E x singleton) : ∃! y,
      Realize E (Fin.snoc (Fin.snoc ![word] x) y) constantValue := ⟨word, rfl, fun y h => h⟩
  obtain ⟨assignment, on, edges⟩ := exists_functionGraph E model constantValue ![word] singleton total
  have assignmentEdges (x y : M) : EdgeSpec E assignment x y ↔ E x singleton ∧ y = word :=
    (realize_edge E ![assignment, x, y] 0 1 2).symm.trans (edges x y)
  have assignmentMaps : Realize E ![assignment, singleton, source] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![assignment, singleton, source] 0 1 2).mpr
      ⟨on, fun x y _ edge => ((assignmentEdges x y).mp edge).2.symm ▸ wordIn⟩
  have sourceFormula := (realize_groupTable E ![source, sourceSquare, sourceOp, sourceOne] 0 1 2 3).mpr sourceGroup
  obtain ⟨lift, ⟨liftHom, extension⟩, _⟩ := targetUniversal source sourceSquare sourceOp sourceOne assignment
    sourceFormula assignmentMaps
  have generatorInSingleton := (single singletonGenerator).mpr rfl
  have targetAssignment := (assignmentEdges singletonGenerator word).mpr ⟨generatorInSingleton, rfl⟩
  have liftWeight := extension singletonGenerator weight word targetGenEdge targetAssignment
  refine ⟨lift, liftHom, liftWeight, ?_⟩
  intro d assign hom dIn assignEdge homEdge
  have indicator := ((blockSpec d assign).mp assignEdge).2
  obtain ⟨coordHom, coordExtension⟩ := homSpec assign hom homEdge
  obtain ⟨composite, compositeHom, compositeEdges⟩ := exists_composedGroupHom E model liftHom coordHom
  have outputFromComposite (value output : M) (valueIn : E value target) (outEdge : EdgeSpec E composite value output)
      (lifted : M) (liftEdge : EdgeSpec E lift value lifted) : EdgeSpec E hom lifted output := by
    obtain ⟨_, other, otherLift, homOutput⟩ := (compositeEdges value output).mp outEdge
    have onLift := ((realize_mapsTo E ![lift, target, source] 0 1 2).mp liftHom.1).1
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![lift, target] 0 1).mp onLift).2 value valueIn
    have eq := (unique other otherLift).trans (unique lifted liftEdge).symm
    exact eq ▸ homOutput
  constructor
  · intro value lifted valueIn liftEdge sameBlock
    have aInD : E generator d := sameBlock.symm ▸ member
    have assigned := (indicator.2 generator weight).mpr ⟨generatorIn, .inl ⟨aInD, rfl⟩⟩
    have coordWeight := coordExtension generator word weight genEdge assigned
    have weightIn := ((realize_mapsTo E ![targetGen, singleton, target] 0 1 2).mp targetGenMaps).2
      singletonGenerator weight generatorInSingleton targetGenEdge
    have compositeWeight := (compositeEdges weight weight).mpr ⟨weightIn, word, liftWeight, coordWeight⟩
    have identity := rankOne_hom_identity_of_generator E model single targetGroup targetGenMaps targetGenEdge
      targetUniversal compositeHom compositeWeight
    exact outputFromComposite value value valueIn (identity value valueIn) lifted liftEdge
  · intro value lifted valueIn liftEdge different
    have notInD : ¬ E generator d := fun hd => different (disjoint d block generator dIn blockIn hd member)
    have assigned := (indicator.2 generator targetOne).mpr ⟨generatorIn, .inr ⟨notInD, rfl⟩⟩
    have coordZero := coordExtension generator word targetOne genEdge assigned
    have weightIn := ((realize_mapsTo E ![targetGen, singleton, target] 0 1 2).mp targetGenMaps).2
      singletonGenerator weight generatorInSingleton targetGenEdge
    have compositeWeight := (compositeEdges weight targetOne).mpr ⟨weightIn, word, liftWeight, coordZero⟩
    have zero := rankOne_hom_trivial_of_generator E model single targetGroup targetGenMaps targetGenEdge
      targetUniversal targetGroup compositeHom compositeWeight
    exact outputFromComposite value targetOne valueIn (zero value valueIn) lifted liftEdge

end OAI.PartitionConsistency.InternalBlockCoordinateLift
