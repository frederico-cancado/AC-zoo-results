import InternalFiberSumCoordinates
import InternalKernelComplementFibers
import InternalUniformCoordinateVectors
import InternalFiberSumFinite
import InternalVectorSupports

/-! A kernel retraction yields finite supports meeting the fibers. -/

namespace OAI.PartitionConsistency.InternalKernelRetractionFiberSupports

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFunctionVectorSpace InternalFields
open InternalHeterogeneousActions InternalPointwiseOperations InternalProjectionLinearity InternalWeightedBlockAdditivity
open InternalUniformCoordinateVectors InternalFiberSumCoordinates InternalFiberSumGraph InternalFiberSumFinite
open InternalKernelComplementFibers InternalVectorSupports InternalCodedFiniteSupports InternalFiniteCoefficientSum

variable {M : Type*} (E : M → M → Prop)

/-- A linear retraction onto the augmentation kernel gives an internal finite
support witness for the original surjection. -/
theorem kernelRetraction_gives_fiberSupports (model : Models E ZF)
    {w domain codomain projection scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction pushforward kernel operator : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (onto : Realize E ![projection, domain, codomain] (surjection 0 1 2))
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain scalarZero f support)
    (linear : LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction pushforward)
    (pushSpec : ∀ f g, EdgeSpec E pushforward f g ↔ E f source ∧
      Realize E ![g, codomain] (functionOn 0 1) ∧
      ∀ index a, EdgeSpec E g index a ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection scalarZero f index masked ∧
          CoefficientSum E w scalars scalarAdd scalarZero domain masked a)
    (kernelSpec : ∀ f, E f kernel ↔ E f source ∧ EdgeSpec E pushforward f targetZero)
    (operatorLinear : LinearMapSpec E scalars source sourceAdd sourceAction operator)
    (operatorRange : ∀ f g, E f source → EdgeSpec E operator f g → E g kernel)
    (operatorFixes : ∀ k, E k kernel → EdgeSpec E operator k k) :
    ∃ supports, FiniteSupportWitness E domain codomain projection supports := by
  have projectionMap := ((realize_surjection E ![projection, domain, codomain] 0 1 2).mp onto).1
  obtain ⟨coordinateProduct, family, coordCart, coordMap, coordSpec⟩ :=
    exists_uniformCoordinateVectors E model field.scalarLaws.addGroup.1 sourceSpec
  obtain ⟨complement, complementLinear, equation, constant⟩ :=
    exists_complement_constant_on_fibers E model field sourceSpace targetSpace linear kernelSpec operatorLinear operatorFixes
  let φ : Formula 4 := stepValue 0 2 1 3
  have meaning (x vector : M) : Realize E (Fin.snoc (Fin.snoc ![family, one] x) vector) φ ↔
      StepValue E family x one vector := by
    simpa [φ, Fin.snoc, Fin.castLT, Fin.castPred] using (realize_stepValue E (Fin.snoc (Fin.snoc ![family, one] x) vector) 0 2 1 3)
  have coordinateTotal (x : M) (hx : E x domain) :
      ∃! vector, Realize E (Fin.snoc (Fin.snoc ![family, one] x) vector) φ := by
    obtain ⟨vector, ⟨_, step⟩, unique⟩ :=
      existsUnique_heterogeneousStepValue E model coordCart coordMap hx field.scalarLaws.oneIn
    refine ⟨vector, (meaning x vector).mpr step, ?_⟩
    intro other ho
    have otherStep := (meaning x other).mp ho
    obtain ⟨pair, ordered, edge⟩ := otherStep
    have hp := ((realize_cartesian E ![coordinateProduct, domain, scalars] 0 1 2).mp coordCart pair).mpr
      ⟨x, one, hx, field.scalarLaws.oneIn, ordered⟩
    have otherIn := ((realize_mapsTo E ![family, coordinateProduct, source] 0 1 2).mp coordMap).2 pair other hp edge
    exact unique other ⟨otherIn, pair, ordered, edge⟩
  obtain ⟨coordinates, coordinatesOn, coordEdges⟩ := exists_functionGraph E model φ ![family, one] domain coordinateTotal
  have coordEdge (x vector : M) : EdgeSpec E coordinates x vector ↔ E x domain ∧ StepValue E family x one vector :=
    (realize_edge E ![coordinates, x, vector] 0 1 2).symm.trans
      ((coordEdges x vector).trans (and_congr_right fun _ => meaning x vector))
  have coordinatesMap : Realize E ![coordinates, domain, source] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![coordinates, domain, source] 0 1 2).mpr ⟨coordinatesOn, ?_⟩
    intro x vector hx edge
    obtain ⟨_, pair, ordered, familyEdge⟩ := (coordEdge x vector).mp edge
    have hp := ((realize_cartesian E ![coordinateProduct, domain, scalars] 0 1 2).mp coordCart pair).mpr
      ⟨x, one, hx, field.scalarLaws.oneIn, ordered⟩
    exact ((realize_mapsTo E ![family, coordinateProduct, source] 0 1 2).mp coordMap).2 pair vector hp familyEdge
  obtain ⟨localVectors, localMap, localEdges⟩ := exists_composition E model coordinatesMap complementLinear.1
  have coordInfo := (realize_mapsTo E ![coordinates, domain, source] 0 1 2).mp coordinatesMap
  have compInfo := (realize_mapsTo E ![complement, source, source] 0 1 2).mp complementLinear.1
  have opInfo := (realize_mapsTo E ![operator, source, source] 0 1 2).mp operatorLinear.1
  have pushInfo := (realize_mapsTo E ![pushforward, source, target] 0 1 2).mp linear.1
  have localInfo := (realize_mapsTo E ![localVectors, domain, source] 0 1 2).mp localMap
  have targetOn (f : M) (hf : E f target) : Realize E ![f, codomain] (functionOn 0 1) :=
    ((realize_mapsTo E ![f, codomain, scalars] 0 1 2).mp ((targetSpec f).mp hf).1).1
  have coordinateValues (x vector : M) (hx : E x domain) (edge : EdgeSpec E coordinates x vector) :
      ∀ t a, EdgeSpec E vector t a ↔ E t domain ∧
        ((t = x ∧ a = one) ∨ (t ≠ x ∧ a = scalarZero)) :=
    ((coordSpec x one vector hx field.scalarLaws.oneIn).mp ((coordEdge x vector).mp edge).2).2
  have pushCoordinate (x vector image output : M) (hx : E x domain)
      (p : EdgeSpec E projection x image) (ce : EdgeSpec E coordinates x vector)
      (pe : EdgeSpec E pushforward vector output) :
      ∀ i a, EdgeSpec E output i a ↔ E i codomain ∧
        ((i = image ∧ a = one) ∨ (i ≠ image ∧ a = scalarZero)) :=
    fiberSumMap_coordinate E model omegaSpec field.scalarLaws.addGroup field.scalarLaws.addComm
      projectionMap sourceSpec targetSpec linear.1 pushSpec hx field.scalarLaws.oneIn p
      (coordInfo.2 x vector hx ce) (coordinateValues x vector hx ce) pe
  apply exists_fiberSupports_of_vectors E model onto localInfo.1
  · intro x y i vx vy hx hy px py lx ly
    obtain ⟨_, ex, exEdge, cxEdge⟩ := (localEdges x vx).mp lx
    obtain ⟨_, ey, eyEdge, cyEdge⟩ := (localEdges y vy).mp ly
    have exIn := coordInfo.2 x ex hx exEdge
    have eyIn := coordInfo.2 y ey hy eyEdge
    obtain ⟨outX, pushX, _⟩ := ((realize_functionOn E ![pushforward, source] 0 1).mp pushInfo.1).2 ex exIn
    obtain ⟨outY, pushY, _⟩ := ((realize_functionOn E ![pushforward, source] 0 1).mp pushInfo.1).2 ey eyIn
    have oxIn := pushInfo.2 ex outX exIn pushX
    have oyIn := pushInfo.2 ey outY eyIn pushY
    have valuesX := pushCoordinate x ex i outX hx px exEdge pushX
    have valuesY := pushCoordinate y ey i outY hy py eyEdge pushY
    have eq := graph_eq_of_edges E model (targetOn outY oyIn) (targetOn outX oxIn)
      (fun j a => (valuesY j a).trans (valuesX j a).symm)
    subst outY
    exact constant ex ey outX vx vy exIn eyIn pushX pushY cxEdge cyEdge
  · intro x vector hx edge
    have vectorIn := localInfo.2 x vector hx edge
    exact ((sourceSpec vector).mp vectorIn).2
  · intro x i vector hx px edge
    obtain ⟨_, ex, exEdge, complementEdge⟩ := (localEdges x vector).mp edge
    have exIn := coordInfo.2 x ex hx exEdge
    have vectorIn := compInfo.2 ex vector exIn complementEdge
    obtain ⟨part, partEdge, _⟩ := ((realize_functionOn E ![operator, source] 0 1).mp opInfo.1).2 ex exIn
    have partKernel := operatorRange ex part exIn partEdge
    have partIn := ((kernelSpec part).mp partKernel).1
    have partPush := ((kernelSpec part).mp partKernel).2
    obtain ⟨imageEx, imageExEdge, _⟩ := ((realize_functionOn E ![pushforward, source] 0 1).mp pushInfo.1).2 ex exIn
    obtain ⟨imageV, imageVEdge, _⟩ := ((realize_functionOn E ![pushforward, source] 0 1).mp pushInfo.1).2 vector vectorIn
    have imageVIn := pushInfo.2 vector imageV vectorIn imageVEdge
    have decomposition := equation ex part vector exIn partEdge complementEdge
    have identityStep := (targetSpace.additiveGroup.2.2.2.2.1 imageV imageVIn).1
    have same := linear.2.1 part vector ex targetZero imageV imageEx imageV partIn vectorIn
      decomposition partPush imageVEdge imageExEdge identityStep
    have imageValues := pushCoordinate x ex i imageEx hx px exEdge imageExEdge
    have iIn := ((realize_mapsTo E ![projection, domain, codomain] 0 1 2).mp projectionMap).2 x i hx px
    have oneEdge : EdgeSpec E imageEx i one := (imageValues i one).mpr ⟨iIn, .inl ⟨rfl, rfl⟩⟩
    have imageVOne : EdgeSpec E imageV i one := same ▸ oneEdge
    obtain ⟨_, masked, mask, sum⟩ := ((pushSpec vector imageV).mp imageVEdge).2.2 i one |>.mp imageVOne
    obtain ⟨z, c, hz, pz, vc, nc⟩ :=
      nonzero_fiberSum_has_input E model omegaSpec field.scalarLaws.addGroup mask sum (Ne.symm field.distinct)
    exact ⟨z, c, hz, vc, nc, pz⟩

/-- A kernel retraction supplies a section when the domain is ordinal-powerset coded. -/
theorem kernelRetraction_gives_codedSection (model : Models E ZF)
    {w domain codomain projection scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction pushforward kernel operator : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (onto : Realize E ![projection, domain, codomain] (surjection 0 1 2))
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain scalarZero f support)
    (linear : LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction pushforward)
    (pushSpec : ∀ f g, EdgeSpec E pushforward f g ↔ E f source ∧
      Realize E ![g, codomain] (functionOn 0 1) ∧
      ∀ index a, EdgeSpec E g index a ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection scalarZero f index masked ∧
          CoefficientSum E w scalars scalarAdd scalarZero domain masked a)
    (kernelSpec : ∀ f, E f kernel ↔ E f source ∧ EdgeSpec E pushforward f targetZero)
    (operatorLinear : LinearMapSpec E scalars source sourceAdd sourceAction operator)
    (operatorRange : ∀ f g, E f source → EdgeSpec E operator f g → E g kernel)
    (operatorFixes : ∀ k, E k kernel → EdgeSpec E operator k k)
    (coding : InternalCodedSections.CodedByOrdinalPowerset E domain) :
    ∃ sectionGraph, InternalCodedSections.Section E projection domain codomain sectionGraph := by
  obtain ⟨supports, witness⟩ := kernelRetraction_gives_fiberSupports E model omegaSpec field onto
    sourceSpace targetSpace sourceSpec targetSpec linear pushSpec kernelSpec operatorLinear operatorRange operatorFixes
  exact section_of_coded_finiteSupports E model coding witness

end OAI.PartitionConsistency.InternalKernelRetractionFiberSupports
