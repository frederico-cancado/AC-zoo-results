import InternalFiberSumLinearity
import InternalSingleValueSum
import InternalPointwiseLaws
import InternalLinearKernelCosets

/-! Images of coordinate vectors under the internal fiber-sum map. -/

namespace OAI.PartitionConsistency.InternalFiberSumCoordinates

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionSpaces InternalPointwiseLaws
open InternalFiniteCoefficientSum InternalSingleValueSum InternalFiberSumGraph

variable {M : Type*} (E : M → M → Prop)

/-- The fiber-sum map sends the vector supported at `selected` with value `v`
to the vector supported at its image with the same value. -/
theorem fiberSumMap_coordinate (model : Models E ZF)
    {w domain codomain projection scalars square add zero source target pushforward
      selected image vector result v : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (projectionMap : Realize E ![projection, domain, codomain] (mapsTo 0 1 2))
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain zero f support)
    (pushMap : Realize E ![pushforward, source, target] (mapsTo 0 1 2))
    (pushSpec : ∀ f g, EdgeSpec E pushforward f g ↔ E f source ∧
      Realize E ![g, codomain] (functionOn 0 1) ∧
      ∀ index value, EdgeSpec E g index value ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection zero f index masked ∧
          CoefficientSum E w scalars add zero domain masked value)
    (selectedIn : E selected domain) (valueIn : E v scalars)
    (projectionEdge : EdgeSpec E projection selected image)
    (vectorIn : E vector source)
    (vectorValues : ∀ x a, EdgeSpec E vector x a ↔ E x domain ∧
      ((x = selected ∧ a = v) ∨ (x ≠ selected ∧ a = zero)))
    (pushEdge : EdgeSpec E pushforward vector result) :
    ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
      ((index = image ∧ value = v) ∨ (index ≠ image ∧ value = zero)) := by
  classical
  have projectionInfo := (realize_mapsTo E ![projection, domain, codomain] 0 1 2).mp projectionMap
  have imageIn := projectionInfo.2 selected image selectedIn projectionEdge
  have vectorData := (sourceSpec vector).mp vectorIn
  have vectorOn := ((realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp vectorData.1).1
  have pushInfo := (realize_mapsTo E ![pushforward, source, target] 0 1 2).mp pushMap
  have resultIn := pushInfo.2 vector result vectorIn pushEdge
  have resultOn := ((realize_mapsTo E ![result, codomain, scalars] 0 1 2).mp ((targetSpec result).mp resultIn).1).1
  have originalZero (x a : M) (ne : x ≠ selected) (edge : EdgeSpec E vector x a) : a = zero :=
    ((vectorValues x a).mp edge).2.elim (fun h => (ne h.1).elim) And.right
  have maskOnImage : FiberMaskSpec E domain projection zero vector image vector := by
    refine ⟨vectorOn, ?_⟩
    intro x a
    constructor
    · intro edge
      have hx := ((vectorValues x a).mp edge).1
      by_cases hp : EdgeSpec E projection x image
      · exact ⟨hx, .inl ⟨hp, edge⟩⟩
      · have ne : x ≠ selected := fun eq => hp (eq.symm ▸ projectionEdge)
        exact ⟨hx, .inr ⟨hp, originalZero x a ne edge⟩⟩
    · rintro ⟨hx, h | h⟩
      · exact h.2
      · have ne : x ≠ selected := fun eq => h.1 (eq.symm ▸ projectionEdge)
        exact (vectorValues x a).mpr ⟨hx, .inr ⟨ne, h.2⟩⟩
  obtain ⟨support, finite, supportSpec⟩ := vectorData.2
  have vectorSum := singleValue_coefficientSum E model omegaSpec group comm valueIn selectedIn
    vectorData.1 vectorValues finite supportSpec
  have imageValue : EdgeSpec E result image v :=
    (((pushSpec vector result).mp pushEdge).2.2 image v).mpr ⟨imageIn, vector, maskOnImage, vectorSum⟩
  obtain ⟨zeroVector, zeroIn, zeroValues⟩ := exists_zeroVector E model group.1 sourceSpec
  obtain ⟨zeroMap, zeroSupport, zeroFinite, zeroSupportSpec⟩ := (sourceSpec zeroVector).mp zeroIn
  have zeroCoordinate (x a : M) : EdgeSpec E zeroVector x a ↔ E x domain ∧
      ((x = selected ∧ a = zero) ∨ (x ≠ selected ∧ a = zero)) := by
    rw [zeroValues x a]
    constructor
    · rintro ⟨hx, rfl⟩
      by_cases eq : x = selected
      · exact ⟨hx, .inl ⟨eq, rfl⟩⟩
      · exact ⟨hx, .inr ⟨eq, rfl⟩⟩
    · rintro ⟨hx, h | h⟩ <;> exact ⟨hx, h.2⟩
  have zeroSum := singleValue_coefficientSum E model omegaSpec group comm group.1 selectedIn
    zeroMap zeroCoordinate zeroFinite zeroSupportSpec
  have outside (index : M) (hi : E index codomain) (ne : index ≠ image) : EdgeSpec E result index zero := by
    have selectedNot : ¬ EdgeSpec E projection selected index := by
      intro other
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![projection, domain] 0 1).mp projectionInfo.1).2 selected selectedIn
      exact ne ((unique index other).trans (unique image projectionEdge).symm)
    have maskZero : FiberMaskSpec E domain projection zero vector index zeroVector := by
      refine ⟨((realize_mapsTo E ![zeroVector, domain, scalars] 0 1 2).mp zeroMap).1, ?_⟩
      intro x a
      constructor
      · intro edge
        obtain ⟨hx, eq⟩ := (zeroValues x a).mp edge
        by_cases hp : EdgeSpec E projection x index
        · have xn : x ≠ selected := fun e => selectedNot (e ▸ hp)
          exact ⟨hx, .inl ⟨hp, (vectorValues x a).mpr ⟨hx, .inr ⟨xn, eq⟩⟩⟩⟩
        · exact ⟨hx, .inr ⟨hp, eq⟩⟩
      · rintro ⟨hx, h | h⟩
        · have xn : x ≠ selected := fun e => selectedNot (e ▸ h.1)
          exact (zeroValues x a).mpr ⟨hx, originalZero x a xn h.2⟩
        · exact (zeroValues x a).mpr ⟨hx, h.2⟩
    exact (((pushSpec vector result).mp pushEdge).2.2 index zero).mpr ⟨hi, zeroVector, maskZero, zeroSum⟩
  intro index value
  constructor
  · intro edge
    have hi := edge_mem_domain E resultOn edge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![result, codomain] 0 1).mp resultOn).2 index hi
    by_cases eq : index = image
    · subst index
      exact ⟨hi, .inl ⟨rfl, (unique value edge).trans (unique v imageValue).symm⟩⟩
    · exact ⟨hi, .inr ⟨eq, (unique value edge).trans (unique zero (outside index hi eq)).symm⟩⟩
  · rintro ⟨hi, h | h⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact imageValue
    · obtain ⟨ne, rfl⟩ := h
      exact outside index hi ne

/-- Coordinate vectors lying over the same index differ by a vector in the
augmentation kernel of the linear fiber-sum map. -/
theorem sameFiber_coordinates_kernel_coset (model : Models E ZF)
    {w domain codomain projection scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction pushforward kernel
      x y image ex ey value : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (sourceSpace : InternalFunctionVectorSpace.VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : InternalFunctionVectorSpace.VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (projectionMap : Realize E ![projection, domain, codomain] (mapsTo 0 1 2))
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain scalarZero f support)
    (linear : InternalWeightedBlockAdditivity.LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction pushforward)
    (pushSpec : ∀ f g, EdgeSpec E pushforward f g ↔ E f source ∧
      Realize E ![g, codomain] (functionOn 0 1) ∧
      ∀ index a, EdgeSpec E g index a ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection scalarZero f index masked ∧
          CoefficientSum E w scalars scalarAdd scalarZero domain masked a)
    (kernelSpec : ∀ f, E f kernel ↔ E f source ∧ EdgeSpec E pushforward f targetZero)
    (hx : E x domain) (hy : E y domain) (valueIn : E value scalars)
    (px : EdgeSpec E projection x image) (py : EdgeSpec E projection y image)
    (exIn : E ex source) (eyIn : E ey source)
    (exValues : ∀ i a, EdgeSpec E ex i a ↔ E i domain ∧
      ((i = x ∧ a = value) ∨ (i ≠ x ∧ a = scalarZero)))
    (eyValues : ∀ i a, EdgeSpec E ey i a ↔ E i domain ∧
      ((i = y ∧ a = value) ∨ (i ≠ y ∧ a = scalarZero))) :
    InternalSubspaceCosets.CosetRelated E sourceAdd kernel ex ey := by
  have info := (realize_mapsTo E ![pushforward, source, target] 0 1 2).mp linear.1
  obtain ⟨outX, edgeX, _⟩ := ((realize_functionOn E ![pushforward, source] 0 1).mp info.1).2 ex exIn
  obtain ⟨outY, edgeY, _⟩ := ((realize_functionOn E ![pushforward, source] 0 1).mp info.1).2 ey eyIn
  have outXIn := info.2 ex outX exIn edgeX
  have outYIn := info.2 ey outY eyIn edgeY
  have outXValues := fiberSumMap_coordinate E model omegaSpec field.scalarLaws.addGroup field.scalarLaws.addComm
    projectionMap sourceSpec targetSpec linear.1 pushSpec hx valueIn px exIn exValues edgeX
  have outYValues := fiberSumMap_coordinate E model omegaSpec field.scalarLaws.addGroup field.scalarLaws.addComm
    projectionMap sourceSpec targetSpec linear.1 pushSpec hy valueIn py eyIn eyValues edgeY
  have outXOn := ((realize_mapsTo E ![outX, codomain, scalars] 0 1 2).mp ((targetSpec outX).mp outXIn).1).1
  have outYOn := ((realize_mapsTo E ![outY, codomain, scalars] 0 1 2).mp ((targetSpec outY).mp outYIn).1).1
  have eq := InternalPointwiseOperations.graph_eq_of_edges E model outYOn outXOn
    (fun i a => (outYValues i a).trans (outXValues i a).symm)
  change outY = outX at eq
  subst outY
  exact InternalLinearKernelCosets.equal_images_kernel_coset E model field sourceSpace targetSpace linear kernelSpec exIn eyIn edgeX edgeY

end OAI.PartitionConsistency.InternalFiberSumCoordinates
