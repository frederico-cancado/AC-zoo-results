import InternalFiberSumGraph
import InternalFiniteRanges

/-! Fiber sums of finite-support vectors have finite support. -/

namespace OAI.PartitionConsistency.InternalFiberSumFinite

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteRanges InternalFiniteIndexedFold
open InternalFiniteCoefficientSum InternalFiberSumGraph

variable {M : Type*} (E : M → M → Prop)

/-- A nonzero fiber sum has a nonzero input coefficient in that fiber. -/
theorem nonzero_fiberSum_has_input (model : Models E ZF)
    {w domain projection scalars square add zero vector index masked value : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E scalars square add zero)
    (mask : FiberMaskSpec E domain projection zero vector index masked)
    (sum : CoefficientSum E w scalars add zero domain masked value) (nonzero : value ≠ zero) :
    ∃ x a, E x domain ∧ EdgeSpec E projection x index ∧ EdgeSpec E vector x a ∧ a ≠ zero := by
  obtain ⟨support, _, fold⟩ := sum
  obtain ⟨x, a, _, edge, ne⟩ := finiteIndexedFold_nonzero_has_input E model omegaSpec group fold nonzero
  obtain ⟨hx, h | h⟩ := (mask.2 x a).mp edge
  · exact ⟨x, a, hx, h.1, h.2, ne⟩
  · exact (ne h.2).elim

/-- The support of the fiber-sum graph is contained in the image of the
original finite support under the projection. -/
theorem exists_finiteFiberSumGraph (model : Models E ZF)
    {w domain codomain projection scalars square add zero finiteSpace vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (projectionOn : Realize E ![projection, domain] (functionOn 0 1))
    (finiteSpec : ∀ f, E f finiteSpace ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (vectorIn : E vector finiteSpace) :
    ∃ result, Realize E ![result, codomain, scalars] (mapsTo 0 1 2) ∧
      (∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
          CoefficientSum E w scalars add zero domain masked value) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain zero result support := by
  obtain ⟨result, maps, resultSpec⟩ := exists_fiberSumGraph E model omegaSpec group comm finiteSpec vectorIn
  obtain ⟨_, inputSupport, inputFinite, inputSpec⟩ := (finiteSpec vector).mp vectorIn
  have sub (x : M) (hx : E x inputSupport) : E x domain := ((inputSpec x).mp hx).1
  obtain ⟨restricted, restrictedOn, restrictedEdges⟩ := exists_graphRestriction E model projectionOn sub
  obtain ⟨image, imageSpec⟩ := exists_image E model projectionOn sub
  have imageFinite : Realize E ![image] finiteFormula := by
    apply finite_image_of_finite_domain E model restrictedOn inputFinite
    intro i
    exact (imageSpec i).trans ⟨fun ⟨x, hx, edge⟩ => ⟨x, hx, (restrictedEdges x i).mpr ⟨hx, edge⟩⟩,
      fun ⟨x, hx, edge⟩ => ⟨x, hx, ((restrictedEdges x i).mp edge).2⟩⟩
  obtain ⟨support, supportSpec⟩ := InternalVectorSupports.exists_vectorSupport E model result zero codomain
  have supportFinite : Realize E ![support] finiteFormula := by
    apply finite_of_subset E model imageFinite
    intro index hi
    obtain ⟨_, value, edge, ne⟩ := (supportSpec index).mp hi
    obtain ⟨_, masked, mask, sum⟩ := (resultSpec index value).mp edge
    obtain ⟨x, a, hx, projectionEdge, originalEdge, nonzero⟩ :=
      nonzero_fiberSum_has_input E model omegaSpec group mask sum ne
    exact (imageSpec index).mpr ⟨x, (inputSpec x).mpr ⟨hx, a, originalEdge, nonzero⟩, projectionEdge⟩
  exact ⟨result, maps, resultSpec, support, supportFinite, supportSpec⟩

end OAI.PartitionConsistency.InternalFiberSumFinite
