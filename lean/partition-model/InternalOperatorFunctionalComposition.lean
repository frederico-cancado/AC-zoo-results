import InternalBasisCoordinateScaling
import InternalProjectionLinearity

/-! Composition of an internal linear operator and scalar functional. -/

namespace OAI.PartitionConsistency.InternalOperatorFunctionalComposition

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionVectorSpace
open InternalAdditiveFunctional InternalProjectionLinearity

variable {M : Type*} (E : M → M → Prop)

/-- Composing a linear self-map with a scalar linear functional produces a
scalar linear functional, with an explicit graph specification. -/
theorem exists_composedScalarFunctional (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action op functional : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (linear : LinearMapSpec E scalars vectors add action op)
    (functionalSpec : AdditiveFunctional E vectors scalars add scalarAdd functional)
    (functionalScale : ∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
      EdgeSpec E functional x a → EdgeSpec E functional y b → StepValue E scalarMul scalar a b) :
    ∃ composed, AdditiveFunctional E vectors scalars add scalarAdd composed ∧
      (∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
        EdgeSpec E composed x a → EdgeSpec E composed y b → StepValue E scalarMul scalar a b) ∧
      ∀ vector value, EdgeSpec E composed vector value ↔ E vector vectors ∧
        ∃ image, EdgeSpec E op vector image ∧ EdgeSpec E functional image value := by
  obtain ⟨composed, composedMap, composedEdges⟩ := exists_composition E model linear.1 functionalSpec.1
  have opInfo := (realize_mapsTo E ![op, vectors, vectors] 0 1 2).mp linear.1
  have vectorCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  have actionValue (scalar x : M) (hs : E scalar scalars) (hx : E x vectors) :
      ∃ result, E result vectors ∧ StepValue E action scalar x result := by
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar x
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨scalar, x, hs, hx, ordered⟩
    have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
    obtain ⟨result, edge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 pair pairIn
    exact ⟨result, actionInfo.2 pair result pairIn edge, pair, ordered, edge⟩
  refine ⟨composed, ⟨composedMap, ?_⟩, ?_, composedEdges⟩
  · intro x y z a b c scalarSum hx hy vectorSum ex ey ez sumStep
    obtain ⟨_, ox, opX, fx⟩ := (composedEdges x a).mp ex
    obtain ⟨_, oy, opY, fy⟩ := (composedEdges y b).mp ey
    obtain ⟨_, oz, opZ, fz⟩ := (composedEdges z c).mp ez
    have oxIn := opInfo.2 x ox hx opX
    have oyIn := opInfo.2 y oy hy opY
    obtain ⟨sum, ⟨_, imageSum⟩, _⟩ := existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 oxIn oyIn
    have same := linear.2.1 x y z ox oy oz sum hx hy vectorSum opX opY opZ imageSum
    subst oz
    exact functionalSpec.2 ox oy sum a b c scalarSum oxIn oyIn imageSum fx fy fz sumStep
  · intro scalar x y a b hs hx scale ex ey
    obtain ⟨_, ox, opX, fx⟩ := (composedEdges x a).mp ex
    obtain ⟨_, oy, opY, fy⟩ := (composedEdges y b).mp ey
    have oxIn := opInfo.2 x ox hx opX
    obtain ⟨scaled, _, scaleImage⟩ := actionValue scalar ox hs oxIn
    have same := linear.2.2 scalar x y ox oy scaled hs hx scale opX opY scaleImage
    subst oy
    exact functionalScale scalar ox scaled a b hs oxIn scaleImage fx fy

#print axioms exists_composedScalarFunctional

end OAI.PartitionConsistency.InternalOperatorFunctionalComposition
