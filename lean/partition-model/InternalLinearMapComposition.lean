import InternalProjectionLinearity

/-! Composition of internal linear self-maps. -/

namespace OAI.PartitionConsistency.InternalLinearMapComposition

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalProjectionLinearity

variable {M : Type*} (E : M → M → Prop)

/-- The composition of two internal linear endomorphisms is linear. -/
theorem exists_composedLinearMap (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action first second : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (firstLinear : LinearMapSpec E scalars vectors add action first)
    (secondLinear : LinearMapSpec E scalars vectors add action second) :
    ∃ composed, LinearMapSpec E scalars vectors add action composed ∧
      ∀ x y, EdgeSpec E composed x y ↔ E x vectors ∧ ∃ middle,
        EdgeSpec E first x middle ∧ EdgeSpec E second middle y := by
  obtain ⟨composed, composedMap, edges⟩ := exists_composition E model firstLinear.1 secondLinear.1
  have firstInfo := (realize_mapsTo E ![first, vectors, vectors] 0 1 2).mp firstLinear.1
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
  refine ⟨composed, ⟨composedMap, ?_, ?_⟩, edges⟩
  · intro x y z px py pz sum hx hy vectorSum ex ey ez projectedSum
    obtain ⟨_, ox, firstX, secondX⟩ := (edges x px).mp ex
    obtain ⟨_, oy, firstY, secondY⟩ := (edges y py).mp ey
    obtain ⟨_, oz, firstZ, secondZ⟩ := (edges z pz).mp ez
    have oxIn := firstInfo.2 x ox hx firstX
    have oyIn := firstInfo.2 y oy hy firstY
    obtain ⟨middleSum, ⟨_, middleStep⟩, _⟩ := existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 oxIn oyIn
    have same := firstLinear.2.1 x y z ox oy oz middleSum hx hy vectorSum firstX firstY firstZ middleStep
    subst oz
    exact secondLinear.2.1 ox oy middleSum px py pz sum oxIn oyIn middleStep secondX secondY secondZ projectedSum
  · intro scalar x z px pz scaled hs hx scale ex ez projectedScale
    obtain ⟨_, ox, firstX, secondX⟩ := (edges x px).mp ex
    obtain ⟨_, oz, firstZ, secondZ⟩ := (edges z pz).mp ez
    have oxIn := firstInfo.2 x ox hx firstX
    obtain ⟨middleScaled, _, middleStep⟩ := actionValue scalar ox hs oxIn
    have same := firstLinear.2.2 scalar x z ox oz middleScaled hs hx scale firstX firstZ middleStep
    subst oz
    exact secondLinear.2.2 scalar ox middleScaled px pz scaled hs oxIn middleStep secondX secondZ projectedScale

#print axioms exists_composedLinearMap

end OAI.PartitionConsistency.InternalLinearMapComposition
