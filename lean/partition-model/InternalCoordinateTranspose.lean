import InternalUniformCoordinateVectors
import InternalHeterogeneousActions

/-! Assemble evaluations on coordinate vectors into one internal product map. -/

namespace OAI.PartitionConsistency.InternalCoordinateTranspose

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalPointwiseOperations InternalHeterogeneousActions InternalWordFold

variable {M : Type*} (E : M → M → Prop)

private def transposeValue : Formula 5 :=
  .ex ((stepValue 0 3 2 5).conj (edge 1 5 4))

private theorem realize_transposeValue (family functional value index result : M) :
    Realize E (Fin.snoc (Fin.snoc ![family, functional, value] index) result) transposeValue ↔
      ∃ vector, StepValue E family index value vector ∧ EdgeSpec E functional vector result := by
  simp only [transposeValue, Realize, realize_stepValue, realize_edge]
  rfl

private def transposeGraph : Formula 5 :=
  (functionOn 4 0).conj (.all (.all ((edge 4 5 6).iff
    ((Formula.mem 5 0).conj (rename ![1, 2, 3, 5, 6] transposeValue)))))

private theorem realize_transposeGraph (domain family functional value result : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, family, functional] value) result) transposeGraph ↔
      Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ index scalar, EdgeSpec E result index scalar ↔ E index domain ∧
          ∃ vector, StepValue E family index value vector ∧ EdgeSpec E functional vector scalar := by
  simp [transposeGraph, transposeValue, Realize, realize_functionOn, realize_edge, realize_stepValue,
    Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]
  intro _ _
  constructor
  · intro h x y
    exact ⟨(h x y).1, fun ⟨hx, v, hv, he⟩ => (h x y).2 hx v hv he⟩
  · intro h x y
    exact ⟨(h x y).mp, fun hx v hv he => (h x y).mpr ⟨hx, v, hv, he⟩⟩

/-- Given an internal family of coordinate vectors and a scalar-valued
internal map on them, construct the single internal product-valued map
whose coordinates are their evaluations. -/
theorem exists_coordinateTranspose (model : Models E ZF)
    {domain values vectors scalars product family functional products : M}
    (cart : Realize E ![product, domain, values] (cartesian 0 1 2))
    (familyMap : Realize E ![family, product, vectors] (mapsTo 0 1 2))
    (functionalMap : Realize E ![functional, vectors, scalars] (mapsTo 0 1 2))
    (full : ∀ g, E g products ↔ Realize E ![g, domain, scalars] (mapsTo 0 1 2)) :
    ∃ transpose, Realize E ![transpose, values, products] (mapsTo 0 1 2) ∧
      ∀ value result, EdgeSpec E transpose value result ↔ E value values ∧
        Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ index scalar, EdgeSpec E result index scalar ↔ E index domain ∧
          ∃ vector, StepValue E family index value vector ∧ EdgeSpec E functional vector scalar := by
  have functionalInfo := (realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp functionalMap
  have coordinate (value : M) (hv : E value values) :
      ∃ result, Realize E ![result, domain, scalars] (mapsTo 0 1 2) ∧
        ∀ index scalar, EdgeSpec E result index scalar ↔ E index domain ∧
          ∃ vector, StepValue E family index value vector ∧ EdgeSpec E functional vector scalar := by
    have total (index : M) (hi : E index domain) :
        ∃! scalar, Realize E (Fin.snoc (Fin.snoc ![family, functional, value] index) scalar) transposeValue := by
      obtain ⟨vector, ⟨vectorIn, step⟩, uniqueVector⟩ :=
        existsUnique_heterogeneousStepValue E model cart familyMap hi hv
      obtain ⟨scalar, edge, uniqueScalar⟩ :=
        ((realize_functionOn E ![functional, vectors] 0 1).mp functionalInfo.1).2 vector vectorIn
      refine ⟨scalar, (realize_transposeValue E family functional value index scalar).mpr ⟨vector, step, edge⟩, ?_⟩
      intro other h
      obtain ⟨vector', step', edge'⟩ := (realize_transposeValue E family functional value index other).mp h
      obtain ⟨pair, ordered, pairEdge⟩ := step'
      have hp := ((realize_cartesian E ![product, domain, values] 0 1 2).mp cart pair).mpr
        ⟨index, value, hi, hv, ordered⟩
      have vector'In := ((realize_mapsTo E ![family, product, vectors] 0 1 2).mp familyMap).2 pair vector' hp pairEdge
      have eq := uniqueVector vector' ⟨vector'In, pair, ordered, pairEdge⟩
      subst vector'
      exact uniqueScalar other edge'
    obtain ⟨result, graph, edges⟩ := exists_functionGraph E model transposeValue ![family, functional, value] domain total
    have spec (index scalar : M) : EdgeSpec E result index scalar ↔ E index domain ∧
        ∃ vector, StepValue E family index value vector ∧ EdgeSpec E functional vector scalar :=
      (realize_edge E ![result, index, scalar] 0 1 2).symm.trans
        ((edges index scalar).trans (and_congr_right fun _ => realize_transposeValue E family functional value index scalar))
    refine ⟨result, (realize_mapsTo E ![result, domain, scalars] 0 1 2).mpr ⟨graph, ?_⟩, spec⟩
    intro index scalar hi edge
    obtain ⟨_, vector, step, output⟩ := (spec index scalar).mp edge
    obtain ⟨pair, ordered, pairEdge⟩ := step
    have hp := ((realize_cartesian E ![product, domain, values] 0 1 2).mp cart pair).mpr
      ⟨index, value, hi, hv, ordered⟩
    have vectorIn := ((realize_mapsTo E ![family, product, vectors] 0 1 2).mp familyMap).2 pair vector hp pairEdge
    exact functionalInfo.2 vector scalar vectorIn output
  have total (value : M) (hv : E value values) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc ![domain, family, functional] value) result) transposeGraph := by
    obtain ⟨result, maps, edges⟩ := coordinate value hv
    have graph := ((realize_mapsTo E ![result, domain, scalars] 0 1 2).mp maps).1
    refine ⟨result, (realize_transposeGraph E domain family functional value result).mpr ⟨graph, edges⟩, ?_⟩
    intro other otherSpec
    obtain ⟨otherGraph, otherEdges⟩ := (realize_transposeGraph E domain family functional value other).mp otherSpec
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherEdges x y).trans (edges x y).symm
  obtain ⟨transpose, transposeGraphOn, transposeEdges⟩ :=
    exists_functionGraph E model transposeGraph ![domain, family, functional] values total
  have spec (value result : M) : EdgeSpec E transpose value result ↔ E value values ∧
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ index scalar, EdgeSpec E result index scalar ↔ E index domain ∧
        ∃ vector, StepValue E family index value vector ∧ EdgeSpec E functional vector scalar :=
    (realize_edge E ![transpose, value, result] 0 1 2).symm.trans
      ((transposeEdges value result).trans (and_congr_right fun _ => realize_transposeGraph E domain family functional value result))
  refine ⟨transpose, (realize_mapsTo E ![transpose, values, products] 0 1 2).mpr ⟨transposeGraphOn, ?_⟩, spec⟩
  intro value result hv edge
  obtain ⟨_, graph, edges⟩ := (spec value result).mp edge
  obtain ⟨canonical, cm, ce⟩ := coordinate value hv
  have eq := graph_eq_of_edges E model graph
    ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp cm).1
    (fun x y => (edges x y).trans (ce x y).symm)
  have resultMap : Realize E ![result, domain, scalars] (mapsTo 0 1 2) := eq.symm ▸ cm
  exact (full result).mpr resultMap

end OAI.PartitionConsistency.InternalCoordinateTranspose
