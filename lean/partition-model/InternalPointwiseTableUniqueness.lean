import InternalScalarActionLaws

/-! Pointwise specifications uniquely determine internal operation graphs. -/

namespace OAI.PartitionConsistency.InternalPointwiseTableUniqueness

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalPointwiseLaws InternalPointwiseOperations InternalScalarActionLaws

variable {M : Type*} (E : M → M → Prop)

/-- Binary operation graphs on the same Cartesian product are equal when
all their internal step values agree. -/
theorem operation_eq_of_steps (model : Models E ZF)
    {left right output squareA squareB opA opB : M}
    (cartA : Realize E ![squareA, left, right] (cartesian 0 1 2))
    (cartB : Realize E ![squareB, left, right] (cartesian 0 1 2))
    (mapsA : Realize E ![opA, squareA, output] (mapsTo 0 1 2))
    (mapsB : Realize E ![opB, squareB, output] (mapsTo 0 1 2))
    (same : ∀ x y result, E x left → E y right →
      (StepValue E opA x y result ↔ StepValue E opB x y result)) : opA = opB := by
  have squareEq : squareB = squareA := model_extensionality E model fun p =>
    (((realize_cartesian E ![squareB, left, right] 0 1 2).mp cartB p).trans
      ((realize_cartesian E ![squareA, left, right] 0 1 2).mp cartA p).symm)
  subst squareB
  have onA := ((realize_mapsTo E ![opA, squareA, output] 0 1 2).mp mapsA).1
  have onB := ((realize_mapsTo E ![opB, squareA, output] 0 1 2).mp mapsB).1
  apply graph_eq_of_edges E model onA onB
  intro pair result
  constructor <;> intro edge
  all_goals
    have hp : E pair squareA := by
      first | exact edge_mem_domain E onA edge | exact edge_mem_domain E onB edge
    obtain ⟨x, y, hx, hy, ordered⟩ :=
      ((realize_cartesian E ![squareA, left, right] 0 1 2).mp cartA pair).mp hp
    first
    | have step : StepValue E opB x y result := (same x y result hx hy).mp ⟨pair, ordered, edge⟩
      obtain ⟨other, otherPair, otherEdge⟩ := step
      have eq := orderedPair_unique E model otherPair ordered
      exact eq ▸ otherEdge
    | have step : StepValue E opA x y result := (same x y result hx hy).mpr ⟨pair, ordered, edge⟩
      obtain ⟨other, otherPair, otherEdge⟩ := step
      have eq := orderedPair_unique E model otherPair ordered
      exact eq ▸ otherEdge

/-- A pointwise operation table is determined by its scalar operation and
its common function carrier. -/
theorem pointwiseOperation_unique (model : Models E ZF)
    {domain scalars vectors scalarOp squareA squareB opA opB : M}
    (cartA : Realize E ![squareA, vectors, vectors] (cartesian 0 1 2))
    (cartB : Realize E ![squareB, vectors, vectors] (cartesian 0 1 2))
    (mapsA : Realize E ![opA, squareA, vectors] (mapsTo 0 1 2))
    (mapsB : Realize E ![opB, squareB, vectors] (mapsTo 0 1 2))
    (specA : PointwiseSpec E domain scalars vectors scalarOp opA)
    (specB : PointwiseSpec E domain scalars vectors scalarOp opB) : opA = opB := by
  apply operation_eq_of_steps E model cartA cartB mapsA mapsB
  intro x y result hx hy
  exact (specA.2 x y result hx hy).trans (specB.2 x y result hx hy).symm

/-- A pointwise scalar-action table is determined by its scalar operation
and its common function carrier. -/
theorem pointwiseAction_unique (model : Models E ZF)
    {domain scalars vectors scalarOp productA productB actionA actionB : M}
    (cartA : Realize E ![productA, scalars, vectors] (cartesian 0 1 2))
    (cartB : Realize E ![productB, scalars, vectors] (cartesian 0 1 2))
    (mapsA : Realize E ![actionA, productA, vectors] (mapsTo 0 1 2))
    (mapsB : Realize E ![actionB, productB, vectors] (mapsTo 0 1 2))
    (specA : ActionSpec E domain scalars vectors scalarOp actionA)
    (specB : ActionSpec E domain scalars vectors scalarOp actionB) : actionA = actionB := by
  apply operation_eq_of_steps E model cartA cartB mapsA mapsB
  intro x y result hx hy
  exact (specA.2 x y result hx hy).trans (specB.2 x y result hx hy).symm

end OAI.PartitionConsistency.InternalPointwiseTableUniqueness
