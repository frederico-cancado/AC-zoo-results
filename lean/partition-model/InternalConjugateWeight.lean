import InternalGroupInnerHom

/-! Homomorphisms preserve the value of a conjugated element whose image is central. -/

namespace OAI.PartitionConsistency.InternalConjugateWeight

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalWordFold
  InternalGroupTable InternalGroupBridge InternalGroupConjugation InternalEvaluationHomomorphism

variable {M : Type*} (E : M → M → Prop)

/-- If the image of a marker is central, its conjugates have that same image. -/
theorem hom_conjugates_have_central_value (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne target targetSquare targetOp targetOne hom marker weight : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homSpec : GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom)
    (markerIn : E marker source) (weightIn : E weight target) (markerValue : EdgeSpec E hom marker weight)
    (central : ∀ x left right, E x target → StepValue E targetOp weight x left →
      StepValue E targetOp x weight right → left = right)
    {g result : M} (gIn : E g source) (conjugate : Conjugates E source sourceOp sourceOne marker g result) :
    EdgeSpec E hom result weight := by
  let := groupStructure E model targetGroup
  let weight' : Carrier E (carrier := target) := ⟨weight, weightIn⟩
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceGroup.2.1)
  have sourceResult {a b c : M} (ha : E a source) (hb : E b source)
      (step : StepValue E sourceOp a b c) : E c source := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![sourceSquare, source, source] 0 1 2).mp sourceCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![sourceOp, sourceSquare, source] 0 1 2).mp sourceGroup.2.2.1).2 pair c hp edge
  obtain ⟨inv, mid, invIn, gi, _, gm, last⟩ := conjugate
  have midIn := sourceResult gIn markerIn gm
  have resultIn := sourceResult midIn invIn last
  have info := (realize_mapsTo E ![hom, source, target] 0 1 2).mp homSpec.1
  have on := (realize_functionOn E ![hom, source] 0 1).mp info.1
  obtain ⟨gv, gEdge, _⟩ := on.2 g gIn
  obtain ⟨iv, iEdge, _⟩ := on.2 inv invIn
  obtain ⟨mv, mEdge, _⟩ := on.2 mid midIn
  obtain ⟨rv, rEdge, _⟩ := on.2 result resultIn
  let gv' : Carrier E (carrier := target) := ⟨gv, info.2 g gv gIn gEdge⟩
  let iv' : Carrier E (carrier := target) := ⟨iv, info.2 inv iv invIn iEdge⟩
  let mv' : Carrier E (carrier := target) := ⟨mv, info.2 mid mv midIn mEdge⟩
  let rv' : Carrier E (carrier := target) := ⟨rv, info.2 result rv resultIn rEdge⟩
  have inverseStep := homSpec.2.2 g inv sourceOne gv iv targetOne gi gEdge iEdge homSpec.2.1
  have firstStep := homSpec.2.2 g marker mid gv weight mv gm gEdge markerValue mEdge
  have finalStep := homSpec.2.2 mid inv result mv iv rv last mEdge iEdge rEdge
  have invEq : gv' * iv' = 1 := (group_mul_spec E model targetGroup gv' iv' (unitEl E targetGroup)).mp inverseStep
  have firstEq : gv' * weight' = mv' := (group_mul_spec E model targetGroup gv' weight' mv').mp firstStep
  have finalEq : mv' * iv' = rv' := (group_mul_spec E model targetGroup mv' iv' rv').mp finalStep
  have comm : weight' * gv' = gv' * weight' := by
    apply Subtype.ext
    exact central gv _ _ gv'.property (mul_spec E model targetGroup weight' gv')
      (mul_spec E model targetGroup gv' weight')
  have rvEq : rv' = weight' := by
    calc
      rv' = mv' * iv' := finalEq.symm
      _ = (gv' * weight') * iv' := by rw [firstEq]
      _ = (weight' * gv') * iv' := by rw [comm]
      _ = weight' * (gv' * iv') := by rw [mul_assoc]
      _ = weight' := by rw [invEq, mul_one]
  have eq : rv = weight := congrArg Subtype.val rvEq
  exact eq ▸ rEdge

end OAI.PartitionConsistency.InternalConjugateWeight
