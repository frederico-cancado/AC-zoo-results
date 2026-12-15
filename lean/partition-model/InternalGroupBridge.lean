import InternalGroupTable
import Mathlib.Algebra.Group.MinimalAxioms

/-! Interpret an internal group table on its external carrier. This is a
metatheoretic interpretation; arbitrary external functions need not be sets in
the model. -/

namespace OAI.PartitionConsistency.InternalGroupBridge

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalWordFold InternalGroupTable

variable {M : Type*} (E : M → M → Prop) (model : Models E ZF)
variable {carrier square op unit : M} (group : GroupTable E carrier square op unit)

abbrev Carrier := {x : M // E x carrier}

include group in
theorem cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
  (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
    ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)

noncomputable def mulOp (a b : Carrier E (carrier := carrier)) : Carrier E (carrier := carrier) :=
  ⟨Classical.choose (existsUnique_stepValue E model (cart E group) group.2.2.1 a.property b.property),
    (Classical.choose_spec (existsUnique_stepValue E model (cart E group) group.2.2.1 a.property b.property)).1.1⟩

theorem mul_spec (a b : Carrier E (carrier := carrier)) : StepValue E op a b (mulOp E model group a b) :=
  (Classical.choose_spec (existsUnique_stepValue E model (cart E group) group.2.2.1 a.property b.property)).1.2

theorem mul_eq (a b c : Carrier E (carrier := carrier)) (h : StepValue E op a b c) :
    mulOp E model group a b = c := by
  apply Subtype.ext
  exact ((Classical.choose_spec (existsUnique_stepValue E model (cart E group) group.2.2.1 a.property b.property)).2
    c ⟨c.property, h⟩).symm

def unitEl : Carrier E (carrier := carrier) := ⟨unit, group.1⟩

noncomputable def invOp (a : Carrier E (carrier := carrier)) : Carrier E (carrier := carrier) :=
  ⟨Classical.choose (group.2.2.2.2.2 a a.property),
    (Classical.choose_spec (group.2.2.2.2.2 a a.property)).1⟩

theorem inverse_spec (a : Carrier E (carrier := carrier)) :
    StepValue E op (invOp E group a) a unit ∧ StepValue E op a (invOp E group a) unit :=
  ⟨(Classical.choose_spec (group.2.2.2.2.2 a a.property)).2.2,
   (Classical.choose_spec (group.2.2.2.2.2 a a.property)).2.1⟩

@[instance_reducible] noncomputable def groupStructure : Group (Carrier E (carrier := carrier)) := by
  letI : Mul (Carrier E (carrier := carrier)) := ⟨mulOp E model group⟩
  letI : Inv (Carrier E (carrier := carrier)) := ⟨invOp E group⟩
  letI : One (Carrier E (carrier := carrier)) := ⟨unitEl E group⟩
  apply Group.ofLeftAxioms
  · intro a b c
    apply Subtype.ext
    exact group.2.2.2.1 a b c _ _ _ _ a.property b.property c.property
      (mul_spec E model group a b) (mul_spec E model group b c)
      (mul_spec E model group (mulOp E model group a b) c)
      (mul_spec E model group a (mulOp E model group b c))
  · intro a
    exact mul_eq E model group _ _ _ (group.2.2.2.2.1 a a.property).1
  · intro a
    exact mul_eq E model group _ _ _ (inverse_spec E group a).1

/-- The interpreted product agrees exactly with the internal multiplication graph. -/
theorem group_mul_spec (a b c : Carrier E (carrier := carrier)) :
    letI := groupStructure E model group
    StepValue E op a b c ↔ a * b = c := by
  change StepValue E op a b c ↔ mulOp E model group a b = c
  exact ⟨mul_eq E model group a b c, fun h => h ▸ mul_spec E model group a b⟩

/-- The interpreted inverse is an internal two-sided inverse. -/
theorem group_inv_spec (a : Carrier E (carrier := carrier)) :
    letI := groupStructure E model group
    StepValue E op (↑(a⁻¹ : Carrier E (carrier := carrier)) : M) a unit ∧
      StepValue E op a (↑(a⁻¹ : Carrier E (carrier := carrier)) : M) unit := by
  exact inverse_spec E group a

end OAI.PartitionConsistency.InternalGroupBridge
