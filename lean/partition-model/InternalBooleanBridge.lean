import InternalBooleanTables
import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Interpretation of internal Boolean tables

Every internal Boolean operation table induces a Boolean algebra on its external
carrier. This interpretation is metatheoretic and does not claim that arbitrary
external subsets or ultrafilters are sets of the model.
-/

namespace OAI.PartitionConsistency.InternalBooleanBridge

open Formula SetLanguage InternalGraphs InternalSlices InternalWordFold
  InternalBooleanTables InternalBooleanIdeals

variable {M : Type*} (E : M → M → Prop) (model : Models E ZF)
variable {carrier square compl meet join zero one : M}
variable (table : BooleanTable E carrier square compl meet join zero one)

abbrev Carrier := {a : M // E a carrier}

noncomputable def op (f : M) (maps : Realize E ![f, square, carrier] (mapsTo 0 1 2))
    (a b : Carrier E (carrier := carrier)) : Carrier E (carrier := carrier) :=
  ⟨Classical.choose (existsUnique_stepValue E model table.cart maps a.property b.property),
    (Classical.choose_spec (existsUnique_stepValue E model table.cart maps a.property b.property)).1.1⟩

theorem op_spec (f : M) (maps : Realize E ![f, square, carrier] (mapsTo 0 1 2))
    (a b : Carrier E (carrier := carrier)) : StepValue E f a b (op E model table f maps a b) :=
  (Classical.choose_spec (existsUnique_stepValue E model table.cart maps a.property b.property)).1.2

theorem op_eq (f : M) (maps : Realize E ![f, square, carrier] (mapsTo 0 1 2))
    (a b c : Carrier E (carrier := carrier)) (h : StepValue E f a b c) :
    op E model table f maps a b = c := by
  apply Subtype.ext
  exact ((Classical.choose_spec (existsUnique_stepValue E model table.cart maps a.property b.property)).2
    c ⟨c.property, h⟩).symm

noncomputable def infOp := op E model table meet table.meetMap
noncomputable def supOp := op E model table join table.joinMap

def botEl : Carrier E (carrier := carrier) := ⟨zero, table.zeroIn⟩
def topEl : Carrier E (carrier := carrier) := ⟨one, table.oneIn⟩

noncomputable def complOp (a : Carrier E (carrier := carrier)) : Carrier E (carrier := carrier) := by
  have info := (realize_mapsTo E ![compl, carrier, carrier] 0 1 2).mp table.complMap
  have existsValue := ((realize_functionOn E ![compl, carrier] 0 1).mp info.1).2 a a.property
  exact ⟨Classical.choose existsValue, info.2 a _ a.property (Classical.choose_spec existsValue).1⟩

theorem compl_spec (a : Carrier E (carrier := carrier)) : EdgeSpec E compl a (complOp E table a) := by
  exact (Classical.choose_spec (((realize_functionOn E ![compl, carrier] 0 1).mp
    ((realize_mapsTo E ![compl, carrier, carrier] 0 1 2).mp table.complMap).1).2 a a.property)).1

@[instance_reducible] noncomputable def latticeStructure : Lattice (Carrier E (carrier := carrier)) := by
  letI : Max (Carrier E (carrier := carrier)) := ⟨supOp E model table⟩
  letI : Min (Carrier E (carrier := carrier)) := ⟨infOp E model table⟩
  apply Lattice.mk'
  · intro a b
    apply Subtype.ext
    exact table.joinComm a b _ _ a.property b.property (op_spec E model table join table.joinMap a b)
      (op_spec E model table join table.joinMap b a)
  · intro a b c
    apply Subtype.ext
    exact table.joinAssoc a b c _ _ _ _ a.property b.property c.property
      (op_spec E model table join table.joinMap a b) (op_spec E model table join table.joinMap b c)
      (op_spec E model table join table.joinMap (supOp E model table a b) c)
      (op_spec E model table join table.joinMap a (supOp E model table b c))
  · intro a b
    apply Subtype.ext
    exact table.meetComm a b _ _ a.property b.property (op_spec E model table meet table.meetMap a b)
      (op_spec E model table meet table.meetMap b a)
  · intro a b c
    apply Subtype.ext
    exact table.meetAssoc a b c _ _ _ _ a.property b.property c.property
      (op_spec E model table meet table.meetMap a b) (op_spec E model table meet table.meetMap b c)
      (op_spec E model table meet table.meetMap (infOp E model table a b) c)
      (op_spec E model table meet table.meetMap a (infOp E model table b c))
  · intro a b
    exact op_eq E model table join table.joinMap a (infOp E model table a b) a
      (table.joinAbsorb a b _ a.property b.property (op_spec E model table meet table.meetMap a b))
  · intro a b
    exact op_eq E model table meet table.meetMap a (supOp E model table a b) a
      (table.meetAbsorb a b _ a.property b.property (op_spec E model table join table.joinMap a b))

@[instance_reducible] noncomputable def distribStructure : DistribLattice (Carrier E (carrier := carrier)) := by
  letI := latticeStructure E model table
  apply DistribLattice.ofInfSupLe
  intro a b c
  apply le_of_eq
  change infOp E model table a (supOp E model table b c) =
    supOp E model table (infOp E model table a b) (infOp E model table a c)
  apply Subtype.ext
  exact table.distrib a b c _ _ _ _ _ a.property b.property c.property
    (op_spec E model table join table.joinMap b c) (op_spec E model table meet table.meetMap a b)
    (op_spec E model table meet table.meetMap a c) (op_spec E model table meet table.meetMap a (supOp E model table b c))
    (op_spec E model table join table.joinMap (infOp E model table a b) (infOp E model table a c))

@[instance_reducible] noncomputable def booleanStructure : BooleanAlgebra (Carrier E (carrier := carrier)) := by
  letI := distribStructure E model table
  letI : Top (Carrier E (carrier := carrier)) := ⟨topEl E table⟩
  letI : Bot (Carrier E (carrier := carrier)) := ⟨botEl E table⟩
  letI : Compl (Carrier E (carrier := carrier)) := ⟨complOp E table⟩
  have meetOne (a : Carrier E (carrier := carrier)) : infOp E model table (topEl E table) a = a :=
    op_eq E model table _ _ _ _ _ (table.meetOne a a.property)
  have joinZero (a : Carrier E (carrier := carrier)) : supOp E model table (botEl E table) a = a :=
    op_eq E model table _ _ _ _ _ (table.joinZero a a.property)
  have complement (a : Carrier E (carrier := carrier)) :
      infOp E model table a (complOp E table a) = botEl E table ∧
      supOp E model table a (complOp E table a) = topEl E table := by
    have h := table.complement a _ a.property (compl_spec E table a)
    exact ⟨op_eq E model table _ _ _ _ _ h.1, op_eq E model table _ _ _ _ _ h.2⟩
  refine { (inferInstance : DistribLattice (Carrier E (carrier := carrier))) with
    compl := complOp E table
    top := topEl E table
    bot := botEl E table
    inf_compl_le_bot := ?_
    top_le_sup_compl := ?_
    le_top := ?_
    bot_le := ?_ }
  · intro a
    change infOp E model table a (complOp E table a) ≤ botEl E table
    exact le_of_eq (complement a).1
  · intro a
    change topEl E table ≤ supOp E model table a (complOp E table a)
    exact le_of_eq (complement a).2.symm
  · intro a
    have h : infOp E model table (topEl E table) a ≤ topEl E table := inf_le_left
    exact (le_of_eq (meetOne a).symm).trans h
  · intro a
    have h : botEl E table ≤ supOp E model table (botEl E table) a := le_sup_left
    exact h.trans (le_of_eq (joinZero a))

/-- The interpreted meet is exactly the internal meet graph. -/
theorem meet_spec (a b c : Carrier E (carrier := carrier)) :
    letI := booleanStructure E model table
    StepValue E meet a b c ↔ a ⊓ b = c := by
  change StepValue E meet a b c ↔ infOp E model table a b = c
  exact ⟨op_eq E model table meet table.meetMap a b c,
    fun h => h ▸ op_spec E model table meet table.meetMap a b⟩

/-- The interpreted join is exactly the internal join graph. -/
theorem join_spec (a b c : Carrier E (carrier := carrier)) :
    letI := booleanStructure E model table
    StepValue E join a b c ↔ a ⊔ b = c := by
  change StepValue E join a b c ↔ supOp E model table a b = c
  exact ⟨op_eq E model table join table.joinMap a b c,
    fun h => h ▸ op_spec E model table join table.joinMap a b⟩

/-- Internal ideals are downward closed in the interpreted Boolean order. -/
theorem ideal_lower {ideal : M} (hi : TableIdeal E carrier meet join zero one ideal)
    (a b : Carrier E (carrier := carrier)) :
    letI := booleanStructure E model table
    a ≤ b → E b ideal → E a ideal := by
  let := booleanStructure E model table
  intro hab hb
  apply hi.2.2.2.1 a b a.property hb
  exact (meet_spec E model table a b a).mpr (inf_eq_left.mpr hab)

/-- Internal ideals are closed under the interpreted join. -/
theorem ideal_sup {ideal : M} (hi : TableIdeal E carrier meet join zero one ideal)
    (a b : Carrier E (carrier := carrier)) :
    letI := booleanStructure E model table
    E a ideal → E b ideal → E (a ⊔ b : Carrier E (carrier := carrier)) ideal := by
  let := booleanStructure E model table
  intro ha hb
  exact hi.2.2.2.2 a b (↑(a ⊔ b) : M) ha hb
    ((join_spec E model table a b (a ⊔ b)).mpr rfl)

/-- An element outside a proper ideal has a part outside the ideal on at
least one side of every Boolean split. -/
theorem outside_ideal_split {ideal : M} (hi : TableIdeal E carrier meet join zero one ideal)
    (a b : Carrier E (carrier := carrier)) :
    letI := booleanStructure E model table
    ¬ E a ideal → ¬ E (a ⊓ b : Carrier E (carrier := carrier)) ideal ∨
      ¬ E (a ⊓ bᶜ : Carrier E (carrier := carrier)) ideal := by
  classical
  let := booleanStructure E model table
  intro ha
  by_contra h
  push Not at h
  have joined := ideal_sup E model table hi (a ⊓ b) (a ⊓ bᶜ) h.1 h.2
  have identity : (a ⊓ b) ⊔ (a ⊓ bᶜ) = a := by
    rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
  exact ha (identity ▸ joined)

end OAI.PartitionConsistency.InternalBooleanBridge
