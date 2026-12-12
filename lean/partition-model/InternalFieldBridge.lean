import InternalFields
import Mathlib.Algebra.Field.MinimalAxioms

/-! From a field table in a model of ZF, construct an ordinary Lean field on
its external carrier. This is a metatheoretic interpretation, not an internal
ZF theorem asserting existence of bases. -/

namespace OAI.PartitionConsistency.InternalFieldBridge
open Formula SetLanguage InternalGraphs InternalSlices InternalWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalFields

variable {M : Type*} (E : M → M → Prop) (model : Models E ZF)
variable {scalars square add mul zero one : M}
variable (field : FieldTable E scalars square add mul zero one)

abbrev Carrier := { x : M // E x scalars }

theorem cart (field : FieldTable E scalars square add mul zero one) : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
  (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
    ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)

noncomputable def op (f : M) (maps : Realize E ![f, square, scalars] (mapsTo 0 1 2))
    (a b : Carrier E (scalars := scalars)) : Carrier E (scalars := scalars) :=
  ⟨Classical.choose (existsUnique_stepValue E model (cart E field) maps a.property b.property),
   (Classical.choose_spec (existsUnique_stepValue E model (cart E field) maps a.property b.property)).1.1⟩

theorem op_spec (f : M) (maps : Realize E ![f, square, scalars] (mapsTo 0 1 2))
    (a b : Carrier E (scalars := scalars)) : StepValue E f a b (op E model field f maps a b) :=
  (Classical.choose_spec (existsUnique_stepValue E model (cart E field) maps a.property b.property)).1.2

theorem op_eq (f : M) (maps : Realize E ![f, square, scalars] (mapsTo 0 1 2))
    (a b r : Carrier E (scalars := scalars)) (h : StepValue E f a b r) :
    op E model field f maps a b = r := by
  apply Subtype.ext
  exact (Classical.choose_spec (existsUnique_stepValue E model (cart E field) maps a.property b.property)).2 r ⟨r.property, h⟩ |>.symm

noncomputable def addOp := op E model field add field.scalarLaws.addGroup.2.2.1
noncomputable def mulOp := op E model field mul field.scalarLaws.mulMap

def zeroEl : Carrier E (scalars := scalars) := ⟨zero, field.scalarLaws.addGroup.1⟩
def oneEl : Carrier E (scalars := scalars) := ⟨one, field.scalarLaws.oneIn⟩

noncomputable def negOp (a : Carrier E (scalars := scalars)) : Carrier E (scalars := scalars) :=
  ⟨Classical.choose (field.scalarLaws.addGroup.2.2.2.2.2 a a.property),
    (Classical.choose_spec (field.scalarLaws.addGroup.2.2.2.2.2 a a.property)).1⟩

theorem neg_spec (a : Carrier E (scalars := scalars)) :
    StepValue E add (negOp E field a) a zero :=
  (Classical.choose_spec (field.scalarLaws.addGroup.2.2.2.2.2 a a.property)).2.2

noncomputable def invOp (a : Carrier E (scalars := scalars)) : Carrier E (scalars := scalars) := by
  classical
  exact if h : a = zeroEl E field then zeroEl E field else
    ⟨Classical.choose (field.inverse a a.property (fun eq => h (Subtype.ext eq))),
      (Classical.choose_spec (field.inverse a a.property (fun eq => h (Subtype.ext eq)))).1⟩

theorem inv_spec (a : Carrier E (scalars := scalars)) (h : a ≠ zeroEl E field) :
    StepValue E mul a (invOp E field a) one := by
  simp only [invOp, dite_eq_right h]
  exact (Classical.choose_spec (field.inverse a a.property (fun eq => h (Subtype.ext eq)))).2

@[instance_reducible] noncomputable def fieldStructure : Field (Carrier E (scalars := scalars)) := by
  letI : Add (Carrier E (scalars := scalars)) := ⟨addOp E model field⟩
  letI : Mul (Carrier E (scalars := scalars)) := ⟨mulOp E model field⟩
  letI : Zero (Carrier E (scalars := scalars)) := ⟨zeroEl E field⟩
  letI : One (Carrier E (scalars := scalars)) := ⟨oneEl E field⟩
  letI : Neg (Carrier E (scalars := scalars)) := ⟨negOp E field⟩
  letI : Inv (Carrier E (scalars := scalars)) := ⟨invOp E field⟩
  apply Field.ofMinimalAxioms
  · intro a b c
    apply Subtype.ext
    exact field.scalarLaws.addGroup.2.2.2.1 a b c (addOp E model field a b)
      (addOp E model field b c) (addOp E model field (addOp E model field a b) c)
      (addOp E model field a (addOp E model field b c)) a.property b.property c.property
      (op_spec E model field _ _ a b) (op_spec E model field _ _ b c)
      (op_spec E model field _ _ (addOp E model field a b) c)
      (op_spec E model field _ _ a (addOp E model field b c))
  · intro a
    exact op_eq E model field add field.scalarLaws.addGroup.2.2.1 _ _ _
      ((field.scalarLaws.addGroup.2.2.2.2.1 a a.property).1)
  · intro a
    exact op_eq E model field add field.scalarLaws.addGroup.2.2.1 _ _ _ (neg_spec E field a)
  · intro a b c
    apply Subtype.ext
    exact field.scalarLaws.mulAssoc a b c (mulOp E model field a b) (mulOp E model field b c)
      (mulOp E model field (mulOp E model field a b) c)
      (mulOp E model field a (mulOp E model field b c)) a.property b.property c.property
      (op_spec E model field _ _ a b) (op_spec E model field _ _ b c)
      (op_spec E model field _ _ (mulOp E model field a b) c)
      (op_spec E model field _ _ a (mulOp E model field b c))
  · intro a b
    apply Subtype.ext
    exact field.mulComm a b (mulOp E model field a b) (mulOp E model field b a) a.property b.property
      (op_spec E model field _ _ a b) (op_spec E model field _ _ b a)
  · intro a
    exact op_eq E model field mul field.scalarLaws.mulMap _ _ _ (field.scalarLaws.mulUnit a a.property)
  · intro a ha
    exact op_eq E model field mul field.scalarLaws.mulMap _ _ _ (inv_spec E field a ha)
  · change invOp E field (zeroEl E field) = zeroEl E field
    simp [invOp]
  · intro a b c
    apply Subtype.ext
    exact field.scalarLaws.vectorDistrib a b c (addOp E model field b c)
      (mulOp E model field a b) (mulOp E model field a c)
      (mulOp E model field a (addOp E model field b c))
      (addOp E model field (mulOp E model field a b) (mulOp E model field a c))
      a.property b.property c.property (op_spec E model field _ _ b c)
      (op_spec E model field _ _ a b) (op_spec E model field _ _ a c)
      (op_spec E model field _ _ a (addOp E model field b c))
      (op_spec E model field _ _ (mulOp E model field a b) (mulOp E model field a c))
  · exact ⟨zeroEl E field, oneEl E field, fun eq => field.distinct (congrArg Subtype.val eq)⟩

/-- The induced field addition is precisely the internal addition graph. -/
theorem field_add_spec (a b c : Carrier E (scalars := scalars)) :
    letI := fieldStructure E model field
    StepValue E add a b c ↔ a + b = c := by
  change StepValue E add a b c ↔ addOp E model field a b = c
  constructor
  · exact op_eq E model field add field.scalarLaws.addGroup.2.2.1 a b c
  · intro h
    exact h ▸ op_spec E model field add field.scalarLaws.addGroup.2.2.1 a b

/-- The induced field multiplication is precisely the internal multiplication graph. -/
theorem field_mul_spec (a b c : Carrier E (scalars := scalars)) :
    letI := fieldStructure E model field
    StepValue E mul a b c ↔ a * b = c := by
  change StepValue E mul a b c ↔ mulOp E model field a b = c
  constructor
  · exact op_eq E model field mul field.scalarLaws.mulMap a b c
  · intro h
    exact h ▸ op_spec E model field mul field.scalarLaws.mulMap a b

theorem field_zero_val :
    letI := fieldStructure E model field
    ((0 : Carrier E (scalars := scalars)) : M) = zero := rfl

theorem field_one_val :
    letI := fieldStructure E model field
    ((1 : Carrier E (scalars := scalars)) : M) = one := rfl

end OAI.PartitionConsistency.InternalFieldBridge

#print axioms OAI.PartitionConsistency.InternalFieldBridge.fieldStructure
#print axioms OAI.PartitionConsistency.InternalFieldBridge.field_add_spec
#print axioms OAI.PartitionConsistency.InternalFieldBridge.field_mul_spec
