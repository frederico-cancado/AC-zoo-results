import InternalFieldBridge

/-! External module interpretation of internal vector-space tables.
This result uses the Lean metatheory; it is not a proof of internal bases. -/
namespace OAI.PartitionConsistency.InternalVectorBridge
open Formula SetLanguage InternalGraphs InternalSlices InternalWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalFields InternalFieldBridge

variable {M : Type*} (E : M → M → Prop) (model : Models E ZF)
variable {scalars scalarSquare add mul zero one : M}
variable (field : FieldTable E scalars scalarSquare add mul zero one)
variable {vectors square addOp z product action : M}
variable (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action)

abbrev V := { x : M // E x vectors }

theorem cart (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action) :
    Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
  (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
    ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)

noncomputable def vadd (a b : V E (vectors := vectors)) : V E (vectors := vectors) :=
  ⟨Classical.choose (existsUnique_stepValue E model (cart E space)
      space.additiveGroup.2.2.1 a.property b.property),
   (Classical.choose_spec (existsUnique_stepValue E model (cart E space)
      space.additiveGroup.2.2.1 a.property b.property)).1.1⟩

theorem vadd_spec (a b : V E (vectors := vectors)) : StepValue E addOp a b (vadd E model space a b) :=
  (Classical.choose_spec (existsUnique_stepValue E model (cart E space)
    space.additiveGroup.2.2.1 a.property b.property)).1.2

theorem vadd_eq (a b r : V E (vectors := vectors)) (h : StepValue E addOp a b r) :
    vadd E model space a b = r := by
  apply Subtype.ext
  exact (Classical.choose_spec (existsUnique_stepValue E model (cart E space)
    space.additiveGroup.2.2.1 a.property b.property)).2 r ⟨r.property, h⟩ |>.symm

def vzero : V E (vectors := vectors) := ⟨z, space.additiveGroup.1⟩

noncomputable def vneg (a : V E (vectors := vectors)) : V E (vectors := vectors) :=
  ⟨Classical.choose (space.additiveGroup.2.2.2.2.2 a a.property),
   (Classical.choose_spec (space.additiveGroup.2.2.2.2.2 a a.property)).1⟩

theorem vneg_spec (a : V E (vectors := vectors)) : StepValue E addOp (vneg E space a) a z :=
  (Classical.choose_spec (space.additiveGroup.2.2.2.2.2 a a.property)).2.2

@[instance_reducible] noncomputable def groupStructure : AddCommGroup (V E (vectors := vectors)) := by
  letI : Zero (V E (vectors := vectors)) := ⟨vzero E space⟩
  letI : Add (V E (vectors := vectors)) := ⟨vadd E model space⟩
  letI : Neg (V E (vectors := vectors)) := ⟨vneg E space⟩
  exact {
    zero := vzero E space
    add := vadd E model space
    neg := vneg E space
    nsmul := nsmulRec
    zsmul := zsmulRec
    zero_add := by
      intro a
      exact vadd_eq E model space _ _ _ ((space.additiveGroup.2.2.2.2.1 a a.property).1)
    add_zero := by
      intro a
      exact vadd_eq E model space _ _ _ ((space.additiveGroup.2.2.2.2.1 a a.property).2)
    neg_add_cancel := by
      intro a
      exact vadd_eq E model space _ _ _ (vneg_spec E space a)
    add_comm := by
      intro a b
      apply Subtype.ext
      exact space.addComm a b (vadd E model space a b) (vadd E model space b a) a.property b.property
        (vadd_spec E model space a b) (vadd_spec E model space b a)
    add_assoc := by
      intro a b c
      apply Subtype.ext
      exact space.additiveGroup.2.2.2.1 a b c (vadd E model space a b) (vadd E model space b c)
        (vadd E model space (vadd E model space a b) c)
        (vadd E model space a (vadd E model space b c)) a.property b.property c.property
        (vadd_spec E model space a b) (vadd_spec E model space b c)
        (vadd_spec E model space (vadd E model space a b) c)
        (vadd_spec E model space a (vadd E model space b c)) }

theorem group_add_spec (a b c : V E (vectors := vectors)) :
    letI := groupStructure E model space
    StepValue E addOp a b c ↔ a + b = c := by
  change StepValue E addOp a b c ↔ vadd E model space a b = c
  constructor
  · exact vadd_eq E model space a b c
  · intro h
    exact h ▸ vadd_spec E model space a b

theorem group_zero_val :
    letI := groupStructure E model space
    ((0 : V E (vectors := vectors)) : M) = z := rfl

/-- Scalar action graphs are total and single-valued on the displayed carriers. -/
theorem existsUnique_action (model : Models E ZF)
    (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action)
    (a : Carrier E (scalars := scalars)) (v : V E (vectors := vectors)) :
    ∃! r, E r vectors ∧ StepValue E action a v r := by
  obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model a v
  have pairIn : E pair product :=
    ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨a, v, a.property, v.property, pairSpec⟩
  have map := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  obtain ⟨result, edge, unique⟩ :=
    ((realize_functionOn E ![action, product] 0 1).mp map.1).2 pair pairIn
  refine ⟨result, ⟨map.2 pair result pairIn edge, pair, pairSpec, edge⟩, ?_⟩
  intro other h
  obtain ⟨pair', pairSpec', edge'⟩ := h.2
  have same := orderedPair_unique E model pairSpec' pairSpec
  rw [same] at edge'
  exact unique other edge'

noncomputable def smulOp (a : Carrier E (scalars := scalars)) (v : V E (vectors := vectors)) :
    V E (vectors := vectors) :=
  ⟨Classical.choose (existsUnique_action E model space a v),
   (Classical.choose_spec (existsUnique_action E model space a v)).1.1⟩

theorem smul_spec (a : Carrier E (scalars := scalars)) (v : V E (vectors := vectors)) :
    StepValue E action a v (smulOp E model space a v) :=
  (Classical.choose_spec (existsUnique_action E model space a v)).1.2

theorem smul_eq (a : Carrier E (scalars := scalars)) (v r : V E (vectors := vectors))
    (h : StepValue E action a v r) : smulOp E model space a v = r := by
  apply Subtype.ext
  exact (Classical.choose_spec (existsUnique_action E model space a v)).2 r ⟨r.property, h⟩ |>.symm

/-- The external carrier of the internal vector-space table is a module over
its external scalar field. -/
@[instance_reducible] noncomputable def moduleStructure :
    letI := fieldStructure E model field
    letI := groupStructure E model space
    Module (Carrier E (scalars := scalars)) (V E (vectors := vectors)) := by
  letI := fieldStructure E model field
  letI := groupStructure E model space
  letI : SMul (Carrier E (scalars := scalars)) (V E (vectors := vectors)) := ⟨smulOp E model space⟩
  have hmul (a b : Carrier E (scalars := scalars)) (v : V E (vectors := vectors)) :
      (a * b) • v = a • (b • v) := by
    apply Subtype.ext
    symm
    exact space.actionAssoc a b (a*b) v (smulOp E model space b v)
      (smulOp E model space a (smulOp E model space b v))
      (smulOp E model space (a*b) v)
      a.property b.property (a*b).property v.property
      (op_spec E model field mul field.scalarLaws.mulMap a b)
      (smul_spec E model space b v) (smul_spec E model space a (b • v))
      (smul_spec E model space (a*b) v)
  have hone (v : V E (vectors := vectors)) : (1 : Carrier E (scalars := scalars)) • v = v := by
    apply Subtype.ext
    exact space.actionUnit v (smulOp E model space (oneEl E field) v) v.property
      (smul_spec E model space (oneEl E field) v)
  have hvadd (a : Carrier E (scalars := scalars)) (v w : V E (vectors := vectors)) :
      a • (v + w) = a • v + a • w := by
    apply Subtype.ext
    exact space.vectorDistrib a v w (vadd E model space v w) (smulOp E model space a v)
      (smulOp E model space a w) (smulOp E model space a (vadd E model space v w))
      (vadd E model space (smulOp E model space a v) (smulOp E model space a w))
      a.property v.property w.property (vadd_spec E model space v w)
      (smul_spec E model space a v) (smul_spec E model space a w)
      (smul_spec E model space a (v+w)) (vadd_spec E model space (a • v) (a • w))
  have hsadd (a b : Carrier E (scalars := scalars)) (v : V E (vectors := vectors)) :
      (a+b) • v = a • v + b • v := by
    apply Subtype.ext
    exact space.scalarDistrib a b (a+b) v (smulOp E model space a v) (smulOp E model space b v)
      (smulOp E model space (a+b) v)
      (vadd E model space (smulOp E model space a v) (smulOp E model space b v))
      a.property b.property (a+b).property v.property
      (op_spec E model field add field.scalarLaws.addGroup.2.2.1 a b)
      (smul_spec E model space a v) (smul_spec E model space b v)
      (smul_spec E model space (a+b) v) (vadd_spec E model space (a • v) (b • v))
  refine { smul := smulOp E model space
           mul_smul := hmul
           one_smul := hone
           smul_add := hvadd
           add_smul := hsadd
           smul_zero := ?_
           zero_smul := ?_ }
  · intro a
    have h := hvadd a 0 0
    simp only [add_zero] at h
    apply add_left_cancel (a := a • (0 : V E (vectors := vectors)))
    simpa using h.symm
  · intro v
    have h := hsadd 0 0 v
    simp only [add_zero] at h
    apply add_left_cancel (a := (0 : Carrier E (scalars := scalars)) • v)
    simpa using h.symm

theorem module_smul_spec (a : Carrier E (scalars := scalars)) (v w : V E (vectors := vectors)) :
    letI := fieldStructure E model field
    letI := groupStructure E model space
    letI := moduleStructure E model field space
    StepValue E action a v w ↔ a • v = w := by
  change StepValue E action a v w ↔ smulOp E model space a v = w
  constructor
  · exact smul_eq E model space a v w
  · intro h
    exact h ▸ smul_spec E model space a v

end OAI.PartitionConsistency.InternalVectorBridge
#print axioms OAI.PartitionConsistency.InternalVectorBridge.groupStructure
#print axioms OAI.PartitionConsistency.InternalVectorBridge.group_add_spec
#print axioms OAI.PartitionConsistency.InternalVectorBridge.moduleStructure
#print axioms OAI.PartitionConsistency.InternalVectorBridge.module_smul_spec
