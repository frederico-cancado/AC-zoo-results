module

public import ACZoo.Part01
public import ACZoo.Part02
public import ACZoo.Part03
public import ACZoo.Part05

@[expose] public section

/- InternalFunctionVectorSpace · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal vector-space laws for finitely supported functions

The scalar laws are explicit hypotheses about internal operation tables. The
result constructs an internal additive group and scalar action and verifies
all four module laws by the previously checked pointwise arguments.
-/

namespace OAI.PartitionConsistency.InternalFunctionVectorSpace

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalGroupTable InternalPointwiseLaws
open InternalPointwiseInverses InternalScalarActions InternalScalarActionLaws

variable {M : Type*} (E : M → M → Prop)

structure ScalarLaws (scalars square add mul zero one : M) : Prop where
  addGroup : GroupTable E scalars square add zero
  oneIn : E one scalars
  mulMap : Realize E ![mul, square, scalars] (mapsTo 0 1 2)
  zeroAbsorbs : ∀ a, E a scalars → StepValue E mul a zero zero
  addComm : ∀ a b l r, E a scalars → E b scalars →
    StepValue E add a b l → StepValue E add b a r → l = r
  mulAssoc : ∀ a b c ab bc l r, E a scalars → E b scalars → E c scalars →
    StepValue E mul a b ab → StepValue E mul b c bc →
    StepValue E mul ab c l → StepValue E mul a bc r → l = r
  mulUnit : ∀ a, E a scalars → StepValue E mul one a a
  vectorDistrib : ∀ a b c bc ab ac l r, E a scalars → E b scalars → E c scalars →
    StepValue E add b c bc → StepValue E mul a b ab → StepValue E mul a c ac →
    StepValue E mul a bc l → StepValue E add ab ac r → l = r
  scalarDistrib : ∀ a b c ab ac bc l r, E a scalars → E b scalars → E c scalars →
    StepValue E add a b ab → StepValue E mul a c ac → StepValue E mul b c bc →
    StepValue E mul ab c l → StepValue E add ac bc r → l = r

/-- An internal additive group and an internal scalar action satisfying the
usual module identities, expressed in terms of the operation graphs. -/
structure VectorSpaceTable (scalars add mul zero one vectors square addOp z product action : M) : Prop where
  additiveGroup : GroupTable E vectors square addOp z
  addComm : ∀ f g l r, E f vectors → E g vectors →
    StepValue E addOp f g l → StepValue E addOp g f r → l = r
  productCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2)
  actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2)
  actionAssoc : ∀ a b ab f bf l r, E a scalars → E b scalars → E ab scalars → E f vectors →
    StepValue E mul a b ab → StepValue E action b f bf → StepValue E action a bf l →
    StepValue E action ab f r → l = r
  actionUnit : ∀ f r, E f vectors → StepValue E action one f r → r = f
  vectorDistrib : ∀ a f g fg af ag l r, E a scalars → E f vectors → E g vectors →
    StepValue E addOp f g fg → StepValue E action a f af → StepValue E action a g ag →
    StepValue E action a fg l → StepValue E addOp af ag r → l = r
  scalarDistrib : ∀ a b ab f af bf l r, E a scalars → E b scalars → E ab scalars → E f vectors →
    StepValue E add a b ab → StepValue E action a f af → StepValue E action b f bf →
    StepValue E action ab f l → StepValue E addOp af bf r → l = r

/-- Construct the finitely supported function vector-space tables over scalar
operations satisfying the indicated algebraic laws. -/
theorem exists_finiteSupportVectorSpace (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one : M}
    (scalar : ScalarLaws E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) := by
  obtain ⟨vectors, square, addOp, z, addGroup, finite, _, addSpec⟩ :=
    exists_finiteSupportGroup E model scalar.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalar.addGroup.2.1)
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp addGroup.2.1)
  obtain ⟨product, action, cart, maps, actionValues⟩ :=
    exists_finiteSupportAction E model scalar.addGroup.1 scalarCart scalar.mulMap scalar.zeroAbsorbs finite
  have actionSpec : ActionSpec E domain scalars vectors mul action :=
    ⟨fun f hf => ((finite f).mp hf).1, actionValues⟩
  refine ⟨vectors, square, addOp, z, product, action, ?_, finite⟩
  refine ⟨addGroup, ?_, cart, maps, ?_, ?_, ?_, ?_⟩
  · exact fun f g l r hf hg hl hr =>
      pointwise_comm E model addCart addGroup.2.2.1 addSpec scalar.addComm hf hg hl hr
  · exact fun a b ab f bf l r ha hb hab hf hs hbf hl hr =>
      action_assoc E model cart maps actionSpec scalar.mulAssoc ha hb hab hf hs hbf hl hr
  · exact fun f r hf hr =>
      action_identity E model scalarCart scalar.mulMap cart maps actionSpec scalar.oneIn scalar.mulUnit hf hr
  · exact fun a f g fg af ag l r ha hf hg hfg haf hag hl hr =>
      action_distributes_vector_add E model cart maps addCart addGroup.2.2.1
        actionSpec addSpec scalar.vectorDistrib ha hf hg hfg haf hag hl hr
  · exact fun a b ab f af bf l r ha hb hab hf hs haf hbf hl hr =>
      action_distributes_scalar_add E model cart maps addCart addGroup.2.2.1
        actionSpec addSpec scalar.scalarDistrib ha hb hab hf hs haf hbf hl hr

end OAI.PartitionConsistency.InternalFunctionVectorSpace

end

/- InternalAlgebraFormulas · Frederico Cançado, CC BY 4.0. -/
section

/-!
# First-order formulas for internal scalar and module laws

The formulas below express the operation-table laws in the original set
language, so they can be quantified over inside arbitrary models of ZF.
-/

namespace OAI.PartitionConsistency.InternalAlgebraFormulas

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalGroupTable InternalFunctionVectorSpace

variable {M : Type*} (E : M → M → Prop)

def scalarAbsorbs {n : ℕ} (carrier mul zero : Fin n) : Formula n :=
  rename ![carrier, mul, zero] (.all ((Formula.mem 3 0).imp (stepValue 1 3 2 2)) : Formula 3)

theorem realize_scalarAbsorbs {n : ℕ} (v : Fin n → M) (carrier mul zero : Fin n) :
    Realize E v (scalarAbsorbs carrier mul zero) ↔
      ∀ a, E a (v carrier) → StepValue E (v mul) a (v zero) (v zero) := by
  simp [scalarAbsorbs, Realize, realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

def operationComm {n : ℕ} (carrier op : Fin n) : Formula n :=
  rename ![carrier, op] (.all (.all (.all (.all
    ((Formula.mem 2 0).imp ((Formula.mem 3 0).imp
      ((stepValue 1 2 3 4).imp ((stepValue 1 3 2 5).imp (Formula.equal 4 5)))))))) : Formula 2)

theorem realize_operationComm {n : ℕ} (v : Fin n → M) (carrier op : Fin n) :
    Realize E v (operationComm carrier op) ↔
      ∀ a b l r, E a (v carrier) → E b (v carrier) →
        StepValue E (v op) a b l → StepValue E (v op) b a r → l = r := by
  simp [operationComm, Realize, realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

def operationAssoc {n : ℕ} (carrier op : Fin n) : Formula n :=
  rename ![carrier, op] ((.all (.all (.all (.all (.all (.all (.all ((Formula.mem 2 0).imp ((Formula.mem 3 0).imp ((Formula.mem 4 0).imp ((stepValue 1 2 3 5).imp ((stepValue 1 3 4 6).imp ((stepValue 1 5 4 7).imp ((stepValue 1 2 6 8).imp (Formula.equal 7 8))))))))))))))) : Formula 2)

theorem realize_operationAssoc {n : ℕ} (v : Fin n → M) (carrier op : Fin n) :
    Realize E v (operationAssoc carrier op) ↔
      ∀ a b c ab bc l r, E a (v carrier) → E b (v carrier) → E c (v carrier) →
        StepValue E (v op) a b ab → StepValue E (v op) b c bc →
        StepValue E (v op) ab c l → StepValue E (v op) a bc r → l = r := by
  simp [operationAssoc, Realize, realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

def operationLeftUnit {n : ℕ} (carrier op one : Fin n) : Formula n :=
  rename ![carrier, op, one] (.all ((Formula.mem 3 0).imp (stepValue 1 2 3 3)) : Formula 3)

theorem realize_operationLeftUnit {n : ℕ} (v : Fin n → M) (carrier op one : Fin n) :
    Realize E v (operationLeftUnit carrier op one) ↔
      ∀ a, E a (v carrier) → StepValue E (v op) (v one) a a := by
  simp [operationLeftUnit, Realize, realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

def operationVectorDistrib {n : ℕ} (carrier add mul : Fin n) : Formula n :=
  rename ![carrier, add, mul] ((.all (.all (.all (.all (.all (.all (.all (.all ((Formula.mem 3 0).imp ((Formula.mem 4 0).imp ((Formula.mem 5 0).imp ((stepValue 1 4 5 6).imp ((stepValue 2 3 4 7).imp ((stepValue 2 3 5 8).imp ((stepValue 2 3 6 9).imp ((stepValue 1 7 8 10).imp (Formula.equal 9 10))))))))))))))))) : Formula 3)

theorem realize_operationVectorDistrib {n : ℕ} (v : Fin n → M) (carrier add mul : Fin n) :
    Realize E v (operationVectorDistrib carrier add mul) ↔
      ∀ a b c bc ab ac l r, E a (v carrier) → E b (v carrier) → E c (v carrier) →
        StepValue E (v add) b c bc → StepValue E (v mul) a b ab → StepValue E (v mul) a c ac →
        StepValue E (v mul) a bc l → StepValue E (v add) ab ac r → l = r := by
  simp [operationVectorDistrib, Realize, realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

def operationScalarDistrib {n : ℕ} (carrier add mul : Fin n) : Formula n :=
  rename ![carrier, add, mul] ((.all (.all (.all (.all (.all (.all (.all (.all ((Formula.mem 3 0).imp ((Formula.mem 4 0).imp ((Formula.mem 5 0).imp ((stepValue 1 3 4 6).imp ((stepValue 2 3 5 7).imp ((stepValue 2 4 5 8).imp ((stepValue 2 6 5 9).imp ((stepValue 1 7 8 10).imp (Formula.equal 9 10))))))))))))))))) : Formula 3)

theorem realize_operationScalarDistrib {n : ℕ} (v : Fin n → M) (carrier add mul : Fin n) :
    Realize E v (operationScalarDistrib carrier add mul) ↔
      ∀ a b c ab ac bc l r, E a (v carrier) → E b (v carrier) → E c (v carrier) →
        StepValue E (v add) a b ab → StepValue E (v mul) a c ac → StepValue E (v mul) b c bc →
        StepValue E (v mul) ab c l → StepValue E (v add) ac bc r → l = r := by
  simp [operationScalarDistrib, Realize, realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

def scalarLaws {n : ℕ} (scalars square add mul zero one : Fin n) : Formula n :=
  (groupTable scalars square add zero).conj ((Formula.mem one scalars).conj
    ((mapsTo mul square scalars).conj ((scalarAbsorbs scalars mul zero).conj
      ((operationComm scalars add).conj ((operationAssoc scalars mul).conj
        ((operationLeftUnit scalars mul one).conj
          ((operationVectorDistrib scalars add mul).conj (operationScalarDistrib scalars add mul))))))))

theorem realize_scalarLaws {n : ℕ} (v : Fin n → M) (scalars square add mul zero one : Fin n) :
    Realize E v (scalarLaws scalars square add mul zero one) ↔
      ScalarLaws E (v scalars) (v square) (v add) (v mul) (v zero) (v one) := by
  change (Realize E v (groupTable scalars square add zero) ∧ E (v one) (v scalars) ∧
    Realize E v (mapsTo mul square scalars) ∧ Realize E v (scalarAbsorbs scalars mul zero) ∧
    Realize E v (operationComm scalars add) ∧ Realize E v (operationAssoc scalars mul) ∧
    Realize E v (operationLeftUnit scalars mul one) ∧
    Realize E v (operationVectorDistrib scalars add mul) ∧
    Realize E v (operationScalarDistrib scalars add mul)) ↔ _
  have mapsEq : Realize E v (mapsTo mul square scalars) ↔
      Realize E ![v mul, v square, v scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E v mul square scalars).trans
      (realize_mapsTo E ![v mul, v square, v scalars] 0 1 2).symm
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i⟩
    exact ⟨(realize_groupTable E v scalars square add zero).mp a, b,
      mapsEq.mp c,
      (realize_scalarAbsorbs E v scalars mul zero).mp d,
      (realize_operationComm E v scalars add).mp e,
      (realize_operationAssoc E v scalars mul).mp f,
      (realize_operationLeftUnit E v scalars mul one).mp g,
      (realize_operationVectorDistrib E v scalars add mul).mp h,
      (realize_operationScalarDistrib E v scalars add mul).mp i⟩
  · intro h
    exact ⟨(realize_groupTable E v scalars square add zero).mpr h.addGroup, h.oneIn,
      mapsEq.mpr h.mulMap,
      (realize_scalarAbsorbs E v scalars mul zero).mpr h.zeroAbsorbs,
      (realize_operationComm E v scalars add).mpr h.addComm,
      (realize_operationAssoc E v scalars mul).mpr h.mulAssoc,
      (realize_operationLeftUnit E v scalars mul one).mpr h.mulUnit,
      (realize_operationVectorDistrib E v scalars add mul).mpr h.vectorDistrib,
      (realize_operationScalarDistrib E v scalars add mul).mpr h.scalarDistrib⟩

def actionAssoc {n : ℕ} (scalars vectors mul action : Fin n) : Formula n :=
  rename ![scalars, vectors, mul, action] ((.all (.all (.all (.all (.all (.all (.all ((Formula.mem 4 0).imp ((Formula.mem 5 0).imp ((Formula.mem 6 0).imp ((Formula.mem 7 1).imp ((stepValue 2 4 5 6).imp ((stepValue 3 5 7 8).imp ((stepValue 3 4 8 9).imp ((stepValue 3 6 7 10).imp (Formula.equal 9 10)))))))))))))))) : Formula 4)

theorem realize_actionAssoc {n : ℕ} (v : Fin n → M) (scalars vectors mul action : Fin n) :
    Realize E v (actionAssoc scalars vectors mul action) ↔
      ∀ a b ab f bf l r, E a (v scalars) → E b (v scalars) → E ab (v scalars) → E f (v vectors) →
        StepValue E (v mul) a b ab → StepValue E (v action) b f bf → StepValue E (v action) a bf l →
        StepValue E (v action) ab f r → l = r := by
  simp [actionAssoc, Realize, realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

def actionUnit {n : ℕ} (vectors one action : Fin n) : Formula n :=
  rename ![vectors, one, action] ((.all (.all ((Formula.mem 3 0).imp ((stepValue 2 1 3 4).imp (Formula.equal 4 3))))) : Formula 3)

theorem realize_actionUnit {n : ℕ} (v : Fin n → M) (vectors one action : Fin n) :
    Realize E v (actionUnit vectors one action) ↔
      ∀ f r, E f (v vectors) → StepValue E (v action) (v one) f r → r = f := by
  simp [actionUnit, Realize, realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

def actionVectorDistrib {n : ℕ} (scalars vectors addOp action : Fin n) : Formula n :=
  rename ![scalars, vectors, addOp, action] ((.all (.all (.all (.all (.all (.all (.all (.all ((Formula.mem 4 0).imp ((Formula.mem 5 1).imp ((Formula.mem 6 1).imp ((stepValue 2 5 6 7).imp ((stepValue 3 4 5 8).imp ((stepValue 3 4 6 9).imp ((stepValue 3 4 7 10).imp ((stepValue 2 8 9 11).imp (Formula.equal 10 11))))))))))))))))) : Formula 4)

theorem realize_actionVectorDistrib {n : ℕ} (v : Fin n → M) (scalars vectors addOp action : Fin n) :
    Realize E v (actionVectorDistrib scalars vectors addOp action) ↔
      ∀ a f g fg af ag l r, E a (v scalars) → E f (v vectors) → E g (v vectors) →
        StepValue E (v addOp) f g fg → StepValue E (v action) a f af → StepValue E (v action) a g ag →
        StepValue E (v action) a fg l → StepValue E (v addOp) af ag r → l = r := by
  simp [actionVectorDistrib, Realize, realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

def actionScalarDistrib {n : ℕ} (scalars vectors add action addOp : Fin n) : Formula n :=
  rename ![scalars, vectors, add, action, addOp] ((.all (.all (.all (.all (.all (.all (.all (.all ((Formula.mem 5 0).imp ((Formula.mem 6 0).imp ((Formula.mem 7 0).imp ((Formula.mem 8 1).imp ((stepValue 2 5 6 7).imp ((stepValue 3 5 8 9).imp ((stepValue 3 6 8 10).imp ((stepValue 3 7 8 11).imp ((stepValue 4 9 10 12).imp (Formula.equal 11 12)))))))))))))))))) : Formula 5)

theorem realize_actionScalarDistrib {n : ℕ} (v : Fin n → M) (scalars vectors add action addOp : Fin n) :
    Realize E v (actionScalarDistrib scalars vectors add action addOp) ↔
      ∀ a b ab f af bf l r, E a (v scalars) → E b (v scalars) → E ab (v scalars) → E f (v vectors) →
        StepValue E (v add) a b ab → StepValue E (v action) a f af → StepValue E (v action) b f bf →
        StepValue E (v action) ab f l → StepValue E (v addOp) af bf r → l = r := by
  simp [actionScalarDistrib, Realize, realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

def vectorSpaceTable {n : ℕ} (scalars add mul _zero one vectors square addOp z product action : Fin n) : Formula n :=
  (groupTable vectors square addOp z).conj ((operationComm vectors addOp).conj
    ((cartesian product scalars vectors).conj ((mapsTo action product vectors).conj
      ((actionAssoc scalars vectors mul action).conj ((actionUnit vectors one action).conj
        ((actionVectorDistrib scalars vectors addOp action).conj
          (actionScalarDistrib scalars vectors add action addOp)))))))

theorem realize_vectorSpaceTable {n : ℕ} (v : Fin n → M)
    (scalars add mul zero one vectors square addOp z product action : Fin n) :
    Realize E v (vectorSpaceTable scalars add mul zero one vectors square addOp z product action) ↔
      VectorSpaceTable E (v scalars) (v add) (v mul) (v zero) (v one) (v vectors)
        (v square) (v addOp) (v z) (v product) (v action) := by
  change (Realize E v (groupTable vectors square addOp z) ∧
    Realize E v (operationComm vectors addOp) ∧ Realize E v (cartesian product scalars vectors) ∧
    Realize E v (mapsTo action product vectors) ∧ Realize E v (actionAssoc scalars vectors mul action) ∧
    Realize E v (actionUnit vectors one action) ∧
    Realize E v (actionVectorDistrib scalars vectors addOp action) ∧
    Realize E v (actionScalarDistrib scalars vectors add action addOp)) ↔ _
  have cartEq : Realize E v (cartesian product scalars vectors) ↔
      Realize E ![v product, v scalars, v vectors] (cartesian 0 1 2) :=
    (realize_cartesian E v product scalars vectors).trans
      (realize_cartesian E ![v product, v scalars, v vectors] 0 1 2).symm
  have mapsEq : Realize E v (mapsTo action product vectors) ↔
      Realize E ![v action, v product, v vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E v action product vectors).trans
      (realize_mapsTo E ![v action, v product, v vectors] 0 1 2).symm
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨(realize_groupTable E v vectors square addOp z).mp a,
      (realize_operationComm E v vectors addOp).mp b, cartEq.mp c, mapsEq.mp d,
      (realize_actionAssoc E v scalars vectors mul action).mp e,
      (realize_actionUnit E v vectors one action).mp f,
      (realize_actionVectorDistrib E v scalars vectors addOp action).mp g,
      (realize_actionScalarDistrib E v scalars vectors add action addOp).mp h⟩
  · intro h
    exact ⟨(realize_groupTable E v vectors square addOp z).mpr h.additiveGroup,
      (realize_operationComm E v vectors addOp).mpr h.addComm, cartEq.mpr h.productCart, mapsEq.mpr h.actionMap,
      (realize_actionAssoc E v scalars vectors mul action).mpr h.actionAssoc,
      (realize_actionUnit E v vectors one action).mpr h.actionUnit,
      (realize_actionVectorDistrib E v scalars vectors addOp action).mpr h.vectorDistrib,
      (realize_actionScalarDistrib E v scalars vectors add action addOp).mpr h.scalarDistrib⟩

def finiteFunctions {n : ℕ} (domain scalars zero vectors : Fin n) : Formula n :=
  rename ![domain, scalars, zero, vectors] (.all ((Formula.mem 4 3).iff
    ((mapsTo 4 0 1).conj (finitelySupported 0 2 4))) : Formula 4)

theorem realize_finiteFunctions {n : ℕ} (v : Fin n → M) (domain scalars zero vectors : Fin n) :
    Realize E v (finiteFunctions domain scalars zero vectors) ↔
      ∀ f, E f (v vectors) ↔ Realize E ![f, v domain, v scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E (v domain) (v zero) f support := by
  rw [finiteFunctions, realize_rename]
  have env : v ∘ ![domain, scalars, zero, vectors] = ![v domain, v scalars, v zero, v vectors] := by
    funext i
    fin_cases i <;> rfl
  rw [env]
  change (∀ f, (E f (v vectors) →
    (Realize E (Fin.snoc ![v domain, v scalars, v zero, v vectors] f) (mapsTo 4 0 1) ∧
     Realize E (Fin.snoc ![v domain, v scalars, v zero, v vectors] f) (finitelySupported 0 2 4))) ∧
    ((Realize E (Fin.snoc ![v domain, v scalars, v zero, v vectors] f) (mapsTo 4 0 1) ∧
     Realize E (Fin.snoc ![v domain, v scalars, v zero, v vectors] f) (finitelySupported 0 2 4)) → E f (v vectors))) ↔ _
  have mapAt (f : M) : Realize E (Fin.snoc ![v domain, v scalars, v zero, v vectors] f) (mapsTo 4 0 1) ↔
      Realize E ![f, v domain, v scalars] (mapsTo 0 1 2) := by
    simpa [Fin.snoc, Fin.castLT, Fin.castPred] using
      ((realize_mapsTo E (Fin.snoc ![v domain, v scalars, v zero, v vectors] f) 4 0 1).trans
        (realize_mapsTo E ![f, v domain, v scalars] 0 1 2).symm)
  have supportAt (f : M) : Realize E (Fin.snoc ![v domain, v scalars, v zero, v vectors] f)
      (finitelySupported 0 2 4) ↔ ∃ support, Realize E ![support] finiteFormula ∧
        SupportSpec E (v domain) (v zero) f support := by
    simpa [Fin.snoc, Fin.castLT, Fin.castPred] using
      (realize_finitelySupported E (Fin.snoc ![v domain, v scalars, v zero, v vectors] f) 0 2 4)
  simp only [mapAt, supportAt, iff_def]

end OAI.PartitionConsistency.InternalAlgebraFormulas

end

/- InternalVectorSpaceExistence · Frederico Cançado, CC BY 4.0. -/
section

/-!
# First-order existence of finitely supported vector spaces

This sentence states that every set of coordinates and every scalar table
satisfying the displayed scalar laws admit the corresponding finitely
supported function vector space.
-/

namespace OAI.PartitionConsistency.InternalVectorSpaceExistence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalFunctionVectorSpace InternalAlgebraFormulas

variable {M : Type*} (E : M → M → Prop)

def finiteVectorExists : Formula 7 :=
  .ex (.ex (.ex (.ex (.ex (.ex
    ((vectorSpaceTable 1 3 4 5 6 7 8 9 10 11 12).conj (finiteFunctions 0 1 5 7)))))))

theorem realize_finiteVectorExists (domain scalars scalarSquare add mul zero one : M) :
    Realize E ![domain, scalars, scalarSquare, add, mul, zero, one] finiteVectorExists ↔
      ∃ vectors square addOp z product action,
        VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
        (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
          ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) := by
  simp [finiteVectorExists, Realize, realize_vectorSpaceTable, realize_finiteFunctions]

def finiteVectorSpacesExist : Sentence :=
  .all (.all (.all (.all (.all (.all (.all
    ((scalarLaws 1 2 3 4 5 6).imp finiteVectorExists)))))))

theorem realize_finiteVectorSpacesExist (model : Models E ZF) :
    Realize E Fin.elim0 finiteVectorSpacesExist := by
  simp only [finiteVectorSpacesExist, Realize]
  intro domain scalars square add mul zero one h
  let env : Fin 7 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc Fin.elim0 domain) scalars) square) add) mul) zero) one
  have envEq : env = ![domain, scalars, square, add, mul, zero, one] := by
    funext i
    fin_cases i <;> rfl
  change Realize E env (scalarLaws 1 2 3 4 5 6) at h
  change Realize E env finiteVectorExists
  rw [envEq] at h ⊢
  have laws : ScalarLaws E scalars square add mul zero one :=
    (realize_scalarLaws E ![domain, scalars, square, add, mul, zero, one] 1 2 3 4 5 6).mp h
  have proof := exists_finiteSupportVectorSpace E model (domain := domain) laws
  exact (realize_finiteVectorExists E domain scalars square add mul zero one).mpr proof

/-- A finite first-order ZF derivation of the existence sentence. -/
theorem derives_finiteVectorSpacesExist :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 finiteVectorSpacesExist) := by
  classical
  let sentence := finiteVectorSpacesExist
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_finiteVectorSpacesExist member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalVectorSpaceExistence

end

/- InternalFields · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal fields and finitely supported vector spaces

The predicate includes an additive abelian group, a commutative associative
multiplication with identity, both distributive laws, distinct zero and one,
and multiplicative inverses for all nonzero scalars.
-/

namespace OAI.PartitionConsistency.InternalFields

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalFunctionVectorSpace InternalAlgebraFormulas InternalVectorSpaceExistence
open InternalWordFold

variable {M : Type*} (E : M → M → Prop)

structure FieldTable (scalars square add mul zero one : M) : Prop where
  scalarLaws : ScalarLaws E scalars square add mul zero one
  distinct : zero ≠ one
  mulComm : ∀ a b l r, E a scalars → E b scalars →
    StepValue E mul a b l → StepValue E mul b a r → l = r
  inverse : ∀ a, E a scalars → a ≠ zero → ∃ b, E b scalars ∧ StepValue E mul a b one

def nonzeroInverse {n : ℕ} (scalars mul zero one : Fin n) : Formula n :=
  rename ![scalars, mul, zero, one] (.all ((Formula.mem 4 0).imp
    (((Formula.equal 4 2).neg).imp (.ex ((Formula.mem 5 0).conj (stepValue 1 4 5 3))))) : Formula 4)

theorem realize_nonzeroInverse {n : ℕ} (v : Fin n → M) (scalars mul zero one : Fin n) :
    Realize E v (nonzeroInverse scalars mul zero one) ↔
      ∀ a, E a (v scalars) → a ≠ v zero → ∃ b, E b (v scalars) ∧ StepValue E (v mul) a b (v one) := by
  simp [nonzeroInverse, Realize, realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

def fieldTable {n : ℕ} (scalars square add mul zero one : Fin n) : Formula n :=
  (scalarLaws scalars square add mul zero one).conj (((Formula.equal zero one).neg).conj
    ((operationComm scalars mul).conj (nonzeroInverse scalars mul zero one)))

theorem realize_fieldTable {n : ℕ} (v : Fin n → M) (scalars square add mul zero one : Fin n) :
    Realize E v (fieldTable scalars square add mul zero one) ↔
      FieldTable E (v scalars) (v square) (v add) (v mul) (v zero) (v one) := by
  change (Realize E v (scalarLaws scalars square add mul zero one) ∧ v zero ≠ v one ∧
    Realize E v (operationComm scalars mul) ∧ Realize E v (nonzeroInverse scalars mul zero one)) ↔ _
  constructor
  · rintro ⟨laws, distinct, comm, inv⟩
    exact ⟨(realize_scalarLaws E v scalars square add mul zero one).mp laws, distinct,
      (realize_operationComm E v scalars mul).mp comm, (realize_nonzeroInverse E v scalars mul zero one).mp inv⟩
  · intro f
    exact ⟨(realize_scalarLaws E v scalars square add mul zero one).mpr f.scalarLaws, f.distinct,
      (realize_operationComm E v scalars mul).mpr f.mulComm,
      (realize_nonzeroInverse E v scalars mul zero one).mpr f.inverse⟩

/-- Every internally presented field supplies the finitely supported function
vector space on any internal set of coordinates. -/
theorem field_finiteVectorSpace (model : Models E ZF)
    {domain scalars square add mul zero one : M}
    (field : FieldTable E scalars square add mul zero one) :
    Realize E ![domain, scalars, square, add, mul, zero, one] finiteVectorExists := by
  exact (realize_finiteVectorExists E domain scalars square add mul zero one).mpr
    (exists_finiteSupportVectorSpace E model (domain := domain) field.scalarLaws)

def fieldVectorSpacesExist : Sentence :=
  .all (.all (.all (.all (.all (.all (.all
    ((fieldTable 1 2 3 4 5 6).imp finiteVectorExists)))))))

theorem realize_fieldVectorSpacesExist (model : Models E ZF) :
    Realize E Fin.elim0 fieldVectorSpacesExist := by
  simp only [fieldVectorSpacesExist, Realize]
  intro domain scalars square add mul zero one h
  let env : Fin 7 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
    (Fin.snoc (Fin.snoc Fin.elim0 domain) scalars) square) add) mul) zero) one
  have envEq : env = ![domain, scalars, square, add, mul, zero, one] := by
    funext i
    fin_cases i <;> rfl
  change Realize E env (fieldTable 1 2 3 4 5 6) at h
  change Realize E env finiteVectorExists
  rw [envEq] at h ⊢
  exact field_finiteVectorSpace E model
    ((realize_fieldTable E ![domain, scalars, square, add, mul, zero, one] 1 2 3 4 5 6).mp h)

/-- A finite first-order ZF derivation of the field-specialized existence sentence. -/
theorem derives_fieldVectorSpacesExist :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 fieldVectorSpacesExist) := by
  classical
  let sentence := fieldVectorSpacesExist
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_fieldVectorSpacesExist member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalFields

end

/- InternalZeroWordFold · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Zero-valued internal word folds

An internally finite word whose letters are all the additive identity folds
to that identity. This is an ingredient for proving locality of weighted
block sums; it does not yet establish permutation invariance or construct a
sum indexed by an unordered finite set.
-/

namespace OAI.PartitionConsistency.InternalZeroWordFold

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws
open InternalGroupTable
open InternalFields InternalFunctionSpaces

variable {M : Type*} (E : M → M → Prop)

def zeroWord : Formula 2 := .ex (.ex ((orderedPair 1 2 3).conj
  (.all (.all ((edge 3 4 5).imp (Formula.equal 5 0))))))

theorem realize_zeroWord (zero code : M) :
    Realize E (Fin.snoc ![zero] code) zeroWord ↔
      ∃ n word, OrderedPairSpec E code n word ∧ ∀ i a, EdgeSpec E word i a → a = zero := by
  simp [zeroWord, Realize, realize_orderedPair, realize_edge]

def zeroFoldClaim : Formula 5 := (wordCode 0 1 4).conj
  ((rename ![3, 4] zeroWord).imp (wordFold 0 1 2 1 3 4 3))

private theorem realize_zeroFoldClaim (w carrier op zero code : M) :
    Realize E (Fin.snoc ![w, carrier, op, zero] code) zeroFoldClaim ↔
      Realize E ![w, carrier, code] (wordCode 0 1 2) ∧
      (Realize E (Fin.snoc ![zero] code) zeroWord → WordFold E w carrier op carrier zero code zero) := by
  let env : Fin 5 → M := Fin.snoc ![w, carrier, op, zero] code
  have zenv : env ∘ ![3, 4] = Fin.snoc ![zero] code := by
    funext i; fin_cases i <;> rfl
  have codeEq : Realize E env (wordCode 0 1 4) ↔ Realize E ![w, carrier, code] (wordCode 0 1 2) := by
    simpa [env] using (realize_wordCode E env 0 1 4).trans (realize_wordCode E ![w, carrier, code] 0 1 2).symm
  have foldEq : Realize E env (wordFold 0 1 2 1 3 4 3) ↔ WordFold E w carrier op carrier zero code zero := by
    simpa [env] using realize_wordFold E env 0 1 2 1 3 4 3
  change (Realize E env (wordCode 0 1 4) ∧
    (Realize E env (rename ![3, 4] zeroWord) → Realize E env (wordFold 0 1 2 1 3 4 3))) ↔ _
  rw [realize_rename, zenv, codeEq, foldEq]


/-- A word of additive zeros has zero fold in every ZF model. -/
theorem wordFold_zeroLetters (model : Models E ZF) {w carrier square op zero code : M}
    (hOmega : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (hCode : Realize E ![w, carrier, code] (wordCode 0 1 2))
    (allZero : Realize E (Fin.snoc ![zero] code) zeroWord) :
    WordFold E w carrier op carrier zero code zero := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  let params : Fin 4 → M := ![w, carrier, op, zero]
  have claim := word_induction E model hOmega zeroFoldClaim params (by
    intro len wordCodeValue graph hn empty pair maps
    apply (realize_zeroFoldClaim E w carrier op zero wordCodeValue).mpr
    have codeSpec := (realize_wordCode E ![w, carrier, wordCodeValue] 0 1 2).mpr ⟨len, hn, graph, maps, pair⟩
    refine ⟨codeSpec, fun _ => ?_⟩
    obtain ⟨result, ⟨_, fold⟩, _⟩ := existsUnique_wordFold E model hOmega cart group.2.2.1 group.1 codeSpec
    have fold' : WordFold E w carrier op carrier zero wordCodeValue result := by
      simpa using (realize_wordFold E ![w, carrier, op, carrier, zero, wordCodeValue, result] 0 1 2 3 4 5 6).mp fold
    have equal := wordFold_empty_value E empty pair fold'
    exact equal ▸ fold') (by
    intro before letter after letterIn appended ih
    obtain ⟨beforeCode, beforeZeroFold⟩ := (realize_zeroFoldClaim E w carrier op zero before).mp ih
    obtain ⟨n, f, k, g, canonical, beforePair, hn, fMap, next, hk, afterPair, gMap, canonicalCode, gEdges⟩ :=
      append_wordCode E model hOmega beforeCode letterIn
    have canonicalAppend : Realize E ![before, letter, canonical] (wordAppend 0 1 2) :=
      (realize_wordAppend E ![before, letter, canonical] 0 1 2).mpr
        ⟨n, f, k, g, beforePair, next, afterPair, ((realize_mapsTo E ![g, k, carrier] 0 1 2).mp gMap).1, gEdges⟩
    obtain ⟨u, _, uniqueAppend⟩ := existsUnique_wordAppend E model hOmega beforeCode letterIn
    have same : after = canonical := (uniqueAppend after appended).trans (uniqueAppend canonical canonicalAppend).symm
    have afterCode : Realize E ![w, carrier, after] (wordCode 0 1 2) := same.symm ▸ canonicalCode
    refine (realize_zeroFoldClaim E w carrier op zero after).mpr ⟨afterCode, ?_⟩
    intro afterZeros
    obtain ⟨len, word, next, later, beforePair, succ, afterPair, _, edges⟩ :=
      (realize_wordAppend E ![before, letter, after] 0 1 2).mp appended
    obtain ⟨len', later', zerosPair, zeros⟩ := (realize_zeroWord E zero after).mp afterZeros
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E afterPair zerosPair
    have letterZero : letter = zero := zeros len letter ((edges len letter).mpr (.inr ⟨rfl, rfl⟩))
    obtain ⟨beforeLen, beforeLenIn, beforeGraph, beforeMaps, beforeCodePair⟩ :=
      (realize_wordCode E ![w, carrier, before] 0 1 2).mp beforeCode
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E beforePair beforeCodePair
    have beforeGraph := ((realize_mapsTo E ![word, len, carrier] 0 1 2).mp beforeMaps).1
    have beforeZeros : Realize E (Fin.snoc ![zero] before) zeroWord :=
      (realize_zeroWord E zero before).mpr ⟨len, word, beforePair, fun i a edge =>
        zeros i a ((edges i a).mpr (.inl ⟨edge_mem_domain E beforeGraph edge, edge⟩))⟩
    have beforeFold := beforeZeroFold beforeZeros
    obtain ⟨result, ⟨resultIn, afterFold⟩, _⟩ := existsUnique_wordFold E model hOmega cart group.2.2.1 group.1 afterCode
    have afterFold' : WordFold E w carrier op carrier zero after result := by
      simpa using (realize_wordFold E ![w, carrier, op, carrier, zero, after, result] 0 1 2 3 4 5 6).mp afterFold
    have nextStep := wordFold_append_value E model hOmega cart group.2.2.1 group.1 appended beforeFold afterFold'
    have zeroStep : StepValue E op zero zero zero := (group.2.2.2.2.1 zero group.1).1
    obtain ⟨out, ⟨_, _⟩, unique⟩ := existsUnique_stepValue E model cart group.2.2.1 group.1 group.1
    subst letter
    have equal : result = zero := (unique result ⟨resultIn, nextStep⟩).trans (unique zero ⟨group.1, zeroStep⟩).symm
    exact equal ▸ afterFold')
  exact ((realize_zeroFoldClaim E w carrier op zero code).mp (claim code hCode)).2 allZero

/-- Every value of an internal word fold belongs to its state set. -/
theorem wordFold_result_mem {w alphabet op states initial code result : M}
    (fold : WordFold E w alphabet op states initial code result) : E result states := by
  obtain ⟨n, word, trace, ⟨_, _, d, _, _, _, _, traceMap, _, _⟩, _, edge⟩ := fold
  have maps := (realize_mapsTo E ![trace, d, states] 0 1 2).mp traceMap
  exact maps.2 n result (edge_mem_domain E maps.1 edge) edge

/-- If a weighted finite word has nonzero sum, one of its block coordinates
belongs to the source support. The word may enumerate the block in any order;
permutation invariance of nonzero sums is not claimed here. -/
theorem weightedFold_nonzero_meetsSupport (model : Models E ZF)
    {w scalars square add mul zero one domain block source support weights n enumeration word code result : M}
    (hOmega : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (hn : E n w)
    (wordMap : Realize E ![word, n, scalars] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (weightMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (supportSpec : SupportSpec E domain zero source support)
    (terms : ∀ i, E i n → ∃ c coefficient weight term,
      E c domain ∧ E c block ∧ EdgeSpec E enumeration i c ∧ EdgeSpec E source c coefficient ∧
      EdgeSpec E weights c weight ∧ EdgeSpec E word i term ∧ StepValue E mul weight coefficient term)
    (fold : WordFold E w scalars add scalars zero code result)
    (nonzero : result ≠ zero) : ∃ c, E c block ∧ E c support := by
  classical
  by_contra noMeet
  have wordGraph := ((realize_mapsTo E ![word, n, scalars] 0 1 2).mp wordMap).1
  have weight := (realize_mapsTo E ![weights, domain, scalars] 0 1 2).mp weightMap
  have scalarCart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have zeros : Realize E (Fin.snoc ![zero] code) zeroWord := by
    apply (realize_zeroWord E zero code).mpr
    refine ⟨n, word, pair, ?_⟩
    intro i a edge
    have hi := edge_mem_domain E wordGraph edge
    obtain ⟨c, coefficient, weightValue, term, cIn, cBlock, enum, sourceEdge, weightEdge, wordEdge, product⟩ := terms i hi
    have coefficientZero : coefficient = zero := by
      by_contra h
      exact noMeet ⟨c, cBlock, (supportSpec c).mpr ⟨cIn, coefficient, sourceEdge, h⟩⟩
    subst coefficient
    have weightIn := weight.2 c weightValue cIn weightEdge
    have termIn := ((realize_mapsTo E ![word, n, scalars] 0 1 2).mp wordMap).2 i term hi wordEdge
    obtain ⟨_, _, uniqueWord⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordGraph).2 i hi
    have sameWord := (uniqueWord a edge).trans (uniqueWord term wordEdge).symm
    obtain ⟨out, _, uniqueMul⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap weightIn field.scalarLaws.addGroup.1
    have termZero := (uniqueMul term ⟨termIn, product⟩).trans
      (uniqueMul zero ⟨field.scalarLaws.addGroup.1, field.scalarLaws.zeroAbsorbs weightValue weightIn⟩).symm
    exact sameWord.trans termZero
  have hCode := (realize_wordCode E ![w, scalars, code] 0 1 2).mpr ⟨n, hn, word, wordMap, pair⟩
  have zeroFold := wordFold_zeroLetters E model hOmega field.scalarLaws.addGroup hCode zeros
  obtain ⟨out, _, unique⟩ := existsUnique_wordFold E model hOmega scalarCart
    field.scalarLaws.addGroup.2.2.1 field.scalarLaws.addGroup.1 hCode
  have eq := (unique result ⟨wordFold_result_mem E fold,
    (realize_wordFold E ![w, scalars, add, scalars, zero, code, result] 0 1 2 3 4 5 6).mpr fold⟩).trans
    (unique zero ⟨field.scalarLaws.addGroup.1,
      (realize_wordFold E ![w, scalars, add, scalars, zero, code, zero] 0 1 2 3 4 5 6).mpr zeroFold⟩).symm
  exact nonzero eq

end OAI.PartitionConsistency.InternalZeroWordFold

end

/- InternalWordEvaluationLaws · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Evaluation respects internal cancellation

An internal fold whose letter actions undo each other at inverse letters
factors through reduction. This uses cancellation congruence for definable
relations and therefore applies to the model's own words of internal length.
-/

namespace OAI.PartitionConsistency.InternalWordEvaluationLaws

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalWordCodes InternalWordOperations InternalWordFold InternalWordFoldLaws
open InternalWordMonoid InternalRewriteCongruence InternalWordReduction

variable {M : Type*} (E : M → M → Prop)

/-- Two internal words have a common evaluation. -/
def sameWordFold {n : ℕ} (w alphabet op states initial x y : Fin n) : Formula n :=
  rename ![w, alphabet, op, states, initial, x, y]
    (.ex ((wordFold 0 1 2 3 4 5 7).conj (wordFold 0 1 2 3 4 6 7)) : Formula 7)

theorem realize_sameWordFold {n : ℕ} (v : Fin n → M) (w alphabet op states initial x y : Fin n) :
    Realize E v (sameWordFold w alphabet op states initial x y) ↔
      ∃ r, WordFold E (v w) (v alphabet) (v op) (v states) (v initial) (v x) r ∧
        WordFold E (v w) (v alphabet) (v op) (v states) (v initial) (v y) r := by
  simp [sameWordFold, Realize, realize_wordFold, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- A definable word evaluation for which inverse letters cancel has the
same value on any two words with equal reductions. -/
theorem wordFold_respects_reductionEqual (model : Models E ZF)
    {w alphabet words inverse product op states initial x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2)) (initialMem : E initial states)
    (undo : ∀ s a b t u, E s states → E a alphabet → E b alphabet → EdgeSpec E inverse a b →
      StepValue E op s a t → StepValue E op t b u → u = s)
    (related : ReductionEqual E w alphabet words inverse x y) :
    ∃ value, WordFold E w alphabet op states initial x value ∧
      WordFold E w alphabet op states initial y value := by
  let eval := WordFold E w alphabet op states initial
  have code := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have value (z : M) (hz : E z words) : ∃! t, eval z t := by
    obtain ⟨t, ⟨_, fold⟩, unique⟩ := existsUnique_wordFold E model omegaSpec cart maps initialMem ((code z).mp hz)
    have meaning (s : M) := realize_wordFold E ![w, alphabet, op, states, initial, z, s] 0 1 2 3 4 5 6
    exact ⟨t, (meaning t).mp fold, fun s h => unique s ⟨wordFold_mem E h, (meaning s).mpr h⟩⟩
  have move {z a out r s : M} (append : Realize E ![z, a, out] (wordAppend 0 1 2))
      (hPrior : eval z r) (hLater : eval out s) : StepValue E op r a s :=
    wordFold_append_value E model omegaSpec cart maps initialMem append hPrior hLater
  have member {z r : M} (he : eval z r) : E r states := wordFold_mem E he
  have unique {z r s : M} (hPrior : eval z r) (hLater : eval z s) : r = s := by
    have fold := hPrior
    obtain ⟨_, _, _, run, _, _⟩ := fold
    obtain ⟨n, f, _, hn, pair, word, _⟩ := run
    have hz := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec z).mpr
      ((realize_wordCode E ![w, alphabet, z] 0 1 2).mpr ⟨n, hn, f, word, pair⟩)
    obtain ⟨_, _, uniq⟩ := value z hz
    exact (uniq r hPrior).trans (uniq s hLater).symm
  let R (z z' : M) := ∃ r, eval z r ∧ eval z' r
  have closed : RewriteClosed E words alphabet inverse R := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨r, he, _⟩ := value z hz
      exact ⟨r, he, he⟩
    · rintro _ _ ⟨r, h, h'⟩
      exact ⟨r, h', h⟩
    · rintro _ _ _ ⟨r, h₁, h₂⟩ ⟨s, h₃, h₄⟩
      exact ⟨r, h₁, unique h₃ h₂ ▸ h₄⟩
    · rintro z z' a out out' hz hz' ha append append' ⟨r, he, he'⟩
      obtain ⟨s, hs, _⟩ := value out (wordAppend_mem E model omegaSpec wordsSpec hz ha append)
      obtain ⟨t, ht, _⟩ := value out' (wordAppend_mem E model omegaSpec wordsSpec hz' ha append')
      obtain ⟨_, _, uniq⟩ := existsUnique_stepValue E model cart maps (member he) ha
      have same := (uniq s ⟨member hs, move append he hs⟩).trans (uniq t ⟨member ht, move append' he' ht⟩).symm
      exact ⟨s, hs, same.symm ▸ ht⟩
    · intro z a b mid out hz ha hb opposite append append'
      obtain ⟨s, hs, _⟩ := value z hz
      have midMem := wordAppend_mem E model omegaSpec wordsSpec hz ha append
      obtain ⟨t, ht, _⟩ := value mid midMem
      obtain ⟨u, hu, _⟩ := value out (wordAppend_mem E model omegaSpec wordsSpec midMem hb append')
      exact ⟨s, hs, undo s a b t u (member hs) ha hb opposite (move append hs ht) (move append' ht hu) ▸ hu⟩
  let φ : Formula 7 := sameWordFold 0 1 2 3 4 5 6
  let params : Fin 5 → M := ![w, alphabet, op, states, initial]
  have meaning (a b : M) : R a b ↔ Realize E (Fin.snoc (Fin.snoc params a) b) φ :=
    (realize_sameWordFold E (Fin.snoc (Fin.snoc params a) b) 0 1 2 3 4 5 6).symm
  exact (meaning x y).mpr (rewriteClosed_contains_reductionEqual E model omegaSpec wordsSpec φ params
    (closed.congr E meaning) related)

end OAI.PartitionConsistency.InternalWordEvaluationLaws

end

/- InternalGroupWordEvaluation · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal evaluation in a group

A graph of signed-letter values in an internal group gives a definable
transition by right multiplication. When the assigned values of inverse
letters multiply to the identity, the resulting evaluation graph is constant
on cancellation classes.
-/

namespace OAI.PartitionConsistency.InternalGroupWordEvaluation

open Formula SetLanguage InternalGraphs InternalSlices InternalSetOperations InternalAntichains
open InternalGroupTable InternalWordCodes InternalWordFold InternalWordMonoid
open InternalRewriteCongruence InternalWordEvaluationLaws

variable {M : Type*} (E : M → M → Prop)

def actionValue : Formula 4 :=
  .ex (.ex (.ex ((orderedPair 2 4 5).conj ((edge 1 5 6).conj (stepValue 0 4 6 3)))))

private theorem realize_actionValue (op values pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![op, values] pair) result) actionValue ↔
      ∃ state letter v, OrderedPairSpec E pair state letter ∧ EdgeSpec E values letter v ∧
        StepValue E op state v result := by
  simp [actionValue, Realize, realize_orderedPair, realize_edge, realize_stepValue]

/-- Right multiplication by the supplied letter values is an internal table. -/
theorem exists_groupLetterAction (model : Models E ZF)
    {alphabet values carrier square op unit : M}
    (group : GroupTable E carrier square op unit)
    (assigned : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2)) :
    ∃ product action, Realize E ![product, carrier, alphabet] (cartesian 0 1 2) ∧
      Realize E ![action, product, carrier] (mapsTo 0 1 2) ∧
      ∀ state letter result, StepValue E action state letter result ↔
        E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧
          StepValue E op state v result := by
  obtain ⟨product, cart⟩ := exists_cartesian E model carrier alphabet
  have ps := (realize_cartesian E ![product, carrier, alphabet] 0 1 2).mp cart
  have atLetter := (realize_mapsTo E ![values, alphabet, carrier] 0 1 2).mp assigned
  have squareSpec := (realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1
  have cartSquare : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E _ 0 1 2).mpr squareSpec
  have resultMem {a v t : M} (ha : E a carrier) (hv : E v carrier) (step : StepValue E op a v t) :
      E t carrier := by
    obtain ⟨pair, ordered, edge⟩ := step
    have pairMem := (squareSpec pair).mpr ⟨a, v, ha, hv, ordered⟩
    exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1).2 pair t pairMem edge
  have right_unique (a v : M) (ha : E a carrier) (hv : E v carrier) :
      ∃! y, StepValue E op a v y := by
    obtain ⟨y, ⟨_, step⟩, unique⟩ := existsUnique_stepValue E model cartSquare group.2.2.1 ha hv
    exact ⟨y, step, fun t ht => unique t ⟨resultMem ha hv ht, ht⟩⟩
  have unique (pair : M) (hp : E pair product) :
      ∃! t, Realize E (Fin.snoc (Fin.snoc ![op, values] pair) t) actionValue := by
    obtain ⟨s, a, hs, ha, ordered⟩ := (ps pair).mp hp
    obtain ⟨v, hv, vUnique⟩ := ((realize_functionOn E ![values, alphabet] 0 1).mp atLetter.1).2 a ha
    obtain ⟨t, action, tUnique⟩ := right_unique s v hs (atLetter.2 a v ha hv)
    refine ⟨t, (realize_actionValue E op values pair t).mpr ⟨s, a, v, ordered, hv, action⟩, ?_⟩
    intro u hu
    obtain ⟨s', a', v', pair', otherValue, otherAction⟩ := (realize_actionValue E op values pair u).mp hu
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered pair'
    exact tUnique u (vUnique v' otherValue ▸ otherAction)
  obtain ⟨action, onProduct, edges⟩ := exists_functionGraph E model actionValue ![op, values] product unique
  have facts (p t : M) : EdgeSpec E action p t ↔ E p product ∧
      ∃ s a v, OrderedPairSpec E p s a ∧ EdgeSpec E values a v ∧ StepValue E op s v t :=
    ((realize_edge E ![action, p, t] 0 1 2).symm.trans (edges p t)).trans
      (and_congr_right fun _ => realize_actionValue E op values p t)
  refine ⟨product, action, cart, (realize_mapsTo E ![action, product, carrier] 0 1 2).mpr ⟨onProduct, ?_⟩, ?_⟩
  · intro p t hp edge
    obtain ⟨s, a, v, ordered, hv, hStep⟩ := ((facts p t).mp edge).2
    obtain ⟨s', a', hs, ha, ordered'⟩ := (ps p).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered'
    exact resultMem hs (atLetter.2 a v ha hv) hStep
  · intro s a t
    constructor
    · rintro ⟨p, hp, edge⟩
      obtain ⟨hpMem, s', a', v, hp', hValue, hStep⟩ := (facts p t).mp edge
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E hp hp'
      obtain ⟨s', a', hs, ha, hp'⟩ := (ps p).mp hpMem
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E hp hp'
      exact ⟨hs, ha, v, hValue, hStep⟩
    · rintro ⟨hs, ha, v, hValue, hStep⟩
      obtain ⟨p, hp⟩ := orderedPair_exists E model s a
      exact ⟨p, hp, (facts p t).mpr ⟨(ps p).mpr ⟨s, a, hs, ha, hp⟩, s, a, v, hp, hValue, hStep⟩⟩

/-- Right multiplication by the values of successive inverse letters cancels. -/
theorem groupLetterAction_undo
    {alphabet inverse values action carrier square op unit : M}
    (group : GroupTable E carrier square op unit)
    (assigned : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (oppositeValues : ∀ a b x y, EdgeSpec E inverse a b → EdgeSpec E values a x →
      EdgeSpec E values b y → StepValue E op x y unit)
    (step : ∀ s a t, StepValue E action s a t ↔
      E s carrier ∧ E a alphabet ∧ ∃ v, EdgeSpec E values a v ∧ StepValue E op s v t)
    (s a b t u : M) (hs : E s carrier) (ha : E a alphabet) (hb : E b alphabet)
    (opposite : EdgeSpec E inverse a b) (hPrior : StepValue E action s a t)
    (hLater : StepValue E action t b u) : u = s := by
  have letterMem := (realize_mapsTo E ![values, alphabet, carrier] 0 1 2).mp assigned
  obtain ⟨_, _, x, hx, hSX⟩ := (step s a t).mp hPrior
  obtain ⟨_, _, y, hy, hTY⟩ := (step t b u).mp hLater
  exact group.2.2.2.1 s x y t unit u s hs (letterMem.2 a x ha hx) (letterMem.2 b y hb hy)
    hSX (oppositeValues a b x y opposite hx hy) hTY (group.2.2.2.2.1 s hs).2

/-- The internal word-evaluation graph into a group identifies equal
reductions, for any internal inverse-compatible assignment of letter values. -/
theorem exists_cancellation_invariant_group_evaluation (model : Models E ZF)
    {w alphabet words inverse values carrier square op unit : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op unit)
    (assigned : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (oppositeValues : ∀ a b x y, EdgeSpec E inverse a b → EdgeSpec E values a x →
      EdgeSpec E values b y → StepValue E op x y unit) :
    ∃ graph, Realize E ![graph, words, carrier] (mapsTo 0 1 2) ∧
      ∀ u v, ReductionEqual E w alphabet words inverse u v →
        ∃ z, EdgeSpec E graph u z ∧ EdgeSpec E graph v z := by
  obtain ⟨product, action, cart, maps, step⟩ := exists_groupLetterAction E model group assigned
  obtain ⟨graph, evalMaps, eval⟩ := exists_wordFoldGraph E model omegaSpec cart maps group.1 wordsSpec
  have undo := groupLetterAction_undo E group assigned oppositeValues step
  refine ⟨graph, evalMaps, ?_⟩
  intro u v related
  obtain ⟨z, hu, hv⟩ := wordFold_respects_reductionEqual E model omegaSpec wordsSpec cart maps group.1 undo related
  exact ⟨z, (eval u z).mpr ⟨related.1, wordFold_mem E hu, hu⟩,
    (eval v z).mpr ⟨related.2.1, wordFold_mem E hv, hv⟩⟩

end OAI.PartitionConsistency.InternalGroupWordEvaluation

end

/- InternalGroupEvaluationProduct · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal word evaluation preserves concatenation

For a supplied letter assignment into a group table, the internal fold on
a concatenation is the product of the two folds. The induction is on word
codes inside the ZF model.
-/

namespace OAI.PartitionConsistency.InternalGroupEvaluationProduct

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalGroupTable InternalWordCodes InternalWordOperations InternalWordInduction
open InternalWordFold InternalWordFoldLaws InternalWordConcatenation InternalWordReduction
open InternalWordMonoid InternalGroupWordEvaluation

variable {M : Type*} (E : M → M → Prop)

def concatEvaluates : Formula 10 :=
  (Formula.mem 9 2).conj
    (.all (.all (.all ((wordConcatenation 0 1 2 3 9 10).imp
      ((wordFold 0 1 5 6 7 9 11).imp ((wordFold 0 1 5 6 7 10 12).imp (stepValue 8 4 11 12)))))))

private theorem realize_concatEvaluates
    (w alphabet words left leftValue action carrier unit op right : M) :
    Realize E (Fin.snoc ![w, alphabet, words, left, leftValue, action, carrier, unit, op] right)
      concatEvaluates ↔ E right words ∧ ∀ result v r,
        WordConcatenation E w alphabet words left right result →
        WordFold E w alphabet action carrier unit right v →
        WordFold E w alphabet action carrier unit result r →
        StepValue E op leftValue v r := by
  simp [concatEvaluates, Realize, realize_wordConcatenation, realize_wordFold, realize_stepValue]

theorem wordFold_group_concat (model : Models E ZF)
    {w alphabet words product action values carrier square op unit left leftValue right result v r : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op unit)
    (letters : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (cart : Realize E ![product, carrier, alphabet] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ s a t, StepValue E action s a t ↔
      E s carrier ∧ E a alphabet ∧ ∃ v, EdgeSpec E values a v ∧ StepValue E op s v t)
    (leftMem : E left words) (rightMem : E right words)
    (leftFold : WordFold E w alphabet action carrier unit left leftValue)
    (concat : WordConcatenation E w alphabet words left right result)
    (rightFold : WordFold E w alphabet action carrier unit right v)
    (resultFold : WordFold E w alphabet action carrier unit result r) :
    StepValue E op leftValue v r := by
  have letterMap := (realize_mapsTo E ![values, alphabet, carrier] 0 1 2).mp letters
  have letterFunction := (realize_functionOn E ![values, alphabet] 0 1).mp letterMap.1
  have cartSquare : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E _ 0 1 2).mpr ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  let eval := WordFold E w alphabet action carrier unit
  have existsValue (z : M) (hz : E z words) : ∃! t, eval z t := by
    obtain ⟨t, ⟨_, fold⟩, unique⟩ :=
      existsUnique_wordFold E model omegaSpec cart actionMap group.1 ((codes z).mp hz)
    have meaning (s : M) := realize_wordFold E ![w, alphabet, action, carrier, unit, z, s] 0 1 2 3 4 5 6
    exact ⟨t, (meaning t).mp fold, fun s h => unique s ⟨wordFold_mem E h, (meaning s).mpr h⟩⟩
  let params : Fin 9 → M := ![w, alphabet, words, left, leftValue, action, carrier, unit, op]
  have interpretation (z : M) := realize_concatEvaluates E w alphabet words left leftValue action carrier unit op z
  have allWords := word_induction E model omegaSpec concatEvaluates params (by
    intro len code graph lenMem empty pair maps
    apply (interpretation code).mpr
    refine ⟨(codes code).mpr ((realize_wordCode E ![w, alphabet, code] 0 1 2).mpr
      ⟨len, lenMem, graph, maps, pair⟩), ?_⟩
    intro out codeValue outValue hConcat hCode hOut
    have isEmpty : EmptyWord E w alphabet code := ⟨len, graph, lenMem, empty, pair, maps⟩
    have outEq := wordConcatenation_empty_right_value E isEmpty hConcat
    have valueEq := wordFold_empty_value E empty pair hCode
    subst out
    subst codeValue
    obtain ⟨_, _, unique⟩ := existsValue left leftMem
    have same := (unique leftValue leftFold).trans (unique outValue hOut).symm
    exact same ▸ (group.2.2.2.2.1 leftValue (wordFold_mem E leftFold)).2) (by
    intro before letter after letterMem app prior
    obtain ⟨beforeMem, ih⟩ := (interpretation before).mp prior
    have afterMem := append_mem_wordSet E model omegaSpec wordsSpec beforeMem letterMem app
    apply (interpretation after).mpr
    refine ⟨afterMem, ?_⟩
    intro out afterValue outValue hConcat hAfter hOut
    obtain ⟨partialWord, concatPrior, _⟩ := existsUnique_concatenation E model omegaSpec wordsSpec leftMem beforeMem
    obtain ⟨priorValue, hPrior, _⟩ := existsValue before beforeMem
    obtain ⟨partialValue, hPartial, _⟩ := existsValue partialWord (wordConcatenation_mem E concatPrior)
    have productPrior := ih partialWord priorValue partialValue concatPrior hPrior hPartial
    have appBoth := wordConcatenation_append_step E model omegaSpec leftMem app concatPrior hConcat
    have stepRight := wordFold_append_value E model omegaSpec cart actionMap group.1 app hPrior hAfter
    have stepBoth := wordFold_append_value E model omegaSpec cart actionMap group.1 appBoth hPartial hOut
    obtain ⟨_, _, letterValue, hv, productRight⟩ := (actionStep _ _ _).mp stepRight
    obtain ⟨_, _, otherValue, hv', productBoth⟩ := (actionStep _ _ _).mp stepBoth
    obtain ⟨_, _, single⟩ := letterFunction.2 letter letterMem
    have sameLetterValue := (single otherValue hv').trans (single letterValue hv).symm
    subst otherValue
    have hl := wordFold_mem E leftFold
    have hPriorMem := wordFold_mem E hPrior
    have hLetterValue := letterMap.2 letter letterValue letterMem hv
    obtain ⟨canonical, ⟨_, hCanonical⟩, _⟩ := existsUnique_stepValue E model cartSquare group.2.2.1 hl (wordFold_mem E hAfter)
    have equal := group.2.2.2.1 leftValue priorValue letterValue partialValue afterValue outValue canonical
      hl hPriorMem hLetterValue productPrior productRight productBoth hCanonical
    exact equal.symm ▸ hCanonical)
  exact ((interpretation right).mp (allWords right ((codes right).mp rightMem))).2 result v r concat rightFold resultFold

end OAI.PartitionConsistency.InternalGroupEvaluationProduct

end

/- InternalCommutativeFold · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Local commutation of finite folds

In an internal commutative group, swapping two consecutive final letters
does not change the fold. Equal fold values remain equal after appending the
same letter. Full permutation invariance is a separate obligation.
-/

namespace OAI.PartitionConsistency.InternalCommutativeFold

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordFold InternalWordFoldLaws
open InternalGroupTable InternalZeroWordFold
open InternalWordConcatenation InternalWordMonoid InternalGroupEvaluationProduct InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

/-- Appending the same letter to two words with equal fold values preserves
equality of their folds. -/
theorem wordFold_append_congr (model : Models E ZF)
    {w carrier square op zero before before' letter after after' value left right : M}
    (hOmega : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (letterIn : E letter carrier)
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (append' : Realize E ![before', letter, after'] (wordAppend 0 1 2))
    (beforeFold : WordFold E w carrier op carrier zero before value)
    (beforeFold' : WordFold E w carrier op carrier zero before' value)
    (afterFold : WordFold E w carrier op carrier zero after left)
    (afterFold' : WordFold E w carrier op carrier zero after' right) : left = right := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have leftStep := wordFold_append_value E model hOmega cart group.2.2.1 group.1 append beforeFold afterFold
  have rightStep := wordFold_append_value E model hOmega cart group.2.2.1 group.1 append' beforeFold' afterFold'
  obtain ⟨out, _, unique⟩ := existsUnique_stepValue E model cart group.2.2.1 (wordFold_result_mem E beforeFold) letterIn
  exact (unique left ⟨wordFold_result_mem E afterFold, leftStep⟩).trans
    (unique right ⟨wordFold_result_mem E afterFold', rightStep⟩).symm

/-- Swapping two adjacent final letters preserves the fold in a commutative
internal group. -/
theorem wordFold_swap_lastTwo (model : Models E ZF)
    {w carrier square op zero before a b afterA afterB wordAB wordBA start vA vB resultAB resultBA : M}
    (hOmega : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (ha : E a carrier) (hb : E b carrier)
    (appA : Realize E ![before, a, afterA] (wordAppend 0 1 2))
    (appB : Realize E ![before, b, afterB] (wordAppend 0 1 2))
    (appAB : Realize E ![afterA, b, wordAB] (wordAppend 0 1 2))
    (appBA : Realize E ![afterB, a, wordBA] (wordAppend 0 1 2))
    (foldBefore : WordFold E w carrier op carrier zero before start)
    (foldA : WordFold E w carrier op carrier zero afterA vA)
    (foldB : WordFold E w carrier op carrier zero afterB vB)
    (foldAB : WordFold E w carrier op carrier zero wordAB resultAB)
    (foldBA : WordFold E w carrier op carrier zero wordBA resultBA) : resultAB = resultBA := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have startIn := wordFold_result_mem E foldBefore
  have aStep := wordFold_append_value E model hOmega cart group.2.2.1 group.1 appA foldBefore foldA
  have bStep := wordFold_append_value E model hOmega cart group.2.2.1 group.1 appB foldBefore foldB
  have abStep := wordFold_append_value E model hOmega cart group.2.2.1 group.1 appAB foldA foldAB
  have baStep := wordFold_append_value E model hOmega cart group.2.2.1 group.1 appBA foldB foldBA
  obtain ⟨ab, ⟨abIn, hab⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 ha hb
  obtain ⟨ba, ⟨_, hba⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hb ha
  have same := comm a b ab ba ha hb hab hba
  subst ba
  obtain ⟨combined, ⟨_, hCombined⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 startIn abIn
  have leftEq := group.2.2.2.1 start a b vA ab resultAB combined startIn ha hb aStep hab abStep hCombined
  have rightEq := group.2.2.2.1 start b a vB ab resultBA combined startIn hb ha bStep hba baStep hCombined
  exact leftEq.trans rightEq.symm

/-- Equal group-fold values remain equal after concatenating the same internal
suffix. This works for noncommutative groups as well. -/
theorem wordFold_concat_right_congr (model : Models E ZF)
    {w carrier words square op zero left left' suffix result result' value suffixValue out out' : M}
    (hOmega : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, carrier] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op zero)
    (leftIn : E left words) (left'In : E left' words) (suffixIn : E suffix words)
    (leftFold : WordFold E w carrier op carrier zero left value)
    (leftFold' : WordFold E w carrier op carrier zero left' value)
    (suffixFold : WordFold E w carrier op carrier zero suffix suffixValue)
    (concat : WordConcatenation E w carrier words left suffix result)
    (concat' : WordConcatenation E w carrier words left' suffix result')
    (resultFold : WordFold E w carrier op carrier zero result out)
    (resultFold' : WordFold E w carrier op carrier zero result' out') : out = out' := by
  let identity : Formula 2 := Formula.equal 0 1
  obtain ⟨idGraph, idFunction, idEdges⟩ := exists_functionGraph E model identity Fin.elim0 carrier (by
    intro x _
    exact ⟨x, rfl, fun y h => h.symm⟩)
  have idSpec (x y : M) : EdgeSpec E idGraph x y ↔ E x carrier ∧ x = y := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) identity ↔ x = y := by rfl
    exact (realize_edge E ![idGraph, x, y] 0 1 2).symm.trans
      ((idEdges x y).trans (and_congr_right fun _ => meaning))
  have idMap : Realize E ![idGraph, carrier, carrier] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![idGraph, carrier, carrier] 0 1 2).mpr
      ⟨idFunction, fun x y hx edge => ((idSpec x y).mp edge).2 ▸ hx⟩
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have action (state letter result : M) : StepValue E op state letter result ↔
      E state carrier ∧ E letter carrier ∧ ∃ v, EdgeSpec E idGraph letter v ∧ StepValue E op state v result := by
    constructor
    · intro step
      obtain ⟨pair, pairSpec, pairEdge⟩ := step
      have map := (realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1
      have pairIn := edge_mem_domain E map.1 pairEdge
      obtain ⟨x, y, hx, hy, pair'⟩ := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart pair).mp pairIn
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairSpec pair'
      exact ⟨hx, hy, letter, (idSpec letter letter).mpr ⟨hy, rfl⟩, pair, pairSpec, pairEdge⟩
    · rintro ⟨_, _, v, edge, step⟩
      have eq := ((idSpec letter v).mp edge).2
      exact eq ▸ step
  have leftStep := wordFold_group_concat E model hOmega wordsSpec group idMap cart group.2.2.1 action
    leftIn suffixIn leftFold concat suffixFold resultFold
  have rightStep := wordFold_group_concat E model hOmega wordsSpec group idMap cart group.2.2.1 action
    left'In suffixIn leftFold' concat' suffixFold resultFold'
  obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart group.2.2.1
    (wordFold_result_mem E leftFold) (wordFold_result_mem E suffixFold)
  exact (unique out ⟨wordFold_result_mem E resultFold, leftStep⟩).trans
    (unique out' ⟨wordFold_result_mem E resultFold', rightStep⟩).symm

/-- In a commutative internal group, exchanging two entire finite word blocks
preserves the fold. This does not assume an adjacent-swap chain. -/
theorem wordFold_concat_comm (model : Models E ZF)
    {w carrier words square op zero left right lr rl leftValue rightValue out out' : M}
    (hOmega : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, carrier] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (leftIn : E left words) (rightIn : E right words)
    (leftFold : WordFold E w carrier op carrier zero left leftValue)
    (rightFold : WordFold E w carrier op carrier zero right rightValue)
    (concatLR : WordConcatenation E w carrier words left right lr)
    (concatRL : WordConcatenation E w carrier words right left rl)
    (foldLR : WordFold E w carrier op carrier zero lr out)
    (foldRL : WordFold E w carrier op carrier zero rl out') : out = out' := by
  let identity : Formula 2 := Formula.equal 0 1
  obtain ⟨idGraph, idFunction, idEdges⟩ := exists_functionGraph E model identity Fin.elim0 carrier (by
    intro x _
    exact ⟨x, rfl, fun y h => h.symm⟩)
  have idSpec (x y : M) : EdgeSpec E idGraph x y ↔ E x carrier ∧ x = y := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) identity ↔ x = y := by rfl
    exact (realize_edge E ![idGraph, x, y] 0 1 2).symm.trans
      ((idEdges x y).trans (and_congr_right fun _ => meaning))
  have idMap : Realize E ![idGraph, carrier, carrier] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![idGraph, carrier, carrier] 0 1 2).mpr
      ⟨idFunction, fun x y hx edge => ((idSpec x y).mp edge).2 ▸ hx⟩
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have action (state letter result : M) : StepValue E op state letter result ↔
      E state carrier ∧ E letter carrier ∧ ∃ v, EdgeSpec E idGraph letter v ∧ StepValue E op state v result := by
    constructor
    · intro step
      obtain ⟨pair, pairSpec, pairEdge⟩ := step
      have map := (realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1
      have pairIn := edge_mem_domain E map.1 pairEdge
      obtain ⟨x, y, hx, hy, pair'⟩ := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart pair).mp pairIn
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairSpec pair'
      exact ⟨hx, hy, letter, (idSpec letter letter).mpr ⟨hy, rfl⟩, pair, pairSpec, pairEdge⟩
    · rintro ⟨_, _, v, edge, step⟩
      have eq := ((idSpec letter v).mp edge).2
      exact eq ▸ step
  have lrStep := wordFold_group_concat E model hOmega wordsSpec group idMap cart group.2.2.1 action
    leftIn rightIn leftFold concatLR rightFold foldLR
  have rlStep := wordFold_group_concat E model hOmega wordsSpec group idMap cart group.2.2.1 action
    rightIn leftIn rightFold concatRL leftFold foldRL
  exact comm leftValue rightValue out out' (wordFold_result_mem E leftFold)
    (wordFold_result_mem E rightFold) lrStep rlStep

/-- Swapping adjacent letters inside a word, with an arbitrary common suffix,
preserves its fold in a commutative internal group. -/
theorem wordFold_swap_with_suffix (model : Models E ZF)
    {w carrier words square op zero before a b afterA afterB wordAB wordBA suffix
      totalAB totalBA start vA vB resultAB resultBA suffixValue out out' : M}
    (hOmega : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, carrier] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (ha : E a carrier) (hb : E b carrier)
    (appA : Realize E ![before, a, afterA] (wordAppend 0 1 2))
    (appB : Realize E ![before, b, afterB] (wordAppend 0 1 2))
    (appAB : Realize E ![afterA, b, wordAB] (wordAppend 0 1 2))
    (appBA : Realize E ![afterB, a, wordBA] (wordAppend 0 1 2))
    (foldBefore : WordFold E w carrier op carrier zero before start)
    (foldA : WordFold E w carrier op carrier zero afterA vA)
    (foldB : WordFold E w carrier op carrier zero afterB vB)
    (foldAB : WordFold E w carrier op carrier zero wordAB resultAB)
    (foldBA : WordFold E w carrier op carrier zero wordBA resultBA)
    (wordABIn : E wordAB words) (wordBAIn : E wordBA words) (suffixIn : E suffix words)
    (concatAB : WordConcatenation E w carrier words wordAB suffix totalAB)
    (concatBA : WordConcatenation E w carrier words wordBA suffix totalBA)
    (suffixFold : WordFold E w carrier op carrier zero suffix suffixValue)
    (totalABFold : WordFold E w carrier op carrier zero totalAB out)
    (totalBAFold : WordFold E w carrier op carrier zero totalBA out') : out = out' := by
  have same := wordFold_swap_lastTwo E model hOmega group comm ha hb appA appB appAB appBA
    foldBefore foldA foldB foldAB foldBA
  subst resultBA
  exact wordFold_concat_right_congr E model hOmega wordsSpec group wordABIn wordBAIn suffixIn
    foldAB foldBA suffixFold concatAB concatBA totalABFold totalBAFold



end OAI.PartitionConsistency.InternalCommutativeFold

end

/- InternalReorderingInduction · Frederico Cançado, CC BY 4.0. -/
section

/-! Reduce commutative fold invariance to transposing a final position. -/

namespace OAI.PartitionConsistency.InternalReorderingInduction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteTranspositions InternalEnumerationReordering InternalAlignedReordering
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws
open InternalOmegaInduction InternalOrdinalBounds InternalOrdinalOrder InternalGroupTable InternalCommutativeFold

variable {M : Type*} (E : M → M → Prop)

def foldReorderingInvariant : Formula 5 :=
  .all ((wordReordering 0 1 4 5).imp (.all (.all
    ((wordFold 0 1 2 1 3 4 6).imp ((wordFold 0 1 2 1 3 5 7).imp (Formula.equal 6 7))))))

theorem realize_foldReorderingInvariant (w carrier op zero code : M) :
    Realize E ![w, carrier, op, zero, code] foldReorderingInvariant ↔
      ∀ other, WordReordering E w carrier code other → ∀ x y,
        WordFold E w carrier op carrier zero code x → WordFold E w carrier op carrier zero other y → x = y := by
  simp [foldReorderingInvariant, Realize, realize_wordReordering, realize_wordFold, Fin.snoc, Fin.castPred, Fin.castLT]

attribute [irreducible] foldReorderingInvariant

/-- Full fold invariance follows if swapping the last position with any
other position preserves the fold. -/
theorem wordFold_reordering_of_lastSwap (model : Models E ZF)
    {w carrier square op zero : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (lastSwap : ∀ n ns left right f g j x y, E ns w → SuccessorSpec E ns n → E j ns →
      OrderedPairSpec E left ns f → OrderedPairSpec E right ns g →
      Realize E ![f, ns, carrier] (mapsTo 0 1 2) → Realize E ![g, ns, carrier] (mapsTo 0 1 2) →
      (∀ i value, EdgeSpec E g i value ↔ E i ns ∧ ∃ k, SwapValue j n i k ∧ EdgeSpec E f k value) →
      WordFold E w carrier op carrier zero left x → WordFold E w carrier op carrier zero right y → x = y) :
    ∀ left right x y, WordReordering E w carrier left right →
      WordFold E w carrier op carrier zero left x → WordFold E w carrier op carrier zero right y → x = y := by
  let params : Fin 4 → M := ![w, carrier, op, zero]
  let p : Formula 5 := foldReorderingInvariant
  have env (code : M) : (Fin.snoc params code : Fin 5 → M) = ![w, carrier, op, zero, code] := by
    funext i; fin_cases i <;> rfl
  have meaning (code : M) : Realize E (Fin.snoc params code) p ↔
      ∀ other, WordReordering E w carrier code other → ∀ x y,
        WordFold E w carrier op carrier zero code x → WordFold E w carrier op carrier zero other y → x = y := by
    rw [env]
    exact realize_foldReorderingInvariant E w carrier op zero code
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have foldExists (code : M) (hcode : Realize E ![w, carrier, code] (wordCode 0 1 2)) :
      ∃ x, WordFold E w carrier op carrier zero code x := by
    obtain ⟨x, ⟨_, hx⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 hcode
    exact ⟨x, (realize_wordFold E ![w, carrier, op, carrier, zero, code, x] 0 1 2 3 4 5 6).mp hx⟩
  have claim := omega_induction E model omegaSpec (allWordsOfLength p) (Fin.snoc params carrier) (by
    intro n hn empty
    apply (realize_allWordsOfLength E p params carrier n).mpr
    rintro left ⟨f, leftPair, leftMap⟩
    apply (meaning left).mpr
    intro right reorder x y leftFold rightFold
    obtain ⟨n', m, f', g, q, hn', hm, pairL, pairR, _, _, inj, surj, _⟩ := reorder
    obtain ⟨eqN, _⟩ := orderedPair_injective E pairL leftPair
    subst n'
    have eqM := omega_bijection_eq E model omegaSpec hn hm inj surj
    subst m
    exact (wordFold_empty_value E empty leftPair leftFold).trans
      (wordFold_empty_value E empty pairR rightFold).symm) (by
    intro n ns hn hns succN ih
    apply (realize_allWordsOfLength E p params carrier ns).mpr
    rintro left ⟨f, leftPair, leftMap⟩
    obtain ⟨before, beforeGraph, letter, beforePair, beforeMap, letterIn, leftAppend⟩ :=
      decompose_successor_word E model succN leftPair leftMap
    have ihBefore := (meaning before).mp ((realize_allWordsOfLength E p params carrier n).mp ih before ⟨beforeGraph, beforePair, beforeMap⟩)
    apply (meaning left).mpr
    intro right reorder x y leftFold rightFold
    obtain ⟨n', m, f', g, reindex, hn', hm, pairL, pairR, f'Map, gMap, inj, surj, matching⟩ := reorder
    obtain ⟨eqN, eqF⟩ := orderedPair_injective E pairL leftPair
    subst n'; subst f'
    have eqM := omega_bijection_eq E model omegaSpec hns hm inj surj
    subst m
    obtain ⟨right', g', q, j, jIn, pairR', g'Map, qinj, qsurj, qLast, qMatching, _, _, swapEdges⟩ :=
      exists_last_aligned_reordering E model hns succN leftPair pairR leftMap gMap inj surj matching
    obtain ⟨afterBefore, afterGraph, afterLetter, afterPair, afterMap, _, rightAppend⟩ :=
      decompose_successor_word E model succN pairR' g'Map
    obtain ⟨lettersEq, prefixes⟩ := aligned_appends_cancel E model hn hn leftAppend rightAppend beforePair afterPair
      succN succN leftPair pairR' beforeMap afterMap qinj qsurj qLast qMatching
    have codeBefore : Realize E ![w, carrier, before] (wordCode 0 1 2) :=
      (realize_wordCode E ![w, carrier, before] 0 1 2).mpr ⟨n, hn, beforeGraph, beforeMap, beforePair⟩
    have codeAfter : Realize E ![w, carrier, afterBefore] (wordCode 0 1 2) :=
      (realize_wordCode E ![w, carrier, afterBefore] 0 1 2).mpr ⟨n, hn, afterGraph, afterMap, afterPair⟩
    have codeRight' : Realize E ![w, carrier, right'] (wordCode 0 1 2) :=
      (realize_wordCode E ![w, carrier, right'] 0 1 2).mpr ⟨ns, hns, g', g'Map, pairR'⟩
    obtain ⟨v, beforeFold⟩ := foldExists before codeBefore
    obtain ⟨v', afterFold⟩ := foldExists afterBefore codeAfter
    obtain ⟨z, rightFold'⟩ := foldExists right' codeRight'
    have eqV := ihBefore afterBefore prefixes v v' beforeFold afterFold
    subst v'
    subst afterLetter
    have eqLeft := wordFold_append_congr E model omegaSpec group letterIn leftAppend rightAppend beforeFold afterFold leftFold rightFold'
    have eqRight := lastSwap n ns right right' g g' j y z hns succN jIn pairR pairR' gMap g'Map swapEdges rightFold rightFold'
    exact eqLeft.trans eqRight.symm)
  intro left right x y reorder leftFold rightFold
  have copy := reorder
  obtain ⟨n, _, f, _, _, hn, _, pairL, _, fMap, _, _, _, _⟩ := copy
  exact ((meaning left).mp ((realize_allWordsOfLength E p params carrier n).mp (claim n hn) left ⟨f, pairL, fMap⟩))
    right reorder x y leftFold rightFold



end OAI.PartitionConsistency.InternalReorderingInduction

end

/- InternalWordTransposition · Frederico Cançado, CC BY 4.0. -/
section

/-! Internal word transpositions and their restriction to prefixes. -/

namespace OAI.PartitionConsistency.InternalWordTransposition

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteTranspositions InternalEnumerationReordering InternalAlignedReordering
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws
open InternalGroupTable InternalCommutativeFold

variable {M : Type*} (E : M → M → Prop)

/-- Construct the word obtained by exchanging any two positions. -/
theorem exists_transposedWord (model : Models E ZF) {w carrier n left f a b : M}
    (hn : E n w) (leftPair : OrderedPairSpec E left n f)
    (leftMap : Realize E ![f, n, carrier] (mapsTo 0 1 2)) (ha : E a n) (hb : E b n) :
    ∃ right g, OrderedPairSpec E right n g ∧ Realize E ![g, n, carrier] (mapsTo 0 1 2) ∧
      WordReordering E w carrier left right ∧
      ∀ i value, EdgeSpec E g i value ↔ E i n ∧ ∃ k, SwapValue a b i k ∧ EdgeSpec E f k value := by
  obtain ⟨swap, sinj, ssurj, swapEdges⟩ := exists_transposition E model ha hb
  have sm := ((realize_injection E ![swap, n, n] 0 1 2).mp sinj).1
  obtain ⟨g, gMap, gEdges⟩ := exists_composition E model sm leftMap
  obtain ⟨right, rightPair⟩ := orderedPair_exists E model n g
  have swapInfo := (realize_mapsTo E ![swap, n, n] 0 1 2).mp sm
  have reordered : WordReordering E w carrier left right := by
    refine ⟨n, n, f, g, swap, hn, hn, leftPair, rightPair, leftMap, gMap, sinj, ssurj, ?_⟩
    intro i j value edge ef
    have hi := ((swapEdges i j).mp edge).1
    have hj := swapInfo.2 i j hi edge
    have reverse := (swapEdges j i).mpr ⟨hj, swapValue_symm ((swapEdges i j).mp edge).2⟩
    exact (gEdges j value).mpr ⟨hj, i, reverse, ef⟩
  refine ⟨right, g, rightPair, gMap, reordered, ?_⟩
  intro i value
  rw [gEdges i value]
  constructor
  · rintro ⟨hi, k, edge, val⟩
    exact ⟨hi, k, ((swapEdges i k).mp edge).2, val⟩
  · rintro ⟨hi, k, sw, val⟩
    exact ⟨hi, k, (swapEdges i k).mpr ⟨hi, sw⟩, val⟩

theorem swapValue_in_set {n a b i k : M} (ha : E a n) (hb : E b n) (hi : E i n)
    (swap : SwapValue a b i k) : E k n := by
  rcases swap with ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨_, _, eq⟩
  · exact eq.symm ▸ hb
  · exact eq.symm ▸ ha
  · exact eq.symm ▸ hi

theorem swapValue_fixes_outside (model : Models E ZF) {n a b k : M} (ha : E a n) (hb : E b n)
    (swap : SwapValue a b n k) : k = n := by
  rcases swap with ⟨eq, _⟩ | ⟨eq, _, _⟩ | ⟨_, _, eq⟩
  · exact (InternalFiniteSets.mem_irrefl E model n (eq.symm ▸ ha)).elim
  · exact (InternalFiniteSets.mem_irrefl E model n (eq.symm ▸ hb)).elim
  · exact eq

/-- When both exchanged positions belong to the prefix, the last letters
agree and the prefixes differ by that same transposition. -/
theorem transposition_restricts_prefix (model : Models E ZF)
    {carrier n ns left right f g a b : M}
    (succN : SuccessorSpec E ns n) (ha : E a n) (hb : E b n)
    (leftPair : OrderedPairSpec E left ns f) (rightPair : OrderedPairSpec E right ns g)
    (leftMap : Realize E ![f, ns, carrier] (mapsTo 0 1 2))
    (rightMap : Realize E ![g, ns, carrier] (mapsTo 0 1 2))
    (transposed : ∀ i value, EdgeSpec E g i value ↔ E i ns ∧
      ∃ k, SwapValue a b i k ∧ EdgeSpec E f k value) :
    ∃ beforeL beforeR f0 g0 letter,
      OrderedPairSpec E beforeL n f0 ∧ OrderedPairSpec E beforeR n g0 ∧
      Realize E ![f0, n, carrier] (mapsTo 0 1 2) ∧ Realize E ![g0, n, carrier] (mapsTo 0 1 2) ∧
      E letter carrier ∧ Realize E ![beforeL, letter, left] (wordAppend 0 1 2) ∧
      Realize E ![beforeR, letter, right] (wordAppend 0 1 2) ∧
      ∀ i value, EdgeSpec E g0 i value ↔ E i n ∧
        ∃ k, SwapValue a b i k ∧ EdgeSpec E f0 k value := by
  obtain ⟨beforeL, f0, letterL, pairL, mapL, letterIn, appendL⟩ :=
    decompose_successor_word E model succN leftPair leftMap
  obtain ⟨beforeR, g0, letterR, pairR, mapR, _, appendR⟩ :=
    decompose_successor_word E model succN rightPair rightMap
  obtain ⟨nL, fL, nsL, fFull, pairL', _, fullPairL, _, edgesL⟩ :=
    (realize_wordAppend E ![beforeL, letterL, left] 0 1 2).mp appendL
  obtain ⟨nR, gR, nsR, gFull, pairR', _, fullPairR, _, edgesR⟩ :=
    (realize_wordAppend E ![beforeR, letterR, right] 0 1 2).mp appendR
  obtain ⟨eqN, eqF⟩ := orderedPair_injective E pairL' pairL
  obtain ⟨eqM, eqG⟩ := orderedPair_injective E pairR' pairR
  subst nL; subst fL; subst nR; subst gR
  obtain ⟨eqNS, eqFF⟩ := orderedPair_injective E fullPairL leftPair
  obtain ⟨eqMS, eqGF⟩ := orderedPair_injective E fullPairR rightPair
  subst nsL; subst fFull; subst nsR; subst gFull
  have rightLast := (edgesR n letterR).mpr (.inr ⟨rfl, rfl⟩)
  obtain ⟨_, k, swap, leftValue⟩ := (transposed n letterR).mp rightLast
  have eqK := swapValue_fixes_outside E model ha hb swap
  subst k
  have letterEq : letterR = letterL := ((edgesL n letterR).mp leftValue).elim
    (fun h => (mem_irrefl E model n h.1).elim) And.right
  subst letterR
  refine ⟨beforeL, beforeR, f0, g0, letterL, pairL, pairR, mapL, mapR, letterIn, appendL, appendR, ?_⟩
  intro i value
  constructor
  · intro edge
    have hi := edge_mem_domain E ((realize_mapsTo E ![g0, n, carrier] 0 1 2).mp mapR).1 edge
    have rightFull := (edgesR i value).mpr (.inl ⟨hi, edge⟩)
    obtain ⟨_, k, sw, leftFull⟩ := (transposed i value).mp rightFull
    have hk := swapValue_in_set E ha hb hi sw
    have inPrefix := ((edgesL k value).mp leftFull).elim And.right
      (fun h => (mem_irrefl E model n (h.1 ▸ hk)).elim)
    exact ⟨hi, k, sw, inPrefix⟩
  · rintro ⟨hi, k, sw, edge⟩
    have hk := swapValue_in_set E ha hb hi sw
    have leftFull := (edgesL k value).mpr (.inl ⟨hk, edge⟩)
    have rightFull := (transposed i value).mpr ⟨(succN i).mpr (.inl hi), k, sw, leftFull⟩
    exact ((edgesR i value).mp rightFull).elim And.right
      (fun h => (mem_irrefl E model n (h.1 ▸ hi)).elim)

/-- A fold-invariance hypothesis on a prefix length extends to a swap
whose two positions lie in that prefix. -/
theorem wordFold_transposition_of_prefix (model : Models E ZF)
    {w carrier square op zero n ns left right f g a b x y : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (hn : E n w) (succN : SuccessorSpec E ns n) (ha : E a n) (hb : E b n)
    (leftPair : OrderedPairSpec E left ns f) (rightPair : OrderedPairSpec E right ns g)
    (leftMap : Realize E ![f, ns, carrier] (mapsTo 0 1 2))
    (rightMap : Realize E ![g, ns, carrier] (mapsTo 0 1 2))
    (transposed : ∀ i value, EdgeSpec E g i value ↔ E i ns ∧
      ∃ k, SwapValue a b i k ∧ EdgeSpec E f k value)
    (prefixInvariant : ∀ left' right' f' g' x' y',
      OrderedPairSpec E left' n f' → OrderedPairSpec E right' n g' →
      Realize E ![f', n, carrier] (mapsTo 0 1 2) → Realize E ![g', n, carrier] (mapsTo 0 1 2) →
      (∀ i value, EdgeSpec E g' i value ↔ E i n ∧ ∃ k, SwapValue a b i k ∧ EdgeSpec E f' k value) →
      WordFold E w carrier op carrier zero left' x' → WordFold E w carrier op carrier zero right' y' → x' = y')
    (leftFold : WordFold E w carrier op carrier zero left x)
    (rightFold : WordFold E w carrier op carrier zero right y) : x = y := by
  obtain ⟨beforeL, beforeR, f0, g0, letter, pairL, pairR, mapL, mapR, letterIn, appendL, appendR, prefixSwap⟩ :=
    transposition_restricts_prefix E model succN ha hb leftPair rightPair leftMap rightMap transposed
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have codeL : Realize E ![w, carrier, beforeL] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, beforeL] 0 1 2).mpr ⟨n, hn, f0, mapL, pairL⟩
  have codeR : Realize E ![w, carrier, beforeR] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, beforeR] 0 1 2).mpr ⟨n, hn, g0, mapR, pairR⟩
  obtain ⟨v, ⟨_, foldL⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeL
  obtain ⟨v', ⟨_, foldR⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeR
  have fv : WordFold E w carrier op carrier zero beforeL v :=
    (realize_wordFold E ![w, carrier, op, carrier, zero, beforeL, v] 0 1 2 3 4 5 6).mp foldL
  have fv' : WordFold E w carrier op carrier zero beforeR v' :=
    (realize_wordFold E ![w, carrier, op, carrier, zero, beforeR, v'] 0 1 2 3 4 5 6).mp foldR
  have same := prefixInvariant beforeL beforeR f0 g0 v v' pairL pairR mapL mapR prefixSwap fv fv'
  subst v'
  exact wordFold_append_congr E model omegaSpec group letterIn appendL appendR fv fv' leftFold rightFold



/-- The deterministic value of a transposition. -/
noncomputable def transposedIndex (a b x : M) : M := by
  classical
  exact if x = a then b else if x = b then a else x

theorem swapValue_iff_transposedIndex {a b x y : M} : SwapValue a b x y ↔ y = transposedIndex a b x := by
  classical
  by_cases xa : x = a
  · subst x
    simp [SwapValue, transposedIndex]
  · by_cases xb : x = b
    · subst x
      simp [SwapValue, transposedIndex, xa]
    · simp [SwapValue, transposedIndex, xa, xb]

/-- Conjugating a distant transposition by a prefix transposition moves the
exchange to the final two positions. -/
theorem transposition_conjugation {a b c x : M}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    transposedIndex a b (transposedIndex a c (transposedIndex a b x)) = transposedIndex b c x := by
  classical
  by_cases xa : x = a
  · subst x
    simp [transposedIndex, ab, ac, bc, Ne.symm ab]
  · by_cases xb : x = b
    · subst x
      simp [transposedIndex, Ne.symm ab, Ne.symm ac, Ne.symm bc]
    · by_cases xc : x = c
      · subst x
        simp [transposedIndex, Ne.symm ac, Ne.symm bc]
      · simp [transposedIndex, xa, xb, xc]

theorem transposedIndex_involutive (a b x : M) : transposedIndex a b (transposedIndex a b x) = x := by
  have first : SwapValue a b x (transposedIndex a b x) := swapValue_iff_transposedIndex.mpr rfl
  exact swapValue_iff_transposedIndex.mp (swapValue_symm first) |>.symm

theorem transposition_braid {a b c x : M} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    transposedIndex a c (transposedIndex a b x) = transposedIndex a b (transposedIndex b c x) := by
  have h := congrArg (transposedIndex a b) (transposition_conjugation (x := x) ab ac bc)
  rw [transposedIndex_involutive] at h
  exact h

theorem swapValue_conjugation {a b c x y z t : M}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xy : SwapValue a b x y) (yz : SwapValue a c y z) (zt : SwapValue a b z t) :
    SwapValue b c x t := by
  rw [swapValue_iff_transposedIndex] at xy yz zt ⊢
  rw [zt, yz, xy, transposition_conjugation ab ac bc]






end OAI.PartitionConsistency.InternalWordTransposition

end

/- InternalLastTwoTransposition · Frederico Cançado, CC BY 4.0. -/
section

/-! Fold preservation for a transposition of the final two positions. -/

namespace OAI.PartitionConsistency.InternalLastTwoTransposition

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteTranspositions InternalEnumerationReordering InternalAlignedReordering
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws
open InternalGroupTable InternalCommutativeFold InternalPointwiseOperations InternalWordTransposition

variable {M : Type*} (E : M → M → Prop)

/-- Resolve a transposed graph at a particular exchanged index. -/
theorem transposed_at {domain a b f g i k : M}
    (transposed : ∀ i value, EdgeSpec E g i value ↔ E i domain ∧
      ∃ j, SwapValue a b i j ∧ EdgeSpec E f j value)
    (hi : E i domain) (swap : SwapValue a b i k) :
    ∀ value, EdgeSpec E g i value ↔ EdgeSpec E f k value := by
  intro value
  constructor
  · intro edge
    obtain ⟨_, j, sj, fj⟩ := (transposed i value).mp edge
    have eq := swapValue_unique sj swap
    exact eq ▸ fj
  · intro edge
    exact (transposed i value).mpr ⟨hi, k, swap, edge⟩

/-- Extract the edge description of an append using named word codes. -/
theorem append_edges_for_pairs {before letter after n ns f g : M}
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (beforePair : OrderedPairSpec E before n f) (afterPair : OrderedPairSpec E after ns g) :
    ∀ i value, EdgeSpec E g i value ↔ (E i n ∧ EdgeSpec E f i value) ∨ (i = n ∧ value = letter) := by
  obtain ⟨n', f', ns', g', old, _, new, _, edges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp append
  obtain ⟨eqN, eqF⟩ := orderedPair_injective E old beforePair
  obtain ⟨eqNS, eqG⟩ := orderedPair_injective E new afterPair
  subst n'; subst f'; subst ns'; subst g'
  exact edges

/-- A transposition of the two final positions preserves a fold in an
internal commutative group. -/
theorem wordFold_lastTwo_transposition (model : Models E ZF)
    {w carrier square op zero k n ns left right f g x y : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier →
      StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (hk : E k w) (hn : E n w) (succK : SuccessorSpec E n k) (succN : SuccessorSpec E ns n)
    (leftPair : OrderedPairSpec E left ns f) (rightPair : OrderedPairSpec E right ns g)
    (leftMap : Realize E ![f, ns, carrier] (mapsTo 0 1 2))
    (rightMap : Realize E ![g, ns, carrier] (mapsTo 0 1 2))
    (transposed : ∀ i value, EdgeSpec E g i value ↔ E i ns ∧
      ∃ j, SwapValue k n i j ∧ EdgeSpec E f j value)
    (foldL : WordFold E w carrier op carrier zero left x)
    (foldR : WordFold E w carrier op carrier zero right y) : x = y := by
  obtain ⟨preL, f1, lastL, preLPair, f1Map, lastLIn, appL⟩ :=
    decompose_successor_word E model succN leftPair leftMap
  obtain ⟨preR, g1, lastR, preRPair, g1Map, lastRIn, appR⟩ :=
    decompose_successor_word E model succN rightPair rightMap
  obtain ⟨baseL, f0, prevL, baseLPair, f0Map, prevLIn, appPreL⟩ :=
    decompose_successor_word E model succK preLPair f1Map
  obtain ⟨baseR, g0, prevR, baseRPair, g0Map, prevRIn, appPreR⟩ :=
    decompose_successor_word E model succK preRPair g1Map
  have edgesL := append_edges_for_pairs E appL preLPair leftPair
  have edgesR := append_edges_for_pairs E appR preRPair rightPair
  have edgesPreL := append_edges_for_pairs E appPreL baseLPair preLPair
  have edgesPreR := append_edges_for_pairs E appPreR baseRPair preRPair
  have kInN : E k n := (succK k).mpr (.inr rfl)
  have kInNS : E k ns := (succN k).mpr (.inl kInN)
  have nInNS : E n ns := (succN n).mpr (.inr rfl)
  have kNeN : k ≠ n := fun eq => mem_irrefl E model n (eq ▸ kInN)
  have fLast : EdgeSpec E f n lastL := (edgesL n lastL).mpr (.inr ⟨rfl, rfl⟩)
  have gLast : EdgeSpec E g n lastR := (edgesR n lastR).mpr (.inr ⟨rfl, rfl⟩)
  have fPrev : EdgeSpec E f k prevL := (edgesL k prevL).mpr
    (.inl ⟨kInN, (edgesPreL k prevL).mpr (.inr ⟨rfl, rfl⟩)⟩)
  have gPrev : EdgeSpec E g k prevR := (edgesR k prevR).mpr
    (.inl ⟨kInN, (edgesPreR k prevR).mpr (.inr ⟨rfl, rfl⟩)⟩)
  have gPrevToLast : EdgeSpec E f n prevR :=
    (transposed_at E transposed kInNS (.inl ⟨rfl, rfl⟩) prevR).mp gPrev
  have gLastToPrev : EdgeSpec E f k lastR :=
    (transposed_at E transposed nInNS (.inr (.inl ⟨rfl, Ne.symm kNeN, rfl⟩)) lastR).mp gLast
  have fm := (realize_mapsTo E ![f, ns, carrier] 0 1 2).mp leftMap
  obtain ⟨_, _, lastUnique⟩ := ((realize_functionOn E ![f, ns] 0 1).mp fm.1).2 n nInNS
  obtain ⟨_, _, prevUnique⟩ := ((realize_functionOn E ![f, ns] 0 1).mp fm.1).2 k kInNS
  have eqPrev : prevR = lastL := (lastUnique prevR gPrevToLast).trans (lastUnique lastL fLast).symm
  have eqLast : lastR = prevL := (prevUnique lastR gLastToPrev).trans (prevUnique prevL fPrev).symm
  subst prevR; subst lastR
  have f0Graph := ((realize_mapsTo E ![f0, k, carrier] 0 1 2).mp f0Map).1
  have g0Graph := ((realize_mapsTo E ![g0, k, carrier] 0 1 2).mp g0Map).1
  have baseGraphs : f0 = g0 := by
    apply graph_eq_of_edges E model f0Graph g0Graph
    intro i value
    constructor <;> intro edge
    all_goals
      have hi : E i k := by
        first | exact edge_mem_domain E f0Graph edge | exact edge_mem_domain E g0Graph edge
      have hiN : E i n := (succK i).mpr (.inl hi)
      have hiNS : E i ns := (succN i).mpr (.inl hiN)
      have neK : i ≠ k := fun eq => mem_irrefl E model k (eq ▸ hi)
      have neN : i ≠ n := fun eq => mem_irrefl E model n (eq ▸ hiN)
      have fixed : SwapValue k n i i := .inr (.inr ⟨neK, neN, rfl⟩)
      have equalEdge := transposed_at E transposed hiNS fixed value
      first
      | have f1Edge := (edgesPreL i value).mpr (.inl ⟨hi, edge⟩)
        have fEdge := (edgesL i value).mpr (.inl ⟨hiN, f1Edge⟩)
        have gEdge := equalEdge.mpr fEdge
        have g1Edge := ((edgesR i value).mp gEdge).elim And.right
          (fun h => (neN h.1).elim)
        exact ((edgesPreR i value).mp g1Edge).elim And.right (fun h => (neK h.1).elim)
      | have g1Edge := (edgesPreR i value).mpr (.inl ⟨hi, edge⟩)
        have gEdge := (edgesR i value).mpr (.inl ⟨hiN, g1Edge⟩)
        have fEdge := equalEdge.mp gEdge
        have f1Edge := ((edgesL i value).mp fEdge).elim And.right
          (fun h => (neN h.1).elim)
        exact ((edgesPreL i value).mp f1Edge).elim And.right (fun h => (neK h.1).elim)
  subst g0
  have bases : baseL = baseR := orderedPair_unique E model baseLPair baseRPair
  subst baseR
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have codeBase : Realize E ![w, carrier, baseL] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, baseL] 0 1 2).mpr ⟨k, hk, f0, f0Map, baseLPair⟩
  have codePreL : Realize E ![w, carrier, preL] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, preL] 0 1 2).mpr ⟨n, hn, f1, f1Map, preLPair⟩
  have codePreR : Realize E ![w, carrier, preR] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, preR] 0 1 2).mpr ⟨n, hn, g1, g1Map, preRPair⟩
  have foldExists (code : M) (hcode : Realize E ![w, carrier, code] (wordCode 0 1 2)) :
      ∃ v, WordFold E w carrier op carrier zero code v := by
    obtain ⟨v, ⟨_, fv⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 hcode
    exact ⟨v, (realize_wordFold E ![w, carrier, op, carrier, zero, code, v] 0 1 2 3 4 5 6).mp fv⟩
  obtain ⟨v0, foldBase⟩ := foldExists baseL codeBase
  obtain ⟨vL, foldPreL⟩ := foldExists preL codePreL
  obtain ⟨vR, foldPreR⟩ := foldExists preR codePreR
  exact wordFold_swap_lastTwo E model omegaSpec group comm prevLIn lastLIn appPreL appPreR appL appR
    foldBase foldPreL foldPreR foldL foldR



end OAI.PartitionConsistency.InternalLastTwoTransposition

end

/- InternalDistantLastSwap · Frederico Cançado, CC BY 4.0. -/
section

/-! Reduce a distant final-position transposition to the adjacent case. -/

namespace OAI.PartitionConsistency.InternalDistantLastSwap

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteTranspositions InternalEnumerationReordering InternalAlignedReordering
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws
open InternalGroupTable InternalCommutativeFold InternalPointwiseOperations InternalWordTransposition
open InternalLastTwoTransposition

variable {M : Type*} (E : M → M → Prop)

/-- Swapping `a` with `b` on both sides converts an `a`–`c` word
transposition into a `b`–`c` word transposition. -/
theorem transposed_graphs_braid {domain a b c f g f' g' : M}
    (ha : E a domain) (hb : E b domain) (hc : E c domain)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (f'Map : Realize E ![f', domain] (functionOn 0 1))
    (g'Map : Realize E ![g', domain] (functionOn 0 1))
    (fg : ∀ i value, EdgeSpec E g i value ↔ E i domain ∧ ∃ j, SwapValue a c i j ∧ EdgeSpec E f j value)
    (ff' : ∀ i value, EdgeSpec E f' i value ↔ E i domain ∧ ∃ j, SwapValue a b i j ∧ EdgeSpec E f j value)
    (gg' : ∀ i value, EdgeSpec E g' i value ↔ E i domain ∧ ∃ j, SwapValue a b i j ∧ EdgeSpec E g j value) :
    ∀ i value, EdgeSpec E g' i value ↔ E i domain ∧ ∃ j, SwapValue b c i j ∧ EdgeSpec E f' j value := by
  intro i value
  constructor
  · intro edge
    have hi := edge_mem_domain E g'Map edge
    let s := transposedIndex a b i
    let t := transposedIndex b c i
    have hs : SwapValue a b i s := swapValue_iff_transposedIndex.mpr rfl
    have ht : SwapValue b c i t := swapValue_iff_transposedIndex.mpr rfl
    have hsIn := swapValue_in_set E ha hb hi hs
    have htIn := swapValue_in_set E hb hc hi ht
    have hG := (transposed_at E gg' hi hs value).mp edge
    have hF := (transposed_at E fg hsIn (swapValue_iff_transposedIndex.mpr rfl) value).mp hG
    have braid := transposition_braid (x := i) ab ac bc
    have hF' := (transposed_at E ff' htIn (swapValue_iff_transposedIndex.mpr rfl) value).mpr (braid ▸ hF)
    exact ⟨hi, t, ht, hF'⟩
  · rintro ⟨hi, j, swap, fEdge⟩
    have jIn := edge_mem_domain E f'Map fEdge
    let s := transposedIndex a b i
    let t := transposedIndex b c i
    have hs : SwapValue a b i s := swapValue_iff_transposedIndex.mpr rfl
    have ht : SwapValue b c i t := swapValue_iff_transposedIndex.mpr rfl
    have same := swapValue_unique swap ht
    subst j
    have hsIn := swapValue_in_set E ha hb hi hs
    have hF := (transposed_at E ff' jIn (swapValue_iff_transposedIndex.mpr rfl) value).mp fEdge
    have braid := transposition_braid (x := i) ab ac bc
    have hG := (transposed_at E fg hsIn (swapValue_iff_transposedIndex.mpr rfl) value).mpr (braid.symm ▸ hF)
    exact (transposed_at E gg' hi hs value).mpr hG

/-- Move a distant last-position swap to the final two positions by swapping
both words on the prefix. -/
theorem wordFold_distantLastSwap (model : Models E ZF)
    {w carrier square op zero k n ns left right f g j x y : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (hk : E k w) (hn : E n w) (hns : E ns w)
    (succK : SuccessorSpec E n k) (succN : SuccessorSpec E ns n) (hj : E j k)
    (leftPair : OrderedPairSpec E left ns f) (rightPair : OrderedPairSpec E right ns g)
    (leftMap : Realize E ![f, ns, carrier] (mapsTo 0 1 2))
    (rightMap : Realize E ![g, ns, carrier] (mapsTo 0 1 2))
    (transposed : ∀ i value, EdgeSpec E g i value ↔ E i ns ∧
      ∃ z, SwapValue j n i z ∧ EdgeSpec E f z value)
    (prefixInvariant : ∀ u v left' right' f' g' x' y', E u n → E v n →
      OrderedPairSpec E left' n f' → OrderedPairSpec E right' n g' →
      Realize E ![f', n, carrier] (mapsTo 0 1 2) → Realize E ![g', n, carrier] (mapsTo 0 1 2) →
      (∀ i value, EdgeSpec E g' i value ↔ E i n ∧ ∃ z, SwapValue u v i z ∧ EdgeSpec E f' z value) →
      WordFold E w carrier op carrier zero left' x' → WordFold E w carrier op carrier zero right' y' → x' = y')
    (foldL : WordFold E w carrier op carrier zero left x)
    (foldR : WordFold E w carrier op carrier zero right y) : x = y := by
  have jInN : E j n := (succK j).mpr (.inl hj)
  have kInN : E k n := (succK k).mpr (.inr rfl)
  have jInNS : E j ns := (succN j).mpr (.inl jInN)
  have kInNS : E k ns := (succN k).mpr (.inl kInN)
  have nInNS : E n ns := (succN n).mpr (.inr rfl)
  have jk : j ≠ k := fun eq => mem_irrefl E model k (eq ▸ hj)
  have jn : j ≠ n := fun eq => mem_irrefl E model n (eq ▸ jInN)
  have kn : k ≠ n := fun eq => mem_irrefl E model n (eq ▸ kInN)
  obtain ⟨left', f', leftPair', leftMap', _, leftSwap⟩ :=
    exists_transposedWord E model hns leftPair leftMap jInNS kInNS
  obtain ⟨right', g', rightPair', rightMap', _, rightSwap⟩ :=
    exists_transposedWord E model hns rightPair rightMap jInNS kInNS
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have foldExists (code : M) (word : Realize E ![w, carrier, code] (wordCode 0 1 2)) :
      ∃ value, WordFold E w carrier op carrier zero code value := by
    obtain ⟨value, ⟨_, fold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 word
    exact ⟨value, (realize_wordFold E ![w, carrier, op, carrier, zero, code, value] 0 1 2 3 4 5 6).mp fold⟩
  have leftCode : Realize E ![w, carrier, left'] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, left'] 0 1 2).mpr ⟨ns, hns, f', leftMap', leftPair'⟩
  have rightCode : Realize E ![w, carrier, right'] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, right'] 0 1 2).mpr ⟨ns, hns, g', rightMap', rightPair'⟩
  obtain ⟨x', foldL'⟩ := foldExists left' leftCode
  obtain ⟨y', foldR'⟩ := foldExists right' rightCode
  have xEq := wordFold_transposition_of_prefix E model omegaSpec group hn succN jInN kInN
    leftPair leftPair' leftMap leftMap' leftSwap (fun l r fl gr u v => prefixInvariant j k l r fl gr u v jInN kInN) foldL foldL'
  have yEq := wordFold_transposition_of_prefix E model omegaSpec group hn succN jInN kInN
    rightPair rightPair' rightMap rightMap' rightSwap (fun l r fl gr u v => prefixInvariant j k l r fl gr u v jInN kInN) foldR foldR'
  have adjacent := transposed_graphs_braid E jInNS kInNS nInNS jk jn kn
    ((realize_mapsTo E ![f', ns, carrier] 0 1 2).mp leftMap').1
    ((realize_mapsTo E ![g', ns, carrier] 0 1 2).mp rightMap').1 transposed leftSwap rightSwap
  have xy := wordFold_lastTwo_transposition E model omegaSpec group comm hk hn succK succN
    leftPair' rightPair' leftMap' rightMap' adjacent foldL' foldR'
  exact xEq.trans (xy.trans yEq.symm)





end OAI.PartitionConsistency.InternalDistantLastSwap

end

/- InternalTranspositionInduction · Frederico Cançado, CC BY 4.0. -/
section

/-! Induction for fold preservation under finite word transpositions. -/

namespace OAI.PartitionConsistency.InternalTranspositionInduction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteTranspositions InternalEnumerationReordering InternalAlignedReordering
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws
open InternalOmegaInduction InternalOrdinalBounds InternalOrdinalOrder InternalGroupTable InternalCommutativeFold InternalPointwiseOperations
open InternalWordTransposition InternalLastTwoTransposition InternalDistantLastSwap InternalZeroWordFold

variable {M : Type*} (E : M → M → Prop)

theorem transposedIndex_comm (a b x : M) : transposedIndex a b x = transposedIndex b a x := by
  classical
  by_cases ab : a = b
  · subst b; rfl
  · by_cases xa : x = a
    · subst x; simp [transposedIndex, ab]
    · by_cases xb : x = b
      · subst x; simp [transposedIndex, Ne.symm ab]
      · simp [transposedIndex, xa, xb]

theorem swapValue_comm {a b x y : M} : SwapValue a b x y ↔ SwapValue b a x y := by
  rw [swapValue_iff_transposedIndex, swapValue_iff_transposedIndex, transposedIndex_comm]

theorem transposedIndex_self (a x : M) : transposedIndex a a x = x := by
  classical
  by_cases h : x = a
  · subst x; simp [transposedIndex]
  · simp [transposedIndex, h]

/-- A swap involving the last position preserves the fold if all swaps on
the predecessor are known to preserve folds. -/
theorem wordFold_lastSwap_of_prefix (model : Models E ZF)
    {w carrier square op zero n ns left right f g j x y : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (hn : E n w) (hns : E ns w) (succN : SuccessorSpec E ns n) (hj : E j ns)
    (leftPair : OrderedPairSpec E left ns f) (rightPair : OrderedPairSpec E right ns g)
    (leftMap : Realize E ![f, ns, carrier] (mapsTo 0 1 2))
    (rightMap : Realize E ![g, ns, carrier] (mapsTo 0 1 2))
    (transposed : ∀ i value, EdgeSpec E g i value ↔ E i ns ∧
      ∃ z, SwapValue j n i z ∧ EdgeSpec E f z value)
    (prefixInvariant : ∀ u v left' right' f' g' x' y', E u n → E v n →
      OrderedPairSpec E left' n f' → OrderedPairSpec E right' n g' →
      Realize E ![f', n, carrier] (mapsTo 0 1 2) → Realize E ![g', n, carrier] (mapsTo 0 1 2) →
      (∀ i value, EdgeSpec E g' i value ↔ E i n ∧ ∃ z, SwapValue u v i z ∧ EdgeSpec E f' z value) →
      WordFold E w carrier op carrier zero left' x' → WordFold E w carrier op carrier zero right' y' → x' = y')
    (foldL : WordFold E w carrier op carrier zero left x)
    (foldR : WordFold E w carrier op carrier zero right y) : x = y := by
  rcases (succN j).mp hj with jOld | jLast
  · rcases omega_zero_or_successor E model omegaSpec hn with empty | ⟨k, hk, succK⟩
    · exact (empty j jOld).elim
    · rcases (succK j).mp jOld with distant | adjacent
      · exact wordFold_distantLastSwap E model omegaSpec group comm hk hn hns succK succN distant
          leftPair rightPair leftMap rightMap transposed prefixInvariant foldL foldR
      · subst j
        exact wordFold_lastTwo_transposition E model omegaSpec group comm hk hn succK succN
          leftPair rightPair leftMap rightMap transposed foldL foldR
  · subst j
    have fg : f = g := by
      apply graph_eq_of_edges E model
        ((realize_mapsTo E ![f, ns, carrier] 0 1 2).mp leftMap).1
        ((realize_mapsTo E ![g, ns, carrier] 0 1 2).mp rightMap).1
      intro i value
      constructor
      · intro edge
        have hi := edge_mem_domain E ((realize_mapsTo E ![f, ns, carrier] 0 1 2).mp leftMap).1 edge
        have sw : SwapValue n n i i := swapValue_iff_transposedIndex.mpr (transposedIndex_self n i).symm
        exact (transposed i value).mpr ⟨hi, i, sw, edge⟩
      · intro edge
        obtain ⟨_, z, sw, fz⟩ := (transposed i value).mp edge
        have eq : z = i := (swapValue_iff_transposedIndex.mp sw).trans (transposedIndex_self n i)
        exact eq ▸ fz
    subst g
    have sameWords : left = right := orderedPair_unique E model leftPair rightPair
    subst right
    have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
      (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
        ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
    have code : Realize E ![w, carrier, left] (wordCode 0 1 2) :=
      (realize_wordCode E ![w, carrier, left] 0 1 2).mpr ⟨ns, hns, f, leftMap, leftPair⟩
    obtain ⟨v, _, unique⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 code
    have eq (z : M) (fold : WordFold E w carrier op carrier zero left z) : z = v :=
      unique z ⟨wordFold_result_mem E fold,
        (realize_wordFold E ![w, carrier, op, carrier, zero, left, z] 0 1 2 3 4 5 6).mpr fold⟩
    exact (eq x foldL).trans (eq y foldR).symm

def swapValueAt {n : ℕ} (a b x y : Fin n) : Formula n := rename ![a, b, x, y] swapValue

theorem realize_swapValueAt {n : ℕ} (v : Fin n → M) (a b x y : Fin n) :
    Realize E v (swapValueAt a b x y) ↔ SwapValue (v a) (v b) (v x) (v y) := by
  simp [swapValueAt, swapValue, SwapValue, Realize]

def TranspositionInvariant (w carrier op zero n : M) : Prop :=
  ∀ a b left right f g x y, E a n → E b n →
    OrderedPairSpec E left n f → OrderedPairSpec E right n g →
    Realize E ![f, n, carrier] (mapsTo 0 1 2) → Realize E ![g, n, carrier] (mapsTo 0 1 2) →
    (∀ i value, EdgeSpec E g i value ↔ E i n ∧ ∃ k, SwapValue a b i k ∧ EdgeSpec E f k value) →
    WordFold E w carrier op carrier zero left x → WordFold E w carrier op carrier zero right y → x = y

def transpositionInvariant : Formula 5 :=
  let edges : Formula 13 := .all (.all ((edge 10 13 14).iff
    ((mem 13 4).conj (.ex ((swapValueAt 5 6 13 15).conj (edge 9 15 14))))))
  let body : Formula 13 := (mem 5 4).imp ((mem 6 4).imp
    ((orderedPair 7 4 9).imp ((orderedPair 8 4 10).imp
    ((mapsTo 9 4 1).imp ((mapsTo 10 4 1).imp
    (edges.imp ((wordFold 0 1 2 1 3 7 11).imp
      ((wordFold 0 1 2 1 3 8 12).imp (Formula.equal 11 12)))))))))
  .all (.all (.all (.all (.all (.all (.all (.all body)))))))

theorem realize_transpositionInvariant (w carrier op zero n : M) :
    Realize E ![w, carrier, op, zero, n] transpositionInvariant ↔ TranspositionInvariant E w carrier op zero n := by
  simp [transpositionInvariant, TranspositionInvariant, Realize, realize_orderedPair, realize_mapsTo,
    realize_edge, realize_wordFold, realize_swapValueAt, iff_def, Fin.snoc, Fin.castPred, Fin.castLT]

attribute [irreducible] transpositionInvariant

/-- Every transposition of an internal finite word preserves its fold in a
commutative internal group. -/
theorem wordFold_transposition_invariant (model : Models E ZF)
    {w carrier square op zero : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba) :
    ∀ n, E n w → TranspositionInvariant E w carrier op zero n := by
  let params : Fin 4 → M := ![w, carrier, op, zero]
  have env (n : M) : (Fin.snoc params n : Fin 5 → M) = ![w, carrier, op, zero, n] := by
    funext i; fin_cases i <;> rfl
  have meaning (n : M) : Realize E (Fin.snoc params n) transpositionInvariant ↔
      TranspositionInvariant E w carrier op zero n := by
    rw [env]
    exact realize_transpositionInvariant E w carrier op zero n
  have claim := omega_induction E model omegaSpec transpositionInvariant params (by
    intro n _ empty
    apply (meaning n).mpr
    intro a _ _ _ _ _ _ _ ha
    exact (empty a ha).elim) (by
    intro n ns hn hns succN ih
    have prefixIH := (meaning n).mp ih
    apply (meaning ns).mpr
    intro a b left right f g x y ha hb leftPair rightPair leftMap rightMap transposed foldL foldR
    rcases (succN a).mp ha with aOld | aLast <;> rcases (succN b).mp hb with bOld | bLast
    · exact wordFold_transposition_of_prefix E model omegaSpec group hn succN aOld bOld leftPair rightPair
        leftMap rightMap transposed (fun l r fl gr u v => prefixIH a b l r fl gr u v aOld bOld) foldL foldR
    · subst b
      exact wordFold_lastSwap_of_prefix E model omegaSpec group comm hn hns succN ha leftPair rightPair
        leftMap rightMap transposed prefixIH foldL foldR
    · subst a
      have reverseSwap (i value : M) : EdgeSpec E g i value ↔ E i ns ∧
          ∃ z, SwapValue b n i z ∧ EdgeSpec E f z value := by
        rw [transposed i value]
        exact and_congr_right fun _ => exists_congr fun z => and_congr swapValue_comm Iff.rfl
      exact wordFold_lastSwap_of_prefix E model omegaSpec group comm hn hns succN hb leftPair rightPair
        leftMap rightMap reverseSwap prefixIH foldL foldR
    · subst a; subst b
      exact wordFold_lastSwap_of_prefix E model omegaSpec group comm hn hns succN ha leftPair rightPair
        leftMap rightMap transposed prefixIH foldL foldR)
  intro n hn
  exact (meaning n).mp (claim n hn)

/-- Arbitrary internal finite word reorderings preserve commutative group folds. -/
theorem wordFold_reordering_invariant (model : Models E ZF)
    {w carrier square op zero : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba) :
    ∀ left right x y, WordReordering E w carrier left right →
      WordFold E w carrier op carrier zero left x → WordFold E w carrier op carrier zero right y → x = y := by
  apply InternalReorderingInduction.wordFold_reordering_of_lastSwap E model omegaSpec group
  intro n ns left right f g j x y hns succN hj pairL pairR mapL mapR transposed foldL foldR
  have nIn : E n ns := (succN n).mpr (.inr rfl)
  exact wordFold_transposition_invariant E model omegaSpec group comm ns hns j n left right f g x y hj nIn
    pairL pairR mapL mapR transposed foldL foldR






end OAI.PartitionConsistency.InternalTranspositionInduction

end

/- InternalLinearCombinationStep · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal evaluation steps for linear combinations

A letter is an ordered pair of a scalar and a vector. The transition adds
its scalar multiple to the running sum. Replacement builds a single operation
table over the internal alphabet, with no choice of representatives.
-/

namespace OAI.PartitionConsistency.InternalLinearCombinationStep

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalWordFold

variable {M : Type*} (E : M → M → Prop)

def combinationStep : Formula 4 :=
  .ex (.ex (.ex (.ex (.ex
    ((orderedPair 2 4 5).conj ((orderedPair 5 6 7).conj
      ((stepValue 1 6 7 8).conj (stepValue 0 4 8 3))))))))

private theorem realize_combinationStep (add action pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![add, action] pair) result) combinationStep ↔
      ∃ state letter scalar vector scaled,
        OrderedPairSpec E pair state letter ∧ OrderedPairSpec E letter scalar vector ∧
        StepValue E action scalar vector scaled ∧ StepValue E add state scaled result := by
  simp only [combinationStep, Realize, realize_orderedPair, realize_stepValue]
  rfl

private theorem existsUnique_actionValue (model : Models E ZF)
    {scalars vectors product action scalar vector : M}
    (cart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (maps : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (hs : E scalar scalars) (hv : E vector vectors) :
    ∃! result, E result vectors ∧ StepValue E action scalar vector result := by
  obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar vector
  have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp cart pair).mpr
    ⟨scalar, vector, hs, hv, ordered⟩
  have actionMap := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp maps
  obtain ⟨result, edge, unique⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionMap.1).2 pair hp
  refine ⟨result, ⟨actionMap.2 pair result hp edge, pair, ordered, edge⟩, ?_⟩
  intro other h
  obtain ⟨pair', ordered', edge'⟩ := h.2
  have eq := orderedPair_unique E model ordered' ordered
  rw [eq] at edge'
  exact unique other edge'

/-- The deterministic operation table for appending a scalar-vector term. -/
theorem exists_combinationStep (model : Models E ZF)
    {scalars vectors actionProduct action addSquare add : M}
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addCart : Realize E ![addSquare, vectors, vectors] (cartesian 0 1 2))
    (addMap : Realize E ![add, addSquare, vectors] (mapsTo 0 1 2)) :
    ∃ alphabet product op,
      Realize E ![alphabet, scalars, vectors] (cartesian 0 1 2) ∧
      Realize E ![product, vectors, alphabet] (cartesian 0 1 2) ∧
      Realize E ![op, product, vectors] (mapsTo 0 1 2) ∧
      ∀ state letter result, StepValue E op state letter result ↔
        E state vectors ∧ E letter alphabet ∧ ∃ scalar vector scaled,
          OrderedPairSpec E letter scalar vector ∧ StepValue E action scalar vector scaled ∧
            StepValue E add state scaled result := by
  obtain ⟨alphabet, alphabetCart⟩ := exists_cartesian E model scalars vectors
  obtain ⟨product, productCart⟩ := exists_cartesian E model vectors alphabet
  have actionOutput (a v r : M) (ha : E a scalars) (hv : E v vectors)
      (step : StepValue E action a v r) : E r vectors := by
    obtain ⟨p, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![actionProduct, scalars, vectors] 0 1 2).mp actionCart p).mpr
      ⟨a, v, ha, hv, ordered⟩
    exact ((realize_mapsTo E ![action, actionProduct, vectors] 0 1 2).mp actionMap).2 p r hp edge
  have addOutput (a b r : M) (ha : E a vectors) (hb : E b vectors)
      (step : StepValue E add a b r) : E r vectors := by
    obtain ⟨p, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![addSquare, vectors, vectors] 0 1 2).mp addCart p).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![add, addSquare, vectors] 0 1 2).mp addMap).2 p r hp edge
  have total (pair : M) (hp : E pair product) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc ![add, action] pair) result) combinationStep := by
    obtain ⟨state, letter, hs, hl, ordered⟩ :=
      ((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp productCart pair).mp hp
    obtain ⟨scalar, vector, ha, hv, orderedLetter⟩ :=
      ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    obtain ⟨scaled, ⟨hscaled, scale⟩, uniqueScale⟩ := existsUnique_actionValue E model actionCart actionMap ha hv
    obtain ⟨result, ⟨_, sum⟩, uniqueSum⟩ := existsUnique_stepValue E model addCart addMap hs hscaled
    refine ⟨result, (realize_combinationStep E add action pair result).mpr
      ⟨state, letter, scalar, vector, scaled, ordered, orderedLetter, scale, sum⟩, ?_⟩
    intro result' resultSpec
    obtain ⟨state', letter', scalar', vector', scaled', ordered', letterOrdered', scale', sum'⟩ :=
      (realize_combinationStep E add action pair result').mp resultSpec
    obtain ⟨eqState, eqLetter⟩ := orderedPair_injective E ordered' ordered
    subst state'
    subst letter'
    obtain ⟨eqScalar, eqVector⟩ := orderedPair_injective E letterOrdered' orderedLetter
    subst scalar'
    subst vector'
    have eqScaled := uniqueScale scaled' ⟨actionOutput scalar vector scaled' ha hv scale', scale'⟩
    subst scaled'
    exact uniqueSum result' ⟨addOutput state scaled result' hs hscaled sum', sum'⟩
  obtain ⟨op, graph, edges⟩ := exists_functionGraph E model combinationStep ![add, action] product total
  have spec (pair result : M) : EdgeSpec E op pair result ↔ E pair product ∧
      ∃ state letter scalar vector scaled,
        OrderedPairSpec E pair state letter ∧ OrderedPairSpec E letter scalar vector ∧
        StepValue E action scalar vector scaled ∧ StepValue E add state scaled result :=
    (realize_edge E ![op, pair, result] 0 1 2).symm.trans
      ((edges pair result).trans (and_congr_right fun _ => realize_combinationStep E add action pair result))
  have maps : Realize E ![op, product, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![op, product, vectors] 0 1 2).mpr ⟨graph, ?_⟩
    intro pair result hp edge
    obtain ⟨state, letter, hs, hl, ordered⟩ :=
      ((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp productCart pair).mp hp
    obtain ⟨scalar, vector, ha, hv, letterOrder⟩ :=
      ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    obtain ⟨_, state', letter', scalar', vector', scaled, ordered', letterOrdered', scale, sum⟩ := (spec pair result).mp edge
    obtain ⟨es, el⟩ := orderedPair_injective E ordered' ordered
    subst state'
    subst letter'
    obtain ⟨ea, ev⟩ := orderedPair_injective E letterOrdered' letterOrder
    subst scalar'
    subst vector'
    exact addOutput state scaled result hs (actionOutput scalar vector scaled ha hv scale) sum
  refine ⟨alphabet, product, op, alphabetCart, productCart, maps, ?_⟩
  intro state letter result
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨hp, state', letter', scalar, vector, scaled, ordered', letterOrder, scale, sum⟩ := (spec pair result).mp edge
    obtain ⟨es, el⟩ := orderedPair_injective E ordered' ordered
    subst state'
    subst letter'
    obtain ⟨state2, letter2, hs, hl, ordered2⟩ := ((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp productCart pair).mp hp
    obtain ⟨eqState, eqLetter⟩ := orderedPair_injective E ordered2 ordered
    subst state2
    subst letter2
    exact ⟨hs, hl, scalar, vector, scaled, letterOrder, scale, sum⟩
  · rintro ⟨hs, hl, scalar, vector, scaled, letterOrder, scale, sum⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model state letter
    have hp := ((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp productCart pair).mpr
      ⟨state, letter, hs, hl, ordered⟩
    exact ⟨pair, ordered, (spec pair result).mpr ⟨hp, state, letter, scalar, vector, scaled, ordered, letterOrder, scale, sum⟩⟩

end OAI.PartitionConsistency.InternalLinearCombinationStep

end

/- InternalLinearBasis · Frederico Cançado, CC BY 4.0. -/
section

/-!
# First-order finite linear combinations and bases

A finite combination uses an internal natural-number length, a scalar
coefficient function, and an injection of positions into the candidate basis.
Its evaluation is an internal word fold using the linear-combination step.
The basis predicate requires spanning and uniqueness of the zero combination.
-/

namespace OAI.PartitionConsistency.InternalLinearBasis

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordCodes InternalWordFold

variable {M : Type*} (E : M → M → Prop)

def Combination (w scalars basis alphabet code coefficients : M) : Prop :=
  ∃ length vectors word, E length w ∧
    Realize E ![coefficients, length, scalars] (mapsTo 0 1 2) ∧
    Realize E ![vectors, length, basis] (injection 0 1 2) ∧
    Realize E ![word, length, alphabet] (mapsTo 0 1 2) ∧
    OrderedPairSpec E code length word ∧
    ∀ i, E i length → ∃ scalar vector letter, EdgeSpec E coefficients i scalar ∧
      EdgeSpec E vectors i vector ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter scalar vector

def combination {n : ℕ} (w scalars basis alphabet code coefficients : Fin n) : Formula n :=
  let point : Formula 10 := (Formula.mem 9 6).imp (.ex (.ex (.ex
    ((edge 5 9 10).conj ((edge 7 9 11).conj ((edge 8 9 12).conj (orderedPair 12 10 11)))))))
  let body : Formula 9 := (Formula.mem 6 0).conj ((mapsTo 5 6 1).conj
    ((injection 7 6 2).conj ((mapsTo 8 6 3).conj ((orderedPair 4 6 8).conj (.all point)))))
  rename ![w, scalars, basis, alphabet, code, coefficients] (.ex (.ex (.ex body)) : Formula 6)

theorem realize_combination {n : ℕ} (v : Fin n → M) (w scalars basis alphabet code coefficients : Fin n) :
    Realize E v (combination w scalars basis alphabet code coefficients) ↔
      Combination E (v w) (v scalars) (v basis) (v alphabet) (v code) (v coefficients) := by
  simp [combination, Combination, Realize, realize_mapsTo, realize_injection, realize_orderedPair,
    realize_edge, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

/-- A basis spans through finite folds and has only the trivial finite
linear relation, with each basis vector appearing at most once. -/
def BasisSpec (w scalars vectors basis scalarZero vectorZero alphabet eval : M) : Prop :=
  (∀ x, E x basis → E x vectors) ∧
  (∀ x, E x vectors → ∃ code coefficients,
    Combination E w scalars basis alphabet code coefficients ∧
      WordFold E w alphabet eval vectors vectorZero code x) ∧
  ∀ code coefficients, Combination E w scalars basis alphabet code coefficients →
    WordFold E w alphabet eval vectors vectorZero code vectorZero →
      ∀ i c, EdgeSpec E coefficients i c → c = scalarZero

def linearBasis {n : ℕ} (w scalars vectors basis scalarZero vectorZero alphabet eval : Fin n) : Formula n :=
  let spans : Formula 8 := .all ((Formula.mem 8 2).imp (.ex (.ex
    ((combination 0 1 3 6 9 10).conj (wordFold 0 6 7 2 5 9 8)))))
  let independent : Formula 8 := .all (.all ((combination 0 1 3 6 8 9).imp
    ((wordFold 0 6 7 2 5 8 5).imp (.all (.all ((edge 9 10 11).imp (Formula.equal 11 4)))))))
  rename ![w, scalars, vectors, basis, scalarZero, vectorZero, alphabet, eval]
    ((subset 3 2).conj (spans.conj independent) : Formula 8)

theorem realize_linearBasis {n : ℕ} (v : Fin n → M)
    (w scalars vectors basis scalarZero vectorZero alphabet eval : Fin n) :
    Realize E v (linearBasis w scalars vectors basis scalarZero vectorZero alphabet eval) ↔
      BasisSpec E (v w) (v scalars) (v vectors) (v basis) (v scalarZero) (v vectorZero) (v alphabet) (v eval) := by
  simp [linearBasis, BasisSpec, Realize, realize_subset, realize_combination, realize_wordFold,
    realize_edge, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

/-- The combination-fold alphabet and transition are exactly the scalar-vector
pairs and the operation `state + scalar • vector`. -/
def CombinationSetup (scalars vectors add action alphabet product eval : M) : Prop :=
  Realize E ![alphabet, scalars, vectors] (cartesian 0 1 2) ∧
  Realize E ![product, vectors, alphabet] (cartesian 0 1 2) ∧
  Realize E ![eval, product, vectors] (mapsTo 0 1 2) ∧
  ∀ state letter result, StepValue E eval state letter result ↔
    E state vectors ∧ E letter alphabet ∧ ∃ scalar vector scaled,
      OrderedPairSpec E letter scalar vector ∧ StepValue E action scalar vector scaled ∧
        StepValue E add state scaled result

def combinationSetup {n : ℕ} (scalars vectors add action alphabet product eval : Fin n) : Formula n :=
  let step : Formula 10 := (stepValue 6 7 8 9).iff
    ((Formula.mem 7 1).conj ((Formula.mem 8 4).conj (.ex (.ex (.ex
      ((orderedPair 8 10 11).conj ((stepValue 3 10 11 12).conj (stepValue 2 7 12 9))))))))
  rename ![scalars, vectors, add, action, alphabet, product, eval]
    ((cartesian 4 0 1).conj ((cartesian 5 1 4).conj
      ((mapsTo 6 5 1).conj (.all (.all (.all step))))) : Formula 7)

theorem realize_combinationSetup {n : ℕ} (v : Fin n → M) (scalars vectors add action alphabet product eval : Fin n) :
    Realize E v (combinationSetup scalars vectors add action alphabet product eval) ↔
      CombinationSetup E (v scalars) (v vectors) (v add) (v action) (v alphabet) (v product) (v eval) := by
  simp [combinationSetup, CombinationSetup, Realize, realize_cartesian, realize_mapsTo,
    realize_stepValue, realize_orderedPair, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]
  intro _ _ _ _
  constructor
  · intro h x y z
    refine ⟨(h x y z).1, ?_⟩
    rintro ⟨hx, hy, s, v, t, order, scale, sum⟩
    exact (h x y z).2 hx hy s v t order scale sum
  · intro h x y z
    refine ⟨(h x y z).mp, ?_⟩
    exact fun hx hy s v t order scale sum => (h x y z).mpr ⟨hx,hy,s,v,t,order,scale,sum⟩

/-- Every pair of suitable operation tables admits a combination setup. -/
theorem exists_combinationSetup (model : Models E ZF)
    {scalars vectors actionProduct action addSquare add : M}
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addCart : Realize E ![addSquare, vectors, vectors] (cartesian 0 1 2))
    (addMap : Realize E ![add, addSquare, vectors] (mapsTo 0 1 2)) :
    ∃ alphabet product eval, CombinationSetup E scalars vectors add action alphabet product eval :=
  InternalLinearCombinationStep.exists_combinationStep E model actionCart actionMap addCart addMap

end OAI.PartitionConsistency.InternalLinearBasis

end

/- InternalBasisNonzero · Frederico Cançado, CC BY 4.0. -/
section

/-! Nonzero vectors have a nonzero coefficient in any basis expansion. -/

namespace OAI.PartitionConsistency.InternalBasisNonzero

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalWordInduction InternalWordOperations InternalLinearBasis InternalFields
open InternalGroupTable InternalFunctionVectorSpace InternalFiniteChainInvariant
open InternalOrdinalBounds InternalOrdinalOrder InternalOmegaBounds

variable {M : Type*} (E : M → M → Prop)

/-- Multiplication of a vector by scalar zero gives vector zero. -/
theorem zeroScalar_action (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action vector result : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (vectorIn : E vector vectors) (step : StepValue E action scalarZero vector result) : result = zero := by
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  have stepCopy := step
  obtain ⟨pair, ordered, edge⟩ := stepCopy
  have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
    ⟨scalarZero, vector, field.scalarLaws.addGroup.1, vectorIn, ordered⟩
  have resultIn := actionInfo.2 pair result pairIn edge
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨sum, ⟨_, sumStep⟩, _⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 resultIn resultIn
  have scalarZeroSum := (field.scalarLaws.addGroup.2.2.2.2.1 scalarZero field.scalarLaws.addGroup.1).1
  have idem := space.scalarDistrib scalarZero scalarZero scalarZero vector result result result sum
    field.scalarLaws.addGroup.1 field.scalarLaws.addGroup.1 field.scalarLaws.addGroup.1 vectorIn
    scalarZeroSum step step step sumStep
  subst sum
  obtain ⟨inverse, inverseIn, inverseStep, _⟩ := space.additiveGroup.2.2.2.2.2 result resultIn
  exact (space.additiveGroup.2.2.2.1 result result inverse result zero zero result
    resultIn resultIn inverseIn sumStep inverseStep inverseStep (space.additiveGroup.2.2.2.2.1 result resultIn).2).symm

/-- An internal finite linear combination all of whose coefficients vanish
has vector-zero value. -/
theorem combination_allZero_value (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval code coefficients result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (combination : Combination E w scalars basis alphabet code coefficients)
    (fold : WordFold E w alphabet eval vectors zero code result)
    (allZero : ∀ i a, EdgeSpec E coefficients i a → a = scalarZero) : result = zero := by
  obtain ⟨n, basisWord, word, hn, coefMap, basisInj, wordMap, pair, terms⟩ := combination
  obtain ⟨len, f, trace, run, pair', resultEdge⟩ := fold
  obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair' pair
  subst len; subst f
  obtain ⟨len, word', traceDomain, _, pair', _, runOn⟩ := run
  obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair' pair
  subst len; subst word'
  obtain ⟨next, nextIn, successor⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
  have sameDomain := successor_unique E model runOn.1 successor
  subst next
  obtain ⟨empty, _, emptySpec⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.1
  have traceInfo := (realize_mapsTo E ![trace, traceDomain, vectors] 0 1 2).mp runOn.2.1
  have wordInfo := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
  let p : Formula 2 := Formula.equal 1 0
  let params : Fin 1 → M := ![zero]
  have atState (state : M) : Realize E (Fin.snoc params state) p ↔ state = zero := by rfl
  have preserved := finiteChain_invariant E model omegaSpec emptySpec nextIn traceInfo.1
    (fun _ => runOn.2.2.1 empty emptySpec) p params ((atState zero).mpr rfl) (by
      intro i j old new hi hj next oldEdge newEdge oldProp
      have iInN : E i n := by
        have iInJ := (next i).mpr (.inr rfl)
        rcases (runOn.1 j).mp hj with old | eq
        · exact ordinal_transitive E (ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) hn) old iInJ
        · exact eq ▸ iInJ
      obtain ⟨scalar, vector, letter, coefEdge, _, wordEdge, letterPair⟩ := terms i iInN
      have scalarEq := allZero i scalar coefEdge
      subst scalar
      have traceOld : old = zero := (atState old).mp oldProp
      subst old
      have evalStep := runOn.2.2.2 i j zero letter new iInN next oldEdge wordEdge newEdge
      obtain ⟨_, _, scalar', vector', scaled, letterPair', scaleStep, sumStep⟩ := (setup.2.2.2 zero letter new).mp evalStep
      obtain ⟨eqScalar, eqVector⟩ := orderedPair_injective E letterPair' letterPair
      subst scalar'; subst vector'
      have letterIn := wordInfo.2 i letter iInN wordEdge
      obtain ⟨_, _, _, vectorIn, ordered⟩ := ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp setup.1 letter).mp letterIn
      have eqVector := (orderedPair_injective E ordered letterPair).2
      subst vector
      have scaledZero := zeroScalar_action E model field space vectorIn scaleStep
      subst scaled
      have newIn := traceInfo.2 j new hj newEdge
      have zeroSum := (space.additiveGroup.2.2.2.2.1 zero space.additiveGroup.1).1
      have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
        (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
          ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
      obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1
        space.additiveGroup.1 space.additiveGroup.1
      have eq := (unique new ⟨newIn, sumStep⟩).trans (unique zero ⟨space.additiveGroup.1, zeroSum⟩).symm
      exact (atState new).mpr eq)
  have nIn : E n traceDomain := (runOn.1 n).mpr (.inr rfl)
  exact (atState result).mp (preserved n nIn result resultEdge)

/-- Any nonzero vector spanned by the encoded basis has an internally
presented finite expansion with at least one nonzero coefficient. -/
theorem basis_nonzero_has_nonzero_coefficient (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval point : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (pointIn : E point vectors) (nonzero : point ≠ zero) :
    ∃ code coefficients i coefficient, Combination E w scalars basis alphabet code coefficients ∧
      WordFold E w alphabet eval vectors zero code point ∧ EdgeSpec E coefficients i coefficient ∧
      coefficient ≠ scalarZero := by
  classical
  obtain ⟨code, coefficients, combination, fold⟩ := basisSpec.2.1 point pointIn
  have existsNonzero : ∃ i coefficient, EdgeSpec E coefficients i coefficient ∧ coefficient ≠ scalarZero := by
    by_contra none
    have allZero (i coefficient : M) (edge : EdgeSpec E coefficients i coefficient) : coefficient = scalarZero := by
      by_contra ne
      exact none ⟨i, coefficient, edge, ne⟩
    exact nonzero (combination_allZero_value E model omegaSpec field space setup combination fold allZero)
  obtain ⟨i, coefficient, edge, ne⟩ := existsNonzero
  exact ⟨code, coefficients, i, coefficient, combination, fold, edge, ne⟩

/-- A nonzero vector has a basis vector with a nonzero, invertible
coefficient in an internal finite expansion. -/
theorem basis_nonzero_has_invertible_term (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval point : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (pointIn : E point vectors) (nonzero : point ≠ zero) :
    ∃ code coefficients n basisWord word i coefficient basisVector inverse,
      Combination E w scalars basis alphabet code coefficients ∧ WordFold E w alphabet eval vectors zero code point ∧
      E n w ∧ OrderedPairSpec E code n word ∧ E i n ∧ EdgeSpec E coefficients i coefficient ∧
      EdgeSpec E basisWord i basisVector ∧ E basisVector basis ∧ E inverse scalars ∧
      StepValue E scalarMul coefficient inverse one := by
  obtain ⟨code, coefficients, i, coefficient, combination, fold, coefficientEdge, ne⟩ :=
    basis_nonzero_has_nonzero_coefficient E model omegaSpec field space setup basisSpec pointIn nonzero
  have copy := combination
  obtain ⟨n, basisWord, word, hn, coefMap, basisInj, _, pair, terms⟩ := copy
  have coefInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coefMap
  have iIn := edge_mem_domain E coefInfo.1 coefficientEdge
  obtain ⟨coefficient', basisVector, _, coefficientEdge', vectorEdge, _, _⟩ := terms i iIn
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp coefInfo.1).2 i iIn
  have same := (unique coefficient' coefficientEdge').trans (unique coefficient coefficientEdge).symm
  subst coefficient'
  have basisInfo := (realize_mapsTo E ![basisWord, n, basis] 0 1 2).mp
    ((realize_injection E ![basisWord, n, basis] 0 1 2).mp basisInj).1
  have basisIn := basisInfo.2 i basisVector iIn vectorEdge
  have coefficientIn := coefInfo.2 i coefficient iIn coefficientEdge
  obtain ⟨inverse, inverseIn, inverseStep⟩ := field.inverse coefficient coefficientIn ne
  exact ⟨code, coefficients, n, basisWord, word, i, coefficient, basisVector, inverse,
    combination, fold, hn, pair, iIn, coefficientEdge, vectorEdge, basisIn, inverseIn, inverseStep⟩







end OAI.PartitionConsistency.InternalBasisNonzero

end

/- InternalZeroInsertion · Frederico Cançado, CC BY 4.0. -/
section

/-! Appending or reordering an inserted zero preserves an internal group fold. -/

namespace OAI.PartitionConsistency.InternalZeroInsertion

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordFold InternalWordFoldLaws InternalGroupTable
open InternalZeroWordFold InternalEnumerationReordering InternalTranspositionInduction

variable {M : Type*} (E : M → M → Prop)

/-- Appending the group identity to an internal word leaves its fold unchanged. -/
theorem wordFold_append_identity (model : Models E ZF)
    {w carrier square op zero before after x y : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (append : Realize E ![before, zero, after] (wordAppend 0 1 2))
    (beforeFold : WordFold E w carrier op carrier zero before x)
    (afterFold : WordFold E w carrier op carrier zero after y) : x = y := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have step := wordFold_append_value E model omegaSpec cart group.2.2.1 group.1 append beforeFold afterFold
  have xIn := wordFold_result_mem E beforeFold
  have yIn := wordFold_result_mem E afterFold
  obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart group.2.2.1 xIn group.1
  exact (unique x ⟨xIn, (group.2.2.2.2.1 x xIn).2⟩).trans (unique y ⟨yIn, step⟩).symm

/-- Inserting the identity anywhere, described by appending it and then
reordering the longer word, leaves the fold unchanged. -/
theorem wordFold_reordered_append_identity (model : Models E ZF)
    {w carrier square op zero before appended after x y z : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (append : Realize E ![before, zero, appended] (wordAppend 0 1 2))
    (reorder : WordReordering E w carrier appended after)
    (beforeFold : WordFold E w carrier op carrier zero before x)
    (appendedFold : WordFold E w carrier op carrier zero appended y)
    (afterFold : WordFold E w carrier op carrier zero after z) : x = z := by
  exact (wordFold_append_identity E model omegaSpec group append beforeFold appendedFold).trans
    (wordFold_reordering_invariant E model omegaSpec group comm appended after y z reorder appendedFold afterFold)

/-- Appending a basis term with zero coefficient preserves the value of
an encoded linear-combination fold. -/
theorem combinationFold_append_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval before letter after vector x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : InternalFunctionVectorSpace.VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : InternalLinearBasis.CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (letterPair : OrderedPairSpec E letter scalarZero vector)
    (vectorIn : E vector vectors)
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (beforeFold : WordFold E w alphabet eval vectors zero before x)
    (afterFold : WordFold E w alphabet eval vectors zero after y) : x = y := by
  have transition := wordFold_append_value E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1
    append beforeFold afterFold
  obtain ⟨_, _, scalar', vector', scaled, pair', scale, sum⟩ := (setup.2.2.2 x letter y).mp transition
  obtain ⟨eqScalar, eqVector⟩ := orderedPair_injective E pair' letterPair
  subst scalar'
  subst vector'
  have scaledZero := InternalBasisNonzero.zeroScalar_action E model field space vectorIn scale
  subst scaled
  have xIn := wordFold_result_mem E beforeFold
  have yIn := wordFold_result_mem E afterFold
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 xIn space.additiveGroup.1
  exact (unique x ⟨xIn, (space.additiveGroup.2.2.2.2.1 x xIn).2⟩).trans (unique y ⟨yIn, sum⟩).symm






end OAI.PartitionConsistency.InternalZeroInsertion

end

/- InternalWordFoldSimulation · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Simulation of internal finite folds

An internal relation between two state spaces that relates the initial
states and is preserved by corresponding letter steps relates every pair of
states in the two runs. The induction is over the model's own omega.
-/

namespace OAI.PartitionConsistency.InternalWordFoldSimulation

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold

variable {M : Type*} (E : M → M → Prop)

/-- Corresponding positions in two finite runs remain related under a
step-preserving internal relation. -/
theorem wordRuns_simulate (model : Models E ZF)
    {w alphabet opA opB statesA statesB initialA initialB n word k traceA traceB relationGraph : M}
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w)
    (hWord : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (hA : RunOn E opA statesA initialA n word k traceA)
    (hB : RunOn E opB statesB initialB n word k traceB)
    (base : EdgeSpec E relationGraph initialA initialB)
    (step : ∀ a b letter a' b', E a statesA → E b statesB → E letter alphabet →
      EdgeSpec E relationGraph a b → StepValue E opA a letter a' → StepValue E opB b letter b' →
      EdgeSpec E relationGraph a' b') :
    ∀ i, E i k → ∀ a b, EdgeSpec E traceA i a → EdgeSpec E traceB i b → EdgeSpec E relationGraph a b := by
  obtain ⟨j, hj, hSucc⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 n hn
  have hk : E k w := (successor_unique E model hA.1 hSucc).symm ▸ hj
  have ordW := omega_is_ordinal E model hOmega
  have ordK := ordinal_of_mem E model ordW hk
  have wordMap := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp hWord
  have wordTotal := ((realize_functionOn E ![word, n] 0 1).mp wordMap.1).2
  have aMap := (realize_mapsTo E ![traceA, k, statesA] 0 1 2).mp hA.2.1
  have bMap := (realize_mapsTo E ![traceB, k, statesB] 0 1 2).mp hB.2.1
  have aTotal := ((realize_functionOn E ![traceA, k] 0 1).mp aMap.1).2
  have bTotal := ((realize_functionOn E ![traceB, k] 0 1).mp bMap.1).2
  let invariant : Formula 5 := .all (.all ((Formula.mem 4 0).imp
    ((edge 1 4 5).imp ((edge 2 4 6).imp (edge 3 5 6)))))
  have calibrated (i : M) : Realize E (Fin.snoc (![k, traceA, traceB, relationGraph] : Fin 4 → M) i) invariant ↔
      ∀ a b, E i k → EdgeSpec E traceA i a → EdgeSpec E traceB i b → EdgeSpec E relationGraph a b := by
    simp [invariant, Realize, realize_edge, Fin.snoc, Fin.castPred, Fin.castLT]
  have all := omega_induction E model hOmega invariant ![k, traceA, traceB, relationGraph] (by
    intro i _ hi
    apply (calibrated i).mpr
    intro a b hiK ha hb
    obtain ⟨u, _, uniqueA⟩ := aTotal i hiK
    obtain ⟨v, _, uniqueB⟩ := bTotal i hiK
    have ea : a = initialA := (uniqueA a ha).trans (uniqueA initialA (hA.2.2.1 i hi)).symm
    have eb : b = initialB := (uniqueB b hb).trans (uniqueB initialB (hB.2.2.1 i hi)).symm
    exact ea.symm ▸ eb.symm ▸ base) (by
    intro i j _ _ hNext ih
    apply (calibrated j).mpr
    intro a' b' hjK ha' hb'
    have hiK := ordinal_transitive E ordK hjK ((hNext i).mpr (.inr rfl))
    have hiN : E i n := ((hA.1 i).mp hiK).elim id (fun eq => by
      subst n
      have eq := successor_unique E model hNext hA.1
      exact (mem_irrefl E model k (eq ▸ hjK)).elim)
    obtain ⟨a, ha, _⟩ := aTotal i hiK
    obtain ⟨b, hb, _⟩ := bTotal i hiK
    obtain ⟨letter, hl, _⟩ := wordTotal i hiN
    have related := (calibrated i).mp ih a b hiK ha hb
    exact step a b letter a' b' (aMap.2 i a hiK ha) (bMap.2 i b hiK hb)
      (wordMap.2 i letter hiN hl) related
      (hA.2.2.2 i j a letter a' hiN hNext ha hl ha')
      (hB.2.2.2 i j b letter b' hiN hNext hb hl hb'))
  intro i hi a b ha hb
  exact (calibrated i).mp (all i (ordinal_transitive E ordW hk hi)) a b hi ha hb

/-- The final values of two folds are related when their steps simulate. -/
theorem wordFold_simulate (model : Models E ZF)
    {w alphabet opA opB statesA statesB initialA initialB code resultA resultB relationGraph : M}
    (hOmega : Realize E ![w] (omega 0))
    (foldA : WordFold E w alphabet opA statesA initialA code resultA)
    (foldB : WordFold E w alphabet opB statesB initialB code resultB)
    (base : EdgeSpec E relationGraph initialA initialB)
    (step : ∀ a b letter a' b', E a statesA → E b statesB → E letter alphabet →
      EdgeSpec E relationGraph a b → StepValue E opA a letter a' → StepValue E opB b letter b' →
      EdgeSpec E relationGraph a' b') : EdgeSpec E relationGraph resultA resultB := by
  obtain ⟨n, word, traceA, runA, pairA, resultEdgeA⟩ := foldA
  obtain ⟨n', word', traceB, runB, pairB, resultEdgeB⟩ := foldB
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairA pairB
  obtain ⟨na, wa, k, hn, pair, wordMap, runA⟩ := runA
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairA pair
  obtain ⟨nb, wb, k', _, pair, _, runB⟩ := runB
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairA pair
  have eqK := successor_unique E model runB.1 runA.1
  subst k'
  have inK : E n k := (runA.1 n).mpr (.inr rfl)
  exact wordRuns_simulate E model hOmega hn wordMap runA runB base step n inK resultA resultB resultEdgeA resultEdgeB

end OAI.PartitionConsistency.InternalWordFoldSimulation

end
