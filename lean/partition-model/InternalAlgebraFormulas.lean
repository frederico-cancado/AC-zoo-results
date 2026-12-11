import InternalFunctionVectorSpace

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
