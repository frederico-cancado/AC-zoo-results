import InternalBooleanTables

/-! First-order formulas for the internal Boolean-algebra ideal predicates. -/

namespace OAI.PartitionConsistency.InternalBooleanFormulas

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
  InternalSetOperations InternalPowersetDuality InternalPowersetPrinciples
  InternalBooleanIdeals InternalBooleanTables InternalAlgebraFormulas
  InternalDiscreteCoverEquivalence InternalWordFold

set_option maxHeartbeats 300000
variable {M : Type*} (E : M → M → Prop)

def tableIdealFormula {n : ℕ} (carrier meet join zero one ideal : Fin n) : Formula n :=
  let down : Formula 6 := .all (.all (((Formula.mem 6 0).conj
    ((Formula.mem 7 5).conj (stepValue 1 6 7 6))).imp (Formula.mem 6 5)))
  let closed : Formula 6 := .all (.all (.all (((Formula.mem 6 5).conj
    ((Formula.mem 7 5).conj (stepValue 2 6 7 8))).imp (Formula.mem 8 5))))
  rename ![carrier, meet, join, zero, one, ideal] ((subset 5 0).conj
    ((Formula.mem 3 5).conj ((Formula.mem 4 5).neg.conj (down.conj closed))) : Formula 6)

theorem realize_tableIdealFormula {n : ℕ} (v : Fin n → M)
    (carrier meet join zero one ideal : Fin n) :
    Realize E v (tableIdealFormula carrier meet join zero one ideal) ↔
      TableIdeal E (v carrier) (v meet) (v join) (v zero) (v one) (v ideal) := by
  simp [tableIdealFormula, TableIdeal, Realize, realize_subset, realize_stepValue,
    Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred, and_imp]

def tablePrimeFormula {n : ℕ} (carrier meet join zero one ideal : Fin n) : Formula n :=
  let prime : Formula 6 := .all (.all (.all (((Formula.mem 6 0).conj
    ((Formula.mem 7 0).conj ((stepValue 1 6 7 8).conj (Formula.mem 8 5)))).imp
      ((Formula.mem 6 5).disj (Formula.mem 7 5)))))
  rename ![carrier, meet, join, zero, one, ideal]
    ((tableIdealFormula 0 1 2 3 4 5).conj prime : Formula 6)

theorem realize_tablePrimeFormula {n : ℕ} (v : Fin n → M)
    (carrier meet join zero one ideal : Fin n) :
    Realize E v (tablePrimeFormula carrier meet join zero one ideal) ↔
      TablePrimeIdeal E (v carrier) (v meet) (v join) (v zero) (v one) (v ideal) := by
  simp [tablePrimeFormula, TablePrimeIdeal, Realize, realize_tableIdealFormula,
    realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred, and_imp]

def absorptionFormula {n : ℕ} (carrier inner outer : Fin n) : Formula n :=
  rename ![carrier, inner, outer] (.all (.all (.all
    (((Formula.mem 3 0).conj ((Formula.mem 4 0).conj (stepValue 1 3 4 5))).imp
      (stepValue 2 3 5 3)))) : Formula 3)

theorem realize_absorptionFormula {n : ℕ} (v : Fin n → M) (carrier inner outer : Fin n) :
    Realize E v (absorptionFormula carrier inner outer) ↔
      ∀ a b ab, E a (v carrier) → E b (v carrier) →
        StepValue E (v inner) a b ab → StepValue E (v outer) a ab a := by
  simp [absorptionFormula, Realize, realize_stepValue, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred, and_imp]

def complementLawFormula {n : ℕ} (carrier compl meet join zero one : Fin n) : Formula n :=
  rename ![carrier, compl, meet, join, zero, one] (.all (.all
    (((Formula.mem 6 0).conj (edge 1 6 7)).imp
      ((stepValue 2 6 7 4).conj (stepValue 3 6 7 5)))) : Formula 6)

theorem realize_complementLawFormula {n : ℕ} (v : Fin n → M)
    (carrier compl meet join zero one : Fin n) :
    Realize E v (complementLawFormula carrier compl meet join zero one) ↔
      ∀ a b, E a (v carrier) → EdgeSpec E (v compl) a b →
        StepValue E (v meet) a b (v zero) ∧ StepValue E (v join) a b (v one) := by
  simp [complementLawFormula, Realize, realize_edge, realize_stepValue, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred, and_imp]

def booleanTableFormula {n : ℕ} (carrier square compl meet join zero one : Fin n) : Formula n :=
  (cartesian square carrier carrier).conj ((mapsTo compl carrier carrier).conj
  ((mapsTo meet square carrier).conj ((mapsTo join square carrier).conj
  ((Formula.mem zero carrier).conj ((Formula.mem one carrier).conj
  ((operationComm carrier meet).conj ((operationComm carrier join).conj
  ((operationAssoc carrier meet).conj ((operationAssoc carrier join).conj
  ((absorptionFormula carrier join meet).conj ((absorptionFormula carrier meet join).conj
  ((operationVectorDistrib carrier join meet).conj
  ((operationLeftUnit carrier meet one).conj ((operationLeftUnit carrier join zero).conj
    (complementLawFormula carrier compl meet join zero one)))))))))))))))

theorem realize_booleanTableFormula {n : ℕ} (v : Fin n → M)
    (carrier square compl meet join zero one : Fin n) :
    Realize E v (booleanTableFormula carrier square compl meet join zero one) ↔
      BooleanTable E (v carrier) (v square) (v compl) (v meet) (v join) (v zero) (v one) := by
  simp only [booleanTableFormula, Realize]
  rw [realize_cartesian, realize_mapsTo, realize_mapsTo, realize_mapsTo,
    realize_operationComm, realize_operationComm, realize_operationAssoc, realize_operationAssoc,
    realize_absorptionFormula, realize_absorptionFormula, realize_operationVectorDistrib,
    realize_operationLeftUnit, realize_operationLeftUnit, realize_complementLawFormula]
  have cartEq := realize_cartesian E ![v square, v carrier, v carrier] 0 1 2
  have cmEq := realize_mapsTo E ![v compl, v carrier, v carrier] 0 1 2
  have mEq := realize_mapsTo E ![v meet, v square, v carrier] 0 1 2
  have jEq := realize_mapsTo E ![v join, v square, v carrier] 0 1 2
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,o,p,q⟩
    exact ⟨cartEq.mpr a, cmEq.mpr b, mEq.mpr c, jEq.mpr d, e, f, g, h, i, j, k, l, m, o, p, q⟩
  · intro h
    exact ⟨cartEq.mp h.cart, cmEq.mp h.complMap, mEq.mp h.meetMap, jEq.mp h.joinMap,
      h.zeroIn, h.oneIn, h.meetComm, h.joinComm, h.meetAssoc, h.joinAssoc,
      h.meetAbsorb, h.joinAbsorb, h.distrib, h.meetOne, h.joinZero, h.complement⟩

/-- The Boolean prime-ideal extension principle in the first-order language of sets. -/
def booleanPrimeIdealFormula : Sentence :=
  .all (.all (.all (.all (.all (.all (.all (.all
    (((booleanTableFormula 0 1 2 3 4 5 6).conj (tableIdealFormula 0 3 4 5 6 7)).imp
      (.ex ((tablePrimeFormula 0 3 4 5 6 8).conj (subset 7 8)))))))))))

theorem realize_booleanPrimeIdealFormula :
    Realize E Fin.elim0 booleanPrimeIdealFormula ↔ BooleanPrimeIdealExtension E := by
  simp [booleanPrimeIdealFormula, BooleanPrimeIdealExtension, Realize,
    realize_booleanTableFormula, realize_tableIdealFormula, realize_tablePrimeFormula,
    realize_subset, Fin.snoc, Fin.castLT, Fin.castPred, and_imp]

def booleanBPIImpliesUltrafilterExtension : Sentence :=
  booleanPrimeIdealFormula.imp ultrafilterExtensionFormula

theorem realize_booleanBPIImpliesUltrafilterExtension (model : Models E ZF) :
    Realize E Fin.elim0 booleanBPIImpliesUltrafilterExtension := by
  change Realize E Fin.elim0 booleanPrimeIdealFormula →
    Realize E Fin.elim0 ultrafilterExtensionFormula
  intro h
  exact (realize_ultrafilterExtensionFormula E).mpr
    (ultrafilterExtension_of_booleanPrimeIdealExtension E model
      ((realize_booleanPrimeIdealFormula E).mp h))

/-- A finite first-order ZF derivation of the encoded Boolean-prime-ideal
extension implication to ultrafilter extension. -/
theorem derives_booleanBPIImpliesUltrafilterExtension :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 booleanBPIImpliesUltrafilterExtension) := by
  classical
  let sentence := booleanBPIImpliesUltrafilterExtension
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _)
      (realize_booleanBPIImpliesUltrafilterExtension member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalBooleanFormulas
