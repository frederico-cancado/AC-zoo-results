import InternalPowersetDuality
import InternalDiscreteCoverEquivalence

/-! First-order encoding of the powerset prime-ideal/ultrafilter equivalence. -/

namespace OAI.PartitionConsistency.InternalPowersetPrinciples

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
  InternalPowersetDuality InternalDiscreteCoverEquivalence

set_option maxHeartbeats 200000

variable {M : Type*} (E : M → M → Prop)

def binaryUnion {n : ℕ} (A B C : Fin n) : Formula n :=
  rename ![A, B, C] (.all ((Formula.mem 3 2).iff
    ((Formula.mem 3 0).disj (Formula.mem 3 1))) : Formula 3)

theorem realize_binaryUnion {n : ℕ} (v : Fin n → M) (A B C : Fin n) :
    Realize E v (binaryUnion A B C) ↔
      ∀ x, E x (v C) ↔ E x (v A) ∨ E x (v B) := by
  simp [binaryUnion, Realize, iff_def, Fin.snoc, Fin.castLT]

def filterFormula {n : ℕ} (space family : Fin n) : Formula n :=
  let noEmpty : Formula 2 := .all ((empty 2).imp (Formula.mem 2 1).neg)
  let upward : Formula 2 := .all (.all
    (((Formula.mem 2 1).conj ((subset 2 3).conj (subset 3 0))).imp (Formula.mem 3 1)))
  let interClosed : Formula 2 := .all (.all
    (((Formula.mem 2 1).conj (Formula.mem 3 1)).imp
      (.ex ((intersectionSet 2 3 4).conj (Formula.mem 4 1)))))
  rename ![space, family] ((coverSubsets 0 1).conj ((Formula.mem 0 1).conj
    (noEmpty.conj (upward.conj interClosed))) : Formula 2)

theorem realize_filterFormula {n : ℕ} (v : Fin n → M) (space family : Fin n) :
    Realize E v (filterFormula space family) ↔ ProperFilter E (v space) (v family) := by
  simp [filterFormula, ProperFilter, Intersection, Realize, realize_coverSubsets,
    realize_empty, EmptySpec, realize_subset, realize_intersectionSet,
    Function.comp_def, Fin.snoc, Fin.castLT, and_imp]

def idealFormula {n : ℕ} (space family : Fin n) : Formula n :=
  let hasEmpty : Formula 2 := .all ((empty 2).imp (Formula.mem 2 1))
  let downward : Formula 2 := .all (.all
    (((Formula.mem 3 1).conj (subset 2 3)).imp (Formula.mem 2 1)))
  let unionClosed : Formula 2 := .all (.all
    (((Formula.mem 2 1).conj (Formula.mem 3 1)).imp
      (.ex ((binaryUnion 2 3 4).conj (Formula.mem 4 1)))))
  rename ![space, family] ((coverSubsets 0 1).conj (hasEmpty.conj
    ((Formula.mem 0 1).neg.conj (downward.conj unionClosed))) : Formula 2)

theorem realize_idealFormula {n : ℕ} (v : Fin n → M) (space family : Fin n) :
    Realize E v (idealFormula space family) ↔ ProperIdeal E (v space) (v family) := by
  simp [idealFormula, ProperIdeal, Realize, realize_coverSubsets, realize_empty,
    EmptySpec, realize_subset, realize_binaryUnion, Function.comp_def, Fin.snoc, Fin.castLT, and_imp]

def primeFormula {n : ℕ} (space family : Fin n) : Formula n :=
  let prime : Formula 2 := .all (.all (.all
    (((subset 2 0).conj ((subset 3 0).conj ((intersectionSet 2 3 4).conj
      (Formula.mem 4 1)))).imp ((Formula.mem 2 1).disj (Formula.mem 3 1)))))
  rename ![space, family] ((idealFormula 0 1).conj prime : Formula 2)

theorem realize_primeFormula {n : ℕ} (v : Fin n → M) (space family : Fin n) :
    Realize E v (primeFormula space family) ↔ PrimeIdeal E (v space) (v family) := by
  simp [primeFormula, PrimeIdeal, Intersection, Realize, realize_idealFormula,
    realize_subset, realize_intersectionSet, Function.comp_def, Fin.snoc, Fin.castLT, and_imp]

def ultrafilterFormula {n : ℕ} (space family : Fin n) : Formula n :=
  let decides : Formula 2 := .all ((subset 2 0).imp
    ((Formula.mem 2 1).disj (.ex ((complementFormula 0 2 3).conj (Formula.mem 3 1)))))
  rename ![space, family] ((filterFormula 0 1).conj decides : Formula 2)

theorem realize_ultrafilterFormula {n : ℕ} (v : Fin n → M) (space family : Fin n) :
    Realize E v (ultrafilterFormula space family) ↔
      InternalPowersetDuality.Ultrafilter E (v space) (v family) := by
  simp [ultrafilterFormula, InternalPowersetDuality.Ultrafilter, Realize,
    realize_filterFormula, realize_subset,
    realize_complementFormula, Function.comp_def, Fin.snoc, Fin.castLT]

def powersetBPIFormula : Sentence :=
  .all (.all ((idealFormula 0 1).imp
    (.ex ((primeFormula 0 2).conj (subset 1 2)))))

theorem realize_powersetBPIFormula :
    Realize E Fin.elim0 powersetBPIFormula ↔ PowersetBPI E := by
  simp [powersetBPIFormula, PowersetBPI, Realize, realize_idealFormula,
    realize_primeFormula, realize_subset, Fin.snoc, Fin.castLT]

def ultrafilterExtensionFormula : Sentence :=
  .all (.all ((filterFormula 0 1).imp
    (.ex ((ultrafilterFormula 0 2).conj (subset 1 2)))))

theorem realize_ultrafilterExtensionFormula :
    Realize E Fin.elim0 ultrafilterExtensionFormula ↔ UltrafilterExtension E := by
  simp [ultrafilterExtensionFormula, UltrafilterExtension, Realize, realize_filterFormula,
    realize_ultrafilterFormula, realize_subset, Fin.snoc, Fin.castLT]

def powersetBPIIffUltrafilterExtension : Sentence :=
  powersetBPIFormula.iff ultrafilterExtensionFormula

theorem realize_powersetBPIIffUltrafilterExtension (model : Models E ZF) :
    Realize E Fin.elim0 powersetBPIIffUltrafilterExtension := by
  change (Realize E Fin.elim0 powersetBPIFormula → Realize E Fin.elim0 ultrafilterExtensionFormula) ∧
    (Realize E Fin.elim0 ultrafilterExtensionFormula → Realize E Fin.elim0 powersetBPIFormula)
  have iff := powersetBPI_iff_ultrafilterExtension E model
  exact ⟨fun h => (realize_ultrafilterExtensionFormula E).mpr
      (iff.mp ((realize_powersetBPIFormula E).mp h)),
    fun h => (realize_powersetBPIFormula E).mpr
      (iff.mpr ((realize_ultrafilterExtensionFormula E).mp h))⟩

/-- A finite derivation from first-order ZF of the encoded powerset
prime-ideal/ultrafilter equivalence. -/
theorem derives_powersetBPIIffUltrafilterExtension :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 powersetBPIIffUltrafilterExtension) := by
  classical
  let sentence := powersetBPIIffUltrafilterExtension
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_powersetBPIIffUltrafilterExtension member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalPowersetPrinciples
