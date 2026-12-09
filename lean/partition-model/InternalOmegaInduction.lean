import InternalAntichains

/-!
# Induction over the omega of an arbitrary model of ZF

Separation forms the internal subset satisfying a first-order formula. A
base case and a successor step make it inductive, so least inductiveness
puts every internal natural number in the subset.
-/

namespace OAI.PartitionConsistency.InternalOmegaInduction

open Formula SetLanguage InternalAntichains

variable {M : Type*} (E : M → M → Prop)

/-- Induction over the internal omega, with any first-order formula and internal parameters. -/
theorem omega_induction {n : ℕ} (model : Models E ZF) {w : M} (hOmega : Realize E ![w] (omega 0))
    (p : Formula (n + 1)) (v : Fin n → M)
    (base : ∀ z, E z w → EmptySpec E z → Realize E (Fin.snoc v z) p)
    (step : ∀ i j, E i w → E j w → SuccessorSpec E j i →
      Realize E (Fin.snoc v i) p → Realize E (Fin.snoc v j) p) :
    ∀ i, E i w → Realize E (Fin.snoc v i) p := by
  obtain ⟨good, hGood⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) v w
  obtain ⟨hInd, hLeast⟩ := (realize_omega E ![w] 0).mp hOmega
  have goodInductive : InductiveSpec E good := by
    constructor
    · obtain ⟨z, hz, hzEmpty⟩ := hInd.1
      exact ⟨z, (hGood z).mpr ⟨hz, base z hz hzEmpty⟩, hzEmpty⟩
    · intro i hi
      obtain ⟨inOmega, hiP⟩ := (hGood i).mp hi
      obtain ⟨j, hj, successor⟩ := hInd.2 i inOmega
      exact ⟨j, (hGood j).mpr ⟨hj, step i j inOmega hj successor hiP⟩, successor⟩
  exact fun i hi => ((hGood i).mp (hLeast good goodInductive i hi)).2

/-- The indicated number is zero or the successor of another member of `w`. -/
def zeroOrSuccessor {n : ℕ} (w number : Fin n) : Formula n :=
  rename ![w, number] ((empty 1).disj (.ex ((Formula.mem 2 0).conj (successor 1 2))) : Formula 2)

theorem realize_zeroOrSuccessor {n : ℕ} (v : Fin n → M) (w number : Fin n) :
    Realize E v (zeroOrSuccessor w number) ↔
      EmptySpec E (v number) ∨ ∃ before, E before (v w) ∧ SuccessorSpec E (v number) before := by
  simp [zeroOrSuccessor, Realize, realize_empty, realize_successor, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- Every internal natural number is zero or has an internal natural predecessor. -/
theorem omega_zero_or_successor (model : Models E ZF) {w number : M}
    (hOmega : Realize E ![w] (omega 0)) (hNumber : E number w) :
    EmptySpec E number ∨ ∃ before, E before w ∧ SuccessorSpec E number before := by
  let p : Formula 2 := zeroOrSuccessor 0 1
  have atNumber (i : M) : Realize E (Fin.snoc ![w] i) p ↔
      EmptySpec E i ∨ ∃ before, E before w ∧ SuccessorSpec E i before :=
    realize_zeroOrSuccessor E (Fin.snoc ![w] i) 0 1
  refine (atNumber number).mp (omega_induction E model hOmega p ![w] ?_ ?_ number hNumber)
  · exact fun i _ emptyI => (atNumber i).mpr (.inl emptyI)
  · exact fun i j hi _ succJ _ => (atNumber j).mpr (.inr ⟨i, hi, succJ⟩)

end OAI.PartitionConsistency.InternalOmegaInduction
