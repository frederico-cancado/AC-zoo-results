import InternalBoundedRemovalRecursion

/-! First-order encoding of the bounded-cover/multiple-selection equivalence. -/

namespace OAI.PartitionConsistency.InternalBoundedSelectionEquivalence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalCoverSelections InternalBoundedRemovalRecursion

variable {M : Type*} (E : M → M → Prop)

def boundedSubchoice {n : ℕ} (bound row chosen : Fin n) : Formula n :=
  rename ![bound, row, chosen] ((nonempty 2).conj ((subset 2 1).conj
    (.ex (injection 3 2 0))) : Formula 3)

theorem realize_boundedSubchoice {n : ℕ} (v : Fin n → M) (bound row chosen : Fin n) :
    Realize E v (boundedSubchoice bound row chosen) ↔
      (∃ x, E x (v chosen)) ∧ (∀ x, E x (v chosen) → E x (v row)) ∧
        ∃ inject, Realize E ![inject, v chosen, v bound] (injection 0 1 2) := by
  simp [boundedSubchoice, Realize, realize_nonempty, realize_subset, realize_injection,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def nonemptyRows {n : ℕ} (family : Fin n) : Formula n :=
  rename ![family] (.all ((Formula.mem 1 0).imp (nonempty 1)) : Formula 1)

theorem realize_nonemptyRows {n : ℕ} (v : Fin n → M) (family : Fin n) :
    Realize E v (nonemptyRows family) ↔ ∀ row, E row (v family) → ∃ x, E x row := by
  simp [nonemptyRows, Realize, realize_nonempty, Function.comp_def, Fin.snoc, Fin.castLT]

def selectedRows {n : ℕ} (bound family selected : Fin n) : Formula n :=
  rename ![bound, family, selected] ((functionOn 2 1).conj
    (.all (.all (((Formula.mem 3 1).conj (edge 2 3 4)).imp
      (boundedSubchoice 0 3 4)))) : Formula 3)

theorem realize_selectedRows {n : ℕ} (v : Fin n → M) (bound family selected : Fin n) :
    Realize E v (selectedRows bound family selected) ↔
      Realize E ![v selected, v family] (functionOn 0 1) ∧
      ∀ row chosen, E row (v family) → EdgeSpec E (v selected) row chosen →
        (∃ x, E x chosen) ∧ (∀ x, E x chosen → E x row) ∧
          ∃ inject, Realize E ![inject, chosen, v bound] (injection 0 1 2) := by
  simp [selectedRows, Realize, realize_functionOn, realize_edge, realize_boundedSubchoice,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, and_imp]

def multipleSelection {n : ℕ} (bound : Fin n) : Formula n :=
  rename ![bound] (.all ((nonemptyRows 1).imp (.ex (selectedRows 0 1 2))) : Formula 1)

theorem realize_multipleSelection {n : ℕ} (v : Fin n → M) (bound : Fin n) :
    Realize E v (multipleSelection bound) ↔ BoundedMultipleSelection E (v bound) := by
  simp [multipleSelection, BoundedMultipleSelection, Realize, realize_nonemptyRows,
    realize_selectedRows, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def coversSet {n : ℕ} (X eta parts : Fin n) : Formula n :=
  rename ![X, eta, parts] (.all ((Formula.mem 3 0).imp
    (.ex (.ex ((Formula.mem 4 1).conj ((edge 2 4 5).conj (Formula.mem 3 5)))))) : Formula 3)

theorem realize_coversSet {n : ℕ} (v : Fin n → M) (X eta parts : Fin n) :
    Realize E v (coversSet X eta parts) ↔
      ∀ x, E x (v X) → ∃ i piece, E i (v eta) ∧ EdgeSpec E (v parts) i piece ∧ E x piece := by
  simp [coversSet, Realize, realize_edge, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def boundedPieces {n : ℕ} (bound eta parts : Fin n) : Formula n :=
  rename ![bound, eta, parts] (.all (.all (((Formula.mem 3 1).conj (edge 2 3 4)).imp
    (.ex (injection 5 4 0)))) : Formula 3)

theorem realize_boundedPieces {n : ℕ} (v : Fin n → M) (bound eta parts : Fin n) :
    Realize E v (boundedPieces bound eta parts) ↔
      ∀ i piece, E i (v eta) → EdgeSpec E (v parts) i piece →
        ∃ inject, Realize E ![inject, piece, v bound] (injection 0 1 2) := by
  simp [boundedPieces, Realize, realize_edge, realize_injection, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT, and_imp]

def coverWitness {n : ℕ} (bound X eta parts : Fin n) : Formula n :=
  (ordinal eta).conj ((functionOn parts eta).conj
    ((coversSet X eta parts).conj (boundedPieces bound eta parts)))

def ordinalBoundedCoverFormula {n : ℕ} (bound : Fin n) : Formula n :=
  rename ![bound] (.all (.ex (.ex (coverWitness 0 1 2 3))) : Formula 1)

private theorem realize_ordinal_at {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (ordinal a) ↔ Realize E ![v a] (ordinal 0) := by
  have env : v ∘ ![a] = ![v a] ∘ ![0] := by
    funext i
    fin_cases i
    rfl
  simp only [ordinal, transitiveSet, membershipLinear, membershipWellFounded, Realize, realize_rename, env]

theorem realize_ordinalBoundedCoverFormula {n : ℕ} (v : Fin n → M) (bound : Fin n) :
    Realize E v (ordinalBoundedCoverFormula bound) ↔ OrdinalBoundedCover E (v bound) := by
  simp [ordinalBoundedCoverFormula, coverWitness, OrdinalBoundedCover, Realize,
    realize_coversSet, realize_boundedPieces, realize_ordinal_at, realize_functionOn,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def boundedCoverIffMultipleSelection : Sentence :=
  .all ((ordinalBoundedCoverFormula 0).iff (multipleSelection 0))

/-- The encoded equivalence is true in every model of first-order ZF. -/
theorem realize_boundedCoverIffMultipleSelection (model : Models E ZF) :
    Realize E Fin.elim0 boundedCoverIffMultipleSelection := by
  intro bound
  have equivalence := ordinalBoundedCover_iff_boundedMultipleSelection E model (bound := bound)
  have hc := realize_ordinalBoundedCoverFormula E (Fin.snoc Fin.elim0 bound) 0
  have hm := realize_multipleSelection E (Fin.snoc Fin.elim0 bound) 0
  change (Realize E (Fin.snoc Fin.elim0 bound) (ordinalBoundedCoverFormula 0) →
    Realize E (Fin.snoc Fin.elim0 bound) (multipleSelection 0)) ∧
    (Realize E (Fin.snoc Fin.elim0 bound) (multipleSelection 0) →
    Realize E (Fin.snoc Fin.elim0 bound) (ordinalBoundedCoverFormula 0))
  constructor
  · intro h
    apply hm.mpr
    exact equivalence.mp (hc.mp h)
  · intro h
    apply hc.mpr
    exact equivalence.mpr (hm.mp h)


/-- First-order completeness yields a finite derivation of the encoded
bounded-cover/multiple-selection equivalence from ZF. -/
theorem derives_boundedCoverIffMultipleSelection :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 boundedCoverIffMultipleSelection) := by
  classical
  let sentence := boundedCoverIffMultipleSelection
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_boundedCoverIffMultipleSelection member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalBoundedSelectionEquivalence
