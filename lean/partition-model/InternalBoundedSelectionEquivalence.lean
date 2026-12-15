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


/-- A function graph covers exactly the elements of `X`. -/
def coversExactly {n : ℕ} (X eta parts : Fin n) : Formula n :=
  rename ![X, eta, parts] (.all ((Formula.mem 3 0).iff
    (.ex (.ex ((Formula.mem 4 1).conj ((edge 2 4 5).conj (Formula.mem 3 5)))))) : Formula 3)

theorem realize_coversExactly {n : ℕ} (v : Fin n → M) (X eta parts : Fin n) :
    Realize E v (coversExactly X eta parts) ↔
      ∀ x, E x (v X) ↔ ∃ i piece, E i (v eta) ∧ EdgeSpec E (v parts) i piece ∧ E x piece := by
  simp [coversExactly, Realize, realize_edge, iff_def, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

def nonemptyBoundedPieces {n : ℕ} (bound eta parts : Fin n) : Formula n :=
  rename ![bound, eta, parts] (.all (.all (((Formula.mem 3 1).conj (edge 2 3 4)).imp
    ((nonempty 4).conj (.ex (injection 5 4 0))))) : Formula 3)

theorem realize_nonemptyBoundedPieces {n : ℕ} (v : Fin n → M) (bound eta parts : Fin n) :
    Realize E v (nonemptyBoundedPieces bound eta parts) ↔
      ∀ i piece, E i (v eta) → EdgeSpec E (v parts) i piece →
        (∃ x, E x piece) ∧ ∃ inject, Realize E ![inject, piece, v bound] (injection 0 1 2) := by
  simp [nonemptyBoundedPieces, Realize, realize_edge, realize_nonempty, realize_injection,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, and_imp]

def disjointPieces {n : ℕ} (eta parts : Fin n) : Formula n :=
  rename ![eta, parts] (.all (.all (.all (.all (.all
    (((Formula.mem 2 0).conj ((Formula.mem 3 0).conj ((edge 1 2 4).conj
      ((edge 1 3 5).conj ((Formula.mem 6 4).conj (Formula.mem 6 5)))))).imp
      (Formula.equal 2 3)))))) : Formula 2)

theorem realize_disjointPieces {n : ℕ} (v : Fin n → M) (eta parts : Fin n) :
    Realize E v (disjointPieces eta parts) ↔
      ∀ i j first second x, E i (v eta) → E j (v eta) → i ≠ j →
        EdgeSpec E (v parts) i first → EdgeSpec E (v parts) j second →
          E x first → ¬ E x second := by
  classical
  simp only [disjointPieces, Realize, realize_rename, realize_edge, Function.comp_apply,
    Fin.snoc, Fin.castLT]
  constructor
  · intro equal i j first second x hi hj different ei ej xi xj
    exact different (equal i j first second x ⟨hi, hj, ei, ej, xi, xj⟩)
  · intro disjoint i j first second x premises
    by_contra different
    exact disjoint i j first second x premises.1 premises.2.1 different
      premises.2.2.1 premises.2.2.2.1 premises.2.2.2.2.1 premises.2.2.2.2.2

def partitionWitness {n : ℕ} (bound X eta parts : Fin n) : Formula n :=
  (ordinal eta).conj ((functionOn parts eta).conj ((coversExactly X eta parts).conj
    ((nonemptyBoundedPieces bound eta parts).conj (disjointPieces eta parts))))

def ordinalNonemptyBoundedPartitionFormula {n : ℕ} (bound : Fin n) : Formula n :=
  rename ![bound] (.all (.ex (.ex (partitionWitness 0 1 2 3))) : Formula 1)

theorem realize_ordinalNonemptyBoundedPartitionFormula {n : ℕ} (v : Fin n → M) (bound : Fin n) :
    Realize E v (ordinalNonemptyBoundedPartitionFormula bound) ↔
      OrdinalNonemptyBoundedPartition E (v bound) := by
  simp [ordinalNonemptyBoundedPartitionFormula, partitionWitness, OrdinalNonemptyBoundedPartition,
    Realize, realize_coversExactly, realize_nonemptyBoundedPieces, realize_disjointPieces,
    realize_ordinal_at, realize_functionOn, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def boundedPartitionIffMultipleSelection : Sentence :=
  .all ((ordinalNonemptyBoundedPartitionFormula 0).iff (multipleSelection 0))

/-- The encoded nonempty-partition equivalence holds in every model of ZF. -/
theorem realize_boundedPartitionIffMultipleSelection (model : Models E ZF) :
    Realize E Fin.elim0 boundedPartitionIffMultipleSelection := by
  intro bound
  have equivalence := ordinalNonemptyBoundedPartition_iff_boundedMultipleSelection E model (bound := bound)
  have hp := realize_ordinalNonemptyBoundedPartitionFormula E (Fin.snoc Fin.elim0 bound) 0
  have hm := realize_multipleSelection E (Fin.snoc Fin.elim0 bound) 0
  change (Realize E (Fin.snoc Fin.elim0 bound) (ordinalNonemptyBoundedPartitionFormula 0) →
    Realize E (Fin.snoc Fin.elim0 bound) (multipleSelection 0)) ∧
    (Realize E (Fin.snoc Fin.elim0 bound) (multipleSelection 0) →
    Realize E (Fin.snoc Fin.elim0 bound) (ordinalNonemptyBoundedPartitionFormula 0))
  exact ⟨fun h => hm.mpr (equivalence.mp (hp.mp h)),
    fun h => hp.mpr (equivalence.mpr (hm.mp h))⟩

/-- A finite first-order ZF derivation of the bounded nonempty-partition
and multiple-selection equivalence. -/
theorem derives_boundedPartitionIffMultipleSelection :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 boundedPartitionIffMultipleSelection) := by
  classical
  let sentence := boundedPartitionIffMultipleSelection
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_boundedPartitionIffMultipleSelection member zf)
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
