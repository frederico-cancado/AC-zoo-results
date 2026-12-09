module

public import Mathlib.LinearAlgebra.Finsupp.Supported

/-!
# Canonical reduced rows on one finite coordinate support

This verifies the local replacement step in §3 of Frederico Cançado's
*Bases over one fixed field and the axiom of choice* (7 December 2026).
The input is the span of one support class, expressed in its finite ordered
coordinates. Reduced rows are characterized by unique existence at each pivot.
The theorem exposes a graph, without extracting a row-selection function.
-/

@[expose] public section

namespace ACZoo.FixedFieldLinear

universe u

variable {F : Type u} [fieldInst : Field F] {n : Nat}

/-- A column is a pivot if some nonzero vector in the subspace starts there. -/
def IsPivot (U : Submodule F (Fin n → F)) (p : Fin n) : Prop :=
  ∃ x : U, (x : Fin n → F) p ≠ 0 ∧ ∀ j : Fin n, j < p → (x : Fin n → F) j = 0

/-- Restrict a vector in the subspace to its intrinsic pivot columns. -/
def pivotCoordinates (U : Submodule F (Fin n → F)) (x : U) : {p // IsPivot U p} → F :=
  fun p => (x : Fin n → F) p.val

/-- The reduced row normalized to `1` at `p` and `0` at the other pivots. -/
def IsCanonicalRow (U : Submodule F (Fin n → F)) (p : Fin n) (x : U) : Prop :=
  (x : Fin n → F) p = 1 ∧
  (∀ j : Fin n, j < p → (x : Fin n → F) j = 0) ∧
  ∀ j : Fin n, IsPivot U j → j ≠ p → (x : Fin n → F) j = 0

private theorem least_index (em : ∀ P : Prop, P ∨ ¬ P) (P : Fin n → Prop)
    (nonempty : ∃ i, P i) : ∃ i, P i ∧ ∀ j, j < i → ¬ P j := by
  obtain ⟨i, hi⟩ := nonempty
  let wf : WellFounded (fun (i j : Fin n) => i.val < j.val) := InvImage.wf Fin.val Nat.lt_wfRel.wf
  induction i using wf.induction with
  | h i ih =>
    rcases em (∃ j, j < i ∧ P j) with earlier | none
    · obtain ⟨j, hj, hPj⟩ := earlier
      exact ih j hj hPj
    · exact ⟨i, hi, fun j hj hPj => none ⟨j, hj, hPj⟩⟩

/-- Two vectors in the subspace with the same pivot coordinates are equal. -/
theorem pivotCoordinates_injective (em : ∀ P : Prop, P ∨ ¬ P) (U : Submodule F (Fin n → F)) :
    Function.Injective (pivotCoordinates U) := by
  intro x y same
  apply Subtype.ext
  funext j
  rcases em ((x : Fin n → F) j = (y : Fin n → F) j) with eq | ne
  · exact eq
  · let difference : U := x - y
    have nonzero : (difference : Fin n → F) j ≠ 0 := sub_ne_zero.mpr ne
    obtain ⟨p, hp, earliest⟩ := least_index em (fun i => (difference : Fin n → F) i ≠ 0) ⟨j, nonzero⟩
    have pivot : IsPivot U p := ⟨difference, hp, fun i hi =>
      (em ((difference : Fin n → F) i = 0)).elim id (fun h => False.elim (earliest i hi h))⟩
    have sameCoordinate : (x : Fin n → F) p = (y : Fin n → F) p :=
      congrFun same ⟨p, pivot⟩
    exact False.elim (hp (sub_eq_zero.mpr sameCoordinate))

private theorem initial_row {U : Submodule F (Fin n → F)} {p : Fin n} (pivot : IsPivot U p) :
    ∃ x : U, (x : Fin n → F) p = 1 ∧ ∀ j : Fin n, j < p → (x : Fin n → F) j = 0 := by
  obtain ⟨x, nonzero, first⟩ := pivot
  -- The division-ring projection supplies the same inverse without using the
  -- default inference route through CommGroupWithZero.
  let inverse := @Inv.inv F (@DivInvMonoid.toInv F (@DivisionRing.toDivInvMonoid F fieldInst.toDivisionRing))
  let scalar := inverse ((x : Fin n → F) p)
  refine ⟨scalar • x, ?_, ?_⟩
  · change scalar * (x : Fin n → F) p = 1
    exact (mul_comm _ _).trans (@DivisionRing.mul_inv_cancel F fieldInst.toDivisionRing _ nonzero)
  · intro j hj
    change scalar * (x : Fin n → F) j = 0
    rw [first j hj, mul_zero]

/-- Eliminate all already processed pivot columns to the right of the current pivot. -/
private theorem exists_eliminated_prefix (em : ∀ P : Prop, P ∨ ¬ P)
    {U : Submodule F (Fin n → F)} {p : Fin n} (pivot : IsPivot U p)
    (k : Nat) (bound : k ≤ n) :
    ∃ x : U, (x : Fin n → F) p = 1 ∧ (∀ j : Fin n, j < p → (x : Fin n → F) j = 0) ∧
      ∀ j : Fin n, j.val < k → p < j → IsPivot U j → (x : Fin n → F) j = 0 := by
  induction k with
  | zero =>
    obtain ⟨x, hp, first⟩ := initial_row pivot
    exact ⟨x, hp, first, fun _ hj _ _ => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ k ih =>
    let q : Fin n := ⟨k, bound⟩
    obtain ⟨x, hp, first, cleared⟩ := ih (Nat.le_of_succ_le bound)
    rcases em (p < q ∧ IsPivot U q) with eliminate | keep
    · obtain ⟨row, hq, zeros⟩ := initial_row eliminate.2
      let z : U := x - (x : Fin n → F) q • row
      have unchanged (j : Fin n) (hj : j < q) : (z : Fin n → F) j = (x : Fin n → F) j := by
        change (x : Fin n → F) j - (x : Fin n → F) q * (row : Fin n → F) j = _
        rw [zeros j hj, mul_zero, sub_zero]
      have eliminated : (z : Fin n → F) q = 0 := by
        change (x : Fin n → F) q - (x : Fin n → F) q * (row : Fin n → F) q = 0
        rw [hq, mul_one, sub_self]
      refine ⟨z, (unchanged p eliminate.1).trans hp, ?_, ?_⟩
      · intro j hj
        exact (unchanged j (Nat.lt_trans hj eliminate.1)).trans (first j hj)
      · intro j hj hpj hjPivot
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with earlier | last
        · exact (unchanged j earlier).trans (cleared j earlier hpj hjPivot)
        · exact (Fin.ext last : j = q).symm ▸ eliminated
    · refine ⟨x, hp, first, ?_⟩
      intro j hj hpj hjPivot
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with earlier | last
      · exact cleared j earlier hpj hjPivot
      · have same : j = q := Fin.ext last
        exact False.elim (keep (same ▸ ⟨hpj, hjPivot⟩))

/-- Each intrinsic pivot has a unique reduced row in the given subspace. -/
theorem existsUnique_canonicalRow (em : ∀ P : Prop, P ∨ ¬ P)
    {U : Submodule F (Fin n → F)} {p : Fin n} (pivot : IsPivot U p) :
    ∃! x : U, IsCanonicalRow U p x := by
  obtain ⟨x, hp, first, later⟩ := exists_eliminated_prefix em pivot n (Nat.le_refl n)
  have other (j : Fin n) (hj : IsPivot U j) (hne : j ≠ p) : (x : Fin n → F) j = 0 := by
    rcases Nat.lt_trichotomy j.val p.val with early | same | late
    · exact first j early
    · exact (hne (Fin.ext same)).elim
    · exact later j j.isLt late hj
  refine ⟨x, ⟨hp, first, other⟩, ?_⟩
  intro y hy
  apply pivotCoordinates_injective em U
  funext j
  change (y : Fin n → F) j.val = (x : Fin n → F) j.val
  rcases em (j.val = p) with same | different
  · exact (congrArg (y : Fin n → F) same).trans
      (hy.1.trans (hp.symm.trans (congrArg (x : Fin n → F) same.symm)))
  · exact (hy.2.2 j.val j.property different).trans (other j.val j.property different).symm

/-- info: 'ACZoo.FixedFieldLinear.pivotCoordinates_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pivotCoordinates_injective

/-- info: 'ACZoo.FixedFieldLinear.existsUnique_canonicalRow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms existsUnique_canonicalRow

end ACZoo.FixedFieldLinear
