module

public import FixedFieldSupportRank
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Canonical reduced rows on one finite coordinate support

This verifies the local replacement step in §3 of Frederico Cançado's
*Bases over one fixed field and the axiom of choice* (7 December 2026).
The input is the span of one support class, expressed in its finite ordered
coordinates. Reduced rows are characterized by unique existence at each pivot,
and finite elimination shows they span the input subspace. The graph requires
no row-selection function. The final transport to the original support class
uses Mathlib's supported-coordinate equivalences.
-/

@[expose] public section

namespace ACZoo.FixedFieldLinear

universe u v w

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

/-- The row set defined by the canonical row graph, without selecting a family. -/
def canonicalRows (U : Submodule F (Fin n → F)) : Set (Fin n → F) :=
  {v | ∃ (p : Fin n) (x : U), IsPivot U p ∧ IsCanonicalRow U p x ∧ (x : Fin n → F) = v}

private theorem decompose_prefix (em : ∀ P : Prop, P ∨ ¬ P)
    {U : Submodule F (Fin n → F)} (x : U) (k : Nat) (bound : k ≤ n) :
    ∃ (c : Fin n → F) (r : U), c ∈ Submodule.span F (canonicalRows U) ∧
      (x : Fin n → F) = c + (r : Fin n → F) ∧ ∀ j : Fin n, j.val < k → (r : Fin n → F) j = 0 := by
  induction k with
  | zero =>
    exact ⟨0, x, Submodule.zero_mem _, (zero_add _).symm,
      fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | succ k ih =>
    let q : Fin n := ⟨k, bound⟩
    obtain ⟨c, r, hc, hx, earlier⟩ := ih (Nat.le_of_succ_le bound)
    rcases em ((r : Fin n → F) q = 0) with already | nonzero
    · refine ⟨c, r, hc, hx, ?_⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with before | atColumn
      · exact earlier j before
      · exact (Fin.ext atColumn : j = q).symm ▸ already
    · have pivot : IsPivot U q := ⟨r, nonzero, earlier⟩
      obtain ⟨row, hrow, _⟩ := existsUnique_canonicalRow em pivot
      let scalar := (r : Fin n → F) q
      let used : Fin n → F := scalar • (row : Fin n → F)
      let remaining : U := r - scalar • row
      have used_mem : used ∈ Submodule.span F (canonicalRows U) := by
        apply Submodule.smul_mem
        exact Submodule.subset_span ⟨q, row, pivot, hrow, rfl⟩
      refine ⟨c + used, remaining, Submodule.add_mem _ hc used_mem, ?_, ?_⟩
      · rw [hx]
        change c + (r : Fin n → F) = (c + used) + ((r : Fin n → F) - used)
        rw [add_assoc, add_comm used, sub_add_cancel]
      · intro j hj
        change (r : Fin n → F) j - scalar * (row : Fin n → F) j = 0
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with before | atColumn
        · rw [hrow.2.1 j before, mul_zero, sub_zero]
          exact earlier j before
        · cases (Fin.ext atColumn : j = q)
          rw [hrow.1, mul_one]
          exact sub_self _

/-- The set of canonical rows spans the original finite-coordinate subspace. -/
theorem span_canonicalRows (em : ∀ P : Prop, P ∨ ¬ P) (U : Submodule F (Fin n → F)) :
    Submodule.span F (canonicalRows U) = U := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨_, x, _, _, rfl⟩
    exact x.property
  · intro v hv
    let x : U := ⟨v, hv⟩
    obtain ⟨c, r, hc, hx, zero⟩ := decompose_prefix em x n (Nat.le_refl n)
    have r_zero : (r : Fin n → F) = 0 := funext fun j => zero j j.isLt
    rw [r_zero, add_zero] at hx
    change v = c at hx
    rw [hx]
    exact hc

/-- Read vectors supported on an ordered finite set as functions on `Fin support.card`. -/
noncomputable def supportCoordinates {Y : Type v} [LinearOrder Y] (support : Finset Y) :
    Finsupp.supported F F (support : Set Y) ≃ₗ[F] (Fin support.card → F) :=
  (Finsupp.supportedEquivFinsupp (R := F) (M := F) (support : Set Y)).trans
    ((Finsupp.linearEquivFunOnFinite F F (↑support : Type v)).trans
      (LinearEquiv.funCongrLeft F F (support.orderIsoOfFin rfl).toEquiv))

/-- Transport the canonical row set back to the ambient free space. -/
noncomputable def canonicalRowsOnSupport {Y : Type v} [LinearOrder Y] (support : Finset Y)
    (U : Submodule F (Y →₀ F)) : Set (Y →₀ F) :=
  let supported := Finsupp.supported F F (support : Set Y)
  let coordinates := supportCoordinates (F := F) support
  let coordinateSpace := (U.comap supported.subtype).map coordinates.toLinearMap
  supported.subtype.comp coordinates.symm.toLinearMap '' canonicalRows coordinateSpace

/-- Canonical rows in support coordinates span the original ambient subspace. -/
theorem span_canonicalRowsOnSupport (em : ∀ P : Prop, P ∨ ¬ P)
    {Y : Type v} [LinearOrder Y] (support : Finset Y) (U : Submodule F (Y →₀ F))
    (contained : U ≤ Finsupp.supported F F (support : Set Y)) :
    Submodule.span F (canonicalRowsOnSupport support U) = U := by
  let supported := Finsupp.supported F F (support : Set Y)
  let coordinates := supportCoordinates (F := F) support
  let back := supported.subtype.comp coordinates.symm.toLinearMap
  let coordinateSpace := (U.comap supported.subtype).map coordinates.toLinearMap
  change Submodule.span F (back '' canonicalRows coordinateSpace) = U
  rw [← Submodule.map_span, span_canonicalRows em]
  change ((U.comap supported.subtype).map coordinates.toLinearMap).map back = U
  rw [← Submodule.map_comp]
  have back_comp_coordinates : back.comp coordinates.toLinearMap = supported.subtype := by
    apply LinearMap.ext
    intro x
    change ((coordinates.symm (coordinates x) : supported) : Y →₀ F) = x
    rw [coordinates.symm_apply_apply]
  rw [back_comp_coordinates, Submodule.map_comap_subtype, inf_of_le_right contained]

/-- The span of the basis vectors with one specified exact support. -/
noncomputable def exactSupportClassSpan {Y : Type v} {C : Type w} {W : Submodule F (Y →₀ F)}
    (basis : Module.Basis C F W) (support : Finset Y) : Submodule F (Y →₀ F) :=
  Submodule.span F (Set.range fun i : {i : C // (basis i : Y →₀ F).support = support} =>
    (basis i.val : Y →₀ F))

/-- The canonical rows on one exact support recover that basis class's original span. -/
theorem span_canonicalRows_exactSupportClass (em : ∀ P : Prop, P ∨ ¬ P)
    {Y : Type v} [LinearOrder Y] {C : Type w} {W : Submodule F (Y →₀ F)}
    (basis : Module.Basis C F W) (support : Finset Y) :
    Submodule.span F (canonicalRowsOnSupport support (exactSupportClassSpan basis support)) =
      exactSupportClassSpan basis support := by
  apply span_canonicalRowsOnSupport em
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  apply (Finsupp.mem_supported F (basis i.val : Y →₀ F)).mpr
  rw [i.property]

/-- info: 'ACZoo.FixedFieldLinear.pivotCoordinates_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pivotCoordinates_injective

/-- info: 'ACZoo.FixedFieldLinear.existsUnique_canonicalRow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms existsUnique_canonicalRow

/-- info: 'ACZoo.FixedFieldLinear.span_canonicalRows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms span_canonicalRows

/-- info: 'ACZoo.FixedFieldLinear.span_canonicalRows_exactSupportClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms span_canonicalRows_exactSupportClass

end ACZoo.FixedFieldLinear
