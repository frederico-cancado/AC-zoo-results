module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Rotate

/-!
# Rotations of lists of integer weights

A list whose length is coprime to its sum has pairwise distinct rotations,
even when the entries repeat. The weight-one case is the rotation lemma on
page 2 of Frederico Cançado's *Nielsen–Schreier and the axiom of choice over ZF*.
-/

namespace List

/-- Sum of the entries weighted by their positions, starting at zero. -/
private def moment : List ℤ → ℤ
  | [] => 0
  | _ :: l => moment l + l.sum

private theorem moment_append (l r : List ℤ) :
    moment (l ++ r) = moment l + moment r + l.length * r.sum := by
  induction l with
  | nil => simp [moment]
  | cons a l ih =>
    rw [cons_append, moment, moment, ih, sum_append, length_cons, Int.natCast_succ,
      Int.add_mul, Int.one_mul]
    omega

/-- A rotation fixing a list forces its length to divide the product of the
cut position and the absolute value of its sum. -/
public theorem length_dvd_mul_sum_of_rotate_eq_self {l : List ℤ} {n : ℕ}
    (h : l.rotate n = l) : l.length ∣ n * l.sum.natAbs := by
  by_cases hl : l = []
  · simp [hl]
  let k := n % l.length
  have hk : k ≤ l.length := (Nat.mod_lt n (length_pos_iff.mpr hl)).le
  have heq : l.take k ++ l.drop k = l.drop k ++ l.take k := by
    rw [take_append_drop, ← rotate_eq_drop_append_take hk]
    exact ((l.rotate_mod n).trans h).symm
  have hm := congrArg moment heq
  rw [moment_append, moment_append, length_take_of_le hk, length_drop,
    Int.ofNat_sub hk, Int.sub_mul] at hm
  have hd : (l.length : ℤ) ∣ (k : ℤ) * l.sum := by
    refine ⟨(l.take k).sum, ?_⟩
    have hsum := congrArg List.sum (take_append_drop k l)
    rw [sum_append] at hsum
    rw [← hsum, Int.mul_add]
    omega
  rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mul_mod, ← Nat.dvd_iff_mod_eq_zero]
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd

/-- Coprimality of the length and the sum rules out equal rotations at
distinct positions in the list. -/
public theorem rotate_injective_of_coprime_length_sum {l : List ℤ}
    (h : l.length.Coprime l.sum.natAbs) :
    Function.Injective fun i : Fin l.length => l.rotate i.val := by
  have noPeriod {i j : Fin l.length} (hij : i.val ≤ j.val)
      (he : l.rotate i.val = l.rotate j.val) : i = j := by
    have hfix : (l.rotate i.val).rotate (j.val - i.val) = l.rotate i.val := by
      rw [rotate_rotate, Nat.add_sub_of_le hij, he]
    have hlt := lt_of_le_of_lt (Nat.sub_le j.val i.val) j.isLt
    have hd := length_dvd_mul_sum_of_rotate_eq_self hfix
    rw [length_rotate, (l.rotate_perm _).sum_eq] at hd
    have hz := Nat.eq_zero_of_dvd_of_lt (h.dvd_of_dvd_mul_right hd) hlt
    exact Fin.ext (Nat.le_antisymm hij (Nat.sub_eq_zero_iff_le.mp hz))
  intro i j he
  rcases Nat.le_total i.val j.val with hle | hle
  · exact noPeriod hle he
  · exact (noPeriod hle he.symm).symm

/-- Distinct cuts of an integer list of sum one give distinct rotations. -/
public theorem rotate_injective_of_sum_eq_one {l : List ℤ} (h : l.sum = 1) :
    Function.Injective fun i : Fin l.length => l.rotate i.val :=
  rotate_injective_of_coprime_length_sum (by rw [h]; exact Nat.coprime_one_right _)

end List
