import RotateSum
import BasisSupport

/-! Local verification of the two independent examples for mathlib review. -/

-- Repeated entries are allowed. Here the sum is one.
example : Function.Injective (fun i : Fin 3 => ([2, 2, -3] : List ℤ).rotate i.val) :=
  List.rotate_injective_of_sum_eq_one (l := [2, 2, -3]) (by decide)

-- The more general result also applies to negative sums.
example : Function.Injective (fun i : Fin 3 => ([-2, 0, 0] : List ℤ).rotate i.val) :=
  List.rotate_injective_of_coprime_length_sum (l := [-2, 0, 0]) (by decide)

-- Without the coprimality condition a nontrivial period is possible.
example : ([1, 0, 1, 0] : List ℤ).rotate 2 = [1, 0, 1, 0] := by decide

/-- info: 'List.length_dvd_mul_sum_of_rotate_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms List.length_dvd_mul_sum_of_rotate_eq_self

/-- info: 'List.rotate_injective_of_coprime_length_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms List.rotate_injective_of_coprime_length_sum

/-- info: 'List.rotate_injective_of_sum_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms List.rotate_injective_of_sum_eq_one

/-- info: 'LinearIndependent.cardinal_le_card_of_repr_support_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LinearIndependent.cardinal_le_card_of_repr_support_subset

/-- info: 'LinearIndependent.cardinal_fiber_repr_support_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LinearIndependent.cardinal_fiber_repr_support_le
