module

public import FixedFieldMinimalDependence
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Shortlex

/-!
# Canonical minimal dependent subfamilies

Section 2 of *Bases over one fixed field and the axiom of choice* uses the
shortlex order of increasing index lists to select a dependent subfamily.
First minimize the cardinality, then compare the increasing lists
lexicographically. Normalize the relation at its first index. These proofs
use Mathlib's ambient metatheory.
-/

@[expose] public section

namespace ACZoo.FixedFieldLinear

variable {F I M : Type*} [Field F] [LinearOrder I] [AddCommGroup M] [Module F M]

/-- Compare finite sets first by cardinality and then by their increasing lists. -/
def FinsetShortlex (s t : Finset I) : Prop :=
  List.Shortlex (· < ·) s.sort t.sort

theorem finsetShortlex_wellFounded [WellFoundedLT I] : WellFounded (FinsetShortlex (I := I)) :=
  InvImage.wf (fun s : Finset I => s.sort (· ≤ ·)) (List.Shortlex.wf wellFounded_lt)

theorem dependentFinsets_nonempty {vectors : I → M}
    (dependent : ¬ LinearIndependent F vectors) :
    {s : Finset I | ¬ LinearIndepOn F vectors (s : Set I)}.Nonempty := by
  obtain ⟨s, _, minimal, _⟩ := exists_minimalDependent_finset dependent
  exact ⟨s, minimal.1⟩

variable [WellFoundedLT I] {vectors : I → M}

/-- The dependent finite subfamily of least size, with lexicographic ties broken
by the increasing list of its indices. -/
noncomputable def canonicalDependentFinset (dependent : ¬ LinearIndependent F vectors) : Finset I :=
  finsetShortlex_wellFounded.min _ (dependentFinsets_nonempty dependent)

theorem canonicalDependentFinset_dependent (dependent : ¬ LinearIndependent F vectors) :
    ¬ LinearIndepOn F vectors (canonicalDependentFinset dependent : Set I) :=
  finsetShortlex_wellFounded.min_mem _ (dependentFinsets_nonempty dependent)

theorem canonicalDependentFinset_not_shortlex_lt (dependent : ¬ LinearIndependent F vectors)
    {s : Finset I} (hs : ¬ LinearIndepOn F vectors (s : Set I)) :
    ¬ FinsetShortlex s (canonicalDependentFinset dependent) :=
  finsetShortlex_wellFounded.not_lt_min {s : Finset I | ¬ LinearIndepOn F vectors (s : Set I)} hs

/-- The shortest increasing list of a dependent subfamily is uniquely specified
by having no earlier dependent subfamily in the shortlex order. -/
theorem canonicalDependentFinset_eq_of_least (dependent : ¬ LinearIndependent F vectors)
    {s : Finset I} (hs : ¬ LinearIndepOn F vectors (s : Set I))
    (least : ∀ t : Finset I, (¬ LinearIndepOn F vectors (t : Set I)) → ¬ FinsetShortlex t s) :
    canonicalDependentFinset dependent = s := by
  have sortEq : (canonicalDependentFinset dependent).sort = s.sort :=
    Std.Trichotomous.trichotomous (r := List.Shortlex (· < ·)) _ _
      (least _ (canonicalDependentFinset_dependent dependent))
      (canonicalDependentFinset_not_shortlex_lt dependent hs)
  simpa only [Finset.sort_toFinset] using congrArg List.toFinset sortEq

theorem canonicalDependentFinset_card_le (dependent : ¬ LinearIndependent F vectors)
    {s : Finset I} (hs : ¬ LinearIndepOn F vectors (s : Set I)) :
    (canonicalDependentFinset dependent).card ≤ s.card := by
  by_contra h
  apply canonicalDependentFinset_not_shortlex_lt dependent hs
  exact List.Shortlex.of_length_lt (by simpa only [Finset.length_sort] using Nat.lt_of_not_ge h)

/-- Among dependent subfamilies of the same least size, the selected increasing
list precedes the increasing list of every distinct one. -/
theorem canonicalDependentFinset_lex_lt_of_card_eq (dependent : ¬ LinearIndependent F vectors)
    {s : Finset I} (hs : ¬ LinearIndepOn F vectors (s : Set I))
    (sameCard : (canonicalDependentFinset dependent).card = s.card)
    (different : canonicalDependentFinset dependent ≠ s) :
    List.Lex (· < ·) (canonicalDependentFinset dependent).sort s.sort := by
  have sameLength : (canonicalDependentFinset dependent).sort.length = s.sort.length := by
    simpa only [Finset.length_sort] using sameCard
  rcases trichotomous_of (List.Shortlex ((· < ·) : I → I → Prop)) (canonicalDependentFinset dependent).sort s.sort with
    before | equal | after
  · exact (List.shortlex_iff_lex sameLength).mp before
  · exact (different (by simpa only [Finset.sort_toFinset] using congrArg List.toFinset equal)).elim
  · exact (canonicalDependentFinset_not_shortlex_lt dependent hs after).elim

theorem canonicalDependentFinset_minimallyDependent (dependent : ¬ LinearIndependent F vectors) :
    MinimallyDependent (F := F) vectors (canonicalDependentFinset dependent : Set I) :=
  minimallyDependent_of_card_minimal (canonicalDependentFinset_dependent dependent)
    (fun _ h => canonicalDependentFinset_card_le dependent h)

theorem canonicalDependentFinset_nonempty (dependent : ¬ LinearIndependent F vectors) :
    (canonicalDependentFinset dependent).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun eq => canonicalDependentFinset_dependent dependent
    (by rw [eq, Finset.coe_empty]; exact linearIndepOn_empty F vectors)

/-- The first index in the increasing list of the selected dependent subfamily. -/
noncomputable def canonicalDependencyPivot (dependent : ¬ LinearIndependent F vectors) : I :=
  (canonicalDependentFinset dependent).min' (canonicalDependentFinset_nonempty dependent)

theorem canonicalDependencyPivot_mem (dependent : ¬ LinearIndependent F vectors) :
    canonicalDependencyPivot dependent ∈ canonicalDependentFinset dependent :=
  Finset.min'_mem _ _

theorem canonicalDependencyPivot_eq_sort_zero (dependent : ¬ LinearIndependent F vectors) :
    canonicalDependencyPivot dependent = (canonicalDependentFinset dependent).sort[0]'(
      by rw [Finset.length_sort]; exact Finset.card_pos.mpr (canonicalDependentFinset_nonempty dependent)) :=
  Finset.min'_eq_sorted_zero

/-- The first index of the canonical subfamily determines a unique normalized
dependence whose support is exactly the selected subfamily. -/
theorem existsUnique_canonicalNormalizedDependency (dependent : ¬ LinearIndependent F vectors) :
    ∃! weights : I →₀ F, weights.support = canonicalDependentFinset dependent ∧
      Finsupp.linearCombination F vectors weights = 0 ∧ weights (canonicalDependencyPivot dependent) = 1 := by
  have minimal := canonicalDependentFinset_minimallyDependent dependent
  have pivotMem : canonicalDependencyPivot dependent ∈ (canonicalDependentFinset dependent : Set I) :=
    canonicalDependencyPivot_mem dependent
  obtain ⟨w, ⟨supported, zero, norm⟩, unique⟩ := existsUnique_normalizedDependency minimal pivotMem
  have nonzero : w ≠ 0 := fun eq => one_ne_zero
    (norm.symm.trans (congrArg (fun c : I →₀ F => c (canonicalDependencyPivot dependent)) eq))
  refine ⟨w, ⟨Finset.coe_injective (support_eq_of_minimal_dependency minimal supported zero nonzero), zero, norm⟩, ?_⟩
  rintro other ⟨support, otherZero, otherNorm⟩
  refine unique other ⟨(Finsupp.mem_supported F other).mpr ?_, otherZero, otherNorm⟩
  rw [support]

/-- info: 'ACZoo.FixedFieldLinear.finsetShortlex_wellFounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finsetShortlex_wellFounded

/-- info: 'ACZoo.FixedFieldLinear.canonicalDependentFinset_eq_of_least' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonicalDependentFinset_eq_of_least

/-- info: 'ACZoo.FixedFieldLinear.canonicalDependentFinset_lex_lt_of_card_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonicalDependentFinset_lex_lt_of_card_eq

/-- info: 'ACZoo.FixedFieldLinear.canonicalDependencyPivot_eq_sort_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonicalDependencyPivot_eq_sort_zero

/-- info: 'ACZoo.FixedFieldLinear.existsUnique_canonicalNormalizedDependency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_canonicalNormalizedDependency

end ACZoo.FixedFieldLinear
