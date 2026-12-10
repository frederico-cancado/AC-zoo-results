module

public import FixedFieldJointCharacters

/-!
# Normalized relations in a minimally dependent family

Deleting any member of a minimally dependent family makes its remaining
vectors independent. Consequently every nonzero relation uses every member,
and its value at a specified member determines it. Section 2 of *Bases over
one fixed field and the axiom of choice* uses this to lift a relation among
projections to an eigenvector in the projection kernel. These proofs use
Mathlib's ambient metatheory.
-/

@[expose] public section

namespace ACZoo.FixedFieldLinear

variable {F I M N J : Type*} [Field F]
variable [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

/-- An indexed dependent family whose deletion at each index is independent. -/
def MinimallyDependent (vectors : I → M) (indices : Set I) : Prop :=
  ¬ LinearIndepOn F vectors indices ∧
    ∀ i ∈ indices, LinearIndepOn F vectors (indices \ {i})

variable {vectors : I → M} {indices : Set I}

/-- A finite dependent set of least cardinality is independent after any deletion. -/
theorem minimallyDependent_of_card_minimal [DecidableEq I] {s : Finset I}
    (dependent : ¬ LinearIndepOn F vectors (s : Set I))
    (least : ∀ t : Finset I, (¬ LinearIndepOn F vectors (t : Set I)) → s.card ≤ t.card) :
    MinimallyDependent (F := F) vectors (s : Set I) := by
  refine ⟨dependent, fun i hi => ?_⟩
  rw [← Finset.coe_erase]
  by_contra h
  exact (Nat.not_le_of_gt (Finset.card_erase_lt_of_mem hi)) (least (s.erase i) h)

/-- Any indexed dependent family admits a nonempty minimally dependent finite
subfamily of least cardinality. -/
theorem exists_minimalDependent_finset [DecidableEq I] (dependent : ¬ LinearIndependent F vectors) :
    ∃ s : Finset I, s.Nonempty ∧ MinimallyDependent (F := F) vectors (s : Set I) ∧
      ∀ t : Finset I, (¬ LinearIndepOn F vectors (t : Set I)) → s.card ≤ t.card := by
  classical
  let admissible (n : Nat) : Prop := ∃ t : Finset I, t.card = n ∧ ¬ LinearIndepOn F vectors (t : Set I)
  obtain ⟨t, weights, relation, w⟩ := (not_linearIndependent_iff.mp dependent)
  have existsAdmissible : ∃ n, admissible n := ⟨t.card, t, rfl,
    not_linearIndepOn_finset_iff.mpr ⟨weights, relation, w⟩⟩
  obtain ⟨s, card, hS⟩ := Nat.find_spec existsAdmissible
  have least (t' : Finset I) (h' : ¬ LinearIndepOn F vectors (t' : Set I)) : s.card ≤ t'.card := by
    rw [card]
    exact Nat.find_min' existsAdmissible (show admissible t'.card from ⟨t', rfl, h'⟩)
  have nonempty : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun eq =>
    hS (by rw [eq, Finset.coe_empty]; exact linearIndepOn_empty F vectors)
  exact ⟨s, nonempty, minimallyDependent_of_card_minimal hS least, least⟩

private theorem dependency_eq_zero_of_pivot_eq_zero
    (minimal : MinimallyDependent (F := F) vectors indices) {pivot : I} (inFamily : pivot ∈ indices)
    {weights : I →₀ F} (supported : weights ∈ Finsupp.supported F F indices)
    (relation : Finsupp.linearCombination F vectors weights = 0) (pivotZero : weights pivot = 0) :
    weights = 0 := by
  apply (linearIndepOn_iff.mp (minimal.2 pivot inFamily)) weights _ relation
  apply (Finsupp.mem_supported' F weights).mpr
  intro j outside
  by_cases eq : j = pivot
  · exact eq.symm ▸ pivotZero
  · exact (Finsupp.mem_supported' F weights).mp supported j
      (fun hj => outside ⟨hj, fun singleton => eq (Set.mem_singleton_iff.mp singleton)⟩)

/-- A nonzero relation on a minimally dependent family has the entire family as its support. -/
theorem support_eq_of_minimal_dependency
    (minimal : MinimallyDependent (F := F) vectors indices) {weights : I →₀ F}
    (supported : weights ∈ Finsupp.supported F F indices)
    (relation : Finsupp.linearCombination F vectors weights = 0) (nonzero : weights ≠ 0) :
    (weights.support : Set I) = indices := by
  apply Set.Subset.antisymm ((Finsupp.mem_supported F weights).mp supported)
  intro i hi
  exact Finsupp.mem_support_iff.mpr fun zero =>
    nonzero (dependency_eq_zero_of_pivot_eq_zero minimal hi supported relation zero)

/-- There is exactly one supported dependence with coefficient `1` at the specified index. -/
theorem existsUnique_normalizedDependency
    (minimal : MinimallyDependent (F := F) vectors indices) {pivot : I} (inFamily : pivot ∈ indices) :
    ∃! weights : I →₀ F, weights ∈ Finsupp.supported F F indices ∧
      Finsupp.linearCombination F vectors weights = 0 ∧ weights pivot = 1 := by
  obtain ⟨w, supported, zero, nonzero⟩ := linearDepOn_iff'.mp minimal.1
  have hp : w pivot ≠ 0 := fun pivotZero =>
    nonzero (dependency_eq_zero_of_pivot_eq_zero minimal inFamily supported zero pivotZero)
  let c : I →₀ F := (w pivot)⁻¹ • w
  have hc : c ∈ Finsupp.supported F F indices := Submodule.smul_mem _ _ supported
  have hcZero : Finsupp.linearCombination F vectors c = 0 := by
    change Finsupp.linearCombination F vectors ((w pivot)⁻¹ • w) = 0
    rw [map_smul, zero, smul_zero]
  have normalization : c pivot = 1 := by
    change ((w pivot)⁻¹ • w : I →₀ F) pivot = 1
    rw [Finsupp.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp]
  refine ⟨c, ⟨hc, hcZero, normalization⟩, ?_⟩
  rintro other ⟨otherSupported, otherZero, otherNormalized⟩
  apply sub_eq_zero.mp
  apply dependency_eq_zero_of_pivot_eq_zero minimal inFamily (sub_mem otherSupported hc)
  · rw [map_sub, otherZero, hcZero, sub_self]
  · rw [Finsupp.sub_apply, otherNormalized, normalization, sub_self]

/-- The unique normalized relation among projected vectors lifts to a nonzero
joint eigenvector of the original character in the kernel of the projection. -/
theorem existsUnique_normalizedProjectedDependency
    (project : M →ₗ[F] N) (operators : J → M →ₗ[F] M) (character : J → F)
    (independent : LinearIndepOn F vectors indices)
    (eigen : ∀ i ∈ indices, ∀ j, operators j (vectors i) = character j • vectors i)
    (minimal : MinimallyDependent (F := F) (project ∘ vectors) indices)
    {pivot : I} (inFamily : pivot ∈ indices) :
    ∃! weights : I →₀ F, weights ∈ Finsupp.supported F F indices ∧ weights pivot = 1 ∧
      JointEigenvector operators character (Finsupp.linearCombination F vectors weights) ∧
      project (Finsupp.linearCombination F vectors weights) = 0 := by
  obtain ⟨c, ⟨supported, zero, normalized⟩, unique⟩ := existsUnique_normalizedDependency minimal inFamily
  have nonzero : Finsupp.linearCombination F vectors c ≠ 0 := by
    intro combinationZero
    have cZero := linearIndepOn_iff.mp independent c supported combinationZero
    exact one_ne_zero (normalized.symm.trans (congrArg (fun weights : I →₀ F => weights pivot) cZero))
  have eigenCombination (j : J) : operators j (Finsupp.linearCombination F vectors c) =
      character j • Finsupp.linearCombination F vectors c := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul, eigen i ((Finsupp.mem_supported F c).mp supported hi) j, smul_comm]
  refine ⟨c, ⟨supported, normalized, ⟨nonzero, eigenCombination⟩, ?_⟩, ?_⟩
  · rw [Finsupp.apply_linearCombination, zero]
  · rintro other ⟨otherSupported, otherNormalized, _, lifted⟩
    exact unique other ⟨otherSupported, (Finsupp.apply_linearCombination F project vectors other).symm.trans lifted,
      otherNormalized⟩

/-- For coordinate projection, the source component block of the normalized
lift is nonempty, eligible, and avoids the already used coordinates. -/
theorem exists_eligibleSourceBlock_of_normalizedProjectedDependency {C : Type*} [DecidableEq C]
    (used : Set C) [DecidablePred (· ∈ used)] (operators : J → (C →₀ F) →ₗ[F] C →₀ F)
    (character : J → F) {original : I → C →₀ F} (independent : LinearIndepOn F original indices)
    (eigen : ∀ i ∈ indices, ∀ j, operators j (original i) = character j • original i)
    (minimal : MinimallyDependent (F := F) (fun i => (original i).filter (· ∈ used)) indices)
    {pivot : I} (inFamily : pivot ∈ indices) :
    ∃ weights : I →₀ F, weights ∈ Finsupp.supported F F indices ∧ weights pivot = 1 ∧
      let lift := Finsupp.linearCombination F original weights
      let edge := fun c d => ∃ j, (operators j (Finsupp.single c (1 : F))) d ≠ 0
      let block := sourceComponentVertices lift.support edge
      block.Nonempty ∧ (block : Set C) ⊆ usedᶜ ∧
        ∀ c ∈ block, character ∈ EligibleAt operators c := by
  let project : (C →₀ F) →ₗ[F] C →₀ F :=
    { toFun := Finsupp.filter (· ∈ used)
      map_add' := fun _ _ => Finsupp.filter_add
      map_smul' := fun _ _ => Finsupp.filter_smul }
  have projectedMinimal : MinimallyDependent (F := F) (project ∘ original) indices := minimal
  have normalized := existsUnique_normalizedProjectedDependency
    (F := F) (I := I) (M := C →₀ F) (N := C →₀ F) (J := J)
    (vectors := original) (indices := indices) project operators character
    independent eigen projectedMinimal (pivot := pivot) inFamily
  obtain ⟨w, ⟨supported, norm, joint, zero⟩, _⟩ := normalized
  let lift := Finsupp.linearCombination F original w
  have filterZero : lift.filter (· ∈ used) = 0 := zero
  have zeroOnUsed := (Finsupp.filter_eq_zero_iff (· ∈ used) lift).mp filterZero
  obtain ⟨nonempty, contained, eligible⟩ := jointEigenvector_eligibleSourceBlock operators joint
  refine ⟨w, supported, norm, nonempty, ?_, eligible⟩
  intro c hc hUsed
  exact (Finsupp.notMem_support_iff.mpr (zeroOnUsed c hUsed)) (contained hc)

/-- info: 'ACZoo.FixedFieldLinear.exists_minimalDependent_finset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_minimalDependent_finset

/-- info: 'ACZoo.FixedFieldLinear.support_eq_of_minimal_dependency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms support_eq_of_minimal_dependency

/-- info: 'ACZoo.FixedFieldLinear.existsUnique_normalizedDependency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_normalizedDependency

/-- info: 'ACZoo.FixedFieldLinear.existsUnique_normalizedProjectedDependency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_normalizedProjectedDependency

/-- info: 'ACZoo.FixedFieldLinear.exists_eligibleSourceBlock_of_normalizedProjectedDependency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_eligibleSourceBlock_of_normalizedProjectedDependency

end ACZoo.FixedFieldLinear
