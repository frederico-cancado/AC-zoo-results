module

public import FixedFieldCanonicalDependence
public import FixedFieldProjectionLabels

/-!
# The transfinite list of proposals for a joint character

At each stage project the original independent family onto the union of the
earlier blocks. Use the canonical normalized dependence among the projections
to obtain a joint eigenvector supported outside that union. Its source
components give the next finite block of eligible coordinates. These proofs
use Mathlib's ambient metatheory.
-/

@[expose] public section

namespace ACZoo.FixedFieldLinear

variable {F C I J B : Type*} [Field F] [LinearOrder I]

/-- Projection onto the coordinates covered by the previous blocks. -/
noncomputable def priorBlockProjection (F : Type*) [Field F] (blocks : B → Finset C) :
    (C →₀ F) →ₗ[F] C →₀ F := by
  classical
  exact { toFun := Finsupp.filter (fun c => ∃ b, c ∈ blocks b)
          map_add' := fun _ _ => Finsupp.filter_add
          map_smul' := fun _ _ => Finsupp.filter_smul }

theorem priorBlockProjection_dependent (blocks : B → Finset C) (vectors : I → C →₀ F)
    (obstruction : ¬ Nonempty (I ↪ Finset B × ℕ)) :
    ¬ LinearIndependent F (priorBlockProjection F blocks ∘ vectors) := by
  classical
  exact projectedFamily_dependent_of_noEmbedding blocks vectors obstruction

variable [WellFoundedLT I]
variable {vectors : I → C →₀ F} {operators : J → (C →₀ F) →ₗ[F] C →₀ F} {character : J → F}

/-- Lift the canonical shortlex dependence, normalized at its first index. -/
noncomputable def canonicalProposalLift (blocks : B → Finset C)
    (independent : LinearIndependent F vectors)
    (eigen : ∀ i j, operators j (vectors i) = character j • vectors i)
    (obstruction : ¬ Nonempty (I ↪ Finset B × ℕ)) :
    {v : C →₀ F // JointEigenvector operators character v ∧ priorBlockProjection F blocks v = 0} := by
  let dependent := priorBlockProjection_dependent blocks vectors obstruction
  let selected : Set I := canonicalDependentFinset dependent
  have pivotMem : canonicalDependencyPivot dependent ∈ selected := canonicalDependencyPivot_mem dependent
  have minimal : MinimallyDependent (F := F) (priorBlockProjection F blocks ∘ vectors) selected :=
    canonicalDependentFinset_minimallyDependent dependent
  have normalized := existsUnique_normalizedProjectedDependency
    (vectors := vectors) (indices := selected) (priorBlockProjection F blocks) operators character
    (independent.linearIndepOn selected) (fun i _ j => eigen i j) minimal pivotMem
  exact ⟨Finsupp.linearCombination F vectors normalized.exists.choose, normalized.exists.choose_spec.2.2⟩

/-- The next block is the union of the source components of the canonical lift. -/
noncomputable def canonicalProposalBlock (blocks : B → Finset C)
    (independent : LinearIndependent F vectors)
    (eigen : ∀ i j, operators j (vectors i) = character j • vectors i)
    (obstruction : ¬ Nonempty (I ↪ Finset B × ℕ)) : Finset C :=
  sourceComponentVertices (canonicalProposalLift blocks independent eigen obstruction).val.support
    (fun c d => ∃ j, (operators j (Finsupp.single c (1 : F))) d ≠ 0)

theorem canonicalProposalBlock_spec [DecidableEq C] (blocks : B → Finset C)
    (independent : LinearIndependent F vectors)
    (eigen : ∀ i j, operators j (vectors i) = character j • vectors i)
    (obstruction : ¬ Nonempty (I ↪ Finset B × ℕ)) :
    let block := canonicalProposalBlock blocks independent eigen obstruction
    block.Nonempty ∧ (∀ b, Disjoint (blocks b) block) ∧ ∀ c ∈ block, character ∈ EligibleAt operators c := by
  classical
  let lift := canonicalProposalLift blocks independent eigen obstruction
  have filterZero : lift.val.filter (fun c => ∃ b, c ∈ blocks b) = 0 := lift.property.2
  have zeroOnPrior := (Finsupp.filter_eq_zero_iff (fun c => ∃ b, c ∈ blocks b) lift.val).mp filterZero
  obtain ⟨nonempty, supported, eligible⟩ := jointEigenvector_eligibleSourceBlock operators lift.property.1
  refine ⟨nonempty, fun b => Finset.disjoint_left.mpr (fun {c} before after => ?_), eligible⟩
  exact (Finsupp.notMem_support_iff.mpr (zeroOnPrior c ⟨b, before⟩)) (supported after)

/-- Well-founded recursion gives a single list of proposals for the character. -/
noncomputable def longEligibleProposals
    (independent : LinearIndependent F vectors)
    (eigen : ∀ i j, operators j (vectors i) = character j • vectors i)
    (obstruction : ∀ i : I, ¬ Nonempty (I ↪ Finset (Set.Iio i) × ℕ)) : I → Finset C :=
  wellFounded_lt.fix fun i previous => canonicalProposalBlock
    (fun j : Set.Iio i => previous j j.property) independent eigen (obstruction i)

theorem longEligibleProposals_eq
    (independent : LinearIndependent F vectors)
    (eigen : ∀ i j, operators j (vectors i) = character j • vectors i)
    (obstruction : ∀ i : I, ¬ Nonempty (I ↪ Finset (Set.Iio i) × ℕ)) (i : I) :
    longEligibleProposals independent eigen obstruction i = canonicalProposalBlock
      (fun j : Set.Iio i => longEligibleProposals independent eigen obstruction j)
      independent eigen (obstruction i) := by
  conv_lhs => unfold longEligibleProposals
  exact WellFounded.fix_eq _ _ _

/-- The long list contains pairwise disjoint nonempty finite eligible blocks. -/
theorem longEligibleProposals_spec [DecidableEq C]
    (independent : LinearIndependent F vectors)
    (eigen : ∀ i j, operators j (vectors i) = character j • vectors i)
    (obstruction : ∀ i : I, ¬ Nonempty (I ↪ Finset (Set.Iio i) × ℕ)) :
    let proposals := longEligibleProposals independent eigen obstruction
    (∀ i, (proposals i).Nonempty) ∧ Pairwise (fun i j => Disjoint (proposals i) (proposals j)) ∧
      ∀ i c, c ∈ proposals i → character ∈ EligibleAt operators c := by
  let proposals := longEligibleProposals independent eigen obstruction
  have step (i : I) : (proposals i).Nonempty ∧ (∀ j < i, Disjoint (proposals j) (proposals i)) ∧
      ∀ c ∈ proposals i, character ∈ EligibleAt operators c := by
    have block := canonicalProposalBlock_spec (fun j : Set.Iio i => proposals j) independent eigen (obstruction i)
    have equation : proposals i = canonicalProposalBlock
        (fun j : Set.Iio i => proposals j) independent eigen (obstruction i) :=
      longEligibleProposals_eq independent eigen obstruction i
    dsimp only at block
    rw [← equation] at block
    exact ⟨block.1, fun j earlier => block.2.1 ⟨j, earlier⟩, block.2.2⟩
  refine ⟨fun i => (step i).1, ?_, fun i => (step i).2.2⟩
  intro i j different
  rcases lt_or_gt_of_ne different with earlier | later
  · exact (step j).2.1 i earlier
  · exact ((step i).2.1 j later).symm

/-- info: 'ACZoo.FixedFieldLinear.canonicalProposalLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonicalProposalLift

/-- info: 'ACZoo.FixedFieldLinear.canonicalProposalBlock_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonicalProposalBlock_spec

/-- info: 'ACZoo.FixedFieldLinear.longEligibleProposals_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms longEligibleProposals_eq

/-- info: 'ACZoo.FixedFieldLinear.longEligibleProposals_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms longEligibleProposals_spec

end ACZoo.FixedFieldLinear
