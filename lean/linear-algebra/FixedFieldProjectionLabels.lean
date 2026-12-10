module

public import FixedFieldSupportRank
public import Mathlib.Data.Set.Card

/-!
# Finite support labels of projected vectors

Section 2 of *Bases over one fixed field and the axiom of choice* labels each
projected vector by the finite set of earlier disjoint blocks meeting its
support. For an independent family, the dimension bound makes each label
fiber finite. Its ordered indices then have distinct natural number ranks.
These proofs use Mathlib's ambient metatheory.
-/

@[expose] public section

namespace ACZoo.FixedFieldLinear

variable {F B C I L : Type*}

open scoped Classical in
/-- The finite label of a support covered by the blocks. Under pairwise
disjointness it contains precisely the blocks that meet the support. -/
noncomputable def supportBlockLabel (blocks : B → Finset C) (support : Finset C)
    (covered : ∀ c ∈ support, ∃ b, c ∈ blocks b) : Finset B :=
  support.attach.image fun (c : {c // c ∈ support}) => Classical.choose (covered c c.property)

/-- Pairwise disjointness makes the block label independent of the choice of
covering witnesses for its coordinates. -/
theorem mem_supportBlockLabel {blocks : B → Finset C} {support : Finset C}
    {covered : ∀ c ∈ support, ∃ b, c ∈ blocks b}
    (disjoint : Pairwise fun b b' => Disjoint (blocks b) (blocks b')) {b : B} :
    b ∈ supportBlockLabel blocks support covered ↔ ∃ c ∈ support, c ∈ blocks b := by
  classical
  unfold supportBlockLabel
  constructor
  · intro hb
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨c, c.property, Classical.choose_spec (covered c c.property)⟩
  · rintro ⟨c, hc, hb⟩
    have same : Classical.choose (covered c hc) = b := by
      by_contra different
      exact (Finset.disjoint_left.mp (disjoint different)) (Classical.choose_spec (covered c hc)) hb
    exact Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, same⟩

private theorem support_subset_labelUnion (blocks : B → Finset C) (support : Finset C)
    (covered : ∀ c ∈ support, ∃ b, c ∈ blocks b) :
    open scoped Classical in support ⊆ (supportBlockLabel blocks support covered).biUnion blocks := by
  classical
  intro c hc
  let b := Classical.choose (covered c hc)
  refine Finset.mem_biUnion.mpr ⟨b, ?_, Classical.choose_spec (covered c hc)⟩
  unfold supportBlockLabel
  exact Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩

/-- All projected vectors with the same block label lie in the finite-dimensional
space supported on that label's union of blocks. -/
theorem blockLabel_fiber_rank_bound [Field F] (blocks : B → Finset C) (vectors : I → C →₀ F)
    (independent : LinearIndependent F vectors)
    (covered : ∀ i c, c ∈ (vectors i).support → ∃ b, c ∈ blocks b) (label : Finset B) :
    let fiber := {i : I // supportBlockLabel blocks (vectors i).support (covered i) = label}
    open scoped Classical in Finite fiber ∧ Nat.card fiber ≤ (label.biUnion blocks).card := by
  classical
  let fiber := {i : I // supportBlockLabel blocks (vectors i).support (covered i) = label}
  refine independent_support_rank_bound (vectors ∘ (Subtype.val : fiber → I))
    (independent.comp Subtype.val Subtype.val_injective) (label.biUnion blocks) (fun i => ?_)
  have h := support_subset_labelUnion blocks (vectors i).support (covered i)
  rw [i.property] at h
  exact h

/-- An ordered domain with finite label fibers embeds by label and the number
of earlier members of the same fiber. -/
noncomputable def finiteLabelRankEmbedding [LinearOrder I] (label : I → L)
    (finite : ∀ l, {i : I | label i = l}.Finite) : I ↪ L × ℕ := by
  let earlier (i : I) : Set I := {j | label j = label i ∧ j < i}
  have earlierFinite (i : I) : (earlier i).Finite :=
    (finite (label i)).subset (fun _ h => h.1)
  have rank_lt {i j : I} (same : label i = label j) (lt : i < j) :
      (earlier i).ncard < (earlier j).ncard := by
    have subset : earlier i ⊆ earlier j := fun _ h => ⟨h.1.trans same, h.2.trans lt⟩
    have strict := (Set.ssubset_iff_of_subset subset).mpr ⟨i, ⟨same, lt⟩, fun h => (lt_irrefl i) h.2⟩
    exact Set.ncard_lt_ncard strict (earlierFinite j)
  refine ⟨fun i => (label i, (earlier i).ncard), fun i j eq => ?_⟩
  have same := congrArg Prod.fst eq
  have rankEq := congrArg Prod.snd eq
  rcases lt_trichotomy i j with lt | equal | lt
  · exact False.elim ((rank_lt same lt).ne rankEq)
  · exact equal
  · exact False.elim ((rank_lt same.symm lt).ne rankEq.symm)

/-- An independent family supported on the previous blocks gives the injection
used in the ordinal bound of the long-list construction. -/
noncomputable def independentProjectedFamilyEmbedding [Field F] [LinearOrder I]
    (blocks : B → Finset C) (vectors : I → C →₀ F) (independent : LinearIndependent F vectors)
    (covered : ∀ i c, c ∈ (vectors i).support → ∃ b, c ∈ blocks b) : I ↪ Finset B × ℕ :=
  finiteLabelRankEmbedding (fun i => supportBlockLabel blocks (vectors i).support (covered i))
    (fun label => (blockLabel_fiber_rank_bound blocks vectors independent covered label).1)

/-- If the ordered family is too long to embed into the labels and ranks of
the preceding blocks, its projections onto those blocks are dependent. -/
theorem projectedFamily_dependent_of_noEmbedding [Field F] [LinearOrder I]
    (blocks : B → Finset C) (vectors : I → C →₀ F)
    [DecidablePred (fun c => ∃ b, c ∈ blocks b)]
    (obstruction : ¬ Nonempty (I ↪ Finset B × ℕ)) :
    ¬ LinearIndependent F (fun i => (vectors i).filter (fun c => ∃ b, c ∈ blocks b)) := by
  intro independent
  refine obstruction ⟨independentProjectedFamilyEmbedding blocks _ independent (fun i c hc => ?_)⟩
  rw [Finsupp.support_filter] at hc
  exact (Finset.mem_filter.mp hc).2

/-- info: 'ACZoo.FixedFieldLinear.mem_supportBlockLabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_supportBlockLabel

/-- info: 'ACZoo.FixedFieldLinear.blockLabel_fiber_rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms blockLabel_fiber_rank_bound

/-- info: 'ACZoo.FixedFieldLinear.independentProjectedFamilyEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms independentProjectedFamilyEmbedding

/-- info: 'ACZoo.FixedFieldLinear.projectedFamily_dependent_of_noEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms projectedFamily_dependent_of_noEmbedding

end ACZoo.FixedFieldLinear
