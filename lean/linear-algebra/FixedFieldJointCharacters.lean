module

public import FixedFieldSupportRank
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Logic.Relation

/-!
# Joint characters of compressed operators

Section 2 of Frederico Cançado's *Bases over one fixed field and the axiom of
choice* bounds the joint characters visible in a finite coordinate set.
The compressed operators need not commute. To shrink a finite relation we
subtract one eigenvalue from a distinguishing operator, killing the leading
term while retaining the desired coefficient up to a nonzero factor.
-/

@[expose] public section

namespace ACZoo.FixedFieldLinear

universe u v w t

variable {F : Type u} [Field F] {M : Type v}
variable {I : Type w} {J : Type t}

/-- A nonzero simultaneous eigenvector with the given character. -/
def JointEigenvector [AddCommMonoid M] [Module F M]
    (operators : J → M →ₗ[F] M) (character : J → F) (x : M) : Prop :=
  x ≠ 0 ∧ ∀ j, operators j x = character j • x

variable [AddCommGroup M] [Module F M]

/-- Joint eigenvectors of distinct characters are independent, with no
commutativity hypothesis on the operator family. -/
theorem jointEigenvectors_linearIndependent [DecidableEq I]
    (operators : J → M →ₗ[F] M) (characters : I → J → F) (vectors : I → M)
    (separates : ∀ {a b}, a ≠ b → ∃ j, characters a j ≠ characters b j)
    (eigenvectors : ∀ a, JointEigenvector operators (characters a) (vectors a)) :
    LinearIndependent F vectors := by
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s absent ih =>
    intro weights relation
    have tail (i : I) (hi : i ∈ s) : weights i = 0 := by
      obtain ⟨j, distinct⟩ := separates (show i ≠ a from fun eq => absent (eq ▸ hi))
      let shifted : M →ₗ[F] M := operators j - characters a j • LinearMap.id
      let newWeight (k : I) := weights k * (characters k j - characters a j)
      have shifted_eigen (k : I) : shifted (vectors k) = (characters k j - characters a j) • vectors k := by
        change (operators j - characters a j • (LinearMap.id : M →ₗ[F] M)) (vectors k) = _
        rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, (eigenvectors k).2 j, sub_smul]
      have shifted_term (k : I) : shifted (weights k • vectors k) = newWeight k • vectors k := by
        rw [map_smul, shifted_eigen, smul_smul]
      have combined := congrArg shifted relation
      rw [map_sum, map_zero] at combined
      have shifted_relation : ∑ k ∈ insert a s, newWeight k • vectors k = 0 :=
        (Finset.sum_congr rfl fun k _ => shifted_term k).symm.trans combined
      have killed : newWeight a = 0 := by
        change weights a * (characters a j - characters a j) = 0
        rw [sub_self, mul_zero]
      rw [Finset.sum_insert absent, killed, zero_smul, zero_add] at shifted_relation
      have weight_zero : newWeight i = 0 := ih newWeight shifted_relation i hi
      exact (mul_eq_zero.mp weight_zero).resolve_right (sub_ne_zero.mpr distinct)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | inTail
    · rw [Finset.sum_insert absent, Finset.sum_eq_zero (fun i hi => by rw [tail i hi, zero_smul]),
        add_zero] at relation
      exact (smul_eq_zero.mp relation).resolve_right (eigenvectors _).1
    · exact tail i inTail

/-- Select witnesses from a finite ordinal inside a proof. -/
private theorem exists_fin_family {X : Type v} {n : Nat} {P : (i : Fin n) → X → Prop}
    (available : ∀ i, ∃ x, P i x) : ∃ f : Fin n → X, ∀ i, P i (f i) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := available 0
    obtain ⟨f, hf⟩ := ih (P := fun i x => P i.succ x) fun i => available i.succ
    refine ⟨Fin.cons x f, fun i => Fin.cases ?_ (fun j => ?_) i⟩
    · simpa only [Fin.cons_zero] using hx
    · simpa only [Fin.cons_succ] using hf j

section SourceComponents

variable {C : Type v}

/-- Reachability by a path whose edges stay inside the finite support. -/
def SupportReach (S : Finset C) (edge : C → C → Prop) : C → C → Prop :=
  Relation.ReflTransGen fun c d => c ∈ S ∧ d ∈ S ∧ edge c d

/-- The union of source strongly connected components, characterized by the
ability to reach every ancestor of a vertex. -/
noncomputable def sourceComponentVertices (S : Finset C) (edge : C → C → Prop) : Finset C := by
  classical
  exact S.filter fun v => ∀ u ∈ S, SupportReach S edge u v → SupportReach S edge v u

theorem mem_sourceComponentVertices {S : Finset C} {edge : C → C → Prop} {v : C} :
    v ∈ sourceComponentVertices S edge ↔
      v ∈ S ∧ ∀ u ∈ S, SupportReach S edge u v → SupportReach S edge v u := by
  classical
  exact Finset.mem_filter

/-- A finite nonempty directed graph has a source component. A vertex with
the fewest ancestors has no ancestor outside its own component. -/
theorem sourceComponentVertices_nonempty (S : Finset C) (edge : C → C → Prop)
    (nonempty : S.Nonempty) : (sourceComponentVertices S edge).Nonempty := by
  classical
  let ancestors (v : C) := S.filter fun u => SupportReach S edge u v
  obtain ⟨v, hv, minimal⟩ := Set.exists_min_image (S : Set C)
    (fun w => (ancestors w).card) S.finite_toSet nonempty
  refine ⟨v, mem_sourceComponentVertices.mpr ⟨hv, ?_⟩⟩
  intro u hu reaches
  have smaller : ancestors u ⊆ ancestors v := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hz, hzu⟩
    exact Finset.mem_filter.mpr ⟨hz, hzu.trans reaches⟩
  have same := Finset.eq_of_subset_of_card_le smaller (minimal u hu)
  have self : v ∈ ancestors v := Finset.mem_filter.mpr ⟨hv, Relation.ReflTransGen.refl⟩
  rw [← same] at self
  exact (Finset.mem_filter.mp self).2

/-- A source component cannot receive an edge from outside that component. -/
theorem sourceComponent_predecessor_reachable {S : Finset C} {edge : C → C → Prop}
    {v u z : C} (source : v ∈ sourceComponentVertices S edge) (hu : u ∈ S) (hz : z ∈ S)
    (zu : edge z u) (uv : SupportReach S edge u v) :
    SupportReach S edge z v ∧ SupportReach S edge v z := by
  have zv := (Relation.ReflTransGen.single ⟨hz, hu, zu⟩).trans uv
  exact ⟨zv, (mem_sourceComponentVertices.mp source).2 z hz zv⟩

/-- The source property holds at every member of the same component. -/
theorem sourceComponentVertices_of_reach {S : Finset C} {edge : C → C → Prop} {u v : C}
    (source : v ∈ sourceComponentVertices S edge) (uS : u ∈ S)
    (uv : SupportReach S edge u v) :
    u ∈ sourceComponentVertices S edge :=
  mem_sourceComponentVertices.mpr ⟨uS, fun z hz zu =>
    uv.trans ((mem_sourceComponentVertices.mp source).2 z hz (zu.trans uv))⟩

end SourceComponents

section Compression

variable {C : Type v} [DecidableEq C]

/-- Cut an operator down to vectors supported on one finite coordinate set. -/
noncomputable def compressToSupport (D : Finset C) (operator : (C →₀ F) →ₗ[F] C →₀ F) :
    Finsupp.supported F F (D : Set C) →ₗ[F] Finsupp.supported F F (D : Set C) :=
  (Finsupp.restrictDom F F (D : Set C)).comp (operator.comp (Finsupp.supported F F (D : Set C)).subtype)

/-- The characters occurring in the simultaneous eigenspaces of the compressed family. -/
def CompressedCharacters (D : Finset C) (operators : J → (C →₀ F) →ₗ[F] C →₀ F) : Set (J → F) :=
  {χ | ∃ x : Finsupp.supported F F (D : Set C), JointEigenvector (fun j => compressToSupport D (operators j)) χ x}

/-- Any finite list of distinct compressed joint characters has length at most the
number of coordinates. The proof chooses only finitely many witnesses. -/
theorem compressedCharacter_family_bound (D : Finset C) (operators : J → (C →₀ F) →ₗ[F] C →₀ F)
    {n : Nat} (characters : Fin n ↪ CompressedCharacters D operators) : n ≤ D.card := by
  let character (i : Fin n) := (characters i).val
  let compressed (j : J) := compressToSupport D (operators j)
  obtain ⟨v, found⟩ := exists_fin_family (P := fun i x => JointEigenvector compressed (character i) x)
    (fun i => (characters i).property)
  have separates {i k : Fin n} (different : i ≠ k) : ∃ j, character i j ≠ character k j :=
    Function.ne_iff.mp (fun same => different (characters.injective (Subtype.ext same)))
  have independent := jointEigenvectors_linearIndependent compressed character v separates found
  have inAmbient := independent.map' (Finsupp.supported F F (D : Set C)).subtype
    (Submodule.ker_subtype _)
  have hmem (i : Fin n) : (v i : C →₀ F).support ⊆ D :=
    Finset.coe_subset.mp ((Finsupp.mem_supported F (v i : C →₀ F)).mp (v i).property)
  have bound := (independent_support_rank_bound ((Finsupp.supported F F (D : Set C)).subtype ∘ v)
    inAmbient D hmem).2
  simpa using bound

/-- The realizable joint characters form a finite set of cardinality at most `D.card`. -/
theorem compressedCharacters_rank_bound (D : Finset C) (operators : J → (C →₀ F) →ₗ[F] C →₀ F) :
    Finite (CompressedCharacters D operators) ∧ Nat.card (CompressedCharacters D operators) ≤ D.card := by
  let A := CompressedCharacters D operators
  have finite : Finite A := by
    rcases finite_or_infinite A with finite | infinite
    · exact finite
    · let _ := infinite
      let excess : Fin (D.card + 1) ↪ A := (Fin.valEmbedding (n := D.card + 1)).trans (Infinite.natEmbedding A)
      exact False.elim (Nat.not_succ_le_self D.card (compressedCharacter_family_bound D operators excess))
  let _ := finite
  let _ := Fintype.ofFinite A
  refine ⟨finite, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact compressedCharacter_family_bound D operators (Fintype.equivFin A).symm.toEmbedding

/-- A nonempty block in a joint eigenvector's support retains its character
when no coefficient of any operator connects the omitted support to the block.
In the manuscript a source strongly connected component is such a block. -/
theorem compress_jointEigenvector_of_no_incoming
    (D : Finset C) (operators : J → (C →₀ F) →ₗ[F] C →₀ F)
    {character : J → F} {v : C →₀ F} (isEigen : JointEigenvector operators character v)
    (nonempty : D.Nonempty) (contained : D ⊆ v.support)
    (noIncoming : ∀ j c d, c ∈ v.support → c ∉ D → d ∈ D →
      (operators j (Finsupp.single c (1 : F))) d = 0) :
    JointEigenvector (fun j => compressToSupport D (operators j)) character
      (Finsupp.restrictDom F F (D : Set C) v) := by
  let project := Finsupp.restrictDom F F (D : Set C)
  let retained : C →₀ F := project v
  have retained_apply (c : C) : retained c = if c ∈ D then v c else 0 := by
    change (Finsupp.filter (· ∈ (D : Set C)) v) c = _
    simp only [Finsupp.filter_apply, Finset.mem_coe]
  refine ⟨?_, fun j => ?_⟩
  · obtain ⟨d, hd⟩ := nonempty
    intro zero
    have coordinate := congrArg (fun x : Finsupp.supported F F (D : Set C) => (x : C →₀ F) d) zero
    change retained d = 0 at coordinate
    rw [retained_apply, ite_eq_left hd] at coordinate
    exact Finsupp.mem_support_iff.mp (contained hd) coordinate
  · let remainder := v - retained
    have omitted {c : C} (hc : c ∈ remainder.support) : c ∈ v.support ∧ c ∉ D := by
      have nonzero := Finsupp.mem_support_iff.mp hc
      change (v - retained) c ≠ 0 at nonzero
      rw [Finsupp.sub_apply, retained_apply] at nonzero
      have outside : c ∉ D := fun inside => nonzero (by rw [ite_eq_left inside, sub_self])
      rw [ite_eq_right outside, sub_zero] at nonzero
      exact ⟨Finsupp.mem_support_iff.mpr nonzero, outside⟩
    have vanish (d : C) (hd : d ∈ D) : (operators j remainder) d = 0 := by
      have expansion : operators j remainder =
          ∑ c ∈ remainder.support, operators j (Finsupp.single c (remainder c)) := by
        calc
          operators j remainder = operators j (remainder.sum Finsupp.single) :=
            congrArg (operators j) remainder.sum_single.symm
          _ = _ := map_sum (operators j) _ _
      rw [expansion, Finset.sum_apply']
      apply Finset.sum_eq_zero
      intro c hc
      have single_scale : Finsupp.single c (remainder c) = remainder c • Finsupp.single c (1 : F) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [single_scale, map_smul, Finsupp.smul_apply, noIncoming j c d (omitted hc).1 (omitted hc).2 hd,
        smul_zero]
    have projected_zero : project (operators j remainder) = 0 := by
      apply Subtype.ext
      ext d
      change (Finsupp.filter (· ∈ (D : Set C)) (operators j remainder)) d = 0
      rw [Finsupp.filter_apply]
      by_cases hd : d ∈ D
      · exact (ite_eq_left hd).trans (vanish d hd)
      · exact ite_eq_right hd
    change project (operators j (v - retained)) = 0 at projected_zero
    rw [map_sub, map_sub, sub_eq_zero] at projected_zero
    change project (operators j retained) = character j • project v
    rw [← projected_zero, isEigen.2 j, map_smul]

/-- The finite block used by each proposal is canonical. Every vertex in this
block belongs to a source component whose compression preserves the character. -/
theorem jointEigenvector_sourceBlock (operators : J → (C →₀ F) →ₗ[F] C →₀ F)
    {character : J → F} {v : C →₀ F} (isEigen : JointEigenvector operators character v) :
    let edge := fun c d => ∃ j, (operators j (Finsupp.single c (1 : F))) d ≠ 0
    let S := v.support
    let block := sourceComponentVertices S edge
    block.Nonempty ∧ block ⊆ S ∧ ∀ c ∈ block,
      ∃ D : Finset C, c ∈ D ∧ D ⊆ block ∧ character ∈ CompressedCharacters D operators ∧
        ∀ d ∈ D, SupportReach S edge c d := by
  classical
  dsimp only
  let edge := fun c d => ∃ j, (operators j (Finsupp.single c (1 : F))) d ≠ 0
  let S := v.support
  let block := sourceComponentVertices S edge
  have support_nonempty : S.Nonempty := Finsupp.support_nonempty_iff.mpr isEigen.1
  refine ⟨sourceComponentVertices_nonempty S edge support_nonempty, ?_, ?_⟩
  · exact fun c hc => (mem_sourceComponentVertices.mp hc).1
  · intro c hc
    have hcS : c ∈ S := (mem_sourceComponentVertices.mp hc).1
    let D := S.filter fun d => SupportReach S edge d c ∧ SupportReach S edge c d
    have cD : c ∈ D := Finset.mem_filter.mpr ⟨hcS, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    have block_subset : D ⊆ block := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdS, dc, _⟩
      exact sourceComponentVertices_of_reach hc hdS dc
    refine ⟨D, cD, block_subset, ?_, fun d hd => (Finset.mem_filter.mp hd).2.2⟩
    refine ⟨Finsupp.restrictDom F F (D : Set C) v,
      compress_jointEigenvector_of_no_incoming D operators isEigen ⟨c, cD⟩
        (fun d hd => (Finset.mem_filter.mp hd).1) ?_⟩
    intro j z d hz hzD hd
    by_contra nonzero
    rcases Finset.mem_filter.mp hd with ⟨hdS, dc, _⟩
    exact hzD (Finset.mem_filter.mpr
      ⟨hz, sourceComponent_predecessor_reachable hc hdS hz ⟨j, nonzero⟩ dc⟩)

/-- Coordinates reachable along a prescribed word of operator labels. -/
noncomputable def operatorWordEndpoints (operators : J → (C →₀ F) →ₗ[F] C →₀ F) (c : C) (word : List J) :
    Finset C :=
  word.foldl (fun reached j => reached.biUnion fun d => (operators j (Finsupp.single d 1)).support) {c}

/-- A path through the finite support has a finite word of labels witnessing its
endpoint. The path need not be chosen uniformly in its endpoint. -/
theorem supportReach_exists_operatorWord (operators : J → (C →₀ F) →ₗ[F] C →₀ F)
    (S : Finset C) {c d : C}
    (reaches : SupportReach S (fun a b => ∃ j, (operators j (Finsupp.single a (1 : F))) b ≠ 0) c d) :
    ∃ word, d ∈ operatorWordEndpoints operators c word := by
  induction reaches with
  | refl => exact ⟨[], Finset.mem_singleton_self _⟩
  | @tail b d _ step ih =>
    obtain ⟨word, atB⟩ := ih
    obtain ⟨j, atD⟩ := step.2.2
    refine ⟨word ++ [j], ?_⟩
    unfold operatorWordEndpoints
    rw [List.foldl_append]
    exact Finset.mem_biUnion.mpr ⟨b, atB, Finsupp.mem_support_iff.mpr atD⟩

/-- The manuscript's eligibility condition at a basis coordinate. -/
def EligibleAt (operators : J → (C →₀ F) →ₗ[F] C →₀ F) (c : C) : Set (J → F) :=
  {χ | ∃ (words : Finset (List J)) (D : Finset C),
    D.Nonempty ∧ D ⊆ words.biUnion (operatorWordEndpoints operators c) ∧
      χ ∈ CompressedCharacters D operators}

private theorem exists_operatorWordFamily (operators : J → (C →₀ F) →ₗ[F] C →₀ F) (c : C)
    (D : Finset C) (covered : ∀ d ∈ D, ∃ word, d ∈ operatorWordEndpoints operators c word) :
    ∃ words : Finset (List J), D ⊆ words.biUnion (operatorWordEndpoints operators c) := by
  classical
  induction D using Finset.induction_on with
  | empty => exact ⟨∅, Finset.empty_subset _⟩
  | insert d D absent ih =>
    obtain ⟨word, endpoint⟩ := covered d (Finset.mem_insert_self _ _)
    obtain ⟨words, hWords⟩ := ih (fun b hb => covered b (Finset.mem_insert_of_mem hb))
    refine ⟨insert word words, fun b hb => ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Finset.mem_biUnion.mpr ⟨word, Finset.mem_insert_self _ _, endpoint⟩
    · obtain ⟨w, hw, hEndpoint⟩ := Finset.mem_biUnion.mp (hWords hb)
      exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_insert_of_mem hw, hEndpoint⟩

/-- Every coordinate in the canonical source block gives the same eligible
character, as required for a proposal in the allocation proof. -/
theorem jointEigenvector_eligibleSourceBlock (operators : J → (C →₀ F) →ₗ[F] C →₀ F)
    {character : J → F} {v : C →₀ F} (isEigen : JointEigenvector operators character v) :
    let edge := fun c d => ∃ j, (operators j (Finsupp.single c (1 : F))) d ≠ 0
    let block := sourceComponentVertices v.support edge
    block.Nonempty ∧ block ⊆ v.support ∧ ∀ c ∈ block, character ∈ EligibleAt operators c := by
  obtain ⟨nonempty, contained, components⟩ := jointEigenvector_sourceBlock operators isEigen
  refine ⟨nonempty, contained, fun c hc => ?_⟩
  obtain ⟨D, cD, _, found, reaches⟩ := components c hc
  obtain ⟨words, covered⟩ := exists_operatorWordFamily operators c D fun d hd =>
    supportReach_exists_operatorWord operators v.support (reaches d hd)
  exact ⟨words, D, ⟨c, cD⟩, covered, found⟩

end Compression

/-- info: 'ACZoo.FixedFieldLinear.jointEigenvectors_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jointEigenvectors_linearIndependent

/-- info: 'ACZoo.FixedFieldLinear.compressedCharacter_family_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressedCharacter_family_bound

/-- info: 'ACZoo.FixedFieldLinear.compressedCharacters_rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compressedCharacters_rank_bound

/-- info: 'ACZoo.FixedFieldLinear.compress_jointEigenvector_of_no_incoming' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compress_jointEigenvector_of_no_incoming

/-- info: 'ACZoo.FixedFieldLinear.sourceComponentVertices_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sourceComponentVertices_nonempty

/-- info: 'ACZoo.FixedFieldLinear.jointEigenvector_sourceBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jointEigenvector_sourceBlock

/-- info: 'ACZoo.FixedFieldLinear.jointEigenvector_eligibleSourceBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jointEigenvector_eligibleSourceBlock

end ACZoo.FixedFieldLinear
