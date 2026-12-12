/-
Adapted from Frederico Cançado’s AC ZOO archive: lean/linear-algebra/FixedFieldAllocation.lean
Repository: https://github.com/frederico-cancado/AC-zoo-results
Source revision: 9c014f843f3ed467e6e704ec64581d160e37fcd2
Source material is licensed CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
The source formalization was developed with Codex assistance. This adaptation changes
module paths and namespaces, and removes in-source axiom reports for package tooling.
-/

module

public import Papers.cancado_fixed_field_bases.Typed.FixedFieldProductProposals
public import Papers.cancado_fixed_field_bases.Typed.FixedFieldBlockSplitting
public import Mathlib.Data.List.Lex
public import Mathlib.Order.PiLex

import Papers.cancado_fixed_field_bases.Typed.FixedFieldBlockAllocation


/-!
# Allocation in the fixed-field product

Section 2 of Frederico Cançado's *Bases over one fixed field and the axiom of
choice* orders each eligible character by its first successful finite set of
operator words, with binary lexicographic order as the finite tie-breaker.
The resulting priorities supply the hypotheses of the abstract allocation
theorem. The statements here use Mathlib's ambient classical metatheory.
-/


@[expose] public section

namespace Papers.cancado_fixed_field_bases

namespace ACZoo.FixedFieldLinear

universe u v w x

section Priorities

/-- Order eligible elements by their first stage and then by their position
in the finite set at that stage. The resulting relation is well-founded and
compares any two elements that occur in the stages. -/
theorem exists_priority_of_finite_stages {A W : Type*} [LinearOrder A] [LinearOrder W]
    [WellFoundedLT W] (stage : W → Set A)
    (finite : ∀ w, (stage w).Finite) :
    ∃ prefers : A → A → Prop, WellFounded prefers ∧
      ∀ a b, (∃ w, a ∈ stage w) → (∃ w, b ∈ stage w) →
        prefers a b ∨ a = b ∨ prefers b a := by
  classical
  let Seen (a : A) := ∃ w, a ∈ stage w
  let first (a : A) (h : Seen a) : W := wellFounded_lt.min {w | a ∈ stage w} h
  have present (a : A) (h : Seen a) : a ∈ stage (first a h) :=
    wellFounded_lt.min_mem {w | a ∈ stage w} h
  let before (w : W) (a : A) := (finite w).toFinset.filter (· < a)
  let key (a : A) (h : Seen a) : W ×ₗ ℕ :=
    toLex (first a h, (before (first a h) a).card)
  have strict (w : W) {a b : A} (ha : a ∈ stage w) (hab : a < b) :
      (before w a).card < (before w b).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨mem, lt⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨mem, lt.trans hab⟩
    · intro eq
      have mem : a ∈ before w b := Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset (finite w)).mpr ha, hab⟩
      have earlier : a ∈ before w a := eq.symm ▸ mem
      unfold before at earlier
      exact (lt_irrefl a) (Finset.mem_filter.mp earlier).2
  let prefers (a b : A) := ∃ (ha : Seen a) (hb : Seen b), key a ha < key b hb
  have accessible (k : W ×ₗ ℕ) : ∀ a (ha : Seen a), key a ha = k → Acc prefers a := by
    refine (wellFounded_lt (α := W ×ₗ ℕ)).induction
      (C := fun n => ∀ a (ha : Seen a), key a ha = n → Acc prefers a) k ?_
    intro k ih a ha eq
    refine Acc.intro a ?_
    rintro b ⟨hb, _, lower⟩
    exact ih (key b hb) (eq ▸ lower) b hb rfl
  refine ⟨prefers, ⟨fun a => ?_⟩, ?_⟩
  · by_cases ha : Seen a
    · exact accessible (key a ha) a ha rfl
    · refine Acc.intro a ?_
      rintro _ ⟨_, ha', _⟩
      exact (ha ha').elim
  intro a b ha hb
  rcases lt_trichotomy (first a ha) (first b hb) with prior | same | later
  · exact .inl ⟨ha, hb, Prod.Lex.left _ _ prior⟩
  · rcases lt_trichotomy a b with prior | sameAB | later
    · refine .inl ⟨ha, hb, Prod.lex_def.mpr (.inr ⟨same, ?_⟩)⟩
      change (before (first a ha) a).card < (before (first b hb) b).card
      rw [← same]
      exact strict _ (present a ha) prior
    · exact .inr (.inl sameAB)
    · refine .inr (.inr ⟨hb, ha, Prod.lex_def.mpr (.inr ⟨same.symm, ?_⟩)⟩)
      change (before (first b hb) b).card < (before (first a ha) a).card
      rw [same]
      exact strict _ (present b hb) later
  · exact .inr (.inr ⟨hb, ha, Prod.Lex.left _ _ later⟩)

end Priorities

private structure ShortlexWord (J : Type*) where
  letters : List J

private instance {J : Type*} [LinearOrder J] : LinearOrder (ShortlexWord J) :=
  LinearOrder.lift' (fun w : ShortlexWord J => (toLex (w.letters.length, w.letters) : ℕ ×ₗ List J))
    (fun ⟨_⟩ ⟨_⟩ h => congrArg ShortlexWord.mk (congrArg (fun p : ℕ ×ₗ List J => (ofLex p).2) h))

private theorem shortlexWord_wf {J : Type*} [LinearOrder J] [WellFoundedLT J] :
    WellFounded ((· < ·) : ShortlexWord J → ShortlexWord J → Prop) :=
  InvImage.wf ShortlexWord.letters (List.Shortlex.wf wellFounded_lt)

private theorem eligible_at_wordSet_finite
    {F A J C : Type*} [Field F] [DecidableEq C] (ops : J → (C →₀ F) →ₗ[F] C →₀ F)
    (χ : A → J → F) (distinct : Function.Injective χ) (c : C) (words : Finset (List J)) :
    {a | ∃ D : Finset C, D.Nonempty ∧ D ⊆ words.biUnion (operatorWordEndpoints ops c) ∧
      χ a ∈ CompressedCharacters D ops}.Finite := by
  classical
  let reachable := words.biUnion (operatorWordEndpoints ops c)
  have finite (D : Finset C) : (χ ⁻¹' CompressedCharacters D ops).Finite := by
    let _ := (compressedCharacters_rank_bound D ops).1
    exact (Set.toFinite _).preimage distinct.injOn
  apply (reachable.powerset.finite_toSet.biUnion
    (t := fun D => χ ⁻¹' CompressedCharacters D ops) fun D _ => finite D).subset
  rintro a ⟨D, _, sub, eig⟩
  exact Set.mem_iUnion₂.mpr ⟨D, Finset.mem_powerset.mpr sub, eig⟩

/-- The priority order at a basis point compares all eligible binary
characters and uses the prescribed shortlex and binary lexicographic orders. -/
theorem exists_eligible_priority
    {F A J C : Type*} [Field F] [LinearOrder J] [WellFoundedLT J] [DecidableEq C]
    (ops : J → (C →₀ F) →ₗ[F] C →₀ F) (bits : A → J → Bool)
    (distinct : Function.Injective bits) (c : C) :
    ∃ prefers : A → A → Prop, WellFounded prefers ∧
      ∀ a b, productCharacter F bits a ∈ EligibleAt ops c →
        productCharacter F bits b ∈ EligibleAt ops c → prefers a b ∨ a = b ∨ prefers b a := by
  classical
  let characterCode (a : A) : Lex (J → Bool) := toLex (bits a)
  let characterOrder : LinearOrder A :=
    LinearOrder.lift' characterCode (toLex.injective.comp distinct)
  let stageCode (words : Finset (ShortlexWord J)) : ℕ ×ₗ List (ShortlexWord J) :=
    toLex (words.sort.length, words.sort)
  let stageOrder : LinearOrder (Finset (ShortlexWord J)) :=
    LinearOrder.lift' stageCode (fun s t h => by
      have same : s.sort = t.sort :=
        congrArg (fun p : ℕ ×ₗ List (ShortlexWord J) => (ofLex p).2) h
      simpa only [Finset.sort_toFinset] using congrArg List.toFinset same)
  let stageWF : @WellFoundedLT (Finset (ShortlexWord J)) stageOrder.toLT := by
    refine (InvImage.wf (fun s : Finset (ShortlexWord J) => s.sort)
      (List.Shortlex.wf shortlexWord_wf)).mono ?_
    intro a b h
    change stageCode a < stageCode b at h
    exact List.shortlex_def.mpr (Prod.Lex.toLex_lt_toLex.mp h)
  let stage (words : Finset (ShortlexWord J)) : Set A :=
    {a | ∃ D : Finset C, D.Nonempty ∧
      D ⊆ (words.image ShortlexWord.letters).biUnion (operatorWordEndpoints ops c) ∧
      productCharacter F bits a ∈ CompressedCharacters D ops}
  obtain ⟨prefers, wf, total⟩ :=
    @exists_priority_of_finite_stages A _ characterOrder stageOrder stageWF stage
    (fun words => eligible_at_wordSet_finite ops _ (productCharacter_injective F bits distinct) c _)
  have seen (a : A) (eligible : productCharacter F bits a ∈ EligibleAt ops c) :
      ∃ words, a ∈ stage words := by
    obtain ⟨words, D, nonempty, sub, eig⟩ := eligible
    refine ⟨words.image ShortlexWord.mk, D, nonempty, ?_, eig⟩
    simpa [Finset.image_image, Function.comp_def] using sub
  exact ⟨prefers, wf, fun a b ha hb => total a b (seen a ha) (seen b hb)⟩

private theorem finiteCover_finite {A : Type*}
    (s : ACZoo.FixedFieldBlockAllocation.FiniteSubset A) : {a | s.1 a}.Finite := by
  obtain ⟨l, bound⟩ := s.2
  exact l.finite_toSet.subset bound

private noncomputable def finiteCoverToFinset {A : Type*}
    (s : ACZoo.FixedFieldBlockAllocation.FiniteSubset A) : Finset A :=
  (finiteCover_finite s).toFinset

private theorem finiteCoverToFinset_injective {A : Type*} :
    Function.Injective (@finiteCoverToFinset A) := by
  intro s t eq
  apply Subtype.ext
  funext a
  apply propext
  have mem (p : ACZoo.FixedFieldBlockAllocation.FiniteSubset A) :
      a ∈ finiteCoverToFinset p ↔ p.1 a := Set.Finite.mem_toFinset _
  exact (mem s).symm.trans (eq.symm ▸ mem t)

/-- In a supplied basis of the full product, the proposals and preferences
yield a single family of nonempty pairwise disjoint finite blocks. -/
theorem exists_allocated_product_blocks
    {F : Type u} [Field F] {A : Type v} {J : Type w} {C : Type x}
    [LinearOrder J] [WellFoundedLT J]
    (basis : Module.Basis C F (HartogsProduct F A)) (bits : A → J → Bool)
    (distinct : Function.Injective bits) :
    ∃ blocks : A → Finset C, (∀ a, (blocks a).Nonempty) ∧
      Pairwise (fun a b => Disjoint (blocks a) (blocks b)) := by
  classical
  let ops := basisBitOperator F basis bits
  let proposals := productCharacterProposals F basis bits
  have spec (a : A) := productCharacterProposals_spec F basis bits a
  choose prefers hPrefWF hPrefTotal using exists_eligible_priority ops bits distinct
  let data : ACZoo.FixedFieldBlockAllocation.Proposals A (finiteLabelHartogs A).ToType C :=
    { earlierSet := {p | p.1 < p.2}
      earlier_wf := wellFounded_lt
      earlier_trans := by
        intro i j k hij hjk
        change i < j at hij
        change j < k at hjk
        change i < k
        exact lt_trans hij hjk
      earlier_total := lt_trichotomy
      block := fun a i => (proposals a i).toList
      block_nonempty := fun a i => by
        obtain ⟨c, hc⟩ := (spec a).1 i
        exact ⟨c, Finset.mem_toList.mpr hc⟩
      block_index_unique := by
        intro a i j c hi hj
        by_contra ne
        exact Finset.disjoint_left.mp ((spec a).2.1 ne)
          (Finset.mem_toList.mp hi) (Finset.mem_toList.mp hj)
      prefersSet := fun c => {p | prefers c p.1 p.2}
      prefers_wf := hPrefWF
      prefers_total := by
        rintro c a b ⟨i, hi⟩ ⟨j, hj⟩
        exact hPrefTotal c a b ((spec a).2.2 i c (Finset.mem_toList.mp hi))
          ((spec b).2.2 j c (Finset.mem_toList.mp hj)) }
  have hartogs : ¬ ∃ g : (finiteLabelHartogs A).ToType →
      ACZoo.FixedFieldBlockAllocation.FiniteSubset A × ℕ, Function.Injective g := by
    rintro ⟨g, hg⟩
    exact finiteLabelHartogs_noEmbedding A
      ⟨⟨fun i => (finiteCoverToFinset (g i).1, (g i).2), by
        intro i j eq
        change (finiteCoverToFinset (g i).1, (g i).2) = (finiteCoverToFinset (g j).1, (g j).2) at eq
        obtain ⟨sameOwners, sameRank⟩ := Prod.mk.inj eq
        exact hg (Prod.ext (finiteCoverToFinset_injective sameOwners) sameRank)⟩⟩
  have allocation (a : A) := data.allocation hartogs a
  choose last nonempty covered using allocation
  let blocks (a : A) := (proposals a (last a)).filter (fun c => data.Owns c a)
  refine ⟨blocks, ?_, ?_⟩
  · intro a
    obtain ⟨c, hc⟩ := nonempty a
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_toList.mp (covered a c hc), hc⟩⟩
  · intro a b different
    exact Finset.disjoint_left.mpr fun _ ha hb =>
      different (data.owner_unique (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)

/-- The product argument and the block-splitting argument compose to extend
linear maps into the free space on any set of distinct binary characters. -/
theorem finsupp_extends_of_binary_embedding
    {F A J : Type u} [Field F] [LinearOrder J] [WellFoundedLT J]
    (bases : HasBasisIn.{u, u} F) (bits : A → J → Bool) (distinct : Function.Injective bits) :
    HasExtensionsIn.{u, u, u} F (A →₀ F) := by
  obtain ⟨C, ⟨basis⟩⟩ := bases (HartogsProduct F A)
  obtain ⟨blocks, nonempty, disjoint⟩ := exists_allocated_product_blocks basis bits distinct
  exact finsupp_extends_of_blocks F bases (product_extends bases _) basis blocks nonempty disjoint



end ACZoo.FixedFieldLinear

end Papers.cancado_fixed_field_bases
