module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import AlgebraicLeastSupport

public section

/-!
# Finite Hall choice from the ultrafilter principle

This is a typed, classical-metatheory formalization of the compactness step.
The ultrafilter-extension principle remains an explicit hypothesis; this file
does not internalize it in ZF or ZFA.
-/

namespace ACZoo.FiniteHallUltrafilter

open Set Filter
open ACZoo.AlgebraicLeastSupport

universe u v
variable {ι : Type u} {β : Type v} [DecidableEq ι] [DecidableEq β]

/-- The ultrafilter-extension principle for one underlying set. -/
@[expose] def UltrafilterExtension (α : Type*) : Prop :=
  ∀ F : Filter α, F.NeBot → ∃ U : Ultrafilter α, (U : Filter α) ≤ F

/-- A matching on a finite collection of indices. -/
structure PartialMatching (family : ι → Finset β) where
  domain : Finset ι
  value : domain → β
  injective : Function.Injective value
  valid : ∀ i : domain, value i ∈ family i

/-- Every finite subfamily has a partial matching under Hall's inequalities. -/
theorem exists_partialMatching (family : ι → Finset β)
    (hall : ∀ F : Finset ι, F.card ≤ (F.biUnion family).card) (F : Finset ι) :
    ∃ p : PartialMatching family, p.domain = F := by
  classical
  have h : ∀ S : Finset F, S.card ≤ (S.biUnion fun i : F => family i).card := by
    intro S
    convert hall (S.image Subtype.val) using 1
    · simp only [Finset.card_image_of_injective S Subtype.coe_injective]
    · rw [Finset.image_biUnion]
  obtain ⟨f, injective, valid⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun i : F => family i)).mp h
  exact ⟨⟨F, f, injective, valid⟩, rfl⟩

def cone (family : ι → Finset β) (F : Finset ι) : Set (PartialMatching family) :=
  {p | F ⊆ p.domain}

/-- The filter basis of extensions of finite index sets. -/
def coneBasis (family : ι → Finset β) : FilterBasis (PartialMatching family) where
  sets := Set.range (cone family)
  nonempty := ⟨cone family ∅, ⟨∅, rfl⟩⟩
  inter_sets := by
    rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
    refine ⟨cone family (F ∪ G), ⟨F ∪ G, rfl⟩, ?_⟩
    intro p hp
    exact ⟨Finset.Subset.trans (Finset.subset_union_left) hp,
      Finset.Subset.trans (Finset.subset_union_right) hp⟩

theorem coneBasis_neBot (family : ι → Finset β)
    (hall : ∀ F : Finset ι, F.card ≤ (F.biUnion family).card) :
    (coneBasis family).filter.NeBot := by
  rw [(coneBasis family).hasBasis.neBot_iff]
  rintro _ ⟨F, rfl⟩
  obtain ⟨p, rfl⟩ := exists_partialMatching family hall F
  exact ⟨p, Finset.Subset.refl _⟩

/-- Ultrafilter extension gives a simultaneous injection for a finite-valued
family satisfying the finite Hall inequalities. -/
theorem finiteHallChoice_of_ultrafilterExtension (family : ι → Finset β)
    (hall : ∀ F : Finset ι, F.card ≤ (F.biUnion family).card)
    (extend : UltrafilterExtension (PartialMatching family)) :
    ∃ f : ι → β, Function.Injective f ∧ ∀ i, f i ∈ family i := by
  classical
  obtain ⟨U, hU⟩ := extend (coneBasis family).filter (coneBasis_neBot family hall)
  have coneLarge (i : ι) : cone family {i} ∈ U := by
    apply hU
    exact (coneBasis family).mem_filter_of_mem ⟨{i}, rfl⟩
  let valueSet (i : ι) (a : β) : Set (PartialMatching family) :=
    {p | ∃ hi : i ∈ p.domain, p.value ⟨i, hi⟩ = a}
  have oneValue (i : ι) : ∃ a ∈ family i, valueSet i a ∈ U := by
    have large : ∀ᶠ p in (U : Filter (PartialMatching family)),
        ∃ a ∈ (↑(family i) : Set β), ∃ hi : i ∈ p.domain, p.value ⟨i, hi⟩ = a := by
      filter_upwards [coneLarge i] with p hp
      have hi : i ∈ p.domain := hp (Finset.mem_singleton_self i)
      exact ⟨p.value ⟨i, hi⟩, p.valid ⟨i, hi⟩, hi, rfl⟩
    exact (Ultrafilter.eventually_exists_mem_iff (Finset.finite_toSet (family i))).mp large
  choose f fMem fLarge using oneValue
  refine ⟨f, ?_, fMem⟩
  intro i j same
  have both : valueSet i (f i) ∩ valueSet j (f j) ∈ U := inter_mem (fLarge i) (fLarge j)
  obtain ⟨p, ⟨hi, hpi⟩, ⟨hj, hpj⟩⟩ := (U.neBot.nonempty_of_mem both)
  have indices : (⟨i, hi⟩ : p.domain) = ⟨j, hj⟩ :=
    p.injective (hpi.trans (same.trans hpj.symm))
  exact congrArg Subtype.val indices

/-- The ultrafilter-extension principle for the relevant partial-matching
spaces supplies the finite-Hall-choice hypothesis. -/
theorem finiteHallChoice_of_ultrafilterExtensions
    (extend : ∀ family : ι → Finset β, UltrafilterExtension (PartialMatching family)) :
    FiniteHallChoice ι β := by
  intro family hall
  exact finiteHallChoice_of_ultrafilterExtension family hall (extend family)

/-- Two independent, mutually algebraically spanning sets are equipotent
when the relevant partial-matching filters admit ultrafilter extensions. -/
theorem algebraicFamilies_equipotent_of_ultrafilterExtensions
    (K L : Type*) [Field K] [Field L] [Algebra K L] [DecidableEq L]
    {B C : Set L} (independentB : AlgebraicIndepOn K id B)
    (independentC : AlgebraicIndepOn K id C)
    (spanBC : ∀ b ∈ B, IsAlgebraic (IntermediateField.adjoin K C) b)
    (spanCB : ∀ c ∈ C, IsAlgebraic (IntermediateField.adjoin K B) c)
    (extendBC : ∀ family : B → Finset L, UltrafilterExtension (PartialMatching family))
    (extendCB : ∀ family : C → Finset L, UltrafilterExtension (PartialMatching family)) :
    Nonempty (B ≃ C) := by
  classical
  exact equipotent_of_finiteHallChoice K L independentB independentC spanBC spanCB
    (finiteHallChoice_of_ultrafilterExtensions extendBC)
    (finiteHallChoice_of_ultrafilterExtensions extendCB)

/-- info: 'ACZoo.FiniteHallUltrafilter.finiteHallChoice_of_ultrafilterExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms finiteHallChoice_of_ultrafilterExtension

/-- info: 'ACZoo.FiniteHallUltrafilter.algebraicFamilies_equipotent_of_ultrafilterExtensions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms algebraicFamilies_equipotent_of_ultrafilterExtensions

end ACZoo.FiniteHallUltrafilter
