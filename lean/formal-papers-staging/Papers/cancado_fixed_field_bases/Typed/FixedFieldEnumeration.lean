/-
Adapted from Frederico Cançado’s AC ZOO archive: lean/linear-algebra/FixedFieldEnumeration.lean
Repository: https://github.com/frederico-cancado/AC-zoo-results
Source revision: 9c014f843f3ed467e6e704ec64581d160e37fcd2
Source material is licensed CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
The source formalization was developed with Codex assistance. This adaptation changes
module paths and namespaces, and removes in-source axiom reports for package tooling.
-/

module

public import Papers.cancado_fixed_field_bases.Typed.FixedFieldSections
public import Mathlib.Order.Sum.Order

import Papers.cancado_fixed_field_bases.Typed.HartogsEnumeration


/-!
# Enumerating powersets from the fixed-field section theorem

The first paragraph of §4 of Frederico Cançado's *Bases over one fixed field
and the axiom of choice* encodes a partial enumeration and its next point,
then iterates a section of the map forgetting that point. This module
implements that coding and iteration in the ambient Lean metatheory.
-/

@[expose] public section

namespace Papers.cancado_fixed_field_bases

namespace ACZoo.FixedFieldLinear

open Cardinal Ordinal
open ACZoo.FixedFieldBases

universe u

variable {O J : Type u}

/-- An injection from a strict initial segment of the Hartogs index. -/
structure PartialEnumeration (O X : Type u) [LT O] where
  /-- The strict initial segment used as the enumeration domain. -/
  cutoff : O
  /-- The value assigned to each index below the cutoff. -/
  entry : {i // i < cutoff} → X
  injective : Function.Injective entry

private def Fresh [LT O] (f : PartialEnumeration O (Set J)) (s : Set J) : Prop :=
  ∀ i, f.entry i ≠ s

private abbrev ProperEnumeration (O J : Type u) [LT O] :=
  {f : PartialEnumeration O (Set J) // ∃ s, Fresh f s}

private abbrev EnumerationExtension (O J : Type u) [LT O] :=
  {p : PartialEnumeration O (Set J) × Set J // Fresh p.1 p.2}

private abbrev EnumerationColumn (O J : Type u) := O ⊕ₗ ((O ×ₗ J) ⊕ₗ J)

private def enumerationCode [LT O] (p : EnumerationExtension O J) : Set (EnumerationColumn O J) :=
  {b | match ofLex b with
    | .inl i => i < p.1.1.cutoff
    | .inr col => match ofLex col with
      | .inl pair => ∃ h : (ofLex pair).1 < p.1.1.cutoff,
          (ofLex pair).2 ∈ p.1.1.entry ⟨(ofLex pair).1, h⟩
      | .inr j => j ∈ p.1.2}

/-- The length, the visited subsets, and the fresh subset are recovered from
their disjoint code columns. -/
private theorem enumerationCode_injective [LinearOrder O] :
    Function.Injective (enumerationCode (O := O) (J := J)) := by
  rintro ⟨⟨⟨i, f, hf⟩, x⟩, hx⟩ ⟨⟨⟨i', f', hf'⟩, x'⟩, hx'⟩ eq
  have cut (j : O) : j < i ↔ j < i' := by
    change (toLex (.inl j) : EnumerationColumn O J) ∈ enumerationCode ⟨(⟨i, f, hf⟩, x), hx⟩ ↔
      (toLex (.inl j) : EnumerationColumn O J) ∈ enumerationCode ⟨(⟨i', f', hf'⟩, x'), hx'⟩
    rw [eq]
  have cutoff_eq : i = i' := by
    rcases lt_trichotomy i i' with before | same | after
    · exact (lt_irrefl i ((cut i).mpr before)).elim
    · exact same
    · exact (lt_irrefl i' ((cut i').mp after)).elim
  subst i'
  have entry_eq : f = f' := by
    funext a
    ext j
    let col : EnumerationColumn O J := toLex (.inr (toLex (.inl (toLex (a.val, j)))))
    have left : col ∈ enumerationCode ⟨(⟨i, f, hf⟩, x), hx⟩ ↔ j ∈ f a :=
      ⟨fun ⟨_, hit⟩ => hit, fun hit => ⟨a.property, hit⟩⟩
    have right : col ∈ enumerationCode ⟨(⟨i, f', hf'⟩, x'), hx'⟩ ↔ j ∈ f' a :=
      ⟨fun ⟨_, hit⟩ => hit, fun hit => ⟨a.property, hit⟩⟩
    rw [eq] at left
    exact left.symm.trans right
  subst f'
  have point_eq : x = x' := by
    ext j
    change (toLex (.inr (toLex (.inr j))) : EnumerationColumn O J) ∈
        enumerationCode ⟨(⟨i, f, hf⟩, x), hx⟩ ↔
      (toLex (.inr (toLex (.inr j))) : EnumerationColumn O J) ∈ enumerationCode ⟨(⟨i, f, hf'⟩, x'),
        hx'⟩
    rw [eq]
  subst x'
  rfl

private def forgetExtension [LT O] (p : EnumerationExtension O J) : ProperEnumeration O J :=
  ⟨p.1.1, p.1.2, p.2⟩

private theorem forgetExtension_surjective [LT O] : Function.Surjective (@forgetExtension O J _)
    := by
  rintro ⟨f, x, fresh⟩
  exact ⟨⟨(f, x), fresh⟩, rfl⟩

private noncomputable def stepFromSection [LT O]
    {sectionMap : ProperEnumeration O J → EnumerationExtension O J}
    (sectionLaw : Function.RightInverse sectionMap forgetExtension) :
    EnumerationStep (fun a b : O => a < b) (Set J) := by
  classical
  let Good (i : O) (history : (j : O) → j < i → Option (Set J)) :=
    ∃ f : {j // j < i} → Set J,
      (∀ j : {j // j < i}, some (f j) = history j j.property) ∧
      Function.Injective f ∧ ∃ x, ∀ j, f j ≠ x
  let enumeration (i : O) (history : (j : O) → j < i → Option (Set J)) (good : Good i history) :
      ProperEnumeration O J :=
    ⟨⟨i, Classical.choose good, (Classical.choose_spec good).2.1⟩, (Classical.choose_spec good).2.2⟩
  let next (i : O) (history : (j : O) → j < i → Option (Set J)) :=
    if good : Good i history then some (sectionMap (enumeration i history good)).1.2 else none
  refine ⟨next, ?_, ?_⟩
  · intro i history x hit j before
    by_cases good : Good i history
    · let known := enumeration i history good
      let chosen := sectionMap known
      have same : chosen.1.1 = known.1 := congrArg Subtype.val (sectionLaw known)
      have fresh : Fresh known.1 chosen.1.2 := same ▸ chosen.2
      have equal : chosen.1.2 = x := by
        simpa [next, good, chosen, known] using hit
      intro atJ
      have agrees := (Classical.choose_spec good).1 ⟨j, before⟩
      exact fresh ⟨j, before⟩ ((Option.some.inj (agrees.trans atJ)).trans equal.symm)
    · simp [next, good] at hit
  · intro i history present injective stop x
    by_contra noHit
    let entry (j : {j // j < i}) := (history j j.property).get (present j j.property)
    have read (j : {j // j < i}) : some (entry j) = history j j.property :=
      Option.some_get (present j j.property)
    have distinct : Function.Injective entry := by
      intro j k same
      exact Subtype.ext (injective j k j.property k.property (entry k)
        ((read j).symm.trans (congrArg some same)) (read k).symm)
    have good : Good i history := ⟨entry, read, distinct, x, fun j same =>
      noHit ⟨j, j.property, (read j).symm.trans (congrArg some same)⟩⟩
    simp [next, good] at stop

/-- The section and the Hartogs recursion give a bijection between the powerset
and a strict initial segment of its Hartogs ordinal. -/
theorem exists_powerset_enumeration_of_bases
    {F J : Type u} [Field F] [LinearOrder J] [WellFoundedLT J] (bases : HasBasisIn.{u, u} F) :
    let H := ((Order.succ #(Set J)).ord).ToType
    ∃ cutoff : H, Nonempty ({i : H // i < cutoff} ≃ Set J) := by
  let H := ((Order.succ #(Set J)).ord).ToType
  have tooLong (f : H → Set J) (injective : ∀ i j, f i = f j → i = j) : False := by
    have hle := (le_def H (Set J)).mpr ⟨⟨f, fun i j => injective i j⟩⟩
    rw [mk_toType, card_ord] at hle
    exact (Order.lt_succ (a := #(Set J))).not_ge hle
  let code : EnumerationExtension H J ↪ Set (EnumerationColumn H J) :=
    ⟨enumerationCode, enumerationCode_injective⟩
  obtain ⟨sectionMap, rightInverse⟩ :=
    exists_section_of_subset_embedding bases code forgetExtension forgetExtension_surjective
  obtain ⟨cutoff, f, injective, onto⟩ :=
    hartogs_initialSegment wellFounded_lt lt_trichotomy Classical.em
      (stepFromSection rightInverse) tooLong
  exact ⟨cutoff, ⟨Equiv.ofBijective f ⟨fun i j => injective i j, onto⟩⟩⟩


end ACZoo.FixedFieldLinear

end Papers.cancado_fixed_field_bases
