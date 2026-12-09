module

public import FixedFieldCanonicalRows
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Assembling basis classes with disjoint indices

In §3 of Frederico Cançado's *Bases over one fixed field and the axiom of
choice* (7 December 2026), each exact-support class of a basis is replaced
inside its own span. The classes are disjoint subsets of the original basis
indices. This file keeps the replacement rows tagged by their original class.
-/

@[expose] public section

namespace ACZoo.FixedFieldLinear

universe u v w s t

section TaggedUnion

variable {F : Type u} [Field F] {M : Type v} [AddCommGroup M] [Module F M]
variable {I : Type w} {T : Type s} {J : T → Type t}

/-- The tagged union remains independent when each local family is independent
and lies in the span of the original vectors with its tag. -/
theorem linearIndependent_taggedUnion (original : I → M) (tag : I → T)
    (original_independent : LinearIndependent F original) (rows : (t : T) → J t → M)
    (local_independent : ∀ t, LinearIndependent F (rows t))
    (contained : ∀ t, Submodule.span F (Set.range (rows t)) ≤
      Submodule.span F (original '' {i | tag i = t})) :
    LinearIndependent F (fun a : Σ t, J t => rows a.1 a.2) := by
  apply linearIndependent_iUnion_finite local_independent
  intro t tags _ absent
  let others : Set I := {i | tag i ∈ tags}
  have separated : Disjoint ({i | tag i = t} : Set I) others := by
    apply Set.disjoint_left.mpr
    intro i eq inside
    change tag i = t at eq
    change tag i ∈ tags at inside
    exact absent (eq ▸ inside)
  apply (original_independent.disjoint_span_image separated).mono (contained t)
  apply iSup₂_le
  intro j hj
  exact (contained j).trans (Submodule.span_mono (Set.image_mono fun i hi => by
    change tag i = j at hi
    change tag i ∈ tags
    exact hi.symm ▸ hj))

/-- Replacing each tagged class by a family with the same span preserves the
span of the entire original family. -/
theorem span_taggedUnion (original : I → M) (tag : I → T) (rows : (t : T) → J t → M)
    (local_span : ∀ t, Submodule.span F (Set.range (rows t)) =
      Submodule.span F (original '' {i | tag i = t})) :
    Submodule.span F (Set.range (fun a : Σ t, J t => rows a.1 a.2)) =
      Submodule.span F (Set.range original) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨t, j⟩, rfl⟩
    have belongs : rows t j ∈ Submodule.span F (Set.range (rows t)) :=
      Submodule.subset_span ⟨j, rfl⟩
    rw [local_span t] at belongs
    exact Submodule.span_mono (by rintro _ ⟨i, _, rfl⟩; exact ⟨i, rfl⟩) belongs
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have belongs : original i ∈ Submodule.span F (original '' {j | tag j = tag i}) :=
      Submodule.subset_span ⟨i, rfl, rfl⟩
    rw [← local_span (tag i)] at belongs
    exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨⟨tag i, j⟩, rfl⟩) belongs

private theorem basis_in_ambient {W : Submodule F M} (basis : Module.Basis I F W) :
    LinearIndependent F (W.subtype ∘ basis) :=
  basis.linearIndependent.map' W.subtype (Submodule.ker_subtype W)

end TaggedUnion

section CanonicalRows

variable {F : Type u} [Field F] {n : Nat}

/-- Evaluate a relation at the pivot of each row to recover its coefficient. -/
theorem canonicalRows_linearIndependent (em : ∀ P : Prop, P ∨ ¬ P)
    (U : Submodule F (Fin n → F)) :
    LinearIndependent F (fun x : canonicalRows U => (x : Fin n → F)) := by
  apply linearIndependent_iff'.mpr
  intro support coefficient relation r hr
  obtain ⟨p, x, hp, hx, value⟩ := r.property
  have pivotEval : (r : Fin n → F) p = 1 := (congrFun value.symm p).trans hx.1
  have otherEval (s : canonicalRows U) (other : s ≠ r) : (s : Fin n → F) p = 0 := by
    obtain ⟨q, y, _, hy, yValue⟩ := s.property
    rcases em (p = q) with same | different
    · cases same
      obtain ⟨z, _, unique⟩ := existsUnique_canonicalRow em hp
      have sameRow : y = x := (unique y hy).trans (unique x hx).symm
      have vectorsEqual : (s : Fin n → F) = (r : Fin n → F) :=
        yValue.symm.trans ((congrArg Subtype.val sameRow).trans value)
      exact False.elim (other (Subtype.ext vectorsEqual))
    · exact (congrFun yValue.symm p).trans (hy.2.2 p hp different)
  have evaluated := congrFun relation p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at evaluated
  rw [Finset.sum_eq_single_of_mem r hr (fun s _ different => by rw [otherEval s different, mul_zero]),
    pivotEval, mul_one] at evaluated
  exact evaluated

/-- The ambient coordinate embedding preserves independence of the row set. -/
theorem canonicalRowsOnSupport_linearIndepOn (em : ∀ P : Prop, P ∨ ¬ P)
    {Y : Type v} [LinearOrder Y] (support : Finset Y) (U : Submodule F (Y →₀ F)) :
    LinearIndepOn F id (canonicalRowsOnSupport support U) := by
  let supported := Finsupp.supported F F (support : Set Y)
  let coordinates := supportCoordinates (F := F) support
  let back := supported.subtype.comp coordinates.symm.toLinearMap
  let coordinateSpace := (U.comap supported.subtype).map coordinates.toLinearMap
  change LinearIndepOn F id (back '' canonicalRows coordinateSpace)
  have injective : Function.Injective back := supported.subtype_injective.comp coordinates.symm.injective
  have independent : LinearIndepOn F id (canonicalRows coordinateSpace) :=
    canonicalRows_linearIndependent em coordinateSpace
  apply independent.image
  rw [LinearMap.ker_eq_bot.mpr injective]
  exact disjoint_bot_right

end CanonicalRows

section ExactSupport

variable {F : Type u} [Field F] {Y : Type v} [LinearOrder Y] {C : Type w}
variable {W : Submodule F (Y →₀ F)} (basis : Module.Basis C F W)

/-- Keep the original exact support as a tag even when a replacement row has
smaller actual support. -/
noncomputable abbrev ExactSupportRow (support : Finset Y) :=
  canonicalRowsOnSupport support (exactSupportClassSpan basis support)

/-- The canonical rows viewed in the ambient free space, with their original tags. -/
noncomputable def taggedExactSupportRows (a : Σ support, ExactSupportRow basis support) : Y →₀ F :=
  a.2.val

private theorem local_exactSupportRows_span (em : ∀ P : Prop, P ∨ ¬ P) (support : Finset Y) :
    Submodule.span F (Set.range fun r : ExactSupportRow basis support => (r : Y →₀ F)) =
      Submodule.span F ((fun i : C => (basis i : Y →₀ F)) '' {i | (basis i : Y →₀ F).support = support}) := by
  rw [Subtype.range_val, span_canonicalRows_exactSupportClass em]
  exact congrArg (Submodule.span F)
    (Set.image_eq_range (fun i : C => (basis i : Y →₀ F)) {i | (basis i : Y →₀ F).support = support}).symm

/-- The tagged rows over all exact-support classes are independent in the original free space. -/
theorem taggedExactSupportRows_linearIndependent (em : ∀ P : Prop, P ∨ ¬ P) :
    LinearIndependent F (taggedExactSupportRows basis) := by
  let ambientBasis : C → Y →₀ F := W.subtype ∘ basis
  have ambientIndependent : LinearIndependent F ambientBasis := basis_in_ambient basis
  let tag (i : C) := (basis i : Y →₀ F).support
  let rows (support : Finset Y) (r : ExactSupportRow basis support) := (r : Y →₀ F)
  apply linearIndependent_taggedUnion ambientBasis tag ambientIndependent rows
  · intro support
    exact canonicalRowsOnSupport_linearIndepOn em support (exactSupportClassSpan basis support)
  · intro support
    exact le_of_eq (local_exactSupportRows_span basis em support)

/-- The new tagged family spans the entire original submodule. -/
theorem span_taggedExactSupportRows (em : ∀ P : Prop, P ∨ ¬ P) :
    Submodule.span F (Set.range (taggedExactSupportRows basis)) = W := by
  let ambientBasis : C → Y →₀ F := W.subtype ∘ basis
  let tag (i : C) := (basis i : Y →₀ F).support
  let rows (support : Finset Y) (r : ExactSupportRow basis support) := (r : Y →₀ F)
  calc
    _ = Submodule.span F (Set.range ambientBasis) :=
      span_taggedUnion ambientBasis tag rows (local_exactSupportRows_span basis em)
    _ = W := by
      change Submodule.span F (Set.range (W.subtype ∘ basis)) = W
      rw [Set.range_comp, ← Submodule.map_span, basis.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Replace every original exact-support class by its canonical rows. -/
noncomputable def exactSupportReplacementBasis (em : ∀ P : Prop, P ∨ ¬ P) :
    Module.Basis (Σ support, ExactSupportRow basis support) F W :=
  (Module.Basis.span (taggedExactSupportRows_linearIndependent basis em)).map
    (LinearEquiv.ofEq _ _ (span_taggedExactSupportRows basis em))

theorem exactSupportReplacementBasis_apply (em : ∀ P : Prop, P ∨ ¬ P)
    (i : Σ support, ExactSupportRow basis support) :
    (exactSupportReplacementBasis basis em i : Y →₀ F) = i.2.val := by
  simp only [exactSupportReplacementBasis, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply,
    Module.Basis.coe_span_apply, taggedExactSupportRows]

end ExactSupport

/-- info: 'ACZoo.FixedFieldLinear.linearIndependent_taggedUnion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linearIndependent_taggedUnion

/-- info: 'ACZoo.FixedFieldLinear.span_taggedUnion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms span_taggedUnion

/-- info: 'ACZoo.FixedFieldLinear.canonicalRows_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms canonicalRows_linearIndependent

/-- info: 'ACZoo.FixedFieldLinear.taggedExactSupportRows_linearIndependent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms taggedExactSupportRows_linearIndependent

/-- info: 'ACZoo.FixedFieldLinear.span_taggedExactSupportRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms span_taggedExactSupportRows

/-- info: 'ACZoo.FixedFieldLinear.exactSupportReplacementBasis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exactSupportReplacementBasis

end ACZoo.FixedFieldLinear
