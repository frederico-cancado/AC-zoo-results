module

public import FixedFieldCanonicalBasis
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order

/-!
# Powerset codes for tagged canonical basis rows

In §3 of Frederico Cançado's *Bases over one fixed field and the axiom of
choice* (7 December 2026), each replacement row has a finite ordered support
label and an index within its class. We use the unique pivot as that index.
The code records the length and columns of the supplied support enumeration
and one pivot marker. Its injectivity is proved on the actual tagged basis
index type from `exactSupportReplacementBasis`.
-/

@[expose] public section

namespace ACZoo.FixedFieldLinear

universe u v w s t

variable {F : Type u} [Field F] {Y : Type v} [LinearOrder Y] {C : Type w}
variable {W : Submodule F (Y →₀ F)} (basis : Module.Basis C F W)

/-- The index set of the replacement basis. -/
noncomputable abbrev TaggedRowIndex := Σ support : Finset Y, ExactSupportRow basis support

/-- The original basis class span in finite support coordinates. -/
noncomputable def exactSupportCoordinateSpan (support : Finset Y) : Submodule F (Fin support.card → F) :=
  let supported := Finsupp.supported F F (support : Set Y)
  let coordinates := supportCoordinates (F := F) support
  ((exactSupportClassSpan basis support).comap supported.subtype).map coordinates.toLinearMap

/-- Extend the finite support coordinates by zero in the ambient free space. -/
noncomputable def exactSupportFromCoordinates (support : Finset Y) : (Fin support.card → F) →ₗ[F] Y →₀ F :=
  (Finsupp.supported F F (support : Set Y)).subtype.comp
    (supportCoordinates (F := F) support).symm.toLinearMap

private theorem fromCoordinates_injective (support : Finset Y) :
    Function.Injective (exactSupportFromCoordinates (F := F) support) :=
  (Finsupp.supported F F (support : Set Y)).subtype_injective.comp
    (supportCoordinates (F := F) support).symm.injective

/-- The pivot of the source row in the finite coordinates of its class. -/
def IsTaggedPivot {support : Finset Y} (row : ExactSupportRow basis support) (p : Fin support.card) : Prop :=
  ∃ x : exactSupportCoordinateSpan basis support, IsPivot (exactSupportCoordinateSpan basis support) p ∧
    IsCanonicalRow (exactSupportCoordinateSpan basis support) p x ∧
      exactSupportFromCoordinates support x.val = row.val

theorem taggedPivot_exists {support : Finset Y} (row : ExactSupportRow basis support) :
    ∃ p, IsTaggedPivot basis row p := by
  obtain ⟨v, hv, hrow⟩ := row.property
  obtain ⟨p, x, hp, hx, rfl⟩ := hv
  exact ⟨p, x, hp, hx, hrow⟩

/-- The same row cannot start in two distinct columns. -/
theorem taggedPivot_unique {support : Finset Y} {row : ExactSupportRow basis support}
    {p q : Fin support.card} (hp : IsTaggedPivot basis row p) (hq : IsTaggedPivot basis row q) : p = q := by
  obtain ⟨x, _, hx, hrowx⟩ := hp
  obtain ⟨y, _, hy, hrowy⟩ := hq
  have same : x.val = y.val := fromCoordinates_injective support (hrowx.trans hrowy.symm)
  rcases Nat.lt_trichotomy p.val q.val with before | atColumn | after
  · have zero : x.val p = 0 := (congrFun same p).trans (hy.2.1 p before)
    exact (one_ne_zero (hx.1.symm.trans zero)).elim
  · exact Fin.ext atColumn
  · have zero : y.val q = 0 := (congrFun same.symm q).trans (hx.2.1 q after)
    exact (one_ne_zero (hy.1.symm.trans zero)).elim

/-- Within a given class, a pivot identifies its unique canonical row. -/
theorem taggedRow_eq_of_pivot (em : ∀ P : Prop, P ∨ ¬ P)
    {support : Finset Y} {r s : ExactSupportRow basis support} {p : Fin support.card}
    (hr : IsTaggedPivot basis r p) (hs : IsTaggedPivot basis s p) : r = s := by
  obtain ⟨x, hp, hx, hrowx⟩ := hr
  obtain ⟨y, _, hy, hrowy⟩ := hs
  obtain ⟨z, _, unique⟩ := existsUnique_canonicalRow (F := F) (n := support.card) em hp
  have same : x = y := (unique x hx).trans (unique y hy).symm
  have values : x.val = y.val := congrArg Subtype.val same
  have images := congrArg (exactSupportFromCoordinates (F := F) support) values
  exact Subtype.ext (hrowx.symm.trans (images.trans hrowy))

/-- Length markers, support data by column, and pivot markers occupy separate summands. -/
abbrev SupportPivotColumn (B : Type s) := Nat ⊕ₗ ((Nat ×ₗ B) ⊕ₗ Nat)

private def lengthColumn (B : Type s) (k : Nat) : SupportPivotColumn B := toLex (.inl k)

private def supportColumn {B : Type s} (k : Nat) (b : B) : SupportPivotColumn B :=
  toLex (.inr (toLex (.inl (toLex (k, b)))))

private def pivotColumn (B : Type s) (k : Nat) : SupportPivotColumn B :=
  toLex (.inr (toLex (.inr k)))

/-- The lexicographic column order is well-founded when the supplied order on
the input code coordinates is well-founded. -/
theorem supportPivotColumn_wellFounded {B : Type s} [LinearOrder B]
    (wellOrder : WellFounded ((· < ·) : B → B → Prop)) :
    WellFounded ((· < ·) : SupportPivotColumn B → SupportPivotColumn B → Prop) := by
  let _ : WellFoundedLT B := wellOrder
  exact wellFounded_lt

variable {B : Type s}

/-- A supplied enumeration of each support codes its ordered finite list as
columns of the subset code. The pivot marker is given by its defining graph. -/
def supportPivotCode (enumerate : ∀ S : Finset Y, Fin S.card ≃o S)
    (pointCode : Y ↪ Set B) (row : TaggedRowIndex basis) : Set (SupportPivotColumn B) :=
  {column | match (ofLex column : Nat ⊕ ((Nat ×ₗ B) ⊕ₗ Nat)) with
    | .inl k => k = row.1.card
    | .inr rest => match ofLex rest with
      | .inl pair =>
        ∃ j : Fin row.1.card, j.val = (ofLex pair).1 ∧ (ofLex pair).2 ∈ pointCode (enumerate row.1 j).val
      | .inr k => ∃ p : Fin row.1.card, p.val = k ∧ IsTaggedPivot basis row.2 p}

private theorem support_subset_of_code_eq
    (enumerate : ∀ S : Finset Y, Fin S.card ≃o S) (pointCode : Y ↪ Set B)
    {a b : TaggedRowIndex basis} (same : supportPivotCode basis enumerate pointCode a =
      supportPivotCode basis enumerate pointCode b) : a.1 ⊆ b.1 := by
  have lengthA : lengthColumn B a.1.card ∈ supportPivotCode basis enumerate pointCode a := rfl
  have lengthB : lengthColumn B a.1.card ∈ supportPivotCode basis enumerate pointCode b := same ▸ lengthA
  have lengthEq : a.1.card = b.1.card := lengthB
  intro x hx
  let i := (enumerate a.1).symm ⟨x, hx⟩
  let j := Fin.cast lengthEq i
  have bitEq : pointCode (enumerate a.1 i).val = pointCode (enumerate b.1 j).val := by
    ext bit
    constructor
    · intro hit
      have ha : supportColumn i.val bit ∈ supportPivotCode basis enumerate pointCode a := ⟨i, rfl, hit⟩
      have hb : supportColumn i.val bit ∈ supportPivotCode basis enumerate pointCode b := same ▸ ha
      obtain ⟨k, hk, hbit⟩ := hb
      have eq : k = j := Fin.ext hk
      exact eq ▸ hbit
    · intro hit
      have hb : supportColumn i.val bit ∈ supportPivotCode basis enumerate pointCode b := ⟨j, rfl, hit⟩
      have ha : supportColumn i.val bit ∈ supportPivotCode basis enumerate pointCode a := same.symm ▸ hb
      obtain ⟨k, hk, hbit⟩ := ha
      have eq : k = i := Fin.ext hk
      exact eq ▸ hbit
  have values := pointCode.injective bitEq
  have recovered : (enumerate a.1 i).val = x :=
    congrArg Subtype.val ((enumerate a.1).apply_symm_apply ⟨x, hx⟩)
  exact (values.symm.trans recovered) ▸ (enumerate b.1 j).property

/-- Equal codes recover the very same tagged element of the replacement basis. -/
theorem supportPivotCode_injective (em : ∀ P : Prop, P ∨ ¬ P)
    (enumerate : ∀ S : Finset Y, Fin S.card ≃o S) (pointCode : Y ↪ Set B) :
    Function.Injective (supportPivotCode basis enumerate pointCode) := by
  intro a b same
  have supports := Finset.Subset.antisymm
    (support_subset_of_code_eq basis enumerate pointCode same)
    (support_subset_of_code_eq basis enumerate pointCode same.symm)
  obtain ⟨S, r⟩ := a
  obtain ⟨T, s⟩ := b
  change S = T at supports
  subst T
  obtain ⟨p, hp⟩ := taggedPivot_exists basis r
  have hpA : pivotColumn B p.val ∈ supportPivotCode basis enumerate pointCode ⟨S, r⟩ := ⟨p, rfl, hp⟩
  have hpB : pivotColumn B p.val ∈ supportPivotCode basis enumerate pointCode ⟨S, s⟩ := same ▸ hpA
  obtain ⟨q, pq, hq⟩ := hpB
  have hrow : r = s := taggedRow_eq_of_pivot basis em hp ((Fin.ext pq : q = p) ▸ hq)
  exact congrArg (Sigma.mk S) hrow

/-- Embed the replacement-basis indices into subsets of the well-orderable column type. -/
noncomputable def supportPivotEmbedding (em : ∀ P : Prop, P ∨ ¬ P)
    (enumerate : ∀ S : Finset Y, Fin S.card ≃o S) (pointCode : Y ↪ Set B) :
    TaggedRowIndex basis ↪ Set (SupportPivotColumn B) :=
  ⟨supportPivotCode basis enumerate pointCode, supportPivotCode_injective basis em enumerate pointCode⟩

/-- Transport the code to an ordinal index type by a supplied embedding of columns. -/
noncomputable def supportPivotEmbeddingAlong {O : Type t} (em : ∀ P : Prop, P ∨ ¬ P)
    (enumerate : ∀ S : Finset Y, Fin S.card ≃o S) (pointCode : Y ↪ Set B)
    (column : SupportPivotColumn B ↪ O) : TaggedRowIndex basis ↪ Set O := by
  let encode := supportPivotEmbedding basis em enumerate pointCode
  refine ⟨fun i => column '' encode i, ?_⟩
  intro a b same
  apply encode.injective
  exact Set.image_injective.mpr column.injective same

/-- info: 'ACZoo.FixedFieldLinear.taggedPivot_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms taggedPivot_exists

/-- info: 'ACZoo.FixedFieldLinear.taggedPivot_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms taggedPivot_unique

/-- info: 'ACZoo.FixedFieldLinear.taggedRow_eq_of_pivot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms taggedRow_eq_of_pivot

/-- info: 'ACZoo.FixedFieldLinear.supportPivotColumn_wellFounded' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms supportPivotColumn_wellFounded

/-- info: 'ACZoo.FixedFieldLinear.supportPivotCode_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supportPivotCode_injective

/-- info: 'ACZoo.FixedFieldLinear.supportPivotEmbeddingAlong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supportPivotEmbeddingAlong

end ACZoo.FixedFieldLinear
