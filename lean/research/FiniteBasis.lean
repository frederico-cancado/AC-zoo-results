import Init

/-!
# Finite coinitial bases

The ordinal-pair lemma and the finite-basis consequences in Frederico Cançado,
*Choice principles after the OpenAI partition-principle model*, version 2026-10-07.1,
Section 2, `reports/2026-10-07/sections/finite_basis.tex`.

The pair lemma uses abstract strict well-orders and an explicit law of excluded
middle. The other declarations give consequences for an abstract relation. These
are typed results and do not implement ZF models or the cardinal normal form.
-/

namespace ACZoo.FiniteBasis

universe u v

/-- A finite list of elements of a family below every member of the family. -/
structure IsCoinitial {α : Type u} (r : α → α → Prop) (s : α → Prop)
    (basis : List α) : Prop where
  subset : ∀ x, x ∈ basis → s x
  covers : ∀ x, s x → ∃ y, y ∈ basis ∧ r y x

/-- Every nonempty family has a finite coinitial list. -/
def HasFiniteBasis {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ s : α → Prop, (∃ x, s x) → ∃ basis, IsCoinitial r s basis

private theorem coinitial_nil {α : Type u} {r : α → α → Prop} {s : α → Prop}
    (empty : ¬ ∃ x, s x) : IsCoinitial r s [] where
  subset := by simp
  covers x hx := False.elim (empty ⟨x, hx⟩)

private theorem coinitial_cons {α : Type u} {r : α → α → Prop} {s : α → Prop}
    (em : ∀ p : Prop, p ∨ ¬ p) {p : α} (hp : s p) {rest : List α}
    (hrest : IsCoinitial r (fun x => s x ∧ ¬ r p x) rest) :
    IsCoinitial r s (p :: rest) where
  subset x hx := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · exact (hrest.subset x hx).1
  covers x hx := by
    rcases em (r p x) with covered | uncovered
    · exact ⟨p, List.mem_cons_self, covered⟩
    · obtain ⟨y, hy, hyx⟩ := hrest.covers x ⟨hx, uncovered⟩
      exact ⟨y, List.mem_cons_of_mem p hy, hyx⟩

/-- The weak comparison associated with a strict order. -/
def WeakLE {α : Type u} (lt : α → α → Prop) (x y : α) : Prop :=
  x = y ∨ lt x y

/-- Coordinatewise comparison of two ordered coordinates. -/
def CoordinateLE {α : Type u} {β : Type v} (lt₁ : α → α → Prop)
    (lt₂ : β → β → Prop) (x y : α × β) : Prop :=
  WeakLE lt₁ x.1 y.1 ∧ WeakLE lt₂ x.2 y.2

private theorem weakLE_of_not_reverse {α : Type u} {lt : α → α → Prop}
    (tri : ∀ x y, lt x y ∨ x = y ∨ lt y x) {x y : α} (h : ¬ lt y x) :
    WeakLE lt x y := by
  rcases tri x y with forward | equal | reverse
  · exact Or.inr forward
  · exact Or.inl equal
  · exact False.elim (h reverse)

private theorem exists_minimal {α : Type u} {lt : α → α → Prop}
    (em : ∀ p : Prop, p ∨ ¬ p) (wf : WellFounded lt) {s : α → Prop}
    (inhabited : ∃ x, s x) : ∃ x, s x ∧ ∀ y, s y → ¬ lt y x := by
  obtain ⟨x, hx⟩ := inhabited
  refine wf.induction (C := fun x => s x → ∃ z, s z ∧ ∀ y, s y → ¬ lt y z) x ?_ hx
  intro x smaller hx
  rcases em (∃ y, s y ∧ lt y x) with existsSmaller | noneSmaller
  · obtain ⟨y, hy, hyx⟩ := existsSmaller
    exact smaller y hyx hy
  · exact ⟨x, hx, fun y hy hyx => noneSmaller ⟨y, hy, hyx⟩⟩

private theorem exists_least_first {α : Type u} {β : Type v} {lt : α → α → Prop}
    (em : ∀ p : Prop, p ∨ ¬ p) (wf : WellFounded lt)
    (tri : ∀ x y, lt x y ∨ x = y ∨ lt y x) {s : α × β → Prop}
    (inhabited : ∃ x, s x) : ∃ p, s p ∧ ∀ x, s x → WeakLE lt p.1 x.1 := by
  have projectionInhabited : ∃ a : α, ∃ b : β, s (a, b) := by
    obtain ⟨⟨a, b⟩, h⟩ := inhabited
    exact ⟨a, b, h⟩
  obtain ⟨a, ⟨b, hp⟩, hmin⟩ := exists_minimal em wf projectionInhabited
  refine ⟨(a, b), hp, ?_⟩
  rintro ⟨x, y⟩ hx
  exact weakLE_of_not_reverse tri (hmin x ⟨y, hx⟩)

private theorem residual_second_lt {α : Type u} {β : Type v}
    {lt₁ : α → α → Prop} {lt₂ : β → β → Prop}
    (em : ∀ p : Prop, p ∨ ¬ p) (tri₂ : ∀ x y, lt₂ x y ∨ x = y ∨ lt₂ y x)
    {s : α × β → Prop} {p x : α × β}
    (first : ∀ z, s z → WeakLE lt₁ p.1 z.1) (hx : s x ∧ ¬ CoordinateLE lt₁ lt₂ p x) :
    lt₂ x.2 p.2 := by
  rcases em (lt₂ x.2 p.2) with below | notBelow
  · exact below
  · exact False.elim (hx.2 ⟨first x hx.1, weakLE_of_not_reverse tri₂ notBelow⟩)

/-- A product of two strict well-orders has finite coinitial bases. -/
theorem product_hasFiniteBasis {α : Type u} {β : Type v}
    {lt₁ : α → α → Prop} {lt₂ : β → β → Prop}
    (em : ∀ p : Prop, p ∨ ¬ p)
    (wf₁ : WellFounded lt₁) (tri₁ : ∀ x y, lt₁ x y ∨ x = y ∨ lt₁ y x)
    (wf₂ : WellFounded lt₂) (tri₂ : ∀ x y, lt₂ x y ∨ x = y ∨ lt₂ y x) :
    HasFiniteBasis (CoordinateLE lt₁ lt₂) := by
  have bounded (b : β) : ∀ s : α × β → Prop, (∀ x, s x → lt₂ x.2 b) →
      ∃ basis, IsCoinitial (CoordinateLE lt₁ lt₂) s basis := by
    apply wf₂.induction b
    intro b smaller s below
    rcases em (∃ x, s x) with inhabited | empty
    · obtain ⟨p, hp, first⟩ := exists_least_first em wf₁ tri₁ inhabited
      let residual := fun x => s x ∧ ¬ CoordinateLE lt₁ lt₂ p x
      obtain ⟨rest, hrest⟩ := smaller p.2 (below p hp) residual
        (fun x hx => residual_second_lt em tri₂ first hx)
      exact ⟨p :: rest, coinitial_cons em hp hrest⟩
    · exact ⟨[], coinitial_nil empty⟩
  intro s inhabited
  obtain ⟨p, hp, first⟩ := exists_least_first em wf₁ tri₁ inhabited
  let residual := fun x => s x ∧ ¬ CoordinateLE lt₁ lt₂ p x
  obtain ⟨rest, hrest⟩ := bounded p.2 residual
    (fun x hx => residual_second_lt em tri₂ first hx)
  exact ⟨p :: rest, coinitial_cons em hp hrest⟩

private theorem list_lift {α : Type u} {β : Type v} (profile : α → β)
    (s : α → Prop) (profiles : List β)
    (occurs : ∀ p, p ∈ profiles → ∃ x, s x ∧ profile x = p) :
    ∃ basis : List α, (∀ x, x ∈ basis → s x) ∧
      ∀ p, p ∈ profiles → ∃ x, x ∈ basis ∧ profile x = p := by
  induction profiles with
  | nil => exact ⟨[], by simp⟩
  | cons p tail ih =>
    obtain ⟨x, hx, hp⟩ := occurs p List.mem_cons_self
    obtain ⟨rest, hrest, lifted⟩ := ih (fun q hq => occurs q (List.mem_cons_of_mem p hq))
    refine ⟨x :: rest, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hrest y hy
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨x, List.mem_cons_self, hp⟩
      · obtain ⟨y, hy, hyq⟩ := lifted q hq
        exact ⟨y, List.mem_cons_of_mem x hy, hyq⟩

/-- Finite coinitiality transfers when comparison of supplied profiles implies the
desired comparison. Only finitely many representatives of profiles are needed. -/
theorem hasFiniteBasis_of_profile_comparison {α : Type u} {β : Type v}
    {r : α → α → Prop} {profileOrder : β → β → Prop} (profile : α → β)
    (fb : HasFiniteBasis profileOrder)
    (compare : ∀ {x y}, profileOrder (profile x) (profile y) → r x y) :
    HasFiniteBasis r := by
  intro s h
  let image := fun p => ∃ x, s x ∧ profile x = p
  obtain ⟨x, hx⟩ := h
  obtain ⟨profiles, hprofiles⟩ := fb image ⟨profile x, x, hx, rfl⟩
  obtain ⟨basis, hbasis, lifted⟩ := list_lift profile s profiles hprofiles.subset
  refine ⟨basis, ⟨hbasis, ?_⟩⟩
  intro y hy
  obtain ⟨p, hp, hpy⟩ := hprofiles.covers (profile y) ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hzp⟩ := lifted p hp
  exact ⟨z, hz, compare (hzp ▸ hpy)⟩

private theorem list_occurrence_bound {α : Type u} (seq : Nat → α) (basis : List α)
    (occurs : ∀ x, x ∈ basis → ∃ n, seq n = x) :
    ∃ j, ∀ x, x ∈ basis → ∃ i, i < j ∧ seq i = x := by
  induction basis with
  | nil => exact ⟨0, by simp⟩
  | cons x tail ih =>
    obtain ⟨i, hi⟩ := occurs x List.mem_cons_self
    obtain ⟨j, hj⟩ := ih (fun y hy => occurs y (List.mem_cons_of_mem x hy))
    refine ⟨max (i + 1) j, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨i, Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_max_left _ _), hi⟩
    · obtain ⟨k, hkj, hk⟩ := hj y hy
      exact ⟨k, Nat.lt_of_lt_of_le hkj (Nat.le_max_right _ _), hk⟩

/-- A finite-basis relation has a forward-comparable pair in every sequence. -/
theorem exists_forward_comparable {α : Type u} {r : α → α → Prop}
    (fb : HasFiniteBasis r) (seq : Nat → α) :
    ∃ i j, i < j ∧ r (seq i) (seq j) := by
  let range := fun x => ∃ n, seq n = x
  obtain ⟨basis, hbasis⟩ := fb range ⟨seq 0, 0, rfl⟩
  obtain ⟨j, hj⟩ := list_occurrence_bound seq basis hbasis.subset
  obtain ⟨x, hx, hxj⟩ := hbasis.covers (seq j) ⟨j, rfl⟩
  obtain ⟨i, hij, rfl⟩ := hj x hx
  exact ⟨i, j, hij, hxj⟩

/-- A finite-basis preorder has no strictly descending sequence. -/
theorem no_strictly_descending_sequence {α : Type u} {r : α → α → Prop}
    (fb : HasFiniteBasis r) (refl : ∀ x, r x x)
    (trans : ∀ {x y z}, r x y → r y z → r x z) (seq : Nat → α) :
    ¬ ∀ n, r (seq (n + 1)) (seq n) ∧ ¬ r (seq n) (seq (n + 1)) := by
  intro descending
  obtain ⟨i, j, hij, forward⟩ := exists_forward_comparable fb seq
  have backwards {a b : Nat} (hab : a ≤ b) : r (seq b) (seq a) := by
    induction hab with
    | refl => exact refl _
    | step hab ih => exact trans (descending _).1 ih
  exact (descending i).2 (trans forward (backwards hij))

/-- An antichain has a finite enumeration when every family has a finite basis.
Apply this to cardinalities themselves, where comparable members of the antichain
are equal as cardinalities. -/
theorem finite_antichain {α : Type u} {r : α → α → Prop}
    (em : ∀ p : Prop, p ∨ ¬ p) (fb : HasFiniteBasis r)
    (s : α → Prop) (antichain : ∀ x y, s x → s y → r x y → x = y) :
    ∃ basis : List α, ∀ x, x ∈ basis ↔ s x := by
  rcases em (∃ x, s x) with inhabited | empty
  · obtain ⟨basis, hbasis⟩ := fb s inhabited
    refine ⟨basis, fun x => ⟨hbasis.subset x, ?_⟩⟩
    intro hx
    obtain ⟨y, hy, hyx⟩ := hbasis.covers x hx
    obtain rfl := antichain y x (hbasis.subset y hy) hx hyx
    exact hy
  · exact ⟨[], fun x => ⟨by simp, fun hx => False.elim (empty ⟨x, hx⟩)⟩⟩

/-- Being a member of a family with no strictly smaller member. -/
def IsMinimal {α : Type u} (r : α → α → Prop) (s : α → Prop) (x : α) : Prop :=
  s x ∧ ∀ y, s y → r y x → y = x

private theorem list_minimal_below {α : Type u} {r : α → α → Prop}
    (em : ∀ p : Prop, p ∨ ¬ p) (refl : ∀ x, r x x)
    (trans : ∀ {x y z}, r x y → r y z → r x z)
    (antisymm : ∀ {x y}, r x y → r y x → x = y) (basis : List α) :
    ∀ x, x ∈ basis → ∃ y, IsMinimal r (· ∈ basis) y ∧ r y x := by
  induction basis with
  | nil => simp
  | cons a tail ih =>
    rcases em (∃ b, b ∈ tail ∧ r b a) with ⟨b, hb, hba⟩ | noneBelow
    · intro x hx
      have tailBelow : ∃ z, z ∈ tail ∧ r z x := by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, hb, hba⟩
        · exact ⟨x, hx, refl x⟩
      obtain ⟨z, hz, hzx⟩ := tailBelow
      obtain ⟨y, ⟨hy, minimal⟩, hyz⟩ := ih z hz
      refine ⟨y, ⟨List.mem_cons_of_mem a hy, ?_⟩, trans hyz hzx⟩
      intro q hq hqy
      rcases List.mem_cons.mp hq with rfl | hq
      · have hby := minimal b hb (trans hba hqy)
        exact antisymm hqy (hby ▸ hba)
      · exact minimal q hq hqy
    · have aMinimal : IsMinimal r (· ∈ a :: tail) a := by
        refine ⟨List.mem_cons_self, ?_⟩
        intro q hq hqa
        rcases List.mem_cons.mp hq with rfl | hq
        · rfl
        · exact False.elim (noneBelow ⟨q, hq, hqa⟩)
      intro x hx
      rcases List.mem_cons.mp hx with hxa | hx
      · subst x
        exact ⟨a, aMinimal, refl a⟩
      · obtain ⟨y, ⟨hy, minimal⟩, hyx⟩ := ih x hx
        rcases em (r a y) with hay | hay
        · exact ⟨a, aMinimal, trans hay hyx⟩
        · refine ⟨y, ⟨List.mem_cons_of_mem a hy, ?_⟩, hyx⟩
          intro q hq hqy
          rcases List.mem_cons.mp hq with rfl | hq
          · exact False.elim (hay hqy)
          · exact minimal q hq hqy

private theorem list_restrict {α : Type u} (em : ∀ p : Prop, p ∨ ¬ p)
    (basis : List α) (p : α → Prop) :
    ∃ out : List α, ∀ x, x ∈ out ↔ x ∈ basis ∧ p x := by
  induction basis with
  | nil => exact ⟨[], by simp⟩
  | cons a tail ih =>
    obtain ⟨rest, hrest⟩ := ih
    rcases em (p a) with ha | ha
    · refine ⟨a :: rest, ?_⟩
      intro x
      simp only [List.mem_cons, hrest]
      constructor
      · intro h
        rcases h with rfl | ⟨hx, hp⟩
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr hx, hp⟩
      · intro ⟨hx, hp⟩
        exact hx.elim Or.inl (fun hx => Or.inr ⟨hx, hp⟩)
    · refine ⟨rest, ?_⟩
      intro x
      simp only [List.mem_cons, hrest]
      constructor
      · exact fun ⟨hx, hp⟩ => ⟨Or.inr hx, hp⟩
      · intro ⟨hx, hp⟩
        rcases hx with rfl | hx
        · exact False.elim (ha hp)
        · exact ⟨hx, hp⟩

/-- A nonempty family in a finite-basis partial order has finitely many minimal
elements, and each family member lies above a minimal element. -/
theorem finite_minimal_elements {α : Type u} {r : α → α → Prop}
    (em : ∀ p : Prop, p ∨ ¬ p) (fb : HasFiniteBasis r)
    (refl : ∀ x, r x x) (trans : ∀ {x y z}, r x y → r y z → r x z)
    (antisymm : ∀ {x y}, r x y → r y x → x = y)
    (s : α → Prop) (inhabited : ∃ x, s x) :
    ∃ minima : List α, (∀ x, x ∈ minima ↔ IsMinimal r s x) ∧
      ∀ x, s x → ∃ y, y ∈ minima ∧ r y x := by
  obtain ⟨basis, hbasis⟩ := fb s inhabited
  obtain ⟨minima, hminima⟩ := list_restrict em basis (IsMinimal r (· ∈ basis))
  have minimaExactly (x : α) : x ∈ minima ↔ IsMinimal r s x := by
    constructor
    · intro hx
      obtain ⟨hx, _, minimal⟩ := (hminima x).1 hx
      refine ⟨hbasis.subset x hx, ?_⟩
      intro y hy hyx
      obtain ⟨z, hz, hzy⟩ := hbasis.covers y hy
      have hzx := minimal z hz (trans hzy hyx)
      exact antisymm hyx (hzx ▸ hzy)
    · rintro ⟨hx, minimal⟩
      obtain ⟨y, hy, hyx⟩ := hbasis.covers x hx
      obtain rfl := minimal y (hbasis.subset y hy) hyx
      exact (hminima y).2 ⟨hy, hy, fun z hz hzy => minimal z (hbasis.subset z hz) hzy⟩
  refine ⟨minima, minimaExactly, ?_⟩
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hbasis.covers x hx
  obtain ⟨z, minimal, hzy⟩ := list_minimal_below em refl trans antisymm basis y hy
  exact ⟨z, (hminima z).2 ⟨minimal.1, minimal⟩, trans hzy hyx⟩

/-- The strict part of a non-strict comparison. -/
def Strict {α : Type u} (r : α → α → Prop) (x y : α) : Prop :=
  r x y ∧ ¬ r y x

/-- Every antichain is enumerated by a finite list. -/
def AllAntichainsFinite {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ s : α → Prop, (∀ x y, s x → s y → r x y → x = y) →
    ∃ basis : List α, ∀ x, x ∈ basis ↔ s x

/-- Finite coinitiality is equivalent to well-foundedness and finite antichains
for an abstract partial order. -/
theorem hasFiniteBasis_iff_wellFounded_and_finite_antichains {α : Type u} {r : α → α → Prop}
    (em : ∀ p : Prop, p ∨ ¬ p) (refl : ∀ x, r x x)
    (trans : ∀ {x y z}, r x y → r y z → r x z)
    (antisymm : ∀ {x y}, r x y → r y x → x = y) :
    HasFiniteBasis r ↔ WellFounded (Strict r) ∧ AllAntichainsFinite r := by
  constructor
  · intro fb
    refine ⟨⟨fun x => ?_⟩, finite_antichain em fb⟩
    rcases em (Acc (Strict r) x) with hx | hx
    · exact hx
    · let inaccessible := fun y => ¬ Acc (Strict r) y
      obtain ⟨minima, hm, below⟩ := finite_minimal_elements em fb refl trans antisymm
        inaccessible ⟨x, hx⟩
      obtain ⟨y, hy, _⟩ := below x hx
      have minimal := (hm y).mp hy
      apply False.elim
      apply minimal.1
      refine Acc.intro y fun z hzy => ?_
      rcases em (Acc (Strict r) z) with accessible | notAccessible
      · exact accessible
      · have eq := minimal.2 z notAccessible hzy.1
        subst z
        exact False.elim (hzy.2 (refl y))
  · rintro ⟨wf, fac⟩ s _
    have below x (hx : s x) : ∃ y, IsMinimal r s y ∧ r y x := by
      refine wf.induction (C := fun x => s x → ∃ y, IsMinimal r s y ∧ r y x) x ?_ hx
      intro x ih hx
      rcases em (∃ z, s z ∧ Strict r z x) with ⟨z, hz, hzx⟩ | noSmaller
      · obtain ⟨y, hy, hyz⟩ := ih z hzx hz
        exact ⟨y, hy, trans hyz hzx.1⟩
      · refine ⟨x, ⟨hx, ?_⟩, refl x⟩
        intro y hy hyx
        rcases em (r x y) with hxy | hxy
        · exact antisymm hyx hxy
        · exact False.elim (noSmaller ⟨y, hy, hyx, hxy⟩)
    obtain ⟨minima, hm⟩ := fac (IsMinimal r s) (fun x y hx hy hxy => hy.2 x hx.1 hxy)
    refine ⟨minima, ⟨fun x hx => ((hm x).mp hx).1, ?_⟩⟩
    intro x hx
    obtain ⟨y, hy, hyx⟩ := below x hx
    exact ⟨y, (hm y).mpr hy, hyx⟩

/-- The dependent-choice hypothesis restricted to successor choices for a relation. -/
def DependentChoiceFor {α : Type u} (lt : α → α → Prop) : Prop :=
  ∀ s : α → Prop, (∀ x, s x → ∃ y, s y ∧ lt y x) →
    ∀ x, s x → ∃ seq : Nat → α, seq 0 = x ∧ ∀ n, s (seq n) ∧ lt (seq (n + 1)) (seq n)

private theorem wellFounded_of_no_descending_sequence {α : Type u} {lt : α → α → Prop}
    (em : ∀ p : Prop, p ∨ ¬ p) (dc : DependentChoiceFor lt)
    (nds : ∀ seq : Nat → α, ¬ ∀ n, lt (seq (n + 1)) (seq n)) : WellFounded lt := by
  let inaccessible := fun x => ¬ Acc lt x
  have successor (x : α) (hx : inaccessible x) : ∃ y, inaccessible y ∧ lt y x := by
    rcases em (∃ y, inaccessible y ∧ lt y x) with witness | noWitness
    · exact witness
    · apply False.elim
      apply hx
      refine Acc.intro x fun y hy => ?_
      rcases em (Acc lt y) with accessible | notAccessible
      · exact accessible
      · exact False.elim (noWitness ⟨y, notAccessible, hy⟩)
  refine ⟨fun x => ?_⟩
  rcases em (Acc lt x) with hx | hx
  · exact hx
  · obtain ⟨seq, _, hseq⟩ := dc inaccessible successor x hx
    exact False.elim (nds seq (fun n => (hseq n).2))

/-- With dependent choice for the strict order, no descending sequences and
finite antichains are equivalent to finite coinitiality. -/
theorem hasFiniteBasis_iff_NDS_and_finite_antichains {α : Type u} {r : α → α → Prop}
    (em : ∀ p : Prop, p ∨ ¬ p) (dc : DependentChoiceFor (Strict r))
    (refl : ∀ x, r x x) (trans : ∀ {x y z}, r x y → r y z → r x z)
    (antisymm : ∀ {x y}, r x y → r y x → x = y) :
    HasFiniteBasis r ↔ (∀ seq : Nat → α, ¬ ∀ n, Strict r (seq (n + 1)) (seq n)) ∧
      AllAntichainsFinite r := by
  constructor
  · intro fb
    exact ⟨no_strictly_descending_sequence fb refl trans, finite_antichain em fb⟩
  · rintro ⟨nds, fac⟩
    exact (hasFiniteBasis_iff_wellFounded_and_finite_antichains em refl trans antisymm).mpr
      ⟨wellFounded_of_no_descending_sequence em dc nds, fac⟩

/-- info: 'ACZoo.FiniteBasis.product_hasFiniteBasis' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms product_hasFiniteBasis

/-- info: 'ACZoo.FiniteBasis.hasFiniteBasis_of_profile_comparison' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms hasFiniteBasis_of_profile_comparison

/-- info: 'ACZoo.FiniteBasis.exists_forward_comparable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms exists_forward_comparable

/-- info: 'ACZoo.FiniteBasis.no_strictly_descending_sequence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms no_strictly_descending_sequence

/-- info: 'ACZoo.FiniteBasis.finite_antichain' depends on axioms: [propext] -/
#guard_msgs in
#print axioms finite_antichain

/-- info: 'ACZoo.FiniteBasis.finite_minimal_elements' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms finite_minimal_elements

/-- info: 'ACZoo.FiniteBasis.hasFiniteBasis_iff_wellFounded_and_finite_antichains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms hasFiniteBasis_iff_wellFounded_and_finite_antichains

/-- info: 'ACZoo.FiniteBasis.hasFiniteBasis_iff_NDS_and_finite_antichains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms hasFiniteBasis_iff_NDS_and_finite_antichains

end ACZoo.FiniteBasis
