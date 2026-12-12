/-
Adapted from Frederico Cançado’s AC ZOO archive: lean/research/FixedFieldBlockAllocation.lean
Repository: https://github.com/frederico-cancado/AC-zoo-results
Source revision: 9c014f843f3ed467e6e704ec64581d160e37fcd2
Source material is licensed CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
The source formalization was developed with Codex assistance. This adaptation changes
module paths and namespaces, and removes in-source axiom reports for package tooling.
-/

module

public import Init
public import Mathlib.Data.Set.Basic


/-!
# Block allocation in the fixed-field bases preprint

This file formalizes the allocation argument in Section 2 of Frederico Cançado,
*Bases over one fixed field and the axiom of choice* (2026-12-07).
The index and priority relations stand for the ordinal order and the well-orders
of eligible characters. The hypothesis excluding an injective graph plays the
role of the defining Hartogs bound. The graph ranks each finite fiber by the
number of its earlier indices. The input is abstract, without a construction
of the proposal blocks or an interpretation in ZF.
-/

@[expose] public section

namespace Papers.cancado_fixed_field_bases

namespace ACZoo.FixedFieldBlockAllocation

universe u v w

variable {Character : Type u} {Index : Type v} {Point : Type w}

/-- A predicate is finitely covered if all its members occur in some finite list. -/
def FinitelyCovered {α : Type u} (P : α → Prop) : Prop :=
  ∃ entries : List α, ∀ a, P a → a ∈ entries

/-- A finite subset represented by its membership predicate and a finite bound. -/
def FiniteSubset (α : Type u) := { P : α → Prop // FinitelyCovered P }

/-- A total single-valued relation with at most one input for each output. -/
def InjectiveGraph {α : Type u} {β : Type v} (G : α → β → Prop) : Prop :=
  (∀ x, ∃ y, G x y) ∧ (∀ x y z, G x y → G x z → y = z) ∧
    ∀ x z y, G x y → G z y → x = z

/-- Proposal blocks and the well-founded orders used by the allocation argument. -/
structure Proposals (Character : Type u) (Index : Type v) (Point : Type w) where
  /-- The strict order on proposal indices, represented by its graph. -/
  earlierSet : Set (Index × Index)
  earlier_wf : WellFounded (fun i j => (i, j) ∈ earlierSet)
  earlier_trans : ∀ {i j k}, (i, j) ∈ earlierSet → (j, k) ∈ earlierSet → (i, k) ∈ earlierSet
  earlier_total : ∀ i j, (i, j) ∈ earlierSet ∨ i = j ∨ (j, i) ∈ earlierSet
  /-- The finite list offered by a character at an index. -/
  block : Character → Index → List Point
  block_nonempty : ∀ a i, ∃ c, c ∈ block a i
  block_index_unique : ∀ {a i j c}, c ∈ block a i → c ∈ block a j → i = j
  /-- At each point, the graph of its strict preference order on characters. -/
  prefersSet : Point → Set (Character × Character)
  prefers_wf : ∀ c, WellFounded (fun a b => (a, b) ∈ prefersSet c)
  prefers_total : ∀ c a b, (∃ i, c ∈ block a i) → (∃ j, c ∈ block b j) →
    (a, b) ∈ prefersSet c ∨ a = b ∨ (b, a) ∈ prefersSet c

namespace Proposals

variable (data : Proposals Character Index Point)

/-- Whether one proposal index precedes another. -/
abbrev earlier (i j : Index) : Prop := (i, j) ∈ data.earlierSet

/-- Whether a point prefers one character to another. -/
abbrev prefers (c : Point) (a b : Character) : Prop := (a, b) ∈ data.prefersSet c

/-- Excluded middle supplied explicitly to the abstract allocation argument. -/
abbrev ExcludedMiddle := ∀ p : Prop, p ∨ ¬ p

private theorem of_not_not (em : ExcludedMiddle) {p : Prop} (h : ¬ ¬ p) : p :=
  Or.elim (em p) id fun hp => (h hp).elim

/-- An index is offered when all earlier indices are rejected. -/
def Offered (R : Character → Index → Prop) (a : Character) (i : Index) : Prop :=
  ∀ j, data.earlier j i → R a j

/-- A character is a candidate for a point when one of its offered blocks contains it. -/
def Candidate (R : Character → Index → Prop) (c : Point) (a : Character) : Prop :=
  ∃ i, data.Offered R a i ∧ c ∈ data.block a i

/-- A point has a better offer when it prefers another candidate. -/
def BetterOffer (R : Character → Index → Prop) (c : Point) (a : Character) : Prop :=
  ∃ b, data.Candidate R c b ∧ data.prefers c b a

/-- A block is rejected when each of its points has a better offer. -/
def Reject (R : Character → Index → Prop) (a : Character) (i : Index) : Prop :=
  ∀ c, c ∈ data.block a i → data.BetterOffer R c a

/-- The intersection of all rejection predicates closed under `Reject`. -/
def FinalRejected (a : Character) (i : Index) : Prop :=
  ∀ R : Character → Index → Prop, (∀ b j, data.Reject R b j → R b j) → R a i

theorem reject_mono {R S : Character → Index → Prop} (h : ∀ a i, R a i → S a i)
    {a : Character} {i : Index} (hr : data.Reject R a i) : data.Reject S a i := by
  intro c hc
  obtain ⟨b, ⟨j, hOffer, hj⟩, hPref⟩ := hr c hc
  exact ⟨b, ⟨j, fun k hk => h b k (hOffer k hk), hj⟩, hPref⟩

theorem reject_final_iff (a : Character) (i : Index) :
    data.Reject data.FinalRejected a i ↔ data.FinalRejected a i := by
  have closed : ∀ b j, data.Reject data.FinalRejected b j → data.FinalRejected b j := by
    intro b j hb R hR
    exact hR b j (data.reject_mono (fun x k hx => hx R hR) hb)
  exact ⟨closed a i, fun h => h (data.Reject data.FinalRejected)
    (fun b j hb => data.reject_mono closed hb)⟩

/-- A character owns a point if it offers that point and has no better competitor. -/
def Owns (c : Point) (a : Character) : Prop :=
  data.Candidate data.FinalRejected c a ∧ ¬ data.BetterOffer data.FinalRejected c a

private theorem exists_minimal {α : Type u} {r : α → α → Prop} (em : ExcludedMiddle)
    (wf : WellFounded r)
    {P : α → Prop} (existence : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → ¬ r y x := by
  obtain ⟨x, hx⟩ := existence
  induction x using wf.induction with
  | h x ih =>
    rcases em (∃ y, P y ∧ r y x) with h | h
    · obtain ⟨y, hy, hyx⟩ := h
      exact ih y hyx hy
    · exact ⟨x, hx, fun y hy hyx => h ⟨y, hy, hyx⟩⟩

theorem exists_owner (em : ExcludedMiddle) {c : Point}
    (h : ∃ a, data.Candidate data.FinalRejected c a) :
    ∃ a, data.Owns c a := by
  obtain ⟨a, ha, hmin⟩ := exists_minimal em (data.prefers_wf c) h
  exact ⟨a, ha, fun ⟨b, hb, hba⟩ => hmin b hb hba⟩

theorem owner_unique {c : Point} {a b : Character} (ha : data.Owns c a) (hb : data.Owns c b) :
    a = b := by
  obtain ⟨i, _, hAi⟩ := ha.1
  obtain ⟨j, _, hBj⟩ := hb.1
  rcases data.prefers_total c a b ⟨i, hAi⟩ ⟨j, hBj⟩ with h | h | h
  · exact (hb.2 ⟨a, ha.1, h⟩).elim
  · exact h
  · exact (ha.2 ⟨b, hb.1, h⟩).elim

theorem terminal_block (em : ExcludedMiddle) {a : Character} (h : ∃ i, ¬ data.FinalRejected a i) :
    ∃ i, (∃ c, data.Owns c a) ∧ (∀ c, data.Owns c a → c ∈ data.block a i) := by
  obtain ⟨i, hi, hmin⟩ := exists_minimal em data.earlier_wf h
  have earlierRejected : ∀ j, data.earlier j i → data.FinalRejected a j := by
    intro j hji
    apply of_not_not em
    intro hj
    exact hmin j hj hji
  have hOff : data.Offered data.FinalRejected a i := earlierRejected
  have hNotReject : ¬ data.Reject data.FinalRejected a i :=
    fun hrej => hi ((data.reject_final_iff a i).mp hrej)
  have hExists : ∃ c, c ∈ data.block a i ∧ ¬ data.BetterOffer data.FinalRejected c a := by
    apply of_not_not em
    intro hAll
    apply hNotReject
    intro c hc
    apply of_not_not em
    intro hBetter
    exact hAll ⟨c, hc, hBetter⟩
  obtain ⟨c, hc, hcBest⟩ := hExists
  refine ⟨i, ⟨c, ⟨i, hOff, hc⟩, hcBest⟩, ?_⟩
  intro x hOwn
  obtain ⟨j, hjOff, hXj⟩ := hOwn.1
  rcases data.earlier_total j i with hji | hji | hij
  · have hBetter := (data.reject_final_iff a j).mpr (earlierRejected j hji) x hXj
    exact (hOwn.2 hBetter).elim
  · exact hji ▸ hXj
  · exact (hi (hjOff i hij)).elim

theorem no_owner_of_all_rejected {a : Character} (h : ∀ i, data.FinalRejected a i) (c : Point) :
    ¬ data.Owns c a := by
  intro hOwn
  obtain ⟨i, _, hi⟩ := hOwn.1
  exact hOwn.2 ((data.reject_final_iff a i).mpr (h i) c hi)

theorem holdings_finitely_covered (em : ExcludedMiddle) (a : Character) :
    FinitelyCovered fun c => data.Owns c a := by
  rcases em (∃ i, ¬ data.FinalRejected a i) with h | h
  · obtain ⟨i, _, hi⟩ := data.terminal_block em h
    exact ⟨data.block a i, hi⟩
  · have rejected (i : Index) : data.FinalRejected a i :=
      of_not_not em fun hi => h ⟨i, hi⟩
    exact ⟨[], fun c hc => (data.no_owner_of_all_rejected rejected c hc).elim⟩

private theorem finite_image_of_single_valued {α : Type u} {β : Type v} (em : ExcludedMiddle)
    (R : α → β → Prop) (single : ∀ a b c, R a b → R a c → b = c) (entries : List α) :
    FinitelyCovered (fun b => ∃ a, a ∈ entries ∧ R a b) := by
  induction entries with
  | nil => exact ⟨[], fun _ ⟨_, ha, _⟩ => (List.not_mem_nil ha).elim⟩
  | cons a entries ih =>
    obtain ⟨values, hvalues⟩ := ih
    rcases em (∃ b, R a b) with ⟨b, hb⟩ | h
    · refine ⟨b :: values, ?_⟩
      rintro c ⟨x, hx, hxc⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons.mpr (Or.inl (single x c b hxc hb))
      · exact List.mem_cons_of_mem b (hvalues c ⟨x, hx, hxc⟩)
    · refine ⟨values, ?_⟩
      rintro c ⟨x, hx, hxc⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (h ⟨c, hxc⟩).elim
      · exact hvalues c ⟨x, hx, hxc⟩

private theorem owners_finitely_covered (em : ExcludedMiddle) (a : Character) (i : Index) :
    FinitelyCovered (fun b => ∃ c, c ∈ data.block a i ∧ data.Owns c b) :=
  finite_image_of_single_valued em data.Owns (fun _ _ _ => data.owner_unique) (data.block a i)

private theorem indices_finitely_covered (em : ExcludedMiddle) (a b : Character) :
    FinitelyCovered (fun i => ∃ c, c ∈ data.block a i ∧ data.Owns c b) := by
  obtain ⟨points, hPoints⟩ := data.holdings_finitely_covered em b
  obtain ⟨indices, hIndices⟩ := finite_image_of_single_valued em
    (fun c i => c ∈ data.block a i) (fun _ _ _ => data.block_index_unique) points
  exact ⟨indices, fun i ⟨c, hc, hOwn⟩ => hIndices i ⟨c, hPoints c hOwn, hc⟩⟩

private def ExactSize {α : Type u} (P : α → Prop) (n : Nat) : Prop :=
  ∃ entries : List α, entries.Nodup ∧ (∀ a, a ∈ entries ↔ P a) ∧ entries.length = n

private theorem exact_size_exists {α : Type u} (em : ExcludedMiddle) {P : α → Prop}
    (h : FinitelyCovered P) : ∃ n, ExactSize P n := by
  have exactWithin (cover : List α) : ∃ entries : List α,
      entries.Nodup ∧ ∀ a, a ∈ entries ↔ a ∈ cover ∧ P a := by
    induction cover with
    | nil =>
      exact ⟨[], List.nodup_nil, fun _ => ⟨fun h => (List.not_mem_nil h).elim, And.left⟩⟩
    | cons x cover ih =>
      obtain ⟨entries, hDistinct, hMem⟩ := ih
      rcases em (P x) with hp | hp
      · rcases em (x ∈ entries) with already | new
        · refine ⟨entries, hDistinct, fun a => ?_⟩
          exact ⟨fun ha => let ⟨hc, hap⟩ := (hMem a).mp ha; ⟨List.mem_cons_of_mem x hc, hap⟩,
            fun ⟨hc, hap⟩ => (List.mem_cons.mp hc).elim
              (fun eq => eq.symm ▸ already) (fun hc => (hMem a).mpr ⟨hc, hap⟩)⟩
        · refine ⟨x :: entries, List.nodup_cons.mpr ⟨new, hDistinct⟩, fun a => ?_⟩
          constructor
          · intro ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact ⟨List.mem_cons_self, hp⟩
            · obtain ⟨hc, hap⟩ := (hMem a).mp ha
              exact ⟨List.mem_cons_of_mem x hc, hap⟩
          · intro ⟨hc, hap⟩
            exact List.mem_cons.mpr ((List.mem_cons.mp hc).imp_right
              (fun hc => (hMem a).mpr ⟨hc, hap⟩))
      · refine ⟨entries, hDistinct, fun a => ?_⟩
        constructor
        · intro ha
          obtain ⟨hc, hap⟩ := (hMem a).mp ha
          exact ⟨List.mem_cons_of_mem x hc, hap⟩
        · intro ⟨hc, hap⟩
          rcases List.mem_cons.mp hc with rfl | hc
          · exact (hp hap).elim
          · exact (hMem a).mpr ⟨hc, hap⟩
  obtain ⟨cover, hCover⟩ := h
  obtain ⟨entries, hDistinct, hMem⟩ := exactWithin cover
  exact ⟨entries.length, entries, hDistinct,
    fun a => ⟨fun xa => ((hMem a).mp xa).2, fun ha => (hMem a).mpr ⟨hCover a ha, ha⟩⟩, rfl⟩

private theorem erase_member {α : Type u} {a : α} {ys : List α} (h : a ∈ ys) :
    ∃ rest : List α, (∀ x, x ∈ ys → x ≠ a → x ∈ rest) ∧ ys.length = rest.length + 1 := by
  induction ys with
  | nil => exact (List.not_mem_nil h).elim
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hTail
    · refine ⟨ys, fun x hx hne => ?_, rfl⟩
      exact (List.mem_cons.mp hx).elim (fun eq => (hne eq).elim) id
    · obtain ⟨rest, hRest, hLen⟩ := ih hTail
      refine ⟨y :: rest, ?_, congrArg Nat.succ hLen⟩
      intro x hx hne
      rcases List.mem_cons.mp hx with rfl | hTail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem y (hRest x hTail hne)

private theorem length_le_of_nodup_subset {α : Type u} {xs ys : List α} (hd : xs.Nodup)
    (hs : ∀ x, x ∈ xs → x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨rest, hRest, hLen⟩ := erase_member (hs x List.mem_cons_self)
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hd
    have hsub : ∀ y, y ∈ xs → y ∈ rest := fun y hy =>
      hRest y (hs y (List.mem_cons_of_mem x hy)) (fun h => hx (h ▸ hy))
    rw [hLen]
    exact Nat.succ_le_succ (ih hxs hsub)

private theorem size_le {α : Type u} {P Q : α → Prop} {m n : Nat}
    (hP : ExactSize P m) (hQ : ExactSize Q n) (hs : ∀ x, P x → Q x) : m ≤ n := by
  obtain ⟨xs, hDistinct, hMem, rfl⟩ := hP
  obtain ⟨ys, _, hMem', rfl⟩ := hQ
  exact length_le_of_nodup_subset hDistinct (fun x hx => (hMem' x).mpr (hs x ((hMem x).mp hx)))

private theorem size_lt {α : Type u} {P Q : α → Prop} {m n : Nat}
    (hP : ExactSize P m) (hQ : ExactSize Q n) (hs : ∀ x, P x → Q x)
    (a : α) (ha : Q a) (hna : ¬ P a) : m < n := by
  obtain ⟨xs, hDistinct, hMem, rfl⟩ := hP
  obtain ⟨ys, _, hMem', rfl⟩ := hQ
  apply length_le_of_nodup_subset (xs := a :: xs)
  · exact List.nodup_cons.mpr ⟨fun h => hna ((hMem a).mp h), hDistinct⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (hMem' x).mpr ha
    · exact (hMem' x).mpr (hs x ((hMem x).mp hx))

private theorem wf_irrefl {α : Type u} {r : α → α →
    Prop} (wf : WellFounded r) (x : α) : ¬ r x x := by
  induction x using wf.induction with
  | h x ih => exact fun h => ih x h h

/-- The abstract allocation theorem with the Hartogs bound stated for graphs. -/
theorem allocation_of_no_injective_graph (em : ExcludedMiddle)
    (hartogs : ¬ ∃ G : Index → FiniteSubset Character × Nat → Prop, InjectiveGraph G)
    (a : Character) :
    ∃ i, (∃ c, data.Owns c a) ∧ (∀ c, data.Owns c a → c ∈ data.block a i) := by
  apply data.terminal_block em
  apply of_not_not em
  intro hTerminal
  have hAll (i : Index) : data.FinalRejected a i :=
    of_not_not em fun hi => hTerminal ⟨i, hi⟩
  let finalOwners (i : Index) : FiniteSubset Character :=
    ⟨fun b => ∃ c, c ∈ data.block a i ∧ data.Owns c b, data.owners_finitely_covered em a i⟩
  have hNonempty (i : Index) : ∃ b, (finalOwners i).val b := by
    obtain ⟨c, hc⟩ := data.block_nonempty a i
    obtain ⟨b, hOwn⟩ := data.exists_owner em ⟨a, i, fun j _ => hAll j, hc⟩
    exact ⟨b, c, hc, hOwn⟩
  have hFibers (s : FiniteSubset Character) :
      FinitelyCovered (fun i => finalOwners i = s) := by
    rcases em (∃ i, finalOwners i = s) with hFiber | hFiber
    · obtain ⟨i, hi⟩ := hFiber
      obtain ⟨b, hb⟩ := hNonempty i
      have hbs : s.val b := hi ▸ hb
      obtain ⟨indices, hIndices⟩ := data.indices_finitely_covered em a b
      refine ⟨indices, fun j hj => hIndices j ?_⟩
      change (finalOwners j).val b
      exact hj.symm ▸ hbs
    · exact ⟨[], fun i hi => (hFiber ⟨i, hi⟩).elim⟩
  let earlierInFiber (i j : Index) := data.earlier j i ∧ finalOwners j = finalOwners i
  let graph (i : Index) (y : FiniteSubset Character × Nat) :=
    y.1 = finalOwners i ∧ ExactSize (earlierInFiber i) y.2
  have rankStrict {i j : Index} {n : Nat} (same : finalOwners i = finalOwners j)
      (hij : data.earlier i j) (hi : ExactSize (earlierInFiber i) n)
      (hj : ExactSize (earlierInFiber j) n) : False := by
    have subset : ∀ k, earlierInFiber i k → earlierInFiber j k := fun _ ⟨hki, hEq⟩ =>
      ⟨data.earlier_trans hki hij, hEq.trans same⟩
    exact Nat.lt_irrefl n (size_lt hi hj subset i ⟨hij, same⟩
      (fun h => wf_irrefl data.earlier_wf i h.1))
  apply hartogs
  refine ⟨graph, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨cover, hCover⟩ := hFibers (finalOwners i)
    obtain ⟨n, hSize⟩ := exact_size_exists em (P := earlierInFiber i)
      ⟨cover, fun j hj => hCover j hj.2⟩
    exact ⟨(finalOwners i, n), rfl, hSize⟩
  · intro i y z hy hz
    exact Prod.ext (hy.1.trans hz.1.symm)
      (Nat.le_antisymm (size_le hy.2 hz.2 (fun _ h => h)) (size_le hz.2 hy.2 (fun _ h => h)))
  · intro i j y hi hj
    have same := hi.1.symm.trans hj.1
    rcases data.earlier_total i j with h | h | h
    · exact (rankStrict same h hi.2 hj.2).elim
    · exact h
    · exact (rankStrict same.symm h hj.2 hi.2).elim

/-- The allocation theorem with the Hartogs bound stated for Lean functions. -/
theorem allocation
    (hartogs : ¬ ∃ g : Index → FiniteSubset Character × Nat, ∀ {x y}, g x = g y → x = y)
    (a : Character) :
    ∃ i, (∃ c, data.Owns c a) ∧ (∀ c, data.Owns c a → c ∈ data.block a i) := by
  apply data.allocation_of_no_injective_graph Classical.em _ a
  rintro ⟨G, hTotal, _, hInj⟩
  let g (i : Index) := Classical.choose (hTotal i)
  have hg (i : Index) : G i (g i) := Classical.choose_spec (hTotal i)
  exact hartogs ⟨g, fun {x y} h => hInj x y (g y) (h ▸ hg x) (hg y)⟩

end Proposals

end ACZoo.FixedFieldBlockAllocation

end Papers.cancado_fixed_field_bases
