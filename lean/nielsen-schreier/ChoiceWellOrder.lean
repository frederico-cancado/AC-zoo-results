import Init

/-!
# Well-ordering from a selector

Generate initial segments by adjoining the selected point of the complement
and by taking arbitrary unions. Each generated segment is a cut in the
resulting order. The only data used are a selector on the given type and
decisions for propositions. The proof also works for an empty type.
-/

namespace ACZoo.NielsenSchreier

universe u

namespace SelectorOrder

variable {α : Type u}
  (pick : (S : α → Prop) → (∃ a, S a) → α)

private def extend (s : α → Prop) (h : ∃ a, ¬ s a) : α → Prop :=
  fun a => s a ∨ a = pick (fun x => ¬ s x) h

private def unionOf (F : (α → Prop) → Prop) : α → Prop :=
  fun a => ∃ s, F s ∧ s a

private inductive Segment : (α → Prop) → Prop where
  | extendBy {s} : Segment s → (h : ∃ a, ¬ s a) → Segment (extend pick s h)
  | glue (F) : (∀ s, F s → Segment s) → Segment (unionOf F)

private def Within (s t : α → Prop) : Prop := ∀ a, s a → t a

/-- Every generated segment that goes beyond this cut contains the next point. -/
private def Cut (s : α → Prop) : Prop :=
  ∀ t, Segment pick t → Within t s ∨ ∃ h, Within (extend pick s h) t

variable (em : ∀ p : Prop, p ∨ ¬ p) (picks : ∀ (S : α → Prop) h, S (pick S h))

include em in
private theorem cut_of_closed {s : α → Prop}
    (closed : ∀ t, Segment pick t → Within t s → t ≠ s →
      ∀ h, Within (extend pick t h) s) : Cut pick s := by
  intro t ht
  induction ht with
  | @extendBy t ht h ih =>
    rcases ih with inside | ⟨k, beyond⟩
    · rcases em (t = s) with rfl | ne
      · exact .inr ⟨h, fun _ ha => ha⟩
      · exact .inl (closed _ ht inside ne h)
    · exact .inr ⟨k, fun a ha => .inl (beyond a ha)⟩
  | glue F _ ih =>
    rcases em (∃ t, F t ∧ ¬ Within t s) with ⟨t, ft, outside⟩ | allInside
    · rcases ih t ft with h | ⟨k, beyond⟩
      · exact (outside h).elim
      · exact .inr ⟨k, fun a ha => ⟨t, ft, beyond a ha⟩⟩
    · left
      rintro a ⟨t, ft, ta⟩
      rcases em (Within t s) with inside | outside
      · exact inside a ta
      · exact (allInside ⟨t, ft, outside⟩).elim

include picks in
private theorem extend_within_cut {s t : α → Prop} (cut : Cut pick s)
    (ht : Segment pick t) (inside : Within t s) (ne : t ≠ s)
    (h : ∃ a, ¬ t a) : Within (extend pick t h) s := by
  rcases cut _ (.extendBy ht h) with good | ⟨k, beyond⟩
  · exact good
  · have fresh : ¬ s (pick (fun x => ¬ s x) k) := picks _ k
    have eq : pick (fun x => ¬ s x) k = pick (fun x => ¬ t x) h := by
      rcases beyond _ (.inr rfl) with old | eq
      · exact (fresh (inside _ old)).elim
      · exact eq
    apply False.elim
    apply ne
    funext a
    apply propext
    refine ⟨inside a, fun ha => ?_⟩
    rcases beyond a (.inl ha) with old | added
    · exact old
    · exact (fresh ((added.trans eq.symm) ▸ ha)).elim

include em picks in
private theorem segment_cut {s : α → Prop} (hs : Segment pick s) : Cut pick s := by
  induction hs with
  | @extendBy s _ k cut =>
    apply cut_of_closed pick em
    intro t ht inside ne h
    rcases cut t ht with before | ⟨_, after⟩
    · rcases em (t = s) with rfl | diff
      · exact fun _ ha => ha
      · exact fun a ha => .inl (extend_within_cut pick picks cut ht before diff h a ha)
    · exact (ne (funext fun a => propext ⟨inside a, after a⟩)).elim
  | glue F _ ih =>
    apply cut_of_closed pick em
    intro t ht inside ne h
    rcases em (∃ s, F s ∧ ¬ Within s t) with ⟨s, fs, larger⟩ | small
    · have cut := ih s fs
      rcases cut t ht with before | ⟨_, after⟩
      · have diff : t ≠ s := fun eq => larger (eq ▸ (fun _ a => a : Within t t))
        exact fun a ha => ⟨s, fs, extend_within_cut pick picks cut ht before diff h a ha⟩
      · exact (larger (fun a ha => after a (.inl ha))).elim
    · apply False.elim
      apply ne
      funext a
      apply propext
      refine ⟨inside a, ?_⟩
      rintro ⟨s, fs, sa⟩
      rcases em (Within s t) with st | larger
      · exact st a sa
      · exact (small ⟨s, fs, larger⟩).elim

private def Earlier (a b : α) : Prop := ∃ s, Segment pick s ∧ s a ∧ ¬ s b

include em picks in
private theorem all_accessible {s : α → Prop} (hs : Segment pick s) :
    ∀ a, s a → Acc (Earlier pick) a := by
  induction hs with
  | @extendBy s hs h ih =>
    rintro a (sa | rfl)
    · exact ih a sa
    · constructor
      rintro b ⟨t, ht, tb, misses⟩
      rcases segment_cut pick em picks hs _ ht with before | ⟨_, after⟩
      · exact ih b (before b tb)
      · exact (misses (after _ (.inr rfl))).elim
  | glue F _ ih =>
    rintro a ⟨t, ft, ta⟩
    exact ih t ft a ta

include em picks in
private theorem all_comparable {s : α → Prop} (hs : Segment pick s) :
    ∀ a, s a → ∀ b, Earlier pick a b ∨ a = b ∨ Earlier pick b a := by
  induction hs with
  | @extendBy s hs h ih =>
    rintro a (sa | rfl) b
    · exact ih a sa b
    · rcases em (s b) with sb | outside
      · exact .inr (.inr ⟨s, hs, sb, picks _ h⟩)
      · rcases em (pick (fun x => ¬ s x) h = b) with eq | ne
        · exact .inr (.inl eq)
        · exact .inl ⟨_, .extendBy hs h, .inr rfl,
            fun hb => hb.elim outside (fun e => ne e.symm)⟩
  | glue F _ ih =>
    rintro a ⟨t, ft, ta⟩
    exact ih t ft a ta

include em picks in
private theorem exhausted : ∃ s, Segment pick s ∧ ∀ a, s a := by
  let s := unionOf (Segment pick)
  have hs : Segment pick s := .glue _ (fun _ ht => ht)
  refine ⟨s, hs, fun a => ?_⟩
  rcases em (s a) with inside | outside
  · exact inside
  · have h : ∃ x, ¬ s x := ⟨a, outside⟩
    have added : s (pick (fun x => ¬ s x) h) := ⟨_, .extendBy hs h, .inr rfl⟩
    exact (picks _ h added).elim

end SelectorOrder

open SelectorOrder

/-- A selector on all inhabited subsets well-orders the given type, using
only propositional excluded middle in addition to the supplied selector. -/
theorem exists_wellOrder_of_selector_em {α : Type u} (em : ∀ p : Prop, p ∨ ¬ p)
    (pick : (S : α → Prop) → (∃ a, S a) → α)
    (picks : ∀ (S : α → Prop) h, S (pick S h)) :
    ∃ lt : α → α → Prop, WellFounded lt ∧ ∀ a b, lt a b ∨ a = b ∨ lt b a := by
  obtain ⟨s, hs, all⟩ := exhausted pick em picks
  exact ⟨Earlier pick, ⟨fun a => all_accessible pick em picks hs a (all a)⟩,
    fun a => all_comparable pick em picks hs a (all a)⟩

/-- The same construction with an explicit decision procedure for propositions. -/
theorem exists_wellOrder_of_selector {α : Type u} (dec : ∀ p : Prop, Decidable p)
    (pick : (S : α → Prop) → (∃ a, S a) → α)
    (picks : ∀ (S : α → Prop) h, S (pick S h)) :
    ∃ lt : α → α → Prop, WellFounded lt ∧ ∀ a b, lt a b ∨ a = b ∨ lt b a :=
  exists_wellOrder_of_selector_em (fun p => (dec p).em) pick picks

/-- info: 'ACZoo.NielsenSchreier.exists_wellOrder_of_selector_em' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms exists_wellOrder_of_selector_em

/-- info: 'ACZoo.NielsenSchreier.exists_wellOrder_of_selector' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms exists_wellOrder_of_selector

end ACZoo.NielsenSchreier
