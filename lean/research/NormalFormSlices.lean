import Init

/-!
# Slicing a surjection by its least presenting index

This transcribes the slicing argument in the October 7 report, §2,
`sections/finite_basis.tex`, Lemma `NF`. A selected system of copies and local
well-orders is explicit data, corresponding to the report's use of choice for
ordinal-indexed families. The construction here takes place in Lean types.
-/

namespace ACZoo.NormalFormSlices

universe u v w

variable {A : Type u} {I : Type v} {X : Type w} (s : A → I → X) (earlier : I → I → Prop)

/-- The part of the image first presented at `i`. -/
def Slice (i : I) (x : X) : Prop :=
  (∃ a, s a i = x) ∧ ∀ j, earlier j i → ¬ ∃ a, s a j = x

theorem slice_exists (wf : WellFounded earlier) (em : ∀ p : Prop, p ∨ ¬ p)
    {x : X} {i : I} (presented : ∃ a, s a i = x) : ∃ j, Slice s earlier j x := by
  induction i using wf.induction with
  | h i ih =>
      rcases em (∃ j, earlier j i ∧ ∃ a, s a j = x) with earlierHit | noEarlierHit
      · obtain ⟨j, before, hit⟩ := earlierHit
        exact ih j before hit
      · exact ⟨i, presented, fun j before hit => noEarlierHit ⟨j, before, hit⟩⟩

theorem slice_unique (order : ∀ i j, earlier i j ∨ i = j ∨ earlier j i)
    {x : X} {i j : I} (fromI : Slice s earlier i x) (fromJ : Slice s earlier j x) : i = j := by
  rcases order i j with before | eq | after
  · exact False.elim (fromJ.2 i before fromI.1)
  · exact eq
  · exact False.elim (fromI.2 j after fromJ.1)

/-- Each nonempty slice is a surjective image of the generator, expressed by a
functional graph. The fallback point is used only for this one slice. -/
theorem slice_surjectiveGraph (em : ∀ p : Prop, p ∨ ¬ p) (i : I) (t : Subtype (Slice s earlier i)) :
    ∃ graph : A → Subtype (Slice s earlier i) → Prop,
      (∀ a, ∃ b, graph a b ∧ ∀ c, graph a c → c = b) ∧
      (∀ b, ∃ a, graph a b) := by
  let graph (a : A) (x : Subtype (Slice s earlier i)) :=
    x.val = s a i ∨ (¬ Slice s earlier i (s a i) ∧ x = t)
  refine ⟨graph, ?_, ?_⟩
  · intro a
    rcases em (Slice s earlier i (s a i)) with belongs | outside
    · refine ⟨⟨s a i, belongs⟩, Or.inl rfl, ?_⟩
      intro c hc
      rcases hc with eq | ⟨no, _⟩
      · exact Subtype.ext eq
      · exact False.elim (no belongs)
    · refine ⟨t, Or.inr ⟨outside, rfl⟩, ?_⟩
      intro c hc
      rcases hc with eq | ⟨_, eq⟩
      · exact False.elim (outside (eq ▸ c.property))
      · exact eq
  · intro b
    obtain ⟨a, ha⟩ := b.property.1
    exact ⟨a, Or.inl ha.symm⟩

variable {s earlier}

/-- The uniformly selected copies of the generator for the designated slices. -/
structure Copies (s : A → I → X) (earlier : I → I → Prop) (copied : I → Prop) where
  copy : (i : {i // copied i}) → A → Subtype (Slice s earlier i.val)
  injective : ∀ i a b, copy i a = copy i b → a = b
  surjective : ∀ i x, ∃ a, copy i a = x

/-- The remaining slices retain their presenting indices for lexicographic ordering. -/
def Remainder (s : A → I → X) (earlier : I → I → Prop) (copied : I → Prop) :=
  PSigma fun i : {i // ¬ copied i} => Subtype (Slice s earlier i.val)

/-- Recover the original set from the disjoint sum of copies and remaining slices. -/
theorem slice_normalForm {copied : I → Prop} (copies : Copies s earlier copied)
    (wf : WellFounded earlier) (order : ∀ i j, earlier i j ∨ i = j ∨ earlier j i)
    (em : ∀ p : Prop, p ∨ ¬ p) (covers : ∀ x, ∃ i a, s a i = x) :
    ∃ join : Sum (A × {i // copied i}) (Remainder s earlier copied) → X,
      (∀ a b, join a = join b → a = b) ∧ (∀ x, ∃ a, join a = x) := by
  let join : Sum (A × {i // copied i}) (Remainder s earlier copied) → X
    | .inl ⟨a, i⟩ => (copies.copy i a).val
    | .inr t => t.snd.val
  refine ⟨join, ?_, ?_⟩
  · rintro (⟨a, i⟩ | ⟨i, x⟩) (⟨b, j⟩ | ⟨j, y⟩) eq
    · change (copies.copy i a).val = (copies.copy j b).val at eq
      have hij : i = j := Subtype.ext (slice_unique s earlier order (copies.copy i a).property
        (eq.symm ▸ (copies.copy j b).property))
      subst j
      exact congrArg Sum.inl (Prod.ext (copies.injective i a b (Subtype.ext eq)) rfl)
    · change (copies.copy i a).val = y.val at eq
      have hij := slice_unique s earlier order (copies.copy i a).property (eq.symm ▸ y.property)
      exact False.elim (j.property (hij ▸ i.property))
    · change x.val = (copies.copy j b).val at eq
      have hij := slice_unique s earlier order x.property (eq.symm ▸ (copies.copy j b).property)
      exact False.elim (i.property (hij.symm ▸ j.property))
    · change x.val = y.val at eq
      have hij : i = j := Subtype.ext (slice_unique s earlier order x.property (eq.symm ▸ y.property))
      subst j
      have hxy : x = y := Subtype.ext eq
      subst y
      rfl
  · intro x
    obtain ⟨i, a, eq⟩ := covers x
    obtain ⟨j, atJ⟩ := slice_exists s earlier wf em (i := i) ⟨a, eq⟩
    rcases em (copied j) with copy | rest
    · obtain ⟨b, hb⟩ := copies.surjective ⟨j, copy⟩ ⟨x, atJ⟩
      exact ⟨.inl ⟨b, ⟨j, copy⟩⟩, congrArg Subtype.val hb⟩
    · exact ⟨.inr ⟨⟨j, rest⟩, ⟨x, atJ⟩⟩, rfl⟩

/-- A strict well-order used to assemble the well-orderable part of the normal form. -/
structure IsWellOrder {α : Type u} (r : α → α → Prop) : Prop where
  wf : WellFounded r
  transitive : ∀ {a b c}, r a b → r b c → r a c
  trichotomy : ∀ a b, r a b ∨ a = b ∨ r b a

/-- The remaining slices form a well-ordered sum when each slice has a supplied
well-order. -/
theorem remainder_wellOrdered {copied : I → Prop} (ordered : IsWellOrder earlier)
    (localOrder : ∀ i : {i // ¬ copied i}, Subtype (Slice s earlier i.val) →
      Subtype (Slice s earlier i.val) → Prop)
    (localWO : ∀ i, IsWellOrder (localOrder i)) :
    IsWellOrder (PSigma.Lex (fun i j : {i // ¬ copied i} => earlier i.val j.val) localOrder) := by
  refine ⟨(PSigma.lex ⟨_, InvImage.wf Subtype.val ordered.wf⟩
    (fun i => ⟨_, (localWO i).wf⟩)).wf, ?_, ?_⟩
  · intro a b c ab bc
    cases ab with
    | left _ _ ab =>
        cases bc with
        | left _ _ bc => exact PSigma.Lex.left _ _ (ordered.transitive ab bc)
        | right _ _ => exact PSigma.Lex.left _ _ ab
    | right i ab =>
        cases bc with
        | left _ _ bc => exact PSigma.Lex.left _ _ bc
        | right _ bc => exact PSigma.Lex.right i ((localWO i).transitive ab bc)
  · intro ⟨i, x⟩ ⟨j, y⟩
    rcases ordered.trichotomy i.val j.val with before | equal | after
    · exact Or.inl (PSigma.Lex.left _ _ before)
    · have hij : i = j := Subtype.ext equal
      subst j
      rcases (localWO i).trichotomy x y with before | equal | after
      · exact Or.inl (PSigma.Lex.right _ before)
      · exact Or.inr (Or.inl (congrArg (PSigma.mk i) equal))
      · exact Or.inr (Or.inr (PSigma.Lex.right _ after))
    · exact Or.inr (Or.inr (PSigma.Lex.left _ _ after))

end ACZoo.NormalFormSlices
