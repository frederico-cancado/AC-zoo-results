import LocalSurjection
import ChoiceWellOrder

/-!
# Nielsen–Schreier, normal subgroups and choice

This is the universe-by-universe version of Cançado's argument in Lean's type theory.
The reverse implication uses the free-target kernel of the local theorem on page 3.
One basis of that kernel supplies the entire choice graph. The graph theorem needs
decisions for propositions, and no operation for extracting witnesses.

For the function-valued equivalence, propositional excluded middle and unique choice
suffice. Unique choice turns a total single-valued relation into a function. In ZF such a
relation on sets already is a function graph. This module does not interpret Lean types in a model of ZF.
-/

namespace ACZoo.NielsenSchreier

open FreeWord FreeWord.Schreier FreeWord.Schreier.Rewriting FreeWord.LocalSurjection

universe u

/-- Every subgroup of the signed-word free group on any alphabet has a free basis. -/
def SubgroupFreeness : Prop :=
  ∀ (A : Type u) (H : Subgroup (FreeGroup A)), Nonempty (FreeBasis H)

/-- The same assertion restricted to subgroups closed under conjugation. -/
def NormalSubgroupFreeness : Prop :=
  ∀ (A : Type u) (H : Subgroup (FreeGroup A)),
    (∀ g h, H.mem h → H.mem (g * h * g⁻¹)) → Nonempty (FreeBasis H)

/-- A single-valued total subrelation of each total relation, as a graph. -/
def GraphChoice : Prop :=
  ∀ (I X : Type u) (R : I → X → Prop), (∀ i, ∃ x, R i x) →
    ∃ S : I → X → Prop, (∀ i x, S i x → R i x) ∧
      ∀ i, ∃ x, S i x ∧ ∀ y, S i y → y = x

/-- Functional choice for arbitrary total relations. -/
def FunctionChoice : Prop :=
  ∀ (I X : Type u) (R : I → X → Prop), (∀ i, ∃ x, R i x) → ∃ f : I → X, ∀ i, R i (f i)

/-- Only the passage from an already single-valued graph to its function. -/
def UniqueChoice : Prop :=
  ∀ (I X : Type u) (S : I → X → Prop),
    (∀ i, ∃ x, S i x ∧ ∀ y, S i y → y = x) → ∃ f : I → X, ∀ i, S i (f i)

theorem normal_of_subgroupFreeness (ns : SubgroupFreeness.{u}) : NormalSubgroupFreeness.{u} :=
  fun A H _ => ns A H

/-- A basis for the normal kernel associated to the relation selects one member
of each fiber. No simultaneous choice of bases or representatives is made. -/
theorem graphChoice_of_normal (dec : ∀ p : Prop, Decidable p)
    (normal : NormalSubgroupFreeness.{u}) : GraphChoice.{u} := by
  intro I X R total
  let D := {p : I × X // R p.1 p.2}
  let r : D → I := fun t => t.val.1
  have onto (i : I) : ∃ t, r t = i := by
    obtain ⟨x, hx⟩ := total i
    exact ⟨⟨(i, x), hx⟩, rfl⟩
  obtain ⟨basis⟩ := normal (Option D) (kernel r) (fun g _ hh => kernel_normal r g hh)
  letI : DecidableEq D := fun a b => dec (a = b)
  letI : DecidableEq I := fun a b => dec (a = b)
  letI : DecidableEq basis.Alphabet := fun a b => dec (a = b)
  let S (i : I) (x : X) := ∃ t : D, SelectsMember r basis i t ∧ r t = i ∧ t.val.2 = x
  refine ⟨S, ?_, ?_⟩
  · rintro i x ⟨t, _, rfl, rfl⟩
    exact t.property
  · intro i
    obtain ⟨t, selected, fiber, unique⟩ := exists_unique_selectedMember r basis onto i
    refine ⟨t.val.2, ⟨t, selected, fiber, rfl⟩, ?_⟩
    rintro y ⟨s, hs, _, rfl⟩
    exact congrArg (fun z : D => z.val.2) (unique s hs)

/-- The only function extraction needed in the reverse implication. -/
theorem choice_of_graphChoice (description : UniqueChoice.{u}) (graph : GraphChoice.{u}) :
    FunctionChoice.{u} := by
  intro I X R total
  obtain ⟨S, sub, unique⟩ := graph I X R total
  obtain ⟨f, hf⟩ := description I X S unique
  exact ⟨f, fun i => sub i _ (hf i)⟩

private theorem wellOrder_of_choice (dec : ∀ p : Prop, Decidable p)
    (choice : FunctionChoice.{u}) (A : Type u) :
    ∃ lt : A → A → Prop, WellFounded lt ∧ ∀ a b, lt a b ∨ a = b ∨ lt b a := by
  let P := {S : A → Prop // ∃ a, S a}
  obtain ⟨f, hf⟩ := choice P A (fun s a => s.val a) (fun s => s.property)
  exact exists_wellOrder_of_selector dec (fun S h => f ⟨S, h⟩) (fun S h => hf ⟨S, h⟩)

/-- Choose the least reduced spelling in every right coset using the given choice
principle. Prefix closure and Schreier rewriting give the inverse free-group maps. -/
private theorem subgroupFreeness_of_choice_dec (dec : ∀ p : Prop, Decidable p)
    (choice : FunctionChoice.{u}) : SubgroupFreeness.{u} := by
  intro A H
  letI : DecidableEq A := fun a b => dec (a = b)
  letI : DecidableEq (FreeGroup A) := fun a b => dec (a = b)
  have em (p : Prop) : p ∨ ¬ p := by
    cases dec p with
    | isTrue h => exact .inl h
    | isFalse h => exact .inr h
  obtain ⟨lt, wf, total⟩ := wellOrder_of_choice dec choice (SignedLetter A)
  obtain ⟨word, least⟩ := choice (FreeGroup A) (List (SignedLetter A))
    (LeastSpelling lt H) (exists_leastSpelling em wf H)
  let T : Transversal H := {
    representative := fun g => FreeGroup.classOf (word g)
    sameCoset := fun g => (least g).1.2
    constant := fun {g h} same => congrArg FreeGroup.classOf
      (leastSpelling_unique total (leastSpelling_congr same (least g)) (least h))
    normalized := congrArg FreeGroup.classOf (leastSpelling_identity (least 1)) }
  have tree : PrefixSpelling T := by
    refine ⟨word, fun _ => rfl, ?_⟩
    intro g before after split
    have whole := least g
    rw [split] at whole
    exact congrArg FreeGroup.classOf
      (leastSpelling_unique total (least (FreeGroup.classOf before)) (leastSpelling_prefix whole))
  exact ⟨freeBasis T tree⟩

/-- A two-point instance of Diaconescu's argument. Functional choice supplies
the decisions used in the proof from choice to subgroup freeness. -/
theorem decisions_of_choice (choice : FunctionChoice.{u}) :
    Nonempty (∀ p : Prop, Decidable p) := by
  let B := ULift.{u} Bool
  let P := {S : B → Prop // ∃ b, S b}
  obtain ⟨f, hf⟩ := choice P B (fun S b => S.val b) (fun S => S.property)
  let pair (p : Prop) (b : Bool) : P :=
    ⟨fun a => a.down = b ∨ p, ⟨⟨b⟩, .inl rfl⟩⟩
  have test (p : Prop) : (f (pair p false)).down = (f (pair p true)).down ↔ p := by
    constructor
    · intro eq
      have left : (f (pair p false)).down = false ∨ p := hf (pair p false)
      have right : (f (pair p true)).down = true ∨ p := hf (pair p true)
      rcases left with hl | hp
      · rcases right with hr | hp
        · exact (Bool.false_ne_true (hl.symm.trans (eq.trans hr))).elim
        · exact hp
      · exact hp
    · intro hp
      have same : pair p false = pair p true :=
        Subtype.ext (funext fun _ => propext ⟨fun _ => .inr hp, fun _ => .inr hp⟩)
      rw [same]
  exact ⟨fun p => if h : (f (pair p false)).down = (f (pair p true)).down then
    .isTrue ((test p).mp h) else .isFalse (fun hp => h ((test p).mpr hp))⟩

/-- No background decisions or unique-choice hypothesis are needed in this direction. -/
theorem subgroupFreeness_of_choice (choice : FunctionChoice.{u}) : SubgroupFreeness.{u} := by
  obtain ⟨dec⟩ := decisions_of_choice choice
  exact subgroupFreeness_of_choice_dec dec choice

/-- In classical logic, unique choice packages the truth values of propositions. -/
private theorem decisions_of_description (em : ∀ p : Prop, p ∨ ¬ p)
    (description : UniqueChoice.{u}) : Nonempty (∀ p : Prop, Decidable p) := by
  let R (p : ULift.{u} Prop) (b : ULift.{u} Bool) := b.down = true ↔ p.down
  have single (p : ULift.{u} Prop) : ∃ x, R p x ∧ ∀ y, R p y → y = x := by
    rcases em p.down with h | h
    · refine ⟨⟨true⟩, ⟨fun _ => h, fun _ => rfl⟩, ?_⟩
      rintro ⟨b⟩ hb
      exact congrArg ULift.up (hb.mpr h)
    · refine ⟨⟨false⟩, ⟨fun e => (Bool.false_ne_true e).elim, fun hp => (h hp).elim⟩, ?_⟩
      rintro ⟨b⟩ hb
      cases b with
      | false => rfl
      | true => exact (h (hb.mp rfl)).elim
  obtain ⟨f, hf⟩ := description _ _ R single
  exact ⟨fun p => if h : (f ⟨p⟩).down = true then .isTrue ((hf ⟨p⟩).mp h)
    else .isFalse (fun hp => h ((hf ⟨p⟩).mpr hp))⟩

/-- The typed equivalences under propositional excluded middle and unique choice. -/
theorem nielsenSchreier_iff_choice (em : ∀ p : Prop, p ∨ ¬ p)
    (description : UniqueChoice.{u}) :
    (SubgroupFreeness.{u} ↔ FunctionChoice.{u}) ∧
    (NormalSubgroupFreeness.{u} ↔ FunctionChoice.{u}) := by
  obtain ⟨dec⟩ := decisions_of_description em description
  have back (normal : NormalSubgroupFreeness.{u}) : FunctionChoice.{u} :=
    choice_of_graphChoice description (graphChoice_of_normal dec normal)
  exact ⟨⟨fun ns => back (normal_of_subgroupFreeness ns), subgroupFreeness_of_choice⟩,
    ⟨back, fun ac => normal_of_subgroupFreeness (subgroupFreeness_of_choice ac)⟩⟩

/-- info: 'ACZoo.NielsenSchreier.graphChoice_of_normal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms graphChoice_of_normal

/-- info: 'ACZoo.NielsenSchreier.decisions_of_choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms decisions_of_choice

/-- info: 'ACZoo.NielsenSchreier.subgroupFreeness_of_choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms subgroupFreeness_of_choice

/-- info: 'ACZoo.NielsenSchreier.nielsenSchreier_iff_choice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nielsenSchreier_iff_choice

end ACZoo.NielsenSchreier
