module

public import Mathlib

@[expose] public section

/- OAI.SetTheory.PartitionConsistency.Logic.Proofs · OpenAI, Apache-2.0. Adapted for Lean modules and this package. -/
section

namespace OAI



/-! ## Logical and set-forcing foundations -/

/-! Ordinary first-order membership syntax and classical natural deduction.
Consistency is syntactic. The forcing interpretation ranges over all
hereditarily symmetric pure-set names without a rank bound. -/












namespace PartitionConsistency

/-- Pure first-order membership syntax with equality. `n` variables are in scope.
A quantifier binds the last variable in its body. There are no atoms/urelements,
function symbols, constants, semantic predicates, or mathematical assumptions
in this syntax. -/
inductive Formula : ℕ → Type where
  | bot {n} : Formula n
  | mem {n} (x y : Fin n) : Formula n
  | equal {n} (x y : Fin n) : Formula n
  | imp {n} (p q : Formula n) : Formula n
  | conj {n} (p q : Formula n) : Formula n
  | disj {n} (p q : Formula n) : Formula n
  | all {n} (p : Formula (n + 1)) : Formula n
  | ex {n} (p : Formula (n + 1)) : Formula n

namespace Formula

abbrev neg {n} (p : Formula n) : Formula n := p.imp .bot
abbrev iff {n} (p q : Formula n) : Formula n := (p.imp q).conj (q.imp p)

/-- Under a binder, a renaming leaves the newly bound variable bound. -/
def liftRen {n m} (r : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.lastCases (Fin.last m) (fun i => (r i).castSucc)

/-- Capture-avoiding renaming; in this relational language all terms are variables. -/
def rename {n m} (r : Fin n → Fin m) : Formula n → Formula m
  | .bot => .bot
  | .mem x y => .mem (r x) (r y)
  | .equal x y => .equal (r x) (r y)
  | .imp p q => .imp (rename r p) (rename r q)
  | .conj p q => .conj (rename r p) (rename r q)
  | .disj p q => .disj (rename r p) (rename r q)
  | .all p => .all (rename (liftRen r) p)
  | .ex p => .ex (rename (liftRen r) p)

abbrev raise {n} (p : Formula n) : Formula (n + 1) := rename Fin.castSucc p

/-- Substitution of a variable term for the variable just quantified. -/
def instantiate {n} (p : Formula (n + 1)) (x : Fin n) : Formula n :=
  rename (Fin.lastCases x id) p

/-- Universal closure of all the free variables. -/
def close : {n : ℕ} → Formula n → Formula 0
  | 0, p => p
  | _ + 1, p => close (.all p)

/-- Satisfaction in an arbitrary relational structure, not necessarily externally
well founded or transitive. In particular, `E` need not be Lean's membership. -/
def Realize {M : Type*} (E : M → M → Prop) {n} (v : Fin n → M) : Formula n → Prop
  | .bot => False
  | .mem x y => E (v x) (v y)
  | .equal x y => v x = v y
  | .imp p q => Realize E v p → Realize E v q
  | .conj p q => Realize E v p ∧ Realize E v q
  | .disj p q => Realize E v p ∨ Realize E v q
  | .all p => ∀ x : M, Realize E (Fin.snoc v x) p
  | .ex p => ∃ x : M, Realize E (Fin.snoc v x) p

@[simp] theorem snoc_comp_liftRen {M : Type*} {n m} (v : Fin m → M)
    (x : M) (r : Fin n → Fin m) :
    Fin.snoc v x ∘ liftRen r = Fin.snoc (v ∘ r) x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [liftRen]

@[simp] theorem realize_rename {M : Type*} (E : M → M → Prop) {n m}
    (p : Formula n) (r : Fin n → Fin m) (v : Fin m → M) :
    Realize E v (rename r p) ↔ Realize E (v ∘ r) p := by
  induction p generalizing m with
  | bot => rfl
  | mem => rfl
  | equal => rfl
  | imp p q hp hq => simp only [rename, Realize, hp, hq]
  | conj p q hp hq => simp only [rename, Realize, hp, hq]
  | disj p q hp hq => simp only [rename, Realize, hp, hq]
  | all p hp => simp only [rename, Realize, hp, snoc_comp_liftRen]
  | ex p hp => simp only [rename, Realize, hp, snoc_comp_liftRen]

@[simp] theorem realize_raise {M : Type*} (E : M → M → Prop) {n}
    (p : Formula n) (v : Fin n → M) (x : M) :
    Realize E (Fin.snoc v x) p.raise ↔ Realize E v p := by
  rw [realize_rename]
  have h : Fin.snoc v x ∘ Fin.castSucc = v := by
    funext i
    simp
  rw [h]

@[simp] theorem realize_instantiate {M : Type*} (E : M → M → Prop) {n}
    (p : Formula (n + 1)) (t : Fin n) (v : Fin n → M) :
    Realize E v (p.instantiate t) ↔ Realize E (Fin.snoc v (v t)) p := by
  rw [instantiate, realize_rename]
  have h : v ∘ Fin.lastCases t id = Fin.snoc v (v t) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [h]

end Formula

abbrev Sentence := Formula 0
abbrev Theory := Set Sentence

/-- Classical first-order natural deduction with equality. Hypotheses may be an
infinite theory, but a derivation is a finite inductive proof. The `allI` and
`exE` rules use a fresh last variable, and shift all assumptions to avoid
capture. We allow finitely many free variables in proofs of closed sentences. -/
inductive Derives : {n : ℕ} → Set (Formula n) → Formula n → Prop where
  | hyp {n} {Γ : Set (Formula n)} {p} : p ∈ Γ → Derives Γ p
  | weaken {n} {Γ Δ : Set (Formula n)} {p} :
      Γ ⊆ Δ → Derives Γ p → Derives Δ p
  | impI {n} {Γ : Set (Formula n)} {p q} :
      Derives (insert p Γ) q → Derives Γ (.imp p q)
  | impE {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ (.imp p q) → Derives Γ p → Derives Γ q
  | botE {n} {Γ : Set (Formula n)} {p} : Derives Γ .bot → Derives Γ p
  | classical {n} {Γ : Set (Formula n)} {p} :
      Derives (insert p.neg Γ) .bot → Derives Γ p
  | conjI {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ p → Derives Γ q → Derives Γ (.conj p q)
  | conjL {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ (.conj p q) → Derives Γ p
  | conjR {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ (.conj p q) → Derives Γ q
  | disjL {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ p → Derives Γ (.disj p q)
  | disjR {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ q → Derives Γ (.disj p q)
  | disjE {n} {Γ : Set (Formula n)} {p q r} :
      Derives Γ (.disj p q) → Derives (insert p Γ) r →
      Derives (insert q Γ) r → Derives Γ r
  | allI {n} {Γ : Set (Formula n)} {p : Formula (n + 1)} :
      Derives (Formula.raise '' Γ) p → Derives Γ (.all p)
  | allE {n} {Γ : Set (Formula n)} {p : Formula (n + 1)} (t : Fin n) :
      Derives Γ (.all p) → Derives Γ (p.instantiate t)
  | exI {n} {Γ : Set (Formula n)} {p : Formula (n + 1)} (t : Fin n) :
      Derives Γ (p.instantiate t) → Derives Γ (.ex p)
  | exE {n} {Γ : Set (Formula n)} {p : Formula (n + 1)} {q : Formula n} :
      Derives Γ (.ex p) → Derives (insert p (Formula.raise '' Γ)) q.raise →
      Derives Γ q
  | eqRefl {n} {Γ : Set (Formula n)} (t : Fin n) : Derives Γ (.equal t t)
  | eqSubst {n} {Γ : Set (Formula n)} {s t : Fin n} (p : Formula (n + 1)) :
      Derives Γ (.equal s t) → Derives Γ (p.instantiate s) →
      Derives Γ (p.instantiate t)
  | rename {n m} {Γ : Set (Formula n)} {p : Formula n} (r : Fin n → Fin m) :
      Derives Γ p → Derives (Formula.rename r '' Γ) (Formula.rename r p)

/-- Sentences are usable as open hypotheses with any finite supply of variables. -/
def Theory.at (T : Theory) (n : ℕ) : Set (Formula n) :=
  Formula.rename Fin.elim0 '' T

/-- Ordinary syntactic consistency: there is no finite natural-deduction proof
of falsity from the theory, with any finite supply of free variables. -/
def Consistent (T : Theory) : Prop := ∀ n, ¬ Derives (T.at n) .bot

/-- A model here is an arbitrary membership structure. This definition places no
external well-foundedness, transitivity, or cardinal assumptions on the model. -/
def Models {M : Type*} (E : M → M → Prop) (T : Theory) : Prop :=
  ∀ p ∈ T, Formula.Realize E Fin.elim0 p

/-- Soundness of the explicitly specified proof calculus. -/
theorem Derives.sound {n} {Γ : Set (Formula n)} {p : Formula n} (h : Derives Γ p)
    {M : Type*} (E : M → M → Prop) (v : Fin n → M)
    (hΓ : ∀ q ∈ Γ, Formula.Realize E v q) : Formula.Realize E v p := by
  induction h with
  | hyp hp => exact hΓ _ hp
  | weaken hsub _ ih => exact ih v (fun q hq => hΓ q (hsub hq))
  | impI _ ih =>
      intro hp
      exact ih v (fun q hq => by
        rcases hq with rfl | hq
        · exact hp
        · exact hΓ _ hq)
  | impE _ _ ih₁ ih₂ => exact ih₁ v hΓ (ih₂ v hΓ)
  | botE _ ih => exact False.elim (ih v hΓ)
  | classical _ ih =>
      by_contra hp
      exact ih v (fun q hq => by
        rcases hq with rfl | hq
        · exact hp
        · exact hΓ _ hq)
  | conjI _ _ ih₁ ih₂ => exact ⟨ih₁ v hΓ, ih₂ v hΓ⟩
  | conjL _ ih => exact (ih v hΓ).1
  | conjR _ ih => exact (ih v hΓ).2
  | disjL _ ih => exact Or.inl (ih v hΓ)
  | disjR _ ih => exact Or.inr (ih v hΓ)
  | disjE _ _ _ ih₁ ih₂ ih₃ =>
      rcases ih₁ v hΓ with hp | hq
      · exact ih₂ v (fun r hr => by
          rcases hr with rfl | hr
          · exact hp
          · exact hΓ _ hr)
      · exact ih₃ v (fun r hr => by
          rcases hr with rfl | hr
          · exact hq
          · exact hΓ _ hr)
  | allI _ ih =>
      intro x
      apply ih (Fin.snoc v x)
      rintro q ⟨r, hr, rfl⟩
      exact (Formula.realize_raise E r v x).2 (hΓ r hr)
  | allE t _ ih =>
      exact (Formula.realize_instantiate E _ t v).2 (ih v hΓ (v t))
  | exI t _ ih =>
      exact ⟨v t, (Formula.realize_instantiate E _ t v).1 (ih v hΓ)⟩
  | exE _ _ ih₁ ih₂ =>
      obtain ⟨x, hx⟩ := ih₁ v hΓ
      apply (Formula.realize_raise E _ v x).1
      apply ih₂ (Fin.snoc v x)
      intro q hq
      rcases hq with rfl | hq
      · exact hx
      · obtain ⟨r, hr, rfl⟩ := hq
        exact (Formula.realize_raise E r v x).2 (hΓ r hr)
  | eqRefl => rfl
  | eqSubst p _ _ ih₁ ih₂ =>
      have he := ih₁ v hΓ
      change v _ = v _ at he
      have hp := ih₂ v hΓ
      rw [Formula.realize_instantiate] at hp
      exact (Formula.realize_instantiate E _ _ _).2 (by simpa only [he] using hp)
  | rename r _ ih =>
      apply (Formula.realize_rename E _ r v).2
      apply ih (v ∘ r)
      intro q hq
      exact (Formula.realize_rename E q r v).1 (hΓ _ ⟨q, hq, rfl⟩)

/-- The final soundness step of the source's metatheoretic argument.  Unlike
`main_consistency`, this helper does not construct any model. -/
theorem consistent_of_model {M : Type*} [Nonempty M] (E : M → M → Prop)
    {T : Theory} (h : Models E T) : Consistent T := by
  intro n d
  let v : Fin n → M := fun _ => Classical.choice ‹Nonempty M›
  apply d.sound E v
  rintro q ⟨r, hr, rfl⟩
  apply (Formula.realize_rename E r Fin.elim0 v).2
  have h₀ : v ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → M) := Subsingleton.elim _ _
  rw [h₀]
  exact h r hr

/-! Finite support for first-order proof translation. -/

namespace Derives

/-- Removing an introduced assumption from a support leaves a subset of the
original context. -/
private theorem drop_subset {α : Type*} {S Γ : Set α} {p : α}
    (h : S ⊆ insert p Γ) : S \ {p} ⊆ Γ := by
  rintro q ⟨hq, hne⟩
  rcases h hq with heq | hq'
  · exact (hne heq).elim
  · exact hq'

private theorem subset_insert_drop {α : Type*} (S : Set α) (p : α) :
    S ⊆ insert p (S \ {p}) := by
  intro q hq
  by_cases hp : q = p
  · exact Or.inl hp
  · exact Or.inr ⟨hq, hp⟩

/-- Every natural-deduction proof uses only finitely many assumptions, even
though its context is allowed to be an arbitrary set. This statement covers
both variable renaming and the fresh-variable quantifier rules. -/
theorem finite_support {n} {Γ : Set (Formula n)} {p : Formula n} (h : Derives Γ p) :
    ∃ Δ : Set (Formula n), Δ.Finite ∧ Δ ⊆ Γ ∧ Derives Δ p := by
  induction h with
  | hyp hp =>
      exact ⟨{_}, Set.finite_singleton _, Set.singleton_subset_iff.mpr hp,
        Derives.hyp (Set.mem_singleton _)⟩
  | weaken hsub _ ih =>
      obtain ⟨Δ, hf, hΔ, hd⟩ := ih
      exact ⟨Δ, hf, hΔ.trans hsub, hd⟩
  | @impI n Γ p q _ ih =>
      obtain ⟨Δ, hf, hΔ, hd⟩ := ih
      exact ⟨Δ \ {p}, hf.sdiff, drop_subset hΔ,
        Derives.impI (hd.weaken (subset_insert_drop Δ p))⟩
  | impE _ _ ih₁ ih₂ =>
      obtain ⟨Δ₁, hf₁, hΔ₁, hd₁⟩ := ih₁
      obtain ⟨Δ₂, hf₂, hΔ₂, hd₂⟩ := ih₂
      exact ⟨Δ₁ ∪ Δ₂, hf₁.union hf₂, Set.union_subset hΔ₁ hΔ₂,
        Derives.impE (hd₁.weaken Set.subset_union_left)
          (hd₂.weaken Set.subset_union_right)⟩
  | botE _ ih =>
      obtain ⟨Δ, hf, hΔ, hd⟩ := ih
      exact ⟨Δ, hf, hΔ, hd.botE⟩
  | @classical n Γ p _ ih =>
      obtain ⟨Δ, hf, hΔ, hd⟩ := ih
      exact ⟨Δ \ {p.neg}, hf.sdiff, drop_subset hΔ,
        Derives.classical (hd.weaken (subset_insert_drop Δ p.neg))⟩
  | conjI _ _ ih₁ ih₂ =>
      obtain ⟨Δ₁, hf₁, hΔ₁, hd₁⟩ := ih₁
      obtain ⟨Δ₂, hf₂, hΔ₂, hd₂⟩ := ih₂
      exact ⟨Δ₁ ∪ Δ₂, hf₁.union hf₂, Set.union_subset hΔ₁ hΔ₂,
        Derives.conjI (hd₁.weaken Set.subset_union_left)
          (hd₂.weaken Set.subset_union_right)⟩
  | conjL _ ih =>
      obtain ⟨Δ, hf, hΔ, hd⟩ := ih
      exact ⟨Δ, hf, hΔ, hd.conjL⟩
  | conjR _ ih =>
      obtain ⟨Δ, hf, hΔ, hd⟩ := ih
      exact ⟨Δ, hf, hΔ, hd.conjR⟩
  | disjL _ ih =>
      obtain ⟨Δ, hf, hΔ, hd⟩ := ih
      exact ⟨Δ, hf, hΔ, hd.disjL⟩
  | disjR _ ih =>
      obtain ⟨Δ, hf, hΔ, hd⟩ := ih
      exact ⟨Δ, hf, hΔ, hd.disjR⟩
  | @disjE n Γ p q r _ _ _ ih₁ ih₂ ih₃ =>
      obtain ⟨Δ₁, hf₁, hΔ₁, hd₁⟩ := ih₁
      obtain ⟨Δ₂, hf₂, hΔ₂, hd₂⟩ := ih₂
      obtain ⟨Δ₃, hf₃, hΔ₃, hd₃⟩ := ih₃
      let Δ := Δ₁ ∪ ((Δ₂ \ {p}) ∪ (Δ₃ \ {q}))
      have h₂ : Δ₂ \ {p} ⊆ Δ :=
        Set.subset_union_left.trans Set.subset_union_right
      have h₃ : Δ₃ \ {q} ⊆ Δ :=
        Set.subset_union_right.trans Set.subset_union_right
      refine ⟨Δ, hf₁.union (hf₂.sdiff.union hf₃.sdiff),
        Set.union_subset hΔ₁ (Set.union_subset (drop_subset hΔ₂) (drop_subset hΔ₃)), ?_⟩
      apply Derives.disjE (hd₁.weaken Set.subset_union_left)
      · exact hd₂.weaken ((subset_insert_drop Δ₂ p).trans (Set.insert_subset_insert h₂))
      · exact hd₃.weaken ((subset_insert_drop Δ₃ q).trans (Set.insert_subset_insert h₃))
  | allI _ ih =>
      obtain ⟨Δ, hf, hΔ, hd⟩ := ih
      obtain ⟨D, hD, hDf, heq⟩ := hf.exists_subset_finite_image_eq hΔ
      refine ⟨D, hDf, hD, Derives.allI ?_⟩
      rwa [heq]
  | allE t _ ih =>
      obtain ⟨Δ, hf, hΔ, hd⟩ := ih
      exact ⟨Δ, hf, hΔ, Derives.allE t hd⟩
  | exI t _ ih =>
      obtain ⟨Δ, hf, hΔ, hd⟩ := ih
      exact ⟨Δ, hf, hΔ, Derives.exI t hd⟩
  | @exE n Γ p q _ _ ih₁ ih₂ =>
      obtain ⟨Δ₁, hf₁, hΔ₁, hd₁⟩ := ih₁
      obtain ⟨Δ₂, hf₂, hΔ₂, hd₂⟩ := ih₂
      obtain ⟨D, hD, hDf, heq⟩ :=
        (show (Δ₂ \ {p}).Finite from hf₂.sdiff).exists_subset_finite_image_eq (drop_subset hΔ₂)
      refine ⟨Δ₁ ∪ D, hf₁.union hDf, Set.union_subset hΔ₁ hD, ?_⟩
      apply Derives.exE (hd₁.weaken Set.subset_union_left)
      apply Derives.weaken ?_ hd₂
      apply (subset_insert_drop Δ₂ p).trans
      apply Set.insert_subset_insert
      rw [← heq]
      exact Set.image_mono Set.subset_union_right
  | eqRefl t =>
      exact ⟨∅, Set.finite_empty, Set.empty_subset _, Derives.eqRefl t⟩
  | eqSubst p _ _ ih₁ ih₂ =>
      obtain ⟨Δ₁, hf₁, hΔ₁, hd₁⟩ := ih₁
      obtain ⟨Δ₂, hf₂, hΔ₂, hd₂⟩ := ih₂
      exact ⟨Δ₁ ∪ Δ₂, hf₁.union hf₂, Set.union_subset hΔ₁ hΔ₂,
        Derives.eqSubst p (hd₁.weaken Set.subset_union_left)
          (hd₂.weaken Set.subset_union_right)⟩
  | rename r _ ih =>
      obtain ⟨Δ, hf, hΔ, hd⟩ := ih
      exact ⟨Formula.rename r '' Δ, hf.image _, Set.image_mono hΔ,
        Derives.rename r hd⟩

end Derives

/-- Restricting the axioms of a consistent theory preserves consistency. -/
theorem Consistent.mono {T S : Theory} (h : Consistent T) (hST : S ⊆ T) :
    Consistent S := by
  intro n hd
  apply h n
  exact hd.weaken (Set.image_mono hST)

/-- A finite contradiction from a theory already follows from a finite
subtheory. This formulates the finite-axiom step needed by the source's
proof-translation alternative, without assuming that translation exists. -/
theorem consistent_iff_finite {T : Theory} :
    Consistent T ↔ ∀ S : Theory, S.Finite → S ⊆ T → Consistent S := by
  constructor
  · intro h S _ hST
    exact h.mono hST
  · intro h n hd
    obtain ⟨Δ, hf, hΔ, hd'⟩ := hd.finite_support
    obtain ⟨S, hST, hSf, heq⟩ := hf.exists_subset_finite_image_eq hΔ
    apply h S hSf hST n
    simpa only [Theory.at, heq] using hd'

-- The set-theoretic sentences are defined below, with only first-order binders.
end PartitionConsistency

end OAI

end

/- OAI.SetTheory.PartitionConsistency.Logic.SetLanguage · OpenAI, Apache-2.0. Adapted for Lean modules and this package. -/
section

namespace OAI

namespace PartitionConsistency
namespace SetLanguage
open Formula

/-! All abbreviations in this namespace expand to formulas of the pure language
of equality and membership. Functions are sets of Kuratowski pairs *inside the
structure*. In particular, no quantification over external Lean functions is
used in PP, Choice, or ordinal-indexed Choice. -/

/-- `a ⊆ b`. -/
def subset {n} (a b : Fin n) : Formula n :=
  rename ![a, b] (Formula.all ((Formula.mem 2 0).imp (Formula.mem 2 1)) : Formula 2)

/-- `a = ∅`. -/
def empty {n} (a : Fin n) : Formula n :=
  rename ![a] (Formula.all (Formula.mem 1 0).neg : Formula 1)

/-- `a ≠ ∅`, stated as existence of a member. -/
def nonempty {n} (a : Fin n) : Formula n :=
  rename ![a] (Formula.ex (Formula.mem 1 0) : Formula 1)

/-- `p = {x,y}`. -/
def unorderedPair {n} (p x y : Fin n) : Formula n :=
  rename ![p, x, y]
    (Formula.all ((Formula.mem 3 0).iff ((Formula.equal 3 1).disj (Formula.equal 3 2))) : Formula 3)

/-- `b = a ∪ {a}`. -/
def successor {n} (b a : Fin n) : Formula n :=
  rename ![b, a]
    (Formula.all ((Formula.mem 2 0).iff ((Formula.mem 2 1).disj (Formula.equal 2 1))) : Formula 2)

/-- Kuratowski ordered pair: `p = {{x},{x,y}}`. -/
def orderedPair {n} (p x y : Fin n) : Formula n :=
  rename ![p, x, y]
    (Formula.ex (Formula.ex ((unorderedPair 3 1 1).conj
      ((unorderedPair 4 1 2).conj (unorderedPair 0 3 4)))) : Formula 3)

/-- The internal graph relation `⟨x,y⟩ ∈ f`. -/
def edge {n} (f x y : Fin n) : Formula n :=
  rename ![f, x, y]
    (Formula.ex ((Formula.mem 3 0).conj (orderedPair 3 1 2)) : Formula 3)

/-- `f` is a set graph of a function whose domain is exactly `d`.
The first conjunct excludes non-pairs and graph entries outside the domain;
the second conjunct asserts totality and single-valuedness. -/
def functionOn {n} (f d : Fin n) : Formula n :=
  rename ![f, d]
    ((Formula.all ((Formula.mem 2 0).imp
        (Formula.ex (Formula.ex ((Formula.mem 3 1).conj (orderedPair 2 3 4)))))).conj
      (Formula.all ((Formula.mem 2 1).imp
        (Formula.ex ((edge 0 2 3).conj (Formula.all ((edge 0 2 4).imp (Formula.equal 4 3))))))) : Formula 2)

/-- Internal set function `f : d → r`. -/
def mapsTo {n} (f d r : Fin n) : Formula n :=
  rename ![f, d, r]
    ((functionOn 0 1).conj
      (Formula.all (Formula.all ((Formula.mem 3 1).imp ((edge 0 3 4).imp (Formula.mem 4 2))))) : Formula 3)

/-- Internal set surjection `f : d ↠ r`. -/
def surjection {n} (f d r : Fin n) : Formula n :=
  rename ![f, d, r]
    ((mapsTo 0 1 2).conj
      (Formula.all ((Formula.mem 3 2).imp (Formula.ex ((Formula.mem 4 1).conj (edge 0 4 3))))) : Formula 3)

/-- Internal set injection `f : d ↪ r`. -/
def injection {n} (f d r : Fin n) : Formula n :=
  rename ![f, d, r]
    ((mapsTo 0 1 2).conj
      (Formula.all (Formula.all (.all
        ((Formula.mem 3 1).imp ((Formula.mem 4 1).imp
          (((edge 0 3 5).conj (edge 0 4 5)).imp (Formula.equal 3 4))))))) : Formula 3)

/-- Transitivity of a set (not transitivity of the external structure). -/
def transitiveSet {n} (a : Fin n) : Formula n :=
  rename ![a]
    (Formula.all (Formula.all ((Formula.mem 1 0).imp ((Formula.mem 2 1).imp (Formula.mem 2 0)))) : Formula 1)

/-- Membership is an internal strict linear order on `a`. -/
def membershipLinear {n} (a : Fin n) : Formula n :=
  rename ![a]
    ((Formula.all ((Formula.mem 1 0).imp (Formula.mem 1 1).neg)).conj
      ((Formula.all (Formula.all (Formula.all ((Formula.mem 1 0).imp ((Formula.mem 2 0).imp ((Formula.mem 3 0).imp
        (((Formula.mem 1 2).conj (Formula.mem 2 3)).imp (Formula.mem 1 3)))))))).conj
        (Formula.all (Formula.all ((Formula.mem 1 0).imp ((Formula.mem 2 0).imp
          ((Formula.equal 1 2).disj ((Formula.mem 1 2).disj (Formula.mem 2 1)))))))) : Formula 1)

/-- Every nonempty internal subset of `a` has a membership-minimal element.
This does NOT assert external well-foundedness of the relation. -/
def membershipWellFounded {n} (a : Fin n) : Formula n :=
  rename ![a]
    (Formula.all (((subset 1 0).conj (nonempty 1)).imp
      (Formula.ex ((Formula.mem 2 1).conj (Formula.all ((Formula.mem 3 1).imp (Formula.mem 3 2).neg))))) : Formula 1)

/-- A von Neumann ordinal: a transitive set internally wellordered by membership. -/
def ordinal {n} (a : Fin n) : Formula n :=
  (transitiveSet a).conj ((membershipLinear a).conj (membershipWellFounded a))

/-- A choice function on the set `A` of nonempty sets. -/
def choiceOn {n} (c A : Fin n) : Formula n :=
  rename ![c, A]
    ((functionOn 0 1).conj
      (Formula.all ((Formula.mem 2 1).imp (Formula.ex ((edge 0 2 3).conj (Formula.mem 3 2))))) : Formula 2)

/-- A graph `F` coding a family of nonempty sets indexed by ordinal `η`. -/
def nonemptyFamily {n} (F η : Fin n) : Formula n :=
  rename ![F, η]
    ((functionOn 0 1).conj
      (Formula.all (Formula.all ((Formula.mem 2 1).imp ((edge 0 2 3).imp (nonempty 3))))) : Formula 2)

/-- `c(ξ) ∈ F(ξ)` for every `ξ ∈ η`, with `c` an internal function. -/
def choiceForFamily {n} (c η F : Fin n) : Formula n :=
  rename ![c, η, F]
    ((functionOn 0 1).conj
      (Formula.all (Formula.all ((Formula.mem 3 1).imp ((edge 2 3 4).imp
        (Formula.ex ((edge 0 3 5).conj (Formula.mem 5 4))))))) : Formula 3)

/-- The Partition Principle. The reverse injection is not required to be a
section of the original surjection. Both `X` and `Y` range over all sets. -/
def PP : Sentence :=
  Formula.all (Formula.all ((Formula.ex (surjection 2 0 1)).imp (Formula.ex (injection 2 1 0))))

/-- Ordinary Choice for every set of nonempty sets. -/
def AC : Sentence :=
  Formula.all ((Formula.all ((Formula.mem 1 0).imp (nonempty 1))).imp (Formula.ex (choiceOn 1 0)))

/-- Choice for every ordinal-indexed family of nonempty sets, including ordinals
which may fail to be well founded from outside a model. -/
def ACwo : Sentence :=
  Formula.all ((ordinal 0).imp
    (Formula.all ((nonemptyFamily 1 0).imp (Formula.ex (choiceForFamily 2 0 1)))))

/-! Full pure-set ZF, not a finite fragment and not ZFA. -/

def extensionality : Sentence :=
  Formula.all (Formula.all ((Formula.all ((Formula.mem 2 0).iff (Formula.mem 2 1))).imp (Formula.equal 0 1)))

def emptySet : Sentence := Formula.ex (empty 0)

def pairing : Sentence := Formula.all (Formula.all (Formula.ex (unorderedPair 2 0 1)))

def union : Sentence :=
  Formula.all (Formula.ex (Formula.all ((Formula.mem 2 1).iff (Formula.ex ((Formula.mem 3 0).conj (Formula.mem 2 3))))))

def powerSet : Sentence := Formula.all (Formula.ex (Formula.all ((Formula.mem 2 1).iff (subset 2 0))))

def infinity : Sentence :=
  Formula.ex ((Formula.ex ((Formula.mem 1 0).conj (empty 1))).conj
    (Formula.all ((Formula.mem 1 0).imp (Formula.ex ((Formula.mem 2 0).conj (successor 2 1))))))

def foundation : Sentence :=
  Formula.all ((nonempty 0).imp
    (Formula.ex ((Formula.mem 1 0).conj (Formula.all ((Formula.mem 2 1).imp (Formula.mem 2 0).neg)))))

/-- The instance of Separation for an entirely arbitrary formula `p(params,x)`.
All parameters are universally closed. Neither the quantifier complexity of
`p` nor the number of parameters is bounded. -/
def separation {n} (p : Formula (n + 1)) : Sentence :=
  let A : Fin (n + 3) := (Fin.last n).castSucc.castSucc
  let B : Fin (n + 3) := (Fin.last (n + 1)).castSucc
  let x : Fin (n + 3) := Fin.last (n + 2)
  let r : Fin (n + 1) → Fin (n + 3) :=
    Fin.lastCases x (fun i => i.castSucc.castSucc.castSucc)
  close (Formula.all (Formula.ex (Formula.all ((Formula.mem x B).iff ((Formula.mem x A).conj (rename r p))))))

/-- Substitution into a binary formula with `n` additional parameters. -/
def relation {n m} (p : Formula (n + 2)) (params : Fin n → Fin m) (x y : Fin m) :
    Formula m :=
  rename (Fin.lastCases y (Fin.lastCases x params)) p

/-- The instance of Replacement for an entirely arbitrary formula
`p(params,x,y)`: if it is single-valued and total on `A`, its image is a set.
As with Separation, the parameters are all universally closed. -/
def replacement {n} (p : Formula (n + 2)) : Sentence :=
  let unique : Formula (n + 3) :=
    Formula.all ((relation p (fun i => i.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 3))).imp
      (Formula.equal (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc))
  let totalFunctional : Formula (n + 1) :=
    Formula.all ((Formula.mem (Fin.last (n + 1)) (Fin.last n).castSucc).imp
      (Formula.ex ((relation p (fun i => i.castSucc.castSucc.castSucc)
        (Fin.last (n + 1)).castSucc (Fin.last (n + 2))).conj unique)))
  let image : Formula (n + 1) :=
    Formula.ex (Formula.all ((Formula.mem (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc).iff
      (Formula.ex ((Formula.mem (Fin.last (n + 3)) (Fin.last n).castSucc.castSucc.castSucc).conj
        (relation p (fun i => i.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc)))))
  close (Formula.all (totalFunctional.imp image))

/-- Exactly the axioms and all schema instances of pure first-order ZF. -/
inductive IsZFAxiom : Sentence → Prop where
  | extensionality : IsZFAxiom extensionality
  | emptySet : IsZFAxiom emptySet
  | pairing : IsZFAxiom pairing
  | union : IsZFAxiom union
  | powerSet : IsZFAxiom powerSet
  | infinity : IsZFAxiom infinity
  | foundation : IsZFAxiom foundation
  | separation {n} (p : Formula (n + 1)) : IsZFAxiom (separation p)
  | replacement {n} (p : Formula (n + 2)) : IsZFAxiom (replacement p)

/-- Zermelo–Fraenkel set theory, without Choice. -/
def ZF : Theory := {p | IsZFAxiom p}

/-- The exact theory in target `thm:main-consistency`. -/
def targetTheory : Theory := ZF ∪ {PP, ACwo, AC.neg}

end SetLanguage
end PartitionConsistency

end OAI

end

/- HomogeneousInputs · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The homogeneous-image hypotheses in the partition-principle model

The October 7 AC ZOO report uses a nonempty generator with ordinal-product
presentations and homogeneous non-well-orderable images. This module states
those hypotheses in the same first-order membership language as the original
OpenAI model and packages the existing presentation and image theorems into a
single forced sentence. The finite-basis deduction inside ZF is separate.
-/

namespace OAI.PartitionConsistency

namespace SetLanguage

open Formula

/- OpenAI, ClassFibers.lean, Apache-2.0. Excerpt for this project. -/


/-- A set is wellorderable exactly when it embeds in some ordinal. Both
quantified witnesses are internal sets; the injection is an internal graph. -/
def wellorderableFormula : Formula 1 :=
  .ex ((ordinal 1).conj (.ex (injection 2 0 1)))

def wellorderable {n} (a : Fin n) : Formula n :=
  Formula.rename ![a] wellorderableFormula



/-- `z` is an ordered pair whose entries belong to `a` and `b`. -/
def productMember {n : ℕ} (a b z : Fin n) : Formula n :=
  rename ![a, b, z] (.ex (.ex (((Formula.mem 3 0).conj (.mem 4 1)).conj
    (orderedPair 2 3 4))) : Formula 3)

/-- Every member of `c`, and only a member of `c`, is a pair from `a` and `b`. -/
def cartesian {n : ℕ} (c a b : Fin n) : Formula n :=
  rename ![c, a, b] (.all ((Formula.mem 3 0).iff (productMember 1 2 3)) : Formula 3)

/-- Every nonempty set is an image of the product of the generator and an ordinal. -/
def ordinalProductImages : Formula 1 :=
  .all ((nonempty 1).imp (.ex ((ordinal 2).conj
    (.ex ((cartesian 3 0 2).conj (.ex (surjection 4 3 1)))))))

/-- A non-well-orderable image of the generator is bijective with it. -/
def homogeneousImages : Formula 1 :=
  .all (.all (((surjection 2 0 1).conj (wellorderable 1).neg).imp
    (.ex ((surjection 3 0 1).conj (injection 3 0 1)))))

/-- The two generator properties used alongside the original theory's `ACwo`. -/
def homogeneousGenerator : Sentence :=
  .ex ((nonempty 0).conj (ordinalProductImages.conj homogeneousImages))

end SetLanguage

end OAI.PartitionConsistency

end

/- OAI.SetTheory.PartitionConsistency.Forcing.ForcingQuotient · OpenAI, Apache-2.0. Adapted for Lean modules and this package. -/
section

namespace OAI

namespace PartitionConsistency
/-! External generic filters and the name-quotient truth lemma.
These results do not supply the internal symmetric system or its ZF axioms.
They work on a set of name codes with specified atomic forcing relations. -/
namespace ForcingQuotient

/-- Stronger conditions are smaller. -/
def Dense {P : Type*} [Preorder P] (D : Set P) : Prop :=
  ∀ p, ∃ q, q ≤ p ∧ q ∈ D

/-- A forcing filter is an order ideal for the opposite order. -/
abbrev GenericFilter (P : Type*) [Preorder P] := Order.Ideal (OrderDual P)

/-- Countably many dense sets can be met through any given condition. This is
Mathlib's Rasiowa–Sikorski lemma with the forcing order convention. -/
theorem exists_generic_through {P I : Type*} [Preorder P] [Countable I]
    (D : I → Set P) (dense : ∀ i, Dense (D i)) (p : P) :
    ∃ G : GenericFilter P, p ∈ G ∧ ∀ i, ∃ q, q ∈ G ∧ q ∈ D i := by
  let _ : Encodable I := Encodable.ofCountable I
  let D' : I → Order.Cofinal (OrderDual P) := fun i =>
    ⟨D i, fun q => by
      obtain ⟨r, hrq, hrD⟩ := dense i q
      exact ⟨r, hrD, hrq⟩⟩
  refine ⟨Order.idealOfCofinals (P := OrderDual P) p D', Order.mem_idealOfCofinals (P := OrderDual P) p D', ?_⟩
  intro i
  obtain ⟨q, hD, hG⟩ := Order.cofinal_meets_idealOfCofinals (P := OrderDual P) p D' i
  exact ⟨q, hG, hD⟩

variable {P : Type*} [Preorder P]

/-- Conditions have a common strengthening. -/
def Compatible (p q : P) : Prop := ∃ r, r ≤ p ∧ r ≤ q

/-- A below-`p` dense set, padded by conditions incompatible with `p`, is dense
in the whole poset. This is how existential local witnesses are obtained
from an external generic filter. -/
theorem dense_local_or_incompatible (p : P) (D : Set P)
    (hD : ∀ q, q ≤ p → ∃ r, r ≤ q ∧ r ∈ D) :
    Dense {q | q ∈ D ∨ ¬ Compatible q p} := by
  intro q
  by_cases h : Compatible q p
  · obtain ⟨r, hrq, hrp⟩ := h
    obtain ⟨s, hsr, hsD⟩ := hD r hrp
    exact ⟨s, hsr.trans hrq, Or.inl hsD⟩
  · exact ⟨q, le_rfl, Or.inr h⟩

theorem compatible_of_mem (G : GenericFilter P) {p q : P}
    (hp : p ∈ G) (hq : q ∈ G) : Compatible p q := by
  obtain ⟨r, _, hrp, hrq⟩ := G.directed _ hp _ hq
  exact ⟨r, hrp, hrq⟩

/-- Atomic forcing laws on a set of name codes. These are only the equality,
substitution and monotonicity laws; this structure contains no ZF axioms,
Choice or Partition Principle assertions. -/
structure AtomicData (P N : Type*) [Preorder P] where
  EqF : P → N → N → Prop
  MemF : P → N → N → Prop
  eq_mono {p q a b} : q ≤ p → EqF p a b → EqF q a b
  mem_mono {p q a b} : q ≤ p → MemF p a b → MemF q a b
  eq_refl (p a) : EqF p a a
  eq_symm {p a b} : EqF p a b → EqF p b a
  eq_trans {p a b c} : EqF p a b → EqF p b c → EqF p a c
  mem_congr {p a a' b b'} : EqF p a a' → EqF p b b' →
    (MemF p a b ↔ MemF p a' b')

namespace AtomicData
variable {N : Type*} (A : AtomicData P N) (G : GenericFilter P)

/-- Equality of codes after adjoining the generic filter. -/
def EqG (a b : N) : Prop := ∃ p, p ∈ G ∧ A.EqF p a b

/-- Membership before descent to equivalence classes. -/
def MemG (a b : N) : Prop := ∃ p, p ∈ G ∧ A.MemF p a b

theorem eqG_refl (a : N) : A.EqG G a a := by
  obtain ⟨p, hp⟩ := G.nonempty
  exact ⟨p, hp, A.eq_refl p a⟩

theorem eqG_symm {a b : N} (h : A.EqG G a b) : A.EqG G b a := by
  obtain ⟨p, hp, hab⟩ := h
  exact ⟨p, hp, A.eq_symm hab⟩

theorem eqG_trans {a b c : N} (h : A.EqG G a b) (k : A.EqG G b c) :
    A.EqG G a c := by
  obtain ⟨p, hp, hab⟩ := h
  obtain ⟨q, hq, hbc⟩ := k
  obtain ⟨r, hr, hrp, hrq⟩ := G.directed _ hp _ hq
  exact ⟨r, hr, A.eq_trans (A.eq_mono hrp hab) (A.eq_mono hrq hbc)⟩

/-- The setoid of internal name codes; no recursion on membership is used. -/
def nameSetoid : Setoid N where
  r := A.EqG G
  iseqv := ⟨A.eqG_refl G, A.eqG_symm G, A.eqG_trans G⟩

theorem memG_transport {a a' b b' : N} (ha : A.EqG G a a')
    (hb : A.EqG G b b') (hm : A.MemG G a b) : A.MemG G a' b' := by
  obtain ⟨p, hp, haa⟩ := ha
  obtain ⟨q, hq, hbb⟩ := hb
  obtain ⟨r, hr, hab⟩ := hm
  obtain ⟨s, hs, hsp, hsq⟩ := G.directed _ hp _ hq
  obtain ⟨t, ht, hts, htr⟩ := G.directed _ hs _ hr
  refine ⟨t, ht, (A.mem_congr ?_ ?_).1 (A.mem_mono htr hab)⟩
  · exact A.eq_mono (@le_trans P _ t s p hts hsp) haa
  · exact A.eq_mono (@le_trans P _ t s q hts hsq) hbb

theorem memG_congr {a a' b b' : N} (ha : A.EqG G a a') (hb : A.EqG G b b') :
    A.MemG G a b ↔ A.MemG G a' b' :=
  ⟨A.memG_transport G ha hb,
    A.memG_transport G (A.eqG_symm G ha) (A.eqG_symm G hb)⟩

/-- The domain of the extension is a quotient of a set of internal name codes. -/
abbrev Extension := Quotient (A.nameSetoid G)

def nameClass (a : N) : A.Extension G := Quotient.mk _ a

/-- Membership on the quotient is independent of both representatives. -/
def Membership (x y : A.Extension G) : Prop :=
  Quotient.liftOn₂ x y (A.MemG G)
    (fun _ _ _ _ ha hb => propext (A.memG_congr G ha hb))

@[simp] theorem nameClass_eq_iff (a b : N) :
    A.nameClass G a = A.nameClass G b ↔ A.EqG G a b := Quotient.eq

@[simp] theorem membership_nameClass (a b : N) :
    A.Membership G (A.nameClass G a) (A.nameClass G b) ↔ A.MemG G a b := Iff.rfl

end AtomicData

/-- A basis of classical first-order syntax, with last-variable binders.
All formulas in the target language translate to this basis. -/
inductive BasicFormula : ℕ → Type where
  | bot {n} : BasicFormula n
  | mem {n} (x y : Fin n) : BasicFormula n
  | equal {n} (x y : Fin n) : BasicFormula n
  | conj {n} (p q : BasicFormula n) : BasicFormula n
  | neg {n} (p : BasicFormula n) : BasicFormula n
  | ex {n} (p : BasicFormula (n + 1)) : BasicFormula n
  deriving Countable

namespace BasicFormula

def Realize {M : Type*} (E : M → M → Prop) {n} (v : Fin n → M) : BasicFormula n → Prop
  | .bot => False
  | .mem x y => E (v x) (v y)
  | .equal x y => v x = v y
  | .conj p q => Realize E v p ∧ Realize E v q
  | .neg p => ¬ Realize E v p
  | .ex p => ∃ x : M, Realize E (Fin.snoc v x) p

end BasicFormula

namespace AtomicData
variable {N : Type*} (A : AtomicData P N)

/-- Formula-by-formula forcing: existential forcing is local density, NOT a
maximum principle or selection of a single global witness name. -/
def Force (A : AtomicData P N) {n} (v : Fin n → N) (p : P) : BasicFormula n → Prop
  | .bot => False
  | .mem x y => A.MemF p (v x) (v y)
  | .equal x y => A.EqF p (v x) (v y)
  | .conj φ ψ => A.Force v p φ ∧ A.Force v p ψ
  | .neg φ => ∀ q, q ≤ p → ¬ A.Force v q φ
  | .ex φ => ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ x : N, A.Force (Fin.snoc v x) r φ

theorem force_mono {n} (φ : BasicFormula n) (v : Fin n → N) {p q : P}
    (hqp : q ≤ p) (h : A.Force v p φ) : A.Force v q φ := by
  induction φ with
  | bot => exact h
  | mem => exact A.mem_mono hqp h
  | equal => exact A.eq_mono hqp h
  | conj φ ψ hφ hψ => exact ⟨hφ v h.1, hψ v h.2⟩
  | neg φ _ => exact fun r hr => h r (hr.trans hqp)
  | ex φ _ => exact fun r hr => h r (hr.trans hqp)

/-- Conditions deciding the fixed standard formula at a fixed tuple of names. -/
def decisions {n} (φ : BasicFormula n) (v : Fin n → N) : Set P :=
  {p | A.Force v p φ ∨ A.Force v p (.neg φ)}

theorem decisions_dense {n} (φ : BasicFormula n) (v : Fin n → N) :
    Dense (A.decisions φ v) := by
  intro p
  by_cases h : ∃ q, q ≤ p ∧ A.Force v q φ
  · obtain ⟨q, hqp, hq⟩ := h
    exact ⟨q, hqp, Or.inl hq⟩
  · refine ⟨p, le_rfl, Or.inr ?_⟩
    intro q hqp hq
    exact h ⟨q, hqp, hq⟩

/-- Local existential witnesses, together with conditions which force that
there are no witnesses. A generic must meet this uniformly dense set. -/
def witnesses {n} (φ : BasicFormula (n + 1)) (v : Fin n → N) : Set P :=
  {p | (∃ x, A.Force (Fin.snoc v x) p φ) ∨ A.Force v p (.neg (.ex φ))}

theorem witnesses_dense {n} (φ : BasicFormula (n + 1)) (v : Fin n → N) :
    Dense (A.witnesses φ v) := by
  intro p
  by_cases h : ∃ q, q ≤ p ∧ ∃ x, A.Force (Fin.snoc v x) q φ
  · obtain ⟨q, hqp, hq⟩ := h
    exact ⟨q, hqp, Or.inl hq⟩
  · refine ⟨p, le_rfl, Or.inr ?_⟩
    intro q hqp hq
    obtain ⟨r, hrq, hr⟩ := hq q le_rfl
    exact h ⟨r, hrq.trans hqp, hr⟩

/-- All the dense sets needed for the external induction on standard formulas.
Because each formula has finitely many free variables, the requests are
countable whenever the set of name codes is countable. -/
abbrev Request (N : Type*) :=
  (Σ n, BasicFormula n × (Fin n → N)) ⊕ (Σ n, BasicFormula (n + 1) × (Fin n → N))

def requestSet : Request N → Set P
  | .inl ⟨_, φ, v⟩ => A.decisions φ v
  | .inr ⟨_, φ, v⟩ => A.witnesses φ v

theorem requestSet_dense (i : Request N) : Dense (A.requestSet i) := by
  rcases i with ⟨n, φ, v⟩ | ⟨n, φ, v⟩
  · exact A.decisions_dense φ v
  · exact A.witnesses_dense φ v

/-- A filter meets the decision and local-witness dense sets for each fixed
standard formula and tuple. This property is constructed below; it is not a
truth lemma or an assumption that any set-theoretic axiom is forced. -/
def IsGeneric (G : GenericFilter P) : Prop :=
  (∀ n (φ : BasicFormula n) (v : Fin n → N),
    ∃ p, p ∈ G ∧ p ∈ A.decisions φ v) ∧
  (∀ n (φ : BasicFormula (n + 1)) (v : Fin n → N),
    ∃ p, p ∈ G ∧ p ∈ A.witnesses φ v)

/-- Choose a filter through a prescribed condition, meeting any specified
countable family of dense sets as well as every standard formula request. -/
theorem exists_generic [Countable N] {I : Type*} [Countable I]
    (D : I → Set P) (hD : ∀ i, Dense (D i)) (p : P) :
    ∃ G : GenericFilter P, p ∈ G ∧ (∀ i, ∃ q, q ∈ G ∧ q ∈ D i) ∧ A.IsGeneric G := by
  let D' : I ⊕ Request N → Set P := Sum.elim D A.requestSet
  have dense' : ∀ i, Dense (D' i) := by
    intro i
    cases i with
    | inl i => exact hD i
    | inr i => exact A.requestSet_dense i
  obtain ⟨G, hp, hG⟩ := exists_generic_through D' dense' p
  refine ⟨G, hp, (fun i => hG (.inl i)), ?_, ?_⟩
  · intro n φ v
    exact hG (.inr (.inl ⟨n, φ, v⟩))
  · intro n φ v
    exact hG (.inr (.inr ⟨n, φ, v⟩))

/-- Truth in the quotient of names. The proof is an external induction on the
finite formula, never on the membership relation or rank of a name code.
Existential witnesses are obtained locally, without a maximum principle. -/
theorem truth (G : GenericFilter P) (hG : A.IsGeneric G)
    {n} (φ : BasicFormula n) (v : Fin n → N) :
    BasicFormula.Realize (A.Membership G) (A.nameClass G ∘ v) φ ↔
      ∃ p, p ∈ G ∧ A.Force v p φ := by
  induction φ with
  | bot => simp [BasicFormula.Realize, Force]
  | mem x y => rfl
  | equal x y => exact A.nameClass_eq_iff G (v x) (v y)
  | conj φ ψ hφ hψ =>
      change (_ ∧ _) ↔ _
      rw [hφ v, hψ v]
      constructor
      · rintro ⟨⟨p, hp, hpφ⟩, ⟨q, hq, hqψ⟩⟩
        obtain ⟨r, hr, hrp, hrq⟩ := G.directed _ hp _ hq
        exact ⟨r, hr, A.force_mono φ v hrp hpφ, A.force_mono ψ v hrq hqψ⟩
      · rintro ⟨p, hp, hpφ, hpψ⟩
        exact ⟨⟨p, hp, hpφ⟩, ⟨p, hp, hpψ⟩⟩
  | neg φ hφ =>
      change (¬ _) ↔ _
      rw [hφ v]
      constructor
      · intro hn
        obtain ⟨p, hp, hdec⟩ := hG.1 _ φ v
        rcases hdec with hpos | hneg
        · exact (hn ⟨p, hp, hpos⟩).elim
        · exact ⟨p, hp, hneg⟩
      · rintro ⟨p, hp, hneg⟩ ⟨q, hq, hpos⟩
        obtain ⟨r, _, hrp, hrq⟩ := G.directed _ hp _ hq
        exact hneg r hrp (A.force_mono φ v hrq hpos)
  | ex φ hφ =>
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨a, rfl⟩ := Quotient.exists_rep x
        have hx' : BasicFormula.Realize (A.Membership G)
            (A.nameClass G ∘ Fin.snoc v a) φ := by
          rw [Fin.comp_snoc]
          exact hx
        obtain ⟨p, hp, hpφ⟩ := (hφ (Fin.snoc v a)).1 hx'
        refine ⟨p, hp, ?_⟩
        intro q hqp
        exact ⟨q, le_rfl, a, A.force_mono φ (Fin.snoc v a) hqp hpφ⟩
      · rintro ⟨p, hp, hpex⟩
        obtain ⟨q, hq, hqw⟩ := hG.2 _ φ v
        rcases hqw with ⟨a, ha⟩ | hno
        · refine ⟨A.nameClass G a, ?_⟩
          have hx := (hφ (Fin.snoc v a)).2 ⟨q, hq, ha⟩
          rw [Fin.comp_snoc] at hx
          exact hx
        · obtain ⟨r, _, hrp, hrq⟩ := G.directed _ hp _ hq
          exact (hno r hrq (A.force_mono (.ex φ) v hrp hpex)).elim

end AtomicData
end ForcingQuotient

namespace Formula
open ForcingQuotient

/-- Translation to the finite Boolean/existential basis used in the quotient
truth proof. This changes no set-theoretic predicate or quantifier domain. -/
def toBasic {n} : Formula n → BasicFormula n
  | .bot => .bot
  | .mem x y => .mem x y
  | .equal x y => .equal x y
  | .imp φ ψ => .neg (.conj (toBasic φ) (.neg (toBasic ψ)))
  | .conj φ ψ => .conj (toBasic φ) (toBasic ψ)
  | .disj φ ψ => .neg (.conj (.neg (toBasic φ)) (.neg (toBasic ψ)))
  | .all φ => .neg (.ex (.neg (toBasic φ)))
  | .ex φ => .ex (toBasic φ)

/-- Classical truth is invariant under the translation to the basis. -/
theorem realize_toBasic {M : Type*} (E : M → M → Prop) {n}
    (φ : Formula n) (v : Fin n → M) :
    BasicFormula.Realize E v φ.toBasic ↔ Realize E v φ := by
  classical
  induction φ with
  | bot => rfl
  | mem => rfl
  | equal => rfl
  | imp φ ψ hφ hψ =>
      simp only [toBasic, BasicFormula.Realize, hφ, hψ, Realize]
      tauto
  | conj φ ψ hφ hψ => simp only [toBasic, BasicFormula.Realize, hφ, hψ, Realize]
  | disj φ ψ hφ hψ =>
      simp only [toBasic, BasicFormula.Realize, hφ, hψ, Realize]
      tauto
  | all φ hφ => simp only [toBasic, BasicFormula.Realize, hφ, Realize, not_exists, not_not]
  | ex φ hφ => simp only [toBasic, BasicFormula.Realize, hφ, Realize]

end Formula

namespace ForcingQuotient.AtomicData
variable {P N : Type*} [Preorder P] (A : AtomicData P N)

/-- The quotient truth lemma for the entire syntax used in the target
statement, including implication, disjunction and universal quantification. -/
theorem formula_truth (G : GenericFilter P) (hG : A.IsGeneric G)
    {n} (φ : Formula n) (v : Fin n → N) :
    Formula.Realize (A.Membership G) (A.nameClass G ∘ v) φ ↔
      ∃ p, p ∈ G ∧ A.Force v p φ.toBasic := by
  rw [← Formula.realize_toBasic]
  exact A.truth G hG φ.toBasic v

/-- The induced quotient satisfies exactly the sentences forced somewhere in
the generic filter. This is a general logical equivalence, not a construction
forcing the particular target theory. -/
theorem models_iff (G : GenericFilter P) (hG : A.IsGeneric G) (T : Theory) :
    Models (A.Membership G) T ↔
      ∀ φ ∈ T, ∃ p, p ∈ G ∧ A.Force Fin.elim0 p φ.toBasic := by
  have h₀ : A.nameClass G ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → A.Extension G) :=
    Subsingleton.elim _ _
  unfold Models
  apply forall_congr'
  intro φ
  apply forall_congr'
  intro _
  simpa only [h₀] using A.formula_truth G hG φ Fin.elim0

/-- General forcing-to-consistency soundness for countable names. This theorem
is uniform in the theory `T`; it does not assert that the target theory is
forced. Producing its atomic data and proving all of the forced-axiom premises
for the paper's symmetric system remain separate, uncompleted obligations. -/
theorem consistent_of_forcing [Countable N] [Nonempty N] (p₀ : P) {T : Theory}
    (h : ∀ φ ∈ T, A.Force Fin.elim0 p₀ φ.toBasic) : Consistent T := by
  obtain ⟨G, hp₀, _, hG⟩ := A.exists_generic
    (I := Empty) Empty.elim (fun i => nomatch i) p₀
  let _ : Nonempty (A.Extension G) :=
    ⟨A.nameClass G (Classical.choice (inferInstance : Nonempty N))⟩
  apply consistent_of_model (A.Membership G)
  exact (A.models_iff G hG T).2 (fun φ hφ => ⟨p₀, hp₀, h φ hφ⟩)

end ForcingQuotient.AtomicData
end PartitionConsistency

end OAI

end

/- OAI.SetTheory.PartitionConsistency.Logic.CountableModels · OpenAI, Apache-2.0. Adapted for Lean modules and this package. -/
section

namespace OAI

namespace PartitionConsistency
/-! Countable elementary submodels in arbitrary membership structures. -/

namespace CountableModel
open ForcingQuotient

variable {M : Type*} (E : M → M → Prop)

/-- One local existential witness for each formula and parameter tuple. The
selection is external: it makes no choice function in the object structure. -/
noncomputable def witness [Nonempty M] {n}
    (φ : BasicFormula (n + 1)) (v : Fin n → M) : M := by
  classical
  exact if h : ∃ x, BasicFormula.Realize E (Fin.snoc v x) φ then
    Classical.choose h
  else Classical.choice inferInstance

theorem witness_spec [Nonempty M] {n} (φ : BasicFormula (n + 1))
    (v : Fin n → M) (h : ∃ x, BasicFormula.Realize E (Fin.snoc v x) φ) :
    BasicFormula.Realize E (Fin.snoc v (witness E φ v)) φ := by
  classical
  simp only [witness, dite_eq_left h]
  exact Classical.choose_spec h

/-- Close a set once under all formula witnesses with finitely many parameters. -/
noncomputable def step [Nonempty M] (S : Set M) : Set M :=
  S ∪ Set.range (fun i : Σ n, BasicFormula (n + 1) × (Fin n → S) =>
    witness E i.2.1 (Subtype.val ∘ i.2.2))

theorem subset_step [Nonempty M] (S : Set M) : S ⊆ step E S := Set.subset_union_left

theorem step_countable [Nonempty M] {S : Set M} (hS : S.Countable) :
    (step E S).Countable := by
  have : Countable S := hS.to_subtype
  exact hS.union (Set.countable_range _)

/-- Skolem-hull stages, starting from a given nonempty countable set. -/
noncomputable def stage [Nonempty M] (S : Set M) : ℕ → Set M
  | 0 => S
  | n + 1 => step E (stage S n)

/-- The countable union of the finite stages, not closure under arbitrary
external functions. -/
noncomputable def hull [Nonempty M] (S : Set M) : Set M := ⋃ n, stage E S n

theorem stage_mono [Nonempty M] (S : Set M) : Monotone (stage E S) := by
  apply monotone_nat_of_le_succ
  intro n
  exact subset_step E (stage E S n)

theorem stage_countable [Nonempty M] {S : Set M} (hS : S.Countable) (n : ℕ) :
    (stage E S n).Countable := by
  induction n with
  | zero => exact hS
  | succ n ih => exact step_countable E ih

theorem hull_countable [Nonempty M] {S : Set M} (hS : S.Countable) :
    (hull E S).Countable := Set.countable_iUnion (stage_countable E hS)

theorem subset_hull [Nonempty M] (S : Set M) : S ⊆ hull E S := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨0, hx⟩

/-- Every finite tuple drawn from the hull lies at one stage. -/
theorem tuple_bounded [Nonempty M] {S : Set M} {n : ℕ}
    (v : Fin n → hull E S) :
    ∃ k, ∀ i, (v i).val ∈ stage E S k := by
  classical
  have h : ∀ i, ∃ k, (v i).val ∈ stage E S k :=
    fun i => Set.mem_iUnion.mp (v i).property
  choose k hk using h
  refine ⟨Finset.univ.sup k, fun i => ?_⟩
  exact stage_mono E S (Finset.le_sup (Finset.mem_univ i)) (hk i)

/-- The hull is closed under the chosen witness for each formula. -/
theorem witness_mem_hull [Nonempty M] {S : Set M} {n : ℕ}
    (φ : BasicFormula (n + 1)) (v : Fin n → hull E S) :
    witness E φ (Subtype.val ∘ v) ∈ hull E S := by
  obtain ⟨k, hk⟩ := tuple_bounded E v
  apply Set.mem_iUnion.mpr
  refine ⟨k + 1, Or.inr ?_⟩
  exact ⟨⟨n, φ, fun i => ⟨(v i).val, hk i⟩⟩, rfl⟩

/-- Tarski–Vaught condition for a subdomain, stated for the formula basis. -/
def HasWitnesses (S : Set M) : Prop :=
  ∀ n (φ : BasicFormula (n + 1)) (v : Fin n → S),
    (∃ x, BasicFormula.Realize E (Fin.snoc (Subtype.val ∘ v) x) φ) →
      ∃ x : S, BasicFormula.Realize E (Fin.snoc (Subtype.val ∘ v) x.val) φ

theorem hull_hasWitnesses [Nonempty M] (S : Set M) : HasWitnesses E (hull E S) := by
  intro n φ v hex
  exact ⟨⟨witness E φ (Subtype.val ∘ v), witness_mem_hull E φ v⟩,
    witness_spec E φ (Subtype.val ∘ v) hex⟩

/-- Formula truth is preserved and reflected in any subdomain satisfying the
Tarski–Vaught condition. Nothing requires external well-foundedness. -/
theorem basic_elementary {S : Set M} (hS : HasWitnesses E S)
    {n} (φ : BasicFormula n) (v : Fin n → S) :
    BasicFormula.Realize (fun x y : S => E x.val y.val) v φ ↔
      BasicFormula.Realize E (Subtype.val ∘ v) φ := by
  induction φ with
  | bot => rfl
  | mem => rfl
  | equal x y => exact Subtype.ext_iff
  | conj φ ψ hφ hψ =>
      exact and_congr (hφ v) (hψ v)
  | neg φ hφ => exact not_congr (hφ v)
  | ex φ hφ =>
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x.val, ?_⟩
        have h := (hφ (Fin.snoc v x)).1 hx
        rwa [Fin.comp_snoc] at h
      · intro hex
        obtain ⟨x, hx⟩ := hS _ φ v hex
        refine ⟨x, (hφ (Fin.snoc v x)).2 ?_⟩
        rwa [Fin.comp_snoc]

/-- Elementarity for the full language used in `ZF` and the target theory. -/
theorem elementary {S : Set M} (hS : HasWitnesses E S)
    {n} (φ : Formula n) (v : Fin n → S) :
    Formula.Realize (fun x y : S => E x.val y.val) v φ ↔
      Formula.Realize E (Subtype.val ∘ v) φ := by
  rw [← Formula.realize_toBasic, ← Formula.realize_toBasic]
  exact basic_elementary E hS φ.toBasic v

/-- Downward Löwenheim–Skolem for this countable membership language, with
parameters: a countable subset of a nonempty structure extends to a nonempty
countable elementary subdomain of that same structure. -/
theorem exists_countable_elementary [Nonempty M] {S : Set M} (hS : S.Countable) :
    ∃ N : Set M, S ⊆ N ∧ N.Nonempty ∧ N.Countable ∧
      ∀ n (φ : Formula n) (v : Fin n → N),
        Formula.Realize (fun x y : N => E x.val y.val) v φ ↔
          Formula.Realize E (Subtype.val ∘ v) φ := by
  let x₀ : M := Classical.choice inferInstance
  let N := hull E (insert x₀ S)
  refine ⟨N, ?_, ?_, hull_countable E (hS.insert x₀), ?_⟩
  · exact Set.Subset.trans (Set.subset_insert _ _) (subset_hull E _)
  · exact ⟨x₀, subset_hull E _ (Set.mem_insert _ _)⟩
  · intro n φ v
    exact elementary E (hull_hasWitnesses E _) φ v

/-- Every nonempty relational model of any theory in the target language has a
nonempty countable submodel. This is only the downward Löwenheim–Skolem step:
it does not prove completeness or construct a model from syntactic consistency. -/
theorem exists_countable_model [Nonempty M] {T : Theory} (hT : Models E T) :
    ∃ N : Set M, N.Nonempty ∧ N.Countable ∧
      Models (fun x y : N => E x.val y.val) T := by
  obtain ⟨N, _, hN, hct, hel⟩ := exists_countable_elementary E Set.countable_empty
  refine ⟨N, hN, hct, ?_⟩
  intro φ hφ
  apply (hel 0 φ Fin.elim0).2
  have hv : (Subtype.val : N → M) ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → M) :=
    Subsingleton.elim _ _
  rw [hv]
  exact hT φ hφ

end CountableModel
end PartitionConsistency

end OAI

end

/- OAI.SetTheory.PartitionConsistency.Logic.Completeness · OpenAI, Apache-2.0. Adapted for Lean modules and this package. -/
section

namespace OAI

namespace PartitionConsistency
/-! Countable Henkin completeness for the target proof calculus. -/

deriving instance Countable for Formula

namespace Formula

@[simp] theorem liftRen_id (n : ℕ) : liftRen (id : Fin n → Fin n) = id := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [liftRen]

@[simp] theorem liftRen_comp {n m k : ℕ} (r : Fin n → Fin m) (s : Fin m → Fin k) :
    liftRen (s ∘ r) = liftRen s ∘ liftRen r := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [liftRen]

@[simp] theorem rename_id {n} (φ : Formula n) : φ.rename id = φ := by
  induction φ with
  | bot => rfl
  | mem => rfl
  | equal => rfl
  | imp φ ψ hφ hψ => simp [rename, hφ, hψ]
  | conj φ ψ hφ hψ => simp [rename, hφ, hψ]
  | disj φ ψ hφ hψ => simp [rename, hφ, hψ]
  | all φ hφ => simp [rename, hφ]
  | ex φ hφ => simp [rename, hφ]

@[simp] theorem rename_comp {n m k} (φ : Formula n)
    (r : Fin n → Fin m) (s : Fin m → Fin k) :
    (φ.rename r).rename s = φ.rename (s ∘ r) := by
  induction φ generalizing m k with
  | bot => rfl
  | mem => rfl
  | equal => rfl
  | imp φ ψ hφ hψ => simp [rename, hφ, hψ]
  | conj φ ψ hφ hψ => simp [rename, hφ, hψ]
  | disj φ ψ hφ hψ => simp [rename, hφ, hψ]
  | all φ hφ => simp [rename, hφ, liftRen_comp]
  | ex φ hφ => simp [rename, hφ, liftRen_comp]

/-- Instantiation after renaming the free variables extends that renaming by
one chosen variable; this is the capture-avoidance identity for witnesses. -/
@[simp] theorem instantiate_rename {n m} (φ : Formula (n + 1))
    (r : Fin n → Fin m) (t : Fin m) :
    (φ.rename (liftRen r)).instantiate t = φ.rename (Fin.snoc r t) := by
  rw [instantiate, rename_comp]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [liftRen]

@[simp] theorem rename_snoc_castSucc_last {n} (φ : Formula (n + 1)) :
    φ.rename (Fin.snoc Fin.castSucc (Fin.last n)) = φ := by
  have h : Fin.snoc Fin.castSucc (Fin.last n) = (id : Fin (n+1) → Fin (n+1)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [h, rename_id]

@[simp] theorem rename_instantiate {n m} (φ : Formula (n+1))
    (r : Fin n → Fin m) (t : Fin n) :
    (φ.instantiate t).rename r = (φ.rename (liftRen r)).instantiate (r t) := by
  rw [instantiate_rename, instantiate, rename_comp]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

end Formula

namespace Derives

theorem eq_symm {n} {Γ : Set (Formula n)} {s t : Fin n} (h : Derives Γ (.equal s t)) :
    Derives Γ (.equal t s) := by
  have hp := Derives.eqSubst (.equal (Fin.last n) s.castSucc) h (by
    simpa [Formula.instantiate, Formula.rename] using (Derives.eqRefl (Γ := Γ) s))
  simpa [Formula.instantiate, Formula.rename] using hp

theorem eq_trans {n} {Γ : Set (Formula n)} {s t u : Fin n}
    (h : Derives Γ (.equal s t)) (h' : Derives Γ (.equal t u)) :
    Derives Γ (.equal s u) := by
  have hp := Derives.eqSubst (.equal s.castSucc (Fin.last n)) h' (by
    simpa [Formula.instantiate, Formula.rename] using h)
  simpa [Formula.instantiate, Formula.rename] using hp

theorem mem_congr {n} {Γ : Set (Formula n)} {s t s' t' : Fin n}
    (hs : Derives Γ (.equal s s')) (ht : Derives Γ (.equal t t'))
    (hm : Derives Γ (.mem s t)) : Derives Γ (.mem s' t') := by
  have h₁ : Derives Γ (.mem s' t) := by
    have hp := Derives.eqSubst (.mem (Fin.last n) t.castSucc) hs (by
      simpa [Formula.instantiate, Formula.rename] using hm)
    simpa [Formula.instantiate, Formula.rename] using hp
  have hp := Derives.eqSubst (.mem s'.castSucc (Fin.last n)) ht (by
    simpa [Formula.instantiate, Formula.rename] using h₁)
  simpa [Formula.instantiate, Formula.rename] using hp

end Derives

namespace Completeness

/-- Consistency of an open context, with its displayed finite variable supply. -/
def ContextConsistent {n} (Γ : Set (Formula n)) : Prop := ¬ Derives Γ .bot

/-- Enlarging the variable supply is conservative for a nonempty supply.
A retraction substitutes an existing variable for every extra variable. -/
theorem lift_consistent {n m} {Γ : Set (Formula n)} (hn : 0 < n) (hnm : n ≤ m)
    (hΓ : ContextConsistent Γ) :
    ContextConsistent (Formula.rename (Fin.castLE hnm) '' Γ) := by
  intro hd
  let r : Fin m → Fin n := fun i => if h : i.val < n then ⟨i.val, h⟩ else ⟨0, hn⟩
  have hr : r ∘ Fin.castLE hnm = id := by
    funext i
    simp [r]
  apply hΓ
  have h := hd.rename r
  simpa [Formula.rename, Set.image_image, hr] using h

/-- One of the two decisions can always be added without contradiction. -/
theorem consistent_decision {n} {Γ : Set (Formula n)} (hΓ : ContextConsistent Γ)
    (φ : Formula n) :
    ContextConsistent (insert φ Γ) ∨ ContextConsistent (insert φ.neg Γ) := by
  classical
  by_cases hp : ContextConsistent (insert φ Γ)
  · exact Or.inl hp
  · right
    intro hn
    apply hΓ
    exact Derives.impE (Derives.impI (not_not.mp hp)) (Derives.classical hn)

/-- Henkin conditions are genuine consistent first-order contexts. No
satisfiability or model-existence assertion occurs in their definition. -/
structure Condition where
  size : ℕ
  positive : 0 < size
  context : Set (Formula size)
  consistent : ContextConsistent context

namespace Condition

/-- A stronger condition may have more variables and more assumptions. -/
instance : Preorder Condition where
  le q p := ∃ h : p.size ≤ q.size,
    Formula.rename (Fin.castLE h) '' p.context ⊆ q.context
  le_refl p := by
    refine ⟨le_rfl, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    have h : (Fin.castLE (le_rfl : p.size ≤ p.size)) = id := rfl
    simpa [h] using hφ
  le_trans q p r hqp hpr := by
    obtain ⟨hqp, hpq⟩ := hqp
    obtain ⟨hpr, hrp⟩ := hpr
    refine ⟨hpr.trans hqp, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    have hmiddle := hpq ⟨_, hrp ⟨φ, hφ, rfl⟩, rfl⟩
    simpa only [Formula.rename_comp, Function.comp_def, Fin.castLE_castLE] using hmiddle

/-- The canonical embedding of the old variables into a stronger condition. -/
def emb {q p : Condition} (h : q ≤ p) : Fin p.size → Fin q.size := Fin.castLE h.choose

@[simp] theorem emb_val {q p : Condition} (h : q ≤ p) (i : Fin p.size) :
    (emb h i).val = i.val := rfl

/-- Derivations are preserved by extension of conditions. -/
theorem transport {q p : Condition} (h : q ≤ p) {φ : Formula p.size}
    (hd : Derives p.context φ) : Derives q.context (φ.rename (emb h)) :=
  (hd.rename (emb h)).weaken h.choose_spec

def grow (p : Condition) (m : ℕ) (h : p.size ≤ m) : Condition :=
  ⟨m, p.positive.trans_le h, Formula.rename (Fin.castLE h) '' p.context,
    lift_consistent p.positive h p.consistent⟩

theorem grow_le (p : Condition) (m : ℕ) (h : p.size ≤ m) : p.grow m h ≤ p :=
  ⟨h, Set.Subset.rfl⟩

def add (p : Condition) (φ : Formula p.size)
    (h : ContextConsistent (insert φ p.context)) : Condition :=
  ⟨p.size, p.positive, insert φ p.context, h⟩

theorem add_le (p : Condition) (φ : Formula p.size)
    (h : ContextConsistent (insert φ p.context)) : p.add φ h ≤ p := by
  refine ⟨le_rfl, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  have hid : (Fin.castLE (le_rfl : p.size ≤ p.size)) = id := rfl
  change ψ.rename (Fin.castLE (le_rfl : p.size ≤ p.size)) ∈ insert φ p.context
  rw [hid, Formula.rename_id]
  exact Set.mem_insert_of_mem φ hψ

/-- A condition can always accommodate a given finite tuple of variable codes. -/
theorem bound (p : Condition) {n} (v : Fin n → ℕ) :
    ∃ q : Condition, q ≤ p ∧ ∃ w : Fin n → Fin q.size, ∀ i, (w i).val = v i := by
  let m := max p.size (Finset.univ.sup v + 1)
  have hpm : p.size ≤ m := le_max_left _ _
  let q := p.grow m hpm
  have hv : ∀ i, v i < q.size := by
    intro i
    exact (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))).trans_le (le_max_right _ _)
  exact ⟨q, p.grow_le m hpm, fun i => ⟨v i, hv i⟩, fun _ => rfl⟩

end Condition

/-- Extending the variable map by a new last variable is the binder lift. -/
@[simp] theorem snoc_castSucc {n m} (w : Fin n → Fin m) :
    Fin.snoc (Fin.castSucc ∘ w) (Fin.last m) = Formula.liftRen w := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Formula.liftRen]

namespace Condition

/-- Adding a fresh local witness is consistent when existence is derivable.
This is justified by the eigenvariable rule, not by a model assumption. -/
def exWitness (p : Condition) (φ : Formula (p.size + 1))
    (hφ : Derives p.context (.ex φ)) : Condition where
  size := p.size + 1
  positive := Nat.zero_lt_succ _
  context := insert φ (Formula.raise '' p.context)
  consistent := fun hc => p.consistent (Derives.exE hφ hc)

theorem exWitness_le (p : Condition) (φ : Formula (p.size + 1))
    (hφ : Derives p.context (.ex φ)) : p.exWitness φ hφ ≤ p := by
  refine ⟨Nat.le_succ _, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  exact Or.inr ⟨ψ, hψ, rfl⟩

/-- A negated universal has a consistent fresh counterexample context. -/
def allCounterexample (p : Condition) (φ : Formula (p.size + 1))
    (hφ : Derives p.context (Formula.all φ).neg) : Condition where
  size := p.size + 1
  positive := Nat.zero_lt_succ _
  context := insert φ.neg (Formula.raise '' p.context)
  consistent := fun hc =>
    p.consistent (Derives.impE hφ (Derives.allI (Derives.classical hc)))

theorem allCounterexample_le (p : Condition) (φ : Formula (p.size + 1))
    (hφ : Derives p.context (Formula.all φ).neg) : p.allCounterexample φ hφ ≤ p := by
  refine ⟨Nat.le_succ _, ?_⟩
  rintro _ ⟨ψ, hψ, rfl⟩
  exact Or.inr ⟨ψ, hψ, rfl⟩

end Condition

/-- All finite tuples are explicitly included, so this construction treats
all parameters, not just sentences or quantifier-free formulas. -/
def decisions {n} (φ : Formula n) (v : Fin n → ℕ) : Set Condition :=
  {c | ∃ w : Fin n → Fin c.size, (∀ i, (w i).val = v i) ∧
    (Derives c.context (φ.rename w) ∨ Derives c.context (φ.neg.rename w))}

def exWitnesses {n} (φ : Formula (n+1)) (v : Fin n → ℕ) : Set Condition :=
  {c | ∃ w : Fin n → Fin c.size, (∀ i, (w i).val = v i) ∧
    (Derives c.context ((Formula.ex φ).neg.rename w) ∨
      ∃ a : Fin c.size, Derives c.context (φ.rename (Fin.snoc w a)))}

def allCounterexamples {n} (φ : Formula (n+1)) (v : Fin n → ℕ) : Set Condition :=
  {c | ∃ w : Fin n → Fin c.size, (∀ i, (w i).val = v i) ∧
    (Derives c.context ((Formula.all φ).rename w) ∨
      ∃ a : Fin c.size, Derives c.context (φ.neg.rename (Fin.snoc w a)))}

theorem decisions_dense {n} (φ : Formula n) (v : Fin n → ℕ) :
    ForcingQuotient.Dense (decisions φ v) := by
  intro p
  obtain ⟨q, hqp, w, hw⟩ := p.bound v
  rcases consistent_decision q.consistent (φ.rename w) with hpos | hneg
  · exact ⟨q.add (φ.rename w) hpos, (q.add_le _ _).trans hqp, w, hw,
      Or.inl (Derives.hyp (Set.mem_insert _ _))⟩
  · exact ⟨q.add (φ.rename w).neg hneg, (q.add_le _ _).trans hqp, w, hw,
      Or.inr (Derives.hyp (Set.mem_insert _ _))⟩

theorem exWitnesses_dense {n} (φ : Formula (n+1)) (v : Fin n → ℕ) :
    ForcingQuotient.Dense (exWitnesses φ v) := by
  intro p
  obtain ⟨q, hqp, w, hw⟩ := p.bound v
  let ψ := φ.rename (Formula.liftRen w)
  rcases consistent_decision q.consistent (.ex ψ) with hpos | hneg
  · let r := q.add (.ex ψ) hpos
    have hex : Derives r.context (.ex ψ) := Derives.hyp (Set.mem_insert _ _)
    let s := r.exWitness ψ hex
    refine ⟨s, (r.exWitness_le ψ hex).trans ((q.add_le _ _).trans hqp),
      Fin.castSucc ∘ w, hw, Or.inr ⟨Fin.last r.size, ?_⟩⟩
    dsimp only [s, r, Condition.exWitness, Condition.add]
    rw [snoc_castSucc]
    exact Derives.hyp (Set.mem_insert _ _)
  · exact ⟨q.add (Formula.ex ψ).neg hneg, (q.add_le _ _).trans hqp, w, hw,
      Or.inl (Derives.hyp (Set.mem_insert _ _))⟩

theorem allCounterexamples_dense {n} (φ : Formula (n+1)) (v : Fin n → ℕ) :
    ForcingQuotient.Dense (allCounterexamples φ v) := by
  intro p
  obtain ⟨q, hqp, w, hw⟩ := p.bound v
  let ψ := φ.rename (Formula.liftRen w)
  rcases consistent_decision q.consistent (.all ψ) with hpos | hneg
  · exact ⟨q.add (.all ψ) hpos, (q.add_le _ _).trans hqp, w, hw,
      Or.inl (Derives.hyp (Set.mem_insert _ _))⟩
  · let r := q.add (Formula.all ψ).neg hneg
    have hn : Derives r.context (Formula.all ψ).neg := Derives.hyp (Set.mem_insert _ _)
    let s := r.allCounterexample ψ hn
    refine ⟨s, (r.allCounterexample_le ψ hn).trans ((q.add_le _ _).trans hqp),
      Fin.castSucc ∘ w, hw, Or.inr ⟨Fin.last r.size, ?_⟩⟩
    dsimp only [s, r, Condition.allCounterexample, Condition.add]
    rw [snoc_castSucc]
    exact Derives.hyp (Set.mem_insert _ _)

abbrev GenericFilter := ForcingQuotient.GenericFilter Condition

/-- A filter meeting every decision and every local quantifier-witness request. -/
def IsHenkin (G : GenericFilter) : Prop :=
  (∀ n (φ : Formula n) (v : Fin n → ℕ), ∃ p ∈ G, p ∈ decisions φ v) ∧
  (∀ n (φ : Formula (n+1)) (v : Fin n → ℕ), ∃ p ∈ G, p ∈ exWitnesses φ v) ∧
  (∀ n (φ : Formula (n+1)) (v : Fin n → ℕ), ∃ p ∈ G, p ∈ allCounterexamples φ v)

/-- The countable Henkin construction, using only syntactic consistency. -/
theorem exists_henkin (p₀ : Condition) :
    ∃ G : GenericFilter, p₀ ∈ G ∧ IsHenkin G := by
  let Request (j : ℕ) := Σ n, Formula (n+j) × (Fin n → ℕ)
  let D : Request 0 ⊕ (Request 1 ⊕ Request 1) → Set Condition :=
    fun i => match i with
      | .inl ⟨_, φ, v⟩ => decisions φ v
      | .inr (.inl ⟨_, φ, v⟩) => exWitnesses φ v
      | .inr (.inr ⟨_, φ, v⟩) => allCounterexamples φ v
  have hD : ∀ i, ForcingQuotient.Dense (D i) := by
    rintro (⟨n, φ, v⟩ | ⟨n, φ, v⟩ | ⟨n, φ, v⟩)
    · exact decisions_dense φ v
    · exact exWitnesses_dense φ v
    · exact allCounterexamples_dense φ v
  obtain ⟨G, hp₀, hG⟩ := ForcingQuotient.exists_generic_through D hD p₀
  exact ⟨G, hp₀, (fun n φ v => hG (.inl ⟨n, φ, v⟩)),
    (fun n φ v => hG (.inr (.inl ⟨n, φ, v⟩))),
    (fun n φ v => hG (.inr (.inr ⟨n, φ, v⟩)))⟩

/-- Eventual derivability in the directed filter, with all free variables
interpreted as natural-number constant codes. -/
def Proven (G : GenericFilter) {n} (φ : Formula n) (v : Fin n → ℕ) : Prop :=
  ∃ p ∈ G, ∃ w : Fin n → Fin p.size,
    (∀ i, (w i).val = v i) ∧ Derives p.context (φ.rename w)

namespace Proven

variable {G : GenericFilter} {n : ℕ} {φ ψ : Formula n} {v : Fin n → ℕ}

/-- Any existing representation of the tuple can be extended to one carrying
the given derivation. Directedness, not an assumed complete theory, is used. -/
theorem at_condition (h : Proven G φ v) {p : Condition} (hp : p ∈ G)
    (w : Fin n → Fin p.size) (hw : ∀ i, (w i).val = v i) :
    ∃ q : Condition, q ∈ G ∧ ∃ hqp : q ≤ p,
      Derives q.context (φ.rename (Condition.emb hqp ∘ w)) := by
  obtain ⟨r, hr, u, hu, hd⟩ := h
  obtain ⟨q, hq, hqr, hqp⟩ := G.directed _ hr _ hp
  refine ⟨q, hq, hqp, ?_⟩
  have he : Condition.emb hqr ∘ u = Condition.emb hqp ∘ w := by
    funext i
    apply Fin.ext
    exact (hu i).trans (hw i).symm
  simpa only [Formula.rename_comp, he] using Condition.transport hqr hd

/-- Two eventual derivations with the same tuple can be put into a single
consistent context with exactly the same variable map. -/
theorem joint (hφ : Proven G φ v) (hψ : Proven G ψ v) :
    ∃ p ∈ G, ∃ w : Fin n → Fin p.size, (∀ i, (w i).val = v i) ∧
      Derives p.context (φ.rename w) ∧ Derives p.context (ψ.rename w) := by
  obtain ⟨p, hp, w, hw, hdφ⟩ := hφ
  obtain ⟨q, hq, hqp, hdψ⟩ := hψ.at_condition hp w hw
  refine ⟨q, hq, Condition.emb hqp ∘ w, hw, ?_, hdψ⟩
  simpa only [Formula.rename_comp] using Condition.transport hqp hdφ

theorem not_bot : ¬ Proven G (Formula.bot : Formula n) v := by
  rintro ⟨p, _, _, _, hd⟩
  exact p.consistent hd

theorem conjunction : Proven G (φ.conj ψ) v ↔ Proven G φ v ∧ Proven G ψ v := by
  constructor
  · rintro ⟨p, hp, w, hw, hd⟩
    exact ⟨⟨p, hp, w, hw, hd.conjL⟩, ⟨p, hp, w, hw, hd.conjR⟩⟩
  · rintro ⟨hφ, hψ⟩
    obtain ⟨p, hp, w, hw, hdφ, hdψ⟩ := hφ.joint hψ
    exact ⟨p, hp, w, hw, Derives.conjI hdφ hdψ⟩

theorem apply_imp (hpq : Proven G (φ.imp ψ) v) (hp : Proven G φ v) : Proven G ψ v := by
  obtain ⟨p, hp, w, hw, hd₁, hd₂⟩ := hpq.joint hp
  exact ⟨p, hp, w, hw, Derives.impE hd₁ hd₂⟩

theorem contradict (hn : Proven G φ.neg v) (hp : Proven G φ v) : False :=
  not_bot (hn.apply_imp hp)

variable (hG : IsHenkin G)
include hG

/-- This also supplies a filter condition containing any prescribed finite
collection of constant codes, including codes not used by a formula. -/
theorem tuple (v : Fin n → ℕ) :
    ∃ p ∈ G, ∃ w : Fin n → Fin p.size, ∀ i, (w i).val = v i := by
  obtain ⟨p, hp, w, hw, _⟩ := hG.1 n .bot v
  exact ⟨p, hp, w, hw⟩

theorem decision (φ : Formula n) (v : Fin n → ℕ) :
    Proven G φ v ∨ Proven G φ.neg v := by
  obtain ⟨p, hp, w, hw, hd | hd⟩ := hG.1 n φ v
  · exact Or.inl ⟨p, hp, w, hw, hd⟩
  · exact Or.inr ⟨p, hp, w, hw, hd⟩

theorem negation : Proven G φ.neg v ↔ ¬ Proven G φ v := by
  constructor
  · exact contradict
  · intro hn
    exact (decision hG φ v).resolve_left hn

/-- Full substitution of finite variable tuples, in both directions. The
reverse implication includes variables unused in the substituted formula. -/
theorem rename_iff {m} (φ : Formula n) (r : Fin n → Fin m) (v : Fin m → ℕ) :
    Proven G (φ.rename r) v ↔ Proven G φ (v ∘ r) := by
  constructor
  · rintro ⟨p, hp, w, hw, hd⟩
    refine ⟨p, hp, w ∘ r, (fun i => hw (r i)), ?_⟩
    simpa only [Formula.rename_comp] using hd
  · intro hφ
    obtain ⟨p, hp, w, hw⟩ := tuple hG v
    obtain ⟨q, hq, hqp, hd⟩ := hφ.at_condition hp (w ∘ r) (fun i => hw (r i))
    refine ⟨q, hq, Condition.emb hqp ∘ w, hw, ?_⟩
    simpa only [Formula.rename_comp, Function.comp_assoc] using hd

theorem implication : Proven G (φ.imp ψ) v ↔ (Proven G φ v → Proven G ψ v) := by
  constructor
  · exact apply_imp
  · intro h
    classical
    by_cases hφ : Proven G φ v
    · obtain ⟨p, hp, w, hw, hd⟩ := h hφ
      exact ⟨p, hp, w, hw, Derives.impI (hd.weaken (Set.subset_insert _ _))⟩
    · obtain ⟨p, hp, w, hw, hd⟩ := (negation hG).2 hφ
      refine ⟨p, hp, w, hw, Derives.impI ?_⟩
      exact (Derives.impE (hd.weaken (Set.subset_insert _ _))
        (Derives.hyp (Set.mem_insert _ _))).botE

theorem disjunction : Proven G (φ.disj ψ) v ↔ Proven G φ v ∨ Proven G ψ v := by
  constructor
  · intro h
    classical
    by_cases hφ : Proven G φ v
    · exact Or.inl hφ
    · right
      obtain ⟨p, hp, w, hw, hd, hn⟩ := h.joint ((negation hG).2 hφ)
      refine ⟨p, hp, w, hw, Derives.disjE hd ?_ ?_⟩
      · exact (Derives.impE (hn.weaken (Set.subset_insert _ _))
          (Derives.hyp (Set.mem_insert _ _))).botE
      · exact Derives.hyp (Set.mem_insert _ _)
  · rintro (⟨p, hp, w, hw, hd⟩ | ⟨p, hp, w, hw, hd⟩)
    · exact ⟨p, hp, w, hw, hd.disjL⟩
    · exact ⟨p, hp, w, hw, hd.disjR⟩

omit hG in
/-- Universal elimination is a derivable operation on the eventual theory. -/
theorem all_instance {φ : Formula (n+1)} (h : Proven G (.all φ) v) (t : Fin n) :
    Proven G (φ.instantiate t) v := by
  obtain ⟨p, hp, w, hw, hd⟩ := h
  refine ⟨p, hp, w, hw, ?_⟩
  rw [Formula.rename_instantiate]
  exact Derives.allE (w t) hd

/-- The Henkin requests turn existence into an actual constant-code witness. -/
theorem exists_iff (φ : Formula (n+1)) (v : Fin n → ℕ) :
    Proven G (.ex φ) v ↔ ∃ a : ℕ, Proven G φ (Fin.snoc v a) := by
  constructor
  · intro h
    obtain ⟨p, hp, w, hw, hn | ⟨a, ha⟩⟩ := hG.2.1 n φ v
    · exact (contradict ⟨p, hp, w, hw, hn⟩ h).elim
    · refine ⟨a.val, p, hp, Fin.snoc w a, ?_, ha⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hw]
  · rintro ⟨a, p, hp, w, hw, hd⟩
    refine ⟨p, hp, Fin.init w, ?_, ?_⟩
    · intro i
      simpa only [Fin.init, Fin.snoc_castSucc] using hw i.castSucc
    · apply Derives.exI (w (Fin.last n))
      simpa only [Formula.instantiate_rename, Fin.snoc_init_self] using hd

/-- Universal truth is equivalent to truth for every constant code. The
counterexample requests are essential to the reverse implication. -/
theorem all_iff (φ : Formula (n+1)) (v : Fin n → ℕ) :
    Proven G (.all φ) v ↔ ∀ a : ℕ, Proven G φ (Fin.snoc v a) := by
  constructor
  · intro h a
    have hr : Proven G (Formula.all φ).raise (Fin.snoc v a) := by
      apply (rename_iff hG (.all φ) Fin.castSucc _).2
      simpa only [Fin.snoc_comp_castSucc] using h
    have hi := all_instance hr (Fin.last n)
    simpa only [Formula.raise, Formula.rename, Formula.instantiate_rename,
      Formula.rename_snoc_castSucc_last] using hi
  · intro h
    obtain ⟨p, hp, w, hw, hall | ⟨a, ha⟩⟩ := hG.2.2 n φ v
    · exact ⟨p, hp, w, hw, hall⟩
    · have hn : Proven G φ.neg (Fin.snoc v a.val) := by
        refine ⟨p, hp, Fin.snoc w a, ?_, ha⟩
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hw]
      exact (contradict hn (h a.val)).elim

end Proven

/-- Equality and membership of constant codes in the canonical term model. -/
def EqRel (G : GenericFilter) (a b : ℕ) : Prop :=
  Proven G (.equal (0 : Fin 2) 1) ![a,b]

def MemRel (G : GenericFilter) (a b : ℕ) : Prop :=
  Proven G (.mem (0 : Fin 2) 1) ![a,b]

variable {G : GenericFilter} (hG : IsHenkin G)
include hG

theorem equal_iff {n} (i j : Fin n) (v : Fin n → ℕ) :
    Proven G (.equal i j) v ↔ EqRel G (v i) (v j) := by
  have h := Proven.rename_iff hG (.equal (0 : Fin 2) 1) ![i,j] v
  have hv : v ∘ ![i,j] = ![v i, v j] := by
    funext k
    fin_cases k <;> rfl
  rw [hv] at h
  exact h

theorem mem_iff {n} (i j : Fin n) (v : Fin n → ℕ) :
    Proven G (.mem i j) v ↔ MemRel G (v i) (v j) := by
  have h := Proven.rename_iff hG (.mem (0 : Fin 2) 1) ![i,j] v
  have hv : v ∘ ![i,j] = ![v i, v j] := by
    funext k
    fin_cases k <;> rfl
  rw [hv] at h
  exact h

theorem eqRel_refl (a : ℕ) : EqRel G a a := by
  obtain ⟨p, hp, w, hw⟩ := Proven.tuple hG ![a,a]
  refine ⟨p, hp, w, hw, ?_⟩
  have he : w 0 = w 1 := Fin.ext ((hw 0).trans (hw 1).symm)
  change Derives p.context (.equal (w 0) (w 1))
  rw [he]
  exact Derives.eqRefl _

omit hG in
theorem eqRel_symm {a b : ℕ} (h : EqRel G a b) : EqRel G b a := by
  obtain ⟨p, hp, w, hw, hd⟩ := h
  refine ⟨p, hp, ![w 1, w 0], ?_, hd.eq_symm⟩
  intro i
  fin_cases i <;> simp [hw]

theorem eqRel_trans {a b c : ℕ} (hab : EqRel G a b) (hbc : EqRel G b c) :
    EqRel G a c := by
  have h₁ := (equal_iff hG (0 : Fin 3) 1 ![a,b,c]).2 hab
  have h₂ := (equal_iff hG (1 : Fin 3) 2 ![a,b,c]).2 hbc
  obtain ⟨p, hp, w, hw, hd₁, hd₂⟩ := h₁.joint h₂
  have hc : Proven G (.equal (0 : Fin 3) 2) ![a,b,c] :=
    ⟨p, hp, w, hw, hd₁.eq_trans hd₂⟩
  exact (equal_iff hG (0 : Fin 3) 2 ![a,b,c]).1 hc

theorem memRel_congr {a b a' b' : ℕ} (ha : EqRel G a a') (hb : EqRel G b b') :
    MemRel G a b ↔ MemRel G a' b' := by
  have transport : ∀ {a b a' b' : ℕ}, EqRel G a a' → EqRel G b b' →
      MemRel G a b → MemRel G a' b' := by
    intro a b a' b' ha hb hm
    have h₁ := (equal_iff hG (0 : Fin 4) 2 ![a,b,a',b']).2 ha
    have h₂ := (equal_iff hG (1 : Fin 4) 3 ![a,b,a',b']).2 hb
    have h₃ := (mem_iff hG (0 : Fin 4) 1 ![a,b,a',b']).2 hm
    obtain ⟨p, hp, w, hw, hd₁₂, hd₃⟩ := ((Proven.conjunction).2 ⟨h₁,h₂⟩).joint h₃
    have h' : Proven G (.mem (2 : Fin 4) 3) ![a,b,a',b'] :=
      ⟨p, hp, w, hw, Derives.mem_congr hd₁₂.conjL hd₁₂.conjR hd₃⟩
    exact (mem_iff hG (2 : Fin 4) 3 ![a,b,a',b']).1 h'
  exact ⟨transport ha hb, transport (eqRel_symm ha) (eqRel_symm hb)⟩

/-- Quotient of the natural-number constant codes by their syntactically
provable equality. -/
def termSetoid (G : GenericFilter) (hG : IsHenkin G) : Setoid ℕ where
  r := EqRel G
  iseqv := ⟨eqRel_refl hG, eqRel_symm, eqRel_trans hG⟩

def TermModel (G : GenericFilter) (hG : IsHenkin G) : Type := Quotient (termSetoid G hG)

def termClass (G : GenericFilter) (hG : IsHenkin G) (a : ℕ) : TermModel G hG :=
  Quotient.mk _ a

instance termModel_nonempty : Nonempty (TermModel G hG) := ⟨termClass G hG 0⟩
instance termModel_countable : Countable (TermModel G hG) :=
  inferInstanceAs (Countable (Quotient (termSetoid G hG)))

/-- Membership is independent of representatives because first-order equality
has its actual substitution rule. -/
def termMem (G : GenericFilter) (hG : IsHenkin G) :
    TermModel G hG → TermModel G hG → Prop :=
  Quotient.lift₂ (MemRel G) (fun _ _ _ _ ha hb => propext (memRel_congr hG ha hb))

/-- Truth in the countable term model, for every formula and every tuple of
constant codes. This is syntactic completeness, not compactness assumed as a
premise or semantic consistency used as a definition. -/
theorem term_truth {n} (φ : Formula n) (v : Fin n → ℕ) :
    Formula.Realize (termMem G hG) (termClass G hG ∘ v) φ ↔ Proven G φ v := by
  induction φ with
  | bot => exact ⟨False.elim, Proven.not_bot⟩
  | mem i j => exact (mem_iff hG i j v).symm
  | equal i j => exact Quotient.eq.trans (equal_iff hG i j v).symm
  | conj φ ψ hφ hψ =>
      simp only [Formula.Realize, hφ v, hψ v, Proven.conjunction]
  | imp φ ψ hφ hψ =>
      simp only [Formula.Realize, hφ v, hψ v, Proven.implication hG]
  | disj φ ψ hφ hψ =>
      simp only [Formula.Realize, hφ v, hψ v, Proven.disjunction hG]
  | all φ hφ =>
      rw [Proven.all_iff hG]
      constructor
      · intro h a
        apply (hφ (Fin.snoc v a)).1
        simpa only [Fin.comp_snoc, termClass] using h (termClass G hG a)
      · intro h x
        obtain ⟨a, rfl⟩ := Quotient.exists_rep x
        simpa only [Fin.comp_snoc, termClass] using (hφ (Fin.snoc v a)).2 (h a)
  | ex φ hφ =>
      rw [Proven.exists_iff hG]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨a, rfl⟩ := Quotient.exists_rep x
        refine ⟨a, (hφ (Fin.snoc v a)).1 ?_⟩
        simpa only [Fin.comp_snoc, termClass] using hx
      · rintro ⟨a, ha⟩
        refine ⟨termClass G hG a, ?_⟩
        simpa only [Fin.comp_snoc, termClass] using (hφ (Fin.snoc v a)).2 ha

omit hG in
/-- Countable-model completeness for the actual finite-derivation consistency
predicate used in the target. No transitive or externally well-founded model
is asserted. The domain is concretely a quotient of `ℕ`. -/
theorem exists_countable_model {T : Theory} (hT : Consistent T) :
    ∃ M : Type, Nonempty M ∧ Countable M ∧ ∃ E : M → M → Prop, Models E T := by
  let p₀ : Condition := ⟨1, Nat.zero_lt_succ 0, T.at 1, hT 1⟩
  obtain ⟨G, hp₀, hG⟩ := exists_henkin p₀
  refine ⟨TermModel G hG, inferInstance, inferInstance, termMem G hG, ?_⟩
  intro φ hφ
  have ht := term_truth hG φ Fin.elim0
  have hv : termClass G hG ∘ Fin.elim0 = (Fin.elim0 : Fin 0 → TermModel G hG) :=
    Subsingleton.elim _ _
  rw [hv] at ht
  apply ht.2
  refine ⟨p₀, hp₀, Fin.elim0, (fun i => Fin.elim0 i), Derives.hyp ?_⟩
  exact ⟨φ, hφ, rfl⟩

omit hG in
/-- Equivalence of syntactic consistency and countable nonempty models for
this first-order language. This does not perform the constructible or
symmetric-forcing interpretations required in `main_consistency`. -/
theorem consistent_iff_has_countable_model (T : Theory) :
    Consistent T ↔
      ∃ M : Type, Nonempty M ∧ Countable M ∧ ∃ E : M → M → Prop, Models E T := by
  constructor
  · exact exists_countable_model
  · rintro ⟨M, hM, _, E, hE⟩
    let _ := hM
    exact consistent_of_model E hE

end Completeness
end PartitionConsistency

end OAI

end

/- OAI.SetTheory.PartitionConsistency.Logic.GroundModels · OpenAI, Apache-2.0. Adapted for Lean modules and this package. -/
section

namespace OAI

/-! A concrete choice ground and collapse in Lean's universe metatheory.

This supplies an actual well-founded choice ground rather than hypothesizing
one. It does not supply the source's symmetric extension, does not prove the
constructible interpretation in ZF; the main proof below instead uses the concrete forcing interpretation.
-/


namespace PartitionConsistency

namespace Formula
variable {M : Type*} (E : M → M → Prop)

theorem realize_close {n} (φ : Formula n) :
    Realize E Fin.elim0 φ.close ↔ ∀ v : Fin n → M, Realize E v φ := by
  induction n with
  | zero =>
    exact ⟨fun h v => Subsingleton.elim (Fin.elim0 : Fin 0 → M) v ▸ h,
      fun h => h Fin.elim0⟩
  | succ n ih =>
    rw [close, ih]
    change (∀ v : Fin n → M, ∀ x : M, Realize E (Fin.snoc v x) φ) ↔ _
    constructor
    · intro h v
      have hv : Fin.snoc (fun i => v i.castSucc) (v (Fin.last n)) = v := by
        funext i
        refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp
      exact hv ▸ h _ _
    · exact fun h v x => h (Fin.snoc v x)
end Formula


namespace SetLanguage
open Formula
variable {M : Type*} (E : M → M → Prop)

theorem realize_relation {n m} (p : Formula (n + 2))
    (r : Fin n → Fin m) (x y : Fin m) (v : Fin m → M) :
    Realize E v (relation p r x y) ↔
      Realize E (Fin.snoc (Fin.snoc (v ∘ r) (v x)) (v y)) p := by
  rw [relation, realize_rename]
  have hv : v ∘ Fin.lastCases y (Fin.lastCases x r) =
      Fin.snoc (Fin.snoc (v ∘ r) (v x)) (v y) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp [Function.comp_def]
  rw [hv]

theorem realize_separation {n} (p : Formula (n + 1)) :
    Realize E Fin.elim0 (separation p) ↔
      ∀ v : Fin n → M, ∀ A, ∃ B, ∀ x,
        E x B ↔ E x A ∧ Realize E (Fin.snoc v x) p := by
  unfold separation
  rw [realize_close]
  simp only [Realize, realize_rename, Fin.snoc_last, Fin.snoc_castSucc]
  apply forall_congr'
  intro v
  apply forall_congr'
  intro A
  apply exists_congr
  intro B
  apply forall_congr'
  intro x
  have h : Fin.snoc (Fin.snoc (Fin.snoc v A) B) x ∘
      Fin.lastCases (Fin.last (n + 2)) (fun i => i.castSucc.castSucc.castSucc) =
        Fin.snoc v x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  rw [h]
  simp only [iff_def]

theorem realize_replacement {n} (p : Formula (n + 2)) :
    Realize E Fin.elim0 (replacement p) ↔
      ∀ v : Fin n → M, ∀ A,
        (∀ x, E x A → ∃ y, Realize E (Fin.snoc (Fin.snoc v x) y) p ∧
          ∀ z, Realize E (Fin.snoc (Fin.snoc v x) z) p → z = y) →
        ∃ B, ∀ y, E y B ↔ ∃ x, E x A ∧
          Realize E (Fin.snoc (Fin.snoc v x) y) p := by
  unfold replacement
  rw [realize_close]
  simp only [Realize, realize_relation, Fin.snoc_last, Fin.snoc_castSucc]
  have h3 (v : Fin n → M) (a b c : M) :
      Fin.snoc (Fin.snoc (Fin.snoc v a) b) c ∘ (fun i => i.castSucc.castSucc.castSucc) = v := by
    ext i
    simp
  have h4 (v : Fin n → M) (a b c d : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) b) c) d ∘
        (fun i => i.castSucc.castSucc.castSucc.castSucc) = v := by
    ext i
    simp
  simp only [h3, h4, ← iff_def]

end SetLanguage

end PartitionConsistency

end OAI

end
