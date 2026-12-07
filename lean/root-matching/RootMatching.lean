import Init

/-!
# The final root-matching step in the algebraic-closure finite-choice argument

Source: algebraic_closures.tex, section 4, proof of thm:acfin, final paragraph.
This module proves a conditional abstract lemma, not the full field theorem.
All algebraic and set-theoretic interfaces remain explicit hypotheses below.
No classical reasoning or witness-to-function choice is used in this module.
-/

namespace ACZoo.RootMatching

universe u v w z

/-- Constructive unique existence, written out to keep this package Init-only. -/
def UniqueWitness {α : Sort u} (P : α → Prop) : Prop :=
  ∃ a, P a ∧ ∀ b, P b → b = a

/--
The data used in the final paragraph of the source proof.  In the intended
application C and D are supplied algebraic closures, label i a is x_(i,a),
map is the supplied base-field isomorphism, and distinguished i is y_(i,1).

Root preservation in the reflection direction is sufficient: if map c is a
target root, then c is a source root.  A field/polynomial formalization would
have to prove this hypothesis; it is not derived here from opaque field names.
-/
structure RootSystem (I : Type u) (A : I → Type v) (C : Type w) (D : Type z) where
  map : C → D
  label : (i : I) → A i → C
  distinguished : I → D
  sourceRoot : I → C → Prop
  targetRoot : I → D → Prop
  mapInjective : ∀ {c c' : C}, map c = map c' → c = c'
  mapSurjective : ∀ d : D, ∃ c : C, map c = d
  labelsInjective : ∀ (i : I) {a b : A i}, label i a = label i b → a = b
  rootsExhausted : ∀ (i : I) (c : C), sourceRoot i c → ∃ a : A i, label i a = c
  rootsReflected : ∀ (i : I) (c : C), targetRoot i (map c) → sourceRoot i c
  distinguishedIsRoot : ∀ i : I, targetRoot i (distinguished i)

variable {I : Type u} {A : I → Type v} {C : Type w} {D : Type z}

/-- The matching equation that singles out the selected source label. -/
def MatchesAt (r : RootSystem I A C D) (i : I) (a : A i) : Prop :=
  r.map (r.label i a) = r.distinguished i

/--
The main result: for every index, exactly one source label maps to the
specified target root.  The conclusion stays in Prop and uses no choice.
-/
theorem unique_matching_label (r : RootSystem I A C D) (i : I) :
    UniqueWitness (MatchesAt r i) := by
  obtain ⟨c, hc⟩ := r.mapSurjective (r.distinguished i)
  have ht : r.targetRoot i (r.map c) := hc.symm ▸ r.distinguishedIsRoot i
  have hs : r.sourceRoot i c := r.rootsReflected i c ht
  obtain ⟨a, ha⟩ := r.rootsExhausted i c hs
  have hm : MatchesAt r i a := (congrArg r.map ha).trans hc
  refine ⟨a, hm, ?_⟩
  intro b hb
  exact r.labelsInjective i (r.mapInjective (hb.trans hm.symm))

/-- The full family of uniquely defined matches; still only a proposition. -/
theorem functional_relation (r : RootSystem I A C D) :
    ∀ i : I, UniqueWitness (MatchesAt r i) :=
  unique_matching_label r

/-- A supplied dependent function is a matching selector exactly when it
satisfies the source proof's defining equation at every index. -/
def IsMatchingSelector (r : RootSystem I A C D) (f : (i : I) → A i) : Prop :=
  ∀ i, MatchesAt r i (f i)

/-- Any two matching selectors agree pointwise, without function extensionality. -/
theorem matching_selectors_agree (r : RootSystem I A C D)
    (f g : (i : I) → A i)
    (hf : IsMatchingSelector r f) (hg : IsMatchingSelector r g) :
    ∀ i, f i = g i := by
  intro i
  exact r.labelsInjective i (r.mapInjective ((hf i).trans (hg i).symm))

/--
Stronger, Type-level inputs for an executable selector: an actual inverse
procedure and an actual root-label decoder.  These are supplied data, not
functions extracted from the propositional surjectivity/exhaustiveness fields.
-/
structure RootDecoders (r : RootSystem I A C D) where
  preimage : D → C
  rightInverse : ∀ d, r.map (preimage d) = d
  decode : ∀ (i : I) (c : C), r.sourceRoot i c → { a : A i // r.label i a = c }

/-- Construct a match using the explicitly supplied inverse and decoder. -/
def decodedMatch (r : RootSystem I A C D) (d : RootDecoders r) (i : I) :
    { a : A i // MatchesAt r i a } := by
  let c := d.preimage (r.distinguished i)
  have hc : r.map c = r.distinguished i := d.rightInverse (r.distinguished i)
  have ht : r.targetRoot i (r.map c) := hc.symm ▸ r.distinguishedIsRoot i
  have hs : r.sourceRoot i c := r.rootsReflected i c ht
  let a := d.decode i c hs
  exact ⟨a.val, (congrArg r.map a.property).trans hc⟩

/-- A constructive selector when inverse/decoder data have explicitly been supplied. -/
def selectorOfDecoders (r : RootSystem I A C D) (d : RootDecoders r) :
    (i : I) → A i :=
  fun i => (decodedMatch r d i).val

theorem selectorOfDecoders_matches (r : RootSystem I A C D) (d : RootDecoders r) :
    IsMatchingSelector r (selectorOfDecoders r d) :=
  fun i => (decodedMatch r d i).property

end ACZoo.RootMatching
