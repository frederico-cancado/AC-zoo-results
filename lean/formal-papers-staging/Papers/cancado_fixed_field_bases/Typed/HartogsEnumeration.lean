/-
Adapted from Frederico Cançado’s AC ZOO archive: lean/research/HartogsEnumeration.lean
Repository: https://github.com/frederico-cancado/AC-zoo-results
Source revision: 9c014f843f3ed467e6e704ec64581d160e37fcd2
Source material is licensed CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
The source formalization was developed with Codex assistance. This adaptation changes
module paths and namespaces, and removes in-source axiom reports for package tooling.
-/

module

public import Init


/-!
# Enumerating a set with a section for proper initial enumerations

This transcribes the first paragraph of §4 of Frederico Cançado's
*Bases over one fixed field and the axiom of choice*, source commit `74eb32d`.
The well-ordered index and its no-injection property are explicit inputs. The
step takes the history on the current initial segment. For a history that is
an injection, it returns a fresh point or stops when the range is all of `X`.
The section that supplies this step and the ordinal coding in the manuscript
are separate arguments. The final theorem checks the least-code argument in
the second paragraph of §4, with coverage and separation of codes supplied.
-/

@[expose] public section

namespace Papers.cancado_fixed_field_bases

namespace ACZoo.FixedFieldBases

universe u v

/-- A rule for extending partial enumerations along a well-order. -/
structure EnumerationStep {I : Type u} (earlier : I → I → Prop) (X : Type v) where
  /-- The optional next value selected from the previous history. -/
  next : (i : I) → ((j : I) → earlier j i → Option X) → Option X
  fresh : ∀ i history x, next i history = some x →
    ∀ j (before : earlier j i), history j before ≠ some x
  exhausted : ∀ i history,
    (∀ j (before : earlier j i), (history j before).isSome) →
    (∀ j k (beforeJ : earlier j i) (beforeK : earlier k i) x,
      history j beforeJ = some x → history k beforeK = some x → j = k) →
    next i history = none → ∀ x, ∃ j, ∃ before : earlier j i, history j before = some x

variable {I : Type u} {X : Type v} {earlier : I → I → Prop}

private def enumerate (wellFounded : WellFounded earlier) (step : EnumerationStep earlier X) :
    I → Option X :=
  wellFounded.fix step.next

private theorem enumerate_step (wellFounded : WellFounded earlier)
    (step : EnumerationStep earlier X) (i : I) :
    enumerate wellFounded step i = step.next i (fun j _ => enumerate wellFounded step j) :=
  wellFounded.fix_eq _ _

private theorem enumerate_injective_on_successes (wellFounded : WellFounded earlier)
    (step : EnumerationStep earlier X)
    (order : ∀ i j, earlier i j ∨ i = j ∨ earlier j i) {i j : I} {x : X}
    (hi : enumerate wellFounded step i = some x) (hj : enumerate wellFounded step j = some x) :
    i = j := by
  rcases order i j with before | eq | after
  · rw [enumerate_step] at hj
    exact False.elim (step.fresh j _ x hj i before hi)
  · exact eq
  · rw [enumerate_step] at hi
    exact False.elim (step.fresh i _ x hi j after hj)

private theorem exists_minimal (wellFounded : WellFounded earlier)
    (em : ∀ p : Prop, p ∨ ¬ p) (p : I → Prop) {i : I} (member : p i) :
    ∃ k, p k ∧ ∀ j, earlier j k → ¬ p j := by
  induction i using wellFounded.induction with
  | h i ih =>
      rcases em (∃ j, earlier j i ∧ p j) with hasEarlier | noEarlier
      · obtain ⟨j, before, property⟩ := hasEarlier
        exact ih j before property
      · exact ⟨i, member, fun j before property => noEarlier ⟨j, before, property⟩⟩

/-- A uniform extending rule and a no-injection bound yield a bijection from a strict
initial segment of the supplied well-order onto `X`. Excluded middle is explicit. -/
theorem hartogs_initialSegment (wellFounded : WellFounded earlier)
    (order : ∀ i j, earlier i j ∨ i = j ∨ earlier j i)
    (em : ∀ p : Prop, p ∨ ¬ p) (step : EnumerationStep earlier X)
    (noInjection : ∀ f : I → X, ¬ (∀ i j, f i = f j → i = j)) :
    ∃ cutoff : I, ∃ enumeration : {j // earlier j cutoff} → X,
      (∀ i j, enumeration i = enumeration j → i = j) ∧
      (∀ x, ∃ j, enumeration j = x) := by
  let values := enumerate wellFounded step
  have successInjective {i j : I} {x : X} (hi : values i = some x) (hj : values j = some x) :
      i = j := enumerate_injective_on_successes wellFounded step order hi hj
  have firstMissingCandidate : ∃ i, values i = none := by
    rcases em (∃ i, values i = none) with found | absent
    · exact found
    · have allSome (i : I) : (values i).isSome := by
        cases h : values i with
        | none => exact False.elim (absent ⟨i, h⟩)
        | some _ => rfl
      let f (i : I) := (values i).get (allSome i)
      have hf (i : I) : values i = some (f i) := (Option.some_get (allSome i)).symm
      exact False.elim (noInjection f (fun i j eq => successInjective (hf i) (eq ▸ hf j)))
  obtain ⟨candidate, missing⟩ := firstMissingCandidate
  obtain ⟨cutoff, stop, earlierSome⟩ :=
    exists_minimal wellFounded em (fun i => values i = none) missing
  have isSomeEarlier (j : I) (before : earlier j cutoff) : (values j).isSome := by
    cases h : values j with
    | none => exact False.elim (earlierSome j before h)
    | some _ => rfl
  let f (j : {i // earlier i cutoff}) := (values j.val).get (isSomeEarlier j.val j.property)
  have getEq (j : {i // earlier i cutoff}) : values j.val = some (f j) :=
    (Option.some_get (isSomeEarlier j.val j.property)).symm
  refine ⟨cutoff, f, ?_, ?_⟩
  · intro i j eq
    exact Subtype.ext (successInjective (getEq i) (eq ▸ getEq j))
  · intro x
    have stopped : step.next cutoff (fun j _ => values j) = none :=
      (enumerate_step wellFounded step cutoff).symm.trans stop
    obtain ⟨j, before, hj⟩ := step.exhausted cutoff _ isSomeEarlier
      (fun _ _ _ _ _ => successInjective) stopped x
    exact ⟨⟨j, before⟩, Option.some.inj ((getEq ⟨j, before⟩).symm.trans hj)⟩

/-- If each point has a code in a well-order and different points share no code,
their least codes give a well-order of the points. The code predicates need
no simultaneous Type-level choice of witnesses. -/
theorem wellOrder_from_separatedCodes {Code : Type u} {X : Type v} {lt : Code → Code → Prop}
    (wf : WellFounded lt) (trans : ∀ {a b c}, lt a b → lt b c → lt a c)
    (order : ∀ a b, lt a b ∨ a = b ∨ lt b a) (em : ∀ p : Prop, p ∨ ¬ p)
    (codes : X → Code → Prop) (coverage : ∀ x, ∃ c, codes x c)
    (separated : ∀ {x y c}, codes x c → codes y c → x = y) :
    ∃ r : X → X → Prop, WellFounded r ∧ (∀ {a b c}, r a b → r b c → r a c) ∧
      (∀ a b, r a b ∨ a = b ∨ r b a) := by
  let least (x : X) (c : Code) := codes x c ∧ ∀ d, lt d c → ¬ codes x d
  have existsLeast (x : X) : ∃ c, least x c := by
    obtain ⟨c, hc⟩ := coverage x
    exact exists_minimal wf em (codes x) hc
  have uniqueLeast {x : X} {a b : Code} (ha : least x a) (hb : least x b) : a = b := by
    rcases order a b with before | same | after
    · exact False.elim (hb.2 a before ha.1)
    · exact same
    · exact False.elim (ha.2 b after hb.1)
  let r (x y : X) := ∃ a b, least x a ∧ least y b ∧ lt a b
  refine ⟨r, ⟨?_⟩, ?_, ?_⟩
  · have accessible (c : Code) : ∀ x, least x c → Acc r x := by
      induction c using wf.induction with
      | h c ih =>
          intro x hx
          apply Acc.intro x
          intro y hy
          obtain ⟨d, e, yd, xe, de⟩ := hy
          exact ih d (uniqueLeast xe hx ▸ de) y yd
    intro x
    obtain ⟨c, atC⟩ := existsLeast x
    exact accessible c x atC
  · intro x y z hxy hyz
    obtain ⟨a, b, xa, yb, ab⟩ := hxy
    obtain ⟨b', c, yb', zc, bc⟩ := hyz
    exact ⟨a, c, xa, zc, trans (uniqueLeast yb yb' ▸ ab) bc⟩
  · intro x y
    obtain ⟨a, xa⟩ := existsLeast x
    obtain ⟨b, yb⟩ := existsLeast y
    rcases order a b with before | same | after
    · exact Or.inl ⟨a, b, xa, yb, before⟩
    · exact Or.inr (Or.inl (separated (same ▸ xa.1) yb.1))
    · exact Or.inr (Or.inr ⟨b, a, yb, xa, after⟩)

end ACZoo.FixedFieldBases

end Papers.cancado_fixed_field_bases
