import Init

/-!
# Enumerating a set with a section for proper initial enumerations

This transcribes the first paragraph of §4 of Frederico Cançado's
*Bases over one fixed field and the axiom of choice*, source commit `74eb32d`.
The well-ordered index and its no-injection property are explicit inputs. The
step takes the history on the current initial segment. For a history that is
an injection, it returns a fresh point or stops when the range is all of `X`.
The section that supplies this step and the ordinal coding in the manuscript
are separate arguments.
-/

namespace ACZoo.FixedFieldBases

universe u v

/-- A rule for extending partial enumerations along a well-order. -/
structure EnumerationStep {I : Type u} (earlier : I → I → Prop) (X : Type v) where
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

end ACZoo.FixedFieldBases
