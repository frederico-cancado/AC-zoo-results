import InternalIndependentFormula
import InternalLinearSpan

/-! First-order finite rank counterexample predicate. -/

namespace OAI.PartitionConsistency.InternalFiniteRankFormula

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalLinearBasis InternalIndependentSubsets InternalIndependentFormula InternalLinearSpan

variable {M : Type*} (E : M → M → Prop)

def spannedFormula {n : ℕ} (w scalars vectors generating zero alphabet eval point : Fin n) : Formula n :=
  rename ![w, scalars, vectors, generating, zero, alphabet, eval, point] spanned

theorem realize_spannedFormula {n : ℕ} (v : Fin n → M)
    (w scalars vectors generating zero alphabet eval point : Fin n) :
    Realize E v (spannedFormula w scalars vectors generating zero alphabet eval point) ↔
      Spanned E (v w) (v scalars) (v vectors) (v generating) (v zero) (v alphabet) (v eval) (v point) := by
  have env : v ∘ ![w, scalars, vectors, generating, zero, alphabet, eval, point] =
      ![v w, v scalars, v vectors, v generating, v zero, v alphabet, v eval, v point] := by
    funext i; fin_cases i <;> rfl
  simp only [spannedFormula, realize_rename, env]
  have env2 : Fin.snoc ![v w, v scalars, v vectors, v generating, v zero, v alphabet, v eval] (v point) =
      ![v w, v scalars, v vectors, v generating, v zero, v alphabet, v eval, v point] := by
    funext i; fin_cases i <;> rfl
  rw [← env2]
  exact realize_spanned E (v w) (v scalars) (v vectors) (v generating) (v zero) (v alphabet) (v eval) (v point)

/-- A counterexample consists of an m-element basis subset and an
independent family of successor(m) elements contained in its span. -/
def rankCounterexample : Formula 9 :=
  let conditions : Formula 14 :=
    (successor 13 8).conj <| (injection 11 8 9).conj <| (surjection 11 8 9).conj <|
    (injection 12 13 10).conj <| (surjection 12 13 10).conj <| (subset 9 7).conj <|
    (independentFormula 0 1 2 10 3 4 5 6).conj <|
      .all ((Formula.mem 14 10).imp (spannedFormula 0 1 2 9 4 5 6 14))
  .ex <| .ex <| .ex <| .ex <| .ex conditions

def rankClaim : Formula 9 := rankCounterexample.neg

theorem realize_rankCounterexample (w scalars vectors scalarZero zero alphabet eval basis m : M) :
    Realize E ![w, scalars, vectors, scalarZero, zero, alphabet, eval, basis, m] rankCounterexample ↔
      ∃ d generating coordEnum familyEnum successorSize,
        SuccessorSpec E successorSize m ∧
        Realize E ![coordEnum, m, d] (injection 0 1 2) ∧
        Realize E ![coordEnum, m, d] (surjection 0 1 2) ∧
        Realize E ![familyEnum, successorSize, generating] (injection 0 1 2) ∧
        Realize E ![familyEnum, successorSize, generating] (surjection 0 1 2) ∧
        (∀ b, E b d → E b basis) ∧
        Independent E w scalars vectors generating scalarZero zero alphabet eval ∧
        ∀ v, E v generating → Spanned E w scalars vectors d zero alphabet eval v := by
  simp [rankCounterexample, Realize, realize_successor, realize_injection, realize_surjection,
    realize_subset, realize_independentFormula, realize_spannedFormula,
    Fin.snoc, Fin.castLT, Fin.castPred]

#print axioms realize_rankCounterexample

end OAI.PartitionConsistency.InternalFiniteRankFormula
