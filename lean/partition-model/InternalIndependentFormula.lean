import InternalIndependentSubsets

/-! First-order formula for internal linear independence. -/

namespace OAI.PartitionConsistency.InternalIndependentFormula

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalLinearBasis InternalIndependentSubsets

variable {M : Type*} (E : M → M → Prop)

def independentFormula {n : ℕ} (w scalars vectors generating scalarZero zero alphabet eval : Fin n) : Formula n :=
  let independent : Formula 8 := .all (.all ((combination 0 1 3 6 8 9).imp
    ((wordFold 0 6 7 2 5 8 5).imp (.all (.all ((edge 9 10 11).imp (Formula.equal 11 4)))))))
  rename ![w, scalars, vectors, generating, scalarZero, zero, alphabet, eval]
    ((subset 3 2).conj independent : Formula 8)

theorem realize_independentFormula {n : ℕ} (v : Fin n → M)
    (w scalars vectors generating scalarZero zero alphabet eval : Fin n) :
    Realize E v (independentFormula w scalars vectors generating scalarZero zero alphabet eval) ↔
      Independent E (v w) (v scalars) (v vectors) (v generating) (v scalarZero) (v zero) (v alphabet) (v eval) := by
  simp [independentFormula, Independent, Realize, realize_subset, realize_combination, realize_wordFold,
    realize_edge, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

#print axioms realize_independentFormula

end OAI.PartitionConsistency.InternalIndependentFormula
