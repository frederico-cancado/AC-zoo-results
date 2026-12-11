import InternalCoordinateIndependence

/-!
# Restricting internal linearly independent families

Finite combinations over a subset are also combinations over the containing
set. This lets coordinate-unit independence pass to each character slice.
-/

namespace OAI.PartitionConsistency.InternalIndependentSubsets

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis

variable {M : Type*} (E : M → M → Prop)

/-- A finite combination over a subset is a finite combination over the
larger set, with the same code and coefficient graph. -/
theorem combination_mono {w scalars small large alphabet code coefficients : M}
    (sub : ∀ x, E x small → E x large)
    (h : Combination E w scalars small alphabet code coefficients) :
    Combination E w scalars large alphabet code coefficients := by
  obtain ⟨length, vectors, word, hn, coef, inj, wordMap, pair, terms⟩ := h
  have old := (realize_injection E ![vectors, length, small] 0 1 2).mp inj
  have oldMap := (realize_mapsTo E ![vectors, length, small] 0 1 2).mp old.1
  have newMap : Realize E ![vectors, length, large] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![vectors, length, large] 0 1 2).mpr
      ⟨oldMap.1, fun x y hx edge => sub y (oldMap.2 x y hx edge)⟩
  have newInj : Realize E ![vectors, length, large] (injection 0 1 2) :=
    (realize_injection E ![vectors, length, large] 0 1 2).mpr ⟨newMap, old.2⟩
  exact ⟨length, vectors, word, hn, coef, newInj, wordMap, pair, terms⟩

def Independent (w scalars vectors set scalarZero vectorZero alphabet eval : M) : Prop :=
  (∀ x, E x set → E x vectors) ∧
  ∀ code coefficients, Combination E w scalars set alphabet code coefficients →
    WordFold E w alphabet eval vectors vectorZero code vectorZero →
      ∀ i c, EdgeSpec E coefficients i c → c = scalarZero

/-- Every internal subset of an independent set is independent. -/
theorem independent_subset {w scalars vectors small large scalarZero vectorZero alphabet eval : M}
    (independent : Independent E w scalars vectors large scalarZero vectorZero alphabet eval)
    (sub : ∀ x, E x small → E x large) : Independent E w scalars vectors small scalarZero vectorZero alphabet eval := by
  refine ⟨fun x hx => independent.1 x (sub x hx), ?_⟩
  intro code coefficients h fold i c edge
  exact independent.2 code coefficients (combination_mono E sub h) fold i c edge

end OAI.PartitionConsistency.InternalIndependentSubsets
