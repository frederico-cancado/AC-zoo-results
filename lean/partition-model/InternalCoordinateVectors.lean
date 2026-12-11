import InternalFunctionSpaces

/-!
# Internal coordinate vectors

Coordinate functions are built by Replacement, with finite singleton support.
These are set functions in each model of ZF, independent of any field axioms.
-/

namespace OAI.PartitionConsistency.InternalCoordinateVectors

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFunctionSpaces

variable {M : Type*} (E : M → M → Prop)

private def coordinateValue : Formula 5 :=
  ((Formula.equal 3 0).conj (Formula.equal 4 2)).disj
    (((Formula.equal 3 0).neg).conj (Formula.equal 4 1))

private theorem realize_coordinateValue (a zero one x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![a, zero, one] x) y) coordinateValue ↔
      (x = a ∧ y = one) ∨ (x ≠ a ∧ y = zero) := by
  simp only [coordinateValue, Realize]
  rfl

/-- A coordinate vector is a function with one distinguished nonzero value. -/
theorem exists_coordinateVector (model : Models E ZF) {domain scalars zero one a : M}
    (hzero : E zero scalars) (hone : E one scalars) (distinct : one ≠ zero)
    (ha : E a domain) :
    ∃ vector, Realize E ![vector, domain, scalars] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
        ((x = a ∧ y = one) ∨ (x ≠ a ∧ y = zero))) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero vector support := by
  classical
  have total (x : M) (_ : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![a, zero, one] x) y) coordinateValue := by
    by_cases eq : x = a
    · exact ⟨one, (realize_coordinateValue E a zero one x one).mpr (.inl ⟨eq, rfl⟩),
        fun y hy => ((realize_coordinateValue E a zero one x y).mp hy).elim And.right
          (fun h => (h.1 eq).elim)⟩
    · exact ⟨zero, (realize_coordinateValue E a zero one x zero).mpr (.inr ⟨eq, rfl⟩),
        fun y hy => ((realize_coordinateValue E a zero one x y).mp hy).elim
          (fun h => (eq h.1).elim) And.right⟩
  obtain ⟨vector, graph, edges⟩ := exists_functionGraph E model coordinateValue ![a, zero, one] domain total
  have value (x y : M) : EdgeSpec E vector x y ↔ E x domain ∧
      ((x = a ∧ y = one) ∨ (x ≠ a ∧ y = zero)) :=
    (realize_edge E ![vector, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_coordinateValue E a zero one x y))
  have maps : Realize E ![vector, domain, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mpr ⟨graph, fun x y _ h => by
      rcases ((value x y).mp h).2 with h | h
      · exact h.2.symm ▸ hone
      · exact h.2.symm ▸ hzero⟩
  obtain ⟨empty, he⟩ := model emptySet IsZFAxiom.emptySet
  have emptySpec := (realize_empty E _ 0).mp he
  obtain ⟨support, supportSpec⟩ := exists_adjoin E model empty a
  have finite : Realize E ![support] finiteFormula :=
    adjoin_is_finite E model (empty_is_finite E model emptySpec) (emptySpec a) supportSpec
  refine ⟨vector, maps, value, support, finite, fun x => ?_⟩
  constructor
  · intro hx
    have eq : x = a := ((supportSpec x).mp hx).resolve_left (emptySpec x)
    subst x
    exact ⟨ha, one, (value a one).mpr ⟨ha, .inl ⟨rfl, rfl⟩⟩, distinct⟩
  · rintro ⟨_, c, hval, nonzero⟩
    rcases ((value x c).mp hval).2 with h | h
    · exact (supportSpec x).mpr (.inr h.1)
    · exact (nonzero h.2).elim

end OAI.PartitionConsistency.InternalCoordinateVectors
