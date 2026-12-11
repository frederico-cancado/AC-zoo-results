import InternalFields

/-!
# Internal evaluation steps for linear combinations

A letter is an ordered pair of a scalar and a vector. The transition adds
its scalar multiple to the running sum. Replacement builds a single operation
table over the internal alphabet, with no choice of representatives.
-/

namespace OAI.PartitionConsistency.InternalLinearCombinationStep

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalWordFold

variable {M : Type*} (E : M → M → Prop)

private def combinationStep : Formula 4 :=
  .ex (.ex (.ex (.ex (.ex
    ((orderedPair 2 4 5).conj ((orderedPair 5 6 7).conj
      ((stepValue 1 6 7 8).conj (stepValue 0 4 8 3))))))))

private theorem realize_combinationStep (add action pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![add, action] pair) result) combinationStep ↔
      ∃ state letter scalar vector scaled,
        OrderedPairSpec E pair state letter ∧ OrderedPairSpec E letter scalar vector ∧
        StepValue E action scalar vector scaled ∧ StepValue E add state scaled result := by
  simp only [combinationStep, Realize, realize_orderedPair, realize_stepValue]
  rfl

private theorem existsUnique_actionValue (model : Models E ZF)
    {scalars vectors product action scalar vector : M}
    (cart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (maps : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (hs : E scalar scalars) (hv : E vector vectors) :
    ∃! result, E result vectors ∧ StepValue E action scalar vector result := by
  obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar vector
  have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp cart pair).mpr
    ⟨scalar, vector, hs, hv, ordered⟩
  have actionMap := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp maps
  obtain ⟨result, edge, unique⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionMap.1).2 pair hp
  refine ⟨result, ⟨actionMap.2 pair result hp edge, pair, ordered, edge⟩, ?_⟩
  intro other h
  obtain ⟨pair', ordered', edge'⟩ := h.2
  have eq := orderedPair_unique E model ordered' ordered
  rw [eq] at edge'
  exact unique other edge'

/-- The deterministic operation table for appending a scalar-vector term. -/
theorem exists_combinationStep (model : Models E ZF)
    {scalars vectors actionProduct action addSquare add : M}
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addCart : Realize E ![addSquare, vectors, vectors] (cartesian 0 1 2))
    (addMap : Realize E ![add, addSquare, vectors] (mapsTo 0 1 2)) :
    ∃ alphabet product op,
      Realize E ![alphabet, scalars, vectors] (cartesian 0 1 2) ∧
      Realize E ![product, vectors, alphabet] (cartesian 0 1 2) ∧
      Realize E ![op, product, vectors] (mapsTo 0 1 2) ∧
      ∀ state letter result, StepValue E op state letter result ↔
        E state vectors ∧ E letter alphabet ∧ ∃ scalar vector scaled,
          OrderedPairSpec E letter scalar vector ∧ StepValue E action scalar vector scaled ∧
            StepValue E add state scaled result := by
  obtain ⟨alphabet, alphabetCart⟩ := exists_cartesian E model scalars vectors
  obtain ⟨product, productCart⟩ := exists_cartesian E model vectors alphabet
  have actionOutput (a v r : M) (ha : E a scalars) (hv : E v vectors)
      (step : StepValue E action a v r) : E r vectors := by
    obtain ⟨p, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![actionProduct, scalars, vectors] 0 1 2).mp actionCart p).mpr
      ⟨a, v, ha, hv, ordered⟩
    exact ((realize_mapsTo E ![action, actionProduct, vectors] 0 1 2).mp actionMap).2 p r hp edge
  have addOutput (a b r : M) (ha : E a vectors) (hb : E b vectors)
      (step : StepValue E add a b r) : E r vectors := by
    obtain ⟨p, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![addSquare, vectors, vectors] 0 1 2).mp addCart p).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![add, addSquare, vectors] 0 1 2).mp addMap).2 p r hp edge
  have total (pair : M) (hp : E pair product) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc ![add, action] pair) result) combinationStep := by
    obtain ⟨state, letter, hs, hl, ordered⟩ :=
      ((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp productCart pair).mp hp
    obtain ⟨scalar, vector, ha, hv, orderedLetter⟩ :=
      ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    obtain ⟨scaled, ⟨hscaled, scale⟩, uniqueScale⟩ := existsUnique_actionValue E model actionCart actionMap ha hv
    obtain ⟨result, ⟨_, sum⟩, uniqueSum⟩ := existsUnique_stepValue E model addCart addMap hs hscaled
    refine ⟨result, (realize_combinationStep E add action pair result).mpr
      ⟨state, letter, scalar, vector, scaled, ordered, orderedLetter, scale, sum⟩, ?_⟩
    intro result' resultSpec
    obtain ⟨state', letter', scalar', vector', scaled', ordered', letterOrdered', scale', sum'⟩ :=
      (realize_combinationStep E add action pair result').mp resultSpec
    obtain ⟨eqState, eqLetter⟩ := orderedPair_injective E ordered' ordered
    subst state'
    subst letter'
    obtain ⟨eqScalar, eqVector⟩ := orderedPair_injective E letterOrdered' orderedLetter
    subst scalar'
    subst vector'
    have eqScaled := uniqueScale scaled' ⟨actionOutput scalar vector scaled' ha hv scale', scale'⟩
    subst scaled'
    exact uniqueSum result' ⟨addOutput state scaled result' hs hscaled sum', sum'⟩
  obtain ⟨op, graph, edges⟩ := exists_functionGraph E model combinationStep ![add, action] product total
  have spec (pair result : M) : EdgeSpec E op pair result ↔ E pair product ∧
      ∃ state letter scalar vector scaled,
        OrderedPairSpec E pair state letter ∧ OrderedPairSpec E letter scalar vector ∧
        StepValue E action scalar vector scaled ∧ StepValue E add state scaled result :=
    (realize_edge E ![op, pair, result] 0 1 2).symm.trans
      ((edges pair result).trans (and_congr_right fun _ => realize_combinationStep E add action pair result))
  have maps : Realize E ![op, product, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![op, product, vectors] 0 1 2).mpr ⟨graph, ?_⟩
    intro pair result hp edge
    obtain ⟨state, letter, hs, hl, ordered⟩ :=
      ((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp productCart pair).mp hp
    obtain ⟨scalar, vector, ha, hv, letterOrder⟩ :=
      ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    obtain ⟨_, state', letter', scalar', vector', scaled, ordered', letterOrdered', scale, sum⟩ := (spec pair result).mp edge
    obtain ⟨es, el⟩ := orderedPair_injective E ordered' ordered
    subst state'
    subst letter'
    obtain ⟨ea, ev⟩ := orderedPair_injective E letterOrdered' letterOrder
    subst scalar'
    subst vector'
    exact addOutput state scaled result hs (actionOutput scalar vector scaled ha hv scale) sum
  refine ⟨alphabet, product, op, alphabetCart, productCart, maps, ?_⟩
  intro state letter result
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨hp, state', letter', scalar, vector, scaled, ordered', letterOrder, scale, sum⟩ := (spec pair result).mp edge
    obtain ⟨es, el⟩ := orderedPair_injective E ordered' ordered
    subst state'
    subst letter'
    obtain ⟨state2, letter2, hs, hl, ordered2⟩ := ((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp productCart pair).mp hp
    obtain ⟨eqState, eqLetter⟩ := orderedPair_injective E ordered2 ordered
    subst state2
    subst letter2
    exact ⟨hs, hl, scalar, vector, scaled, letterOrder, scale, sum⟩
  · rintro ⟨hs, hl, scalar, vector, scaled, letterOrder, scale, sum⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model state letter
    have hp := ((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp productCart pair).mpr
      ⟨state, letter, hs, hl, ordered⟩
    exact ⟨pair, ordered, (spec pair result).mpr ⟨hp, state, letter, scalar, vector, scaled, ordered, letterOrder, scale, sum⟩⟩

end OAI.PartitionConsistency.InternalLinearCombinationStep
