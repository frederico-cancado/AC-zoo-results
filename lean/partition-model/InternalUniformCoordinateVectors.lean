import InternalPointwiseLaws
import InternalFiniteRanges

/-! A uniform internal family of arbitrary single-coordinate vectors. -/

namespace OAI.PartitionConsistency.InternalUniformCoordinateVectors

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFunctionSpaces InternalFiniteRanges InternalPointwiseOperations InternalSetOperations
open InternalWordFold

variable {M : Type*} (E : M → M → Prop)

private def coordinateValue : Formula 5 :=
  ((Formula.equal 3 0).conj (Formula.equal 4 2)).disj
    (((Formula.equal 3 0).neg).conj (Formula.equal 4 1))

private theorem realize_coordinateValue (index zero value x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![index, zero, value] x) y) coordinateValue ↔
      (x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero) := by
  simp only [coordinateValue, Realize]
  rfl

/-- Construct one single-coordinate function, allowing its value to be zero. -/
theorem exists_singleCoordinate (model : Models E ZF) {domain values zero value index : M}
    (zeroIn : E zero values) (valueIn : E value values) (_indexIn : E index domain) :
    ∃ vector, Realize E ![vector, domain, values] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
        ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero))) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero vector support := by
  classical
  have total (x : M) (_ : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![index, zero, value] x) y) coordinateValue := by
    by_cases eq : x = index
    · exact ⟨value, (realize_coordinateValue E index zero value x value).mpr (.inl ⟨eq, rfl⟩),
        fun y hy => ((realize_coordinateValue E index zero value x y).mp hy).elim And.right
          (fun h => (h.1 eq).elim)⟩
    · exact ⟨zero, (realize_coordinateValue E index zero value x zero).mpr (.inr ⟨eq, rfl⟩),
        fun y hy => ((realize_coordinateValue E index zero value x y).mp hy).elim
          (fun h => (eq h.1).elim) And.right⟩
  obtain ⟨vector, graph, edges⟩ := exists_functionGraph E model coordinateValue ![index, zero, value] domain total
  have vectorValues (x y : M) : EdgeSpec E vector x y ↔ E x domain ∧
      ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero)) :=
    (realize_edge E ![vector, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_coordinateValue E index zero value x y))
  have maps : Realize E ![vector, domain, values] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![vector, domain, values] 0 1 2).mpr ⟨graph, fun x y _ h => by
      rcases ((vectorValues x y).mp h).2 with h | h
      · exact h.2.symm ▸ valueIn
      · exact h.2.symm ▸ zeroIn⟩
  obtain ⟨empty, he⟩ := model emptySet IsZFAxiom.emptySet
  have emptySpec := (realize_empty E _ 0).mp he
  obtain ⟨singleton, singletonSpec⟩ := exists_adjoin E model empty index
  have finiteSingleton : Realize E ![singleton] finiteFormula :=
    adjoin_is_finite E model (empty_is_finite E model emptySpec) (emptySpec index) singletonSpec
  obtain ⟨support, supportSpec⟩ := InternalVectorSupports.exists_vectorSupport E model vector zero domain
  have finite : Realize E ![support] finiteFormula := by
    apply finite_of_subset E model finiteSingleton
    intro x hx
    obtain ⟨_, y, edge, nonzero⟩ := (supportSpec x).mp hx
    rcases ((vectorValues x y).mp edge).2 with ⟨eq, _⟩ | ⟨_, eq⟩
    · exact (singletonSpec x).mpr (.inr eq)
    · exact (nonzero eq).elim
  exact ⟨vector, maps, vectorValues, support, finite, supportSpec⟩

private def coordinatePair : Formula 4 :=
  .ex (.ex ((orderedPair 2 4 5).conj ((functionOn 3 0).conj
    (.all (.all ((edge 3 6 7).iff ((Formula.mem 6 0).conj
      (rename ![4, 1, 5, 6, 7] coordinateValue))))))))

private theorem realize_coordinatePair (domain zero pair vector : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, zero] pair) vector) coordinatePair ↔
      ∃ index value, OrderedPairSpec E pair index value ∧ Realize E ![vector, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
          ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero)) := by
  simp [coordinatePair, coordinateValue, Realize, realize_orderedPair, realize_functionOn, realize_edge,
    Fin.snoc, Fin.castLT, Fin.castPred]
  constructor
  · rintro ⟨i, v, hp, hf, h⟩
    exact ⟨i, v, hp, hf, fun x y => ⟨(h x y).1, fun ⟨hx, hv⟩ => (h x y).2 hx hv⟩⟩
  · rintro ⟨i, v, hp, hf, h⟩
    exact ⟨i, v, hp, hf, fun x y => ⟨(h x y).mp, fun hx hv => (h x y).mpr ⟨hx, hv⟩⟩⟩

/-- One internal graph uniformly assigns the one-coordinate vector to every
index and value, including zero values. -/
theorem exists_uniformCoordinateVectors (model : Models E ZF)
    {domain values zero vectors : M}
    (zeroIn : E zero values)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, values] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) :
    ∃ product family,
      Realize E ![product, domain, values] (cartesian 0 1 2) ∧
      Realize E ![family, product, vectors] (mapsTo 0 1 2) ∧
      ∀ index value vector, E index domain → E value values →
        (StepValue E family index value vector ↔ Realize E ![vector, domain] (functionOn 0 1) ∧
          ∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
            ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero))) := by
  obtain ⟨product, productSpec⟩ := exists_cartesian E model domain values
  have total (pair : M) (hp : E pair product) :
      ∃! vector, Realize E (Fin.snoc (Fin.snoc ![domain, zero] pair) vector) coordinatePair := by
    obtain ⟨index, value, hi, hv, ordered⟩ :=
      ((realize_cartesian E ![product, domain, values] 0 1 2).mp productSpec pair).mp hp
    obtain ⟨vector, maps, edges, _, _, _⟩ := exists_singleCoordinate E model zeroIn hv hi
    have graph := ((realize_mapsTo E ![vector, domain, values] 0 1 2).mp maps).1
    refine ⟨vector, (realize_coordinatePair E domain zero pair vector).mpr ⟨index, value, ordered, graph, edges⟩, ?_⟩
    intro other otherSpec
    obtain ⟨index', value', ordered', otherGraph, otherEdges⟩ :=
      (realize_coordinatePair E domain zero pair other).mp otherSpec
    obtain ⟨eqI, eqV⟩ := orderedPair_injective E ordered' ordered
    subst index'
    subst value'
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherEdges x y).trans (edges x y).symm
  obtain ⟨family, familyGraph, familyEdges⟩ :=
    exists_functionGraph E model coordinatePair ![domain, zero] product total
  have spec (pair vector : M) : EdgeSpec E family pair vector ↔ E pair product ∧
      ∃ index value, OrderedPairSpec E pair index value ∧ Realize E ![vector, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
          ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero)) :=
    (realize_edge E ![family, pair, vector] 0 1 2).symm.trans
      ((familyEdges pair vector).trans (and_congr_right fun _ => realize_coordinatePair E domain zero pair vector))
  have familyMap : Realize E ![family, product, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![family, product, vectors] 0 1 2).mpr ⟨familyGraph, ?_⟩
    intro pair vector hp edge
    obtain ⟨index, value, hi, hv, ordered⟩ :=
      ((realize_cartesian E ![product, domain, values] 0 1 2).mp productSpec pair).mp hp
    obtain ⟨_, index', value', ordered', graph, edges⟩ := (spec pair vector).mp edge
    obtain ⟨eqI, eqV⟩ := orderedPair_injective E ordered' ordered
    subst index'
    subst value'
    obtain ⟨canonical, cm, ce, support, fs, ss⟩ := exists_singleCoordinate E model zeroIn hv hi
    have eq := graph_eq_of_edges E model graph
      ((realize_mapsTo E ![canonical, domain, values] 0 1 2).mp cm).1
      (fun x y => (edges x y).trans (ce x y).symm)
    subst vector
    exact (finite canonical).mpr ⟨cm, support, fs, ss⟩
  refine ⟨product, family, productSpec, familyMap, ?_⟩
  intro index value vector hi hv
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨_, index', value', ordered', graph, edges⟩ := (spec pair vector).mp edge
    obtain ⟨eqI, eqV⟩ := orderedPair_injective E ordered' ordered
    subst index'
    subst value'
    exact ⟨graph, edges⟩
  · rintro ⟨graph, edges⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model index value
    have hp := ((realize_cartesian E ![product, domain, values] 0 1 2).mp productSpec pair).mpr
      ⟨index, value, hi, hv, ordered⟩
    exact ⟨pair, ordered, (spec pair vector).mpr ⟨hp, index, value, ordered, graph, edges⟩⟩

end OAI.PartitionConsistency.InternalUniformCoordinateVectors
