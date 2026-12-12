import InternalUniformFiniteReachability
import InternalFiniteSingletonMap

/-! Finite-word-family reachability from singleton starting points. -/

namespace OAI.PartitionConsistency.InternalPointFiniteReachability

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordInduction InternalFiniteSingletonMap

variable {M : Type*} (E : M → M → Prop)

private def pointReachValue : Formula 4 :=
  .ex (.ex (.ex (.ex ((orderedPair 2 4 5).conj ((edge 0 4 6).conj
    ((orderedPair 7 6 5).conj (edge 1 7 3)))))))

private theorem realize_pointReachValue (singletons reachable pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![singletons, reachable] pair) result) pointReachValue ↔
      ∃ point family singleton input, OrderedPairSpec E pair point family ∧ EdgeSpec E singletons point singleton ∧
        OrderedPairSpec E input singleton family ∧ EdgeSpec E reachable input result := by
  simp [pointReachValue, Realize, realize_orderedPair, realize_edge]

/-- Restrict a uniform finite reachability graph to singleton starts,
collecting all point/family outputs in one internal graph. -/
theorem exists_pointFiniteReachability (model : Models E ZF)
    {points finiteSets wordFamilies reachInputs reachable : M}
    (finiteSpec : ∀ s, E s finiteSets ↔ (∀ x, E x s → E x points) ∧ Realize E ![s] finiteFormula)
    (reachCart : Realize E ![reachInputs, finiteSets, wordFamilies] (cartesian 0 1 2))
    (reachMap : Realize E ![reachable, reachInputs, finiteSets] (mapsTo 0 1 2)) :
    ∃ singletons pointInputs pointReach,
      Realize E ![singletons, points, finiteSets] (mapsTo 0 1 2) ∧
      (∀ point singleton, EdgeSpec E singletons point singleton ↔ E point points ∧ ∀ x, E x singleton ↔ x = point) ∧
      Realize E ![pointInputs, points, wordFamilies] (cartesian 0 1 2) ∧
      Realize E ![pointReach, pointInputs, finiteSets] (mapsTo 0 1 2) ∧
      (∀ pair result, EdgeSpec E pointReach pair result ↔ E pair pointInputs ∧ ∃ point family singleton input,
        OrderedPairSpec E pair point family ∧ EdgeSpec E singletons point singleton ∧
          OrderedPairSpec E input singleton family ∧ EdgeSpec E reachable input result) ∧
      ∀ pair result, EdgeSpec E pointReach pair result →
        Realize E ![result] finiteFormula ∧ ∀ x, E x result → E x points := by
  obtain ⟨singletons, singletonMap, singletonEdges⟩ := exists_finiteSingletonMap E model finiteSpec
  obtain ⟨pointInputs, pointCart⟩ := exists_cartesian E model points wordFamilies
  have singletonInfo := (realize_mapsTo E ![singletons, points, finiteSets] 0 1 2).mp singletonMap
  have reachInfo := (realize_mapsTo E ![reachable, reachInputs, finiteSets] 0 1 2).mp reachMap
  have total (pair : M) (hp : E pair pointInputs) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![singletons, reachable] pair) result) pointReachValue := by
    obtain ⟨point, family, hpnt, hfamily, ordered⟩ :=
      ((realize_cartesian E ![pointInputs, points, wordFamilies] 0 1 2).mp pointCart pair).mp hp
    obtain ⟨singleton, singletonEdge, singletonUnique⟩ :=
      ((realize_functionOn E ![singletons, points] 0 1).mp singletonInfo.1).2 point hpnt
    have singletonIn := singletonInfo.2 point singleton hpnt singletonEdge
    obtain ⟨input, inputPair⟩ := orderedPair_exists E model singleton family
    have inputIn := ((realize_cartesian E ![reachInputs, finiteSets, wordFamilies] 0 1 2).mp reachCart input).mpr
      ⟨singleton, family, singletonIn, hfamily, inputPair⟩
    obtain ⟨result, edge, unique⟩ := ((realize_functionOn E ![reachable, reachInputs] 0 1).mp reachInfo.1).2 input inputIn
    refine ⟨result, (realize_pointReachValue E singletons reachable pair result).mpr
      ⟨point, family, singleton, input, ordered, singletonEdge, inputPair, edge⟩, ?_⟩
    intro other h
    obtain ⟨point', family', singleton', input', ordered', singletonEdge', inputPair', edge'⟩ :=
      (realize_pointReachValue E singletons reachable pair other).mp h
    obtain ⟨ep, ef⟩ := orderedPair_injective E ordered' ordered
    subst point'
    subst family'
    have es := singletonUnique singleton' singletonEdge'
    subst singleton'
    have ei := orderedPair_unique E model inputPair' inputPair
    subst input'
    exact unique other edge'
  obtain ⟨pointReach, on, edgesRaw⟩ := exists_functionGraph E model pointReachValue ![singletons, reachable] pointInputs total
  have edges (pair result : M) : EdgeSpec E pointReach pair result ↔ E pair pointInputs ∧ ∃ point family singleton input,
      OrderedPairSpec E pair point family ∧ EdgeSpec E singletons point singleton ∧
        OrderedPairSpec E input singleton family ∧ EdgeSpec E reachable input result :=
    (realize_edge E ![pointReach, pair, result] 0 1 2).symm.trans
      ((edgesRaw pair result).trans (and_congr_right fun _ => realize_pointReachValue E singletons reachable pair result))
  have map : Realize E ![pointReach, pointInputs, finiteSets] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![pointReach, pointInputs, finiteSets] 0 1 2).mpr ⟨on, ?_⟩
    intro pair result hp edge
    obtain ⟨_, point, family, singleton, input, _, singletonEdge, inputPair, inputEdge⟩ := (edges pair result).mp edge
    have inputIn := edge_mem_domain E reachInfo.1 inputEdge
    exact reachInfo.2 input result inputIn inputEdge
  refine ⟨singletons, pointInputs, pointReach, singletonMap, singletonEdges, pointCart, map, edges, ?_⟩
  intro pair result edge
  have pairIn := edge_mem_domain E ((realize_mapsTo E ![pointReach, pointInputs, finiteSets] 0 1 2).mp map).1 edge
  have resultIn := ((realize_mapsTo E ![pointReach, pointInputs, finiteSets] 0 1 2).mp map).2 pair result pairIn edge
  exact ⟨((finiteSpec result).mp resultIn).2, ((finiteSpec result).mp resultIn).1⟩

#print axioms exists_pointFiniteReachability

end OAI.PartitionConsistency.InternalPointFiniteReachability
