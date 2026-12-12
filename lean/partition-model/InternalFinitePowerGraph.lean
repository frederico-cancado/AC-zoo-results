import InternalFinitePowerSet
import InternalPowerSets
import InternalPointReachabilitySystem

/-! Uniform power sets of an internal family of finite sets. -/

namespace OAI.PartitionConsistency.InternalFinitePowerGraph

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalFiniteSets InternalFiniteRanges InternalFinitePowerSet InternalPowerSets InternalPointReachabilitySystem

variable {M : Type*} (E : M → M → Prop)

private def powerImageValue : Formula 3 := .ex ((edge 0 1 3).conj (powerSetOf 3 2))

private theorem realize_powerImageValue (graph input result : M) :
    Realize E (Fin.snoc (Fin.snoc ![graph] input) result) powerImageValue ↔
      ∃ s, EdgeSpec E graph input s ∧ PowerSetSpec E s result := by
  simp [powerImageValue, Realize, realize_edge, realize_powerSetOf]

/-- An internal family of finite sets has an internal family of their
finite power sets. -/
theorem exists_finitePowerImageGraph (model : Models E ZF) {domain graph : M}
    (on : Realize E ![graph, domain] (functionOn 0 1))
    (finiteOutputs : ∀ i s, EdgeSpec E graph i s → Realize E ![s] finiteFormula) :
    ∃ powers, Realize E ![powers, domain] (functionOn 0 1) ∧
      (∀ i p, EdgeSpec E powers i p ↔ E i domain ∧ ∃ s, EdgeSpec E graph i s ∧ PowerSetSpec E s p) ∧
      ∀ i p, EdgeSpec E powers i p → Realize E ![p] finiteFormula := by
  have total (i : M) (hi : E i domain) : ∃! p,
      Realize E (Fin.snoc (Fin.snoc ![graph] i) p) powerImageValue := by
    obtain ⟨s, edge, unique⟩ := ((realize_functionOn E ![graph, domain] 0 1).mp on).2 i hi
    obtain ⟨p, powerSpec⟩ := exists_powerSet E model s
    refine ⟨p, (realize_powerImageValue E graph i p).mpr ⟨s, edge, powerSpec⟩, ?_⟩
    intro q h
    obtain ⟨other, otherEdge, otherPower⟩ := (realize_powerImageValue E graph i q).mp h
    have same := unique other otherEdge
    subst other
    exact powerSet_unique E model otherPower powerSpec
  obtain ⟨powers, powersOn, edgesRaw⟩ := exists_functionGraph E model powerImageValue ![graph] domain total
  have edges (i p : M) : EdgeSpec E powers i p ↔ E i domain ∧ ∃ s, EdgeSpec E graph i s ∧ PowerSetSpec E s p :=
    (realize_edge E ![powers, i, p] 0 1 2).symm.trans
      ((edgesRaw i p).trans (and_congr_right fun _ => realize_powerImageValue E graph i p))
  refine ⟨powers, powersOn, edges, ?_⟩
  intro i p edge
  obtain ⟨_, s, sEdge, power⟩ := (edges i p).mp edge
  exact finite_powerSet E model (finiteOutputs i s sEdge) power

/-- For every point and finite word family, collect all subsets of its
finite reachable set as a finite internal family. -/
theorem exists_reachableSubsetFamilies (model : Models E ZF)
    {w labels points transitions : M} (system : PointReachabilitySystem E w labels points transitions) :
    ∃ powers, Realize E ![powers, system.pointInputs] (functionOn 0 1) ∧
      (∀ pair p, EdgeSpec E powers pair p ↔ E pair system.pointInputs ∧ ∃ reached,
        EdgeSpec E system.pointReach pair reached ∧ PowerSetSpec E reached p) ∧
      (∀ pair p, EdgeSpec E powers pair p → Realize E ![p] finiteFormula) ∧
      ∀ pair p d, EdgeSpec E powers pair p → E d p →
        Realize E ![d] finiteFormula ∧ ∀ x, E x d → E x points := by
  have pointOn := ((realize_mapsTo E ![system.pointReach, system.pointInputs, system.finiteSets] 0 1 2).mp system.pointMap).1
  obtain ⟨powers, on, edges, finite⟩ := exists_finitePowerImageGraph E model pointOn
    (fun pair reached edge => (system.pointFinite pair reached edge).1)
  refine ⟨powers, on, edges, finite, ?_⟩
  intro pair p d edge member
  obtain ⟨_, reached, reachedEdge, power⟩ := (edges pair p).mp edge
  have sub := (power d).mp member
  have reachedFinite := system.pointFinite pair reached reachedEdge
  exact ⟨finite_of_subset E model reachedFinite.1 sub, fun x hx => reachedFinite.2 x (sub x hx)⟩

#print axioms exists_reachableSubsetFamilies
#print axioms exists_finitePowerImageGraph

end OAI.PartitionConsistency.InternalFinitePowerGraph
