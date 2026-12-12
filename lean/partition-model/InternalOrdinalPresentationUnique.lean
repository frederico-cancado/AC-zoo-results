import InternalWellOrderCodes
import InternalPointwiseOperations

/-! Uniqueness of the graph as well as the ordinal in an order presentation. -/

namespace OAI.PartitionConsistency.InternalOrdinalPresentationUnique

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWellOrderCodes InternalPointedCollapse InternalPointwiseOperations InternalOrdinalBounds InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

/-- An internal well-order has a unique ordinal presentation graph. -/
theorem ordinalPresentation_graph_unique (model : Models E ZF)
    {domain rel a b f g : M}
    (p : OrdinalPresentation E domain rel a f) (q : OrdinalPresentation E domain rel b g) : f = g := by
  have ontoF := (realize_surjection E ![f, domain, a] 0 1 2).mp p.surjection
  have ontoG := (realize_surjection E ![g, domain, b] 0 1 2).mp q.surjection
  have collapse {o h : M} (pres : OrdinalPresentation E domain rel o h) (x u : M)
      (hx : E x domain) (hu : EdgeSpec E h x u) (z : M) :
      E z u ↔ ∃ y, E y domain ∧ EdgeSpec E rel y x ∧ EdgeSpec E h y z := by
    have onto := (realize_surjection E ![h, domain, o] 0 1 2).mp pres.surjection
    constructor
    · intro hzu
      have inO := ordinal_transitive E pres.ordinal
        (((realize_mapsTo E ![h, domain, o] 0 1 2).mp onto.1).2 x u hx hu) hzu
      obtain ⟨y, hy, hz⟩ := onto.2 z inO
      exact ⟨y, hy, (pres.order y x z u hy hx hz hu).mpr hzu, hz⟩
    · rintro ⟨y, hy, before, hz⟩
      exact (pres.order y x z u hy hx hz hu).mp before
  have agrees := collapses_agree E model ontoF.1 ontoG.1 (EdgeSpec E rel) (collapse p) (collapse q)
  have fOn := ((realize_mapsTo E ![f, domain, a] 0 1 2).mp ontoF.1).1
  have gOn := ((realize_mapsTo E ![g, domain, b] 0 1 2).mp ontoG.1).1
  have fValues := (realize_functionOn E ![f, domain] 0 1).mp fOn
  have gValues := (realize_functionOn E ![g, domain] 0 1).mp gOn
  apply graph_eq_of_edges E model fOn gOn
  intro x y
  constructor
  · intro xy
    obtain ⟨pair, pairIn, pairSpec⟩ := xy
    obtain ⟨x', hx', y', pairSpec'⟩ := fValues.1 pair pairIn
    obtain ⟨eqX, eqY⟩ := orderedPair_injective E pairSpec' pairSpec
    subst x'
    subst y'
    obtain ⟨z, xz, _⟩ := gValues.2 x hx'
    exact (agrees x y z hx' ⟨pair, pairIn, pairSpec⟩ xz).symm ▸ xz
  · intro xy
    obtain ⟨pair, pairIn, pairSpec⟩ := xy
    obtain ⟨x', hx', y', pairSpec'⟩ := gValues.1 pair pairIn
    obtain ⟨eqX, eqY⟩ := orderedPair_injective E pairSpec' pairSpec
    subst x'
    subst y'
    obtain ⟨z, xz, _⟩ := fValues.2 x hx'
    exact agrees x z y hx' xz ⟨pair, pairIn, pairSpec⟩ ▸ xz

#print axioms ordinalPresentation_graph_unique

end OAI.PartitionConsistency.InternalOrdinalPresentationUnique
