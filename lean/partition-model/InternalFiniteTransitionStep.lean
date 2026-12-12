import InternalBasisTransitionFamily
import InternalFiniteFamilyUnion

/-! A single label sends a finite set through finitely branching transitions. -/

namespace OAI.PartitionConsistency.InternalFiniteTransitionStep

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordInduction InternalFiniteSets InternalFiniteFamilyUnion

variable {M : Type*} (E : M → M → Prop)

private def transitionAt : Formula 4 := .ex ((orderedPair 4 0 2).conj (edge 1 4 3))

private theorem realize_transitionAt (label transitions point result : M) :
    Realize E (Fin.snoc (Fin.snoc ![label, transitions] point) result) transitionAt ↔
      ∃ pair, OrderedPairSpec E pair label point ∧ EdgeSpec E transitions pair result := by
  simp [transitionAt, Realize, realize_orderedPair, realize_edge]

/-- The union of all one-step transition sets from an internal finite set is
internally finite, uniformly in the supplied label. -/
theorem exists_finiteTransitionStep (model : Models E ZF)
    {labels points product transitions label source : M}
    (cart : Realize E ![product, labels, points] (cartesian 0 1 2))
    (transitionOn : Realize E ![transitions, product] (functionOn 0 1))
    (transitionFinite : ∀ pair out, EdgeSpec E transitions pair out →
      Realize E ![out] finiteFormula ∧ ∀ x, E x out → E x points)
    (labelIn : E label labels) (finite : Realize E ![source] finiteFormula)
    (sourceSub : ∀ x, E x source → E x points) :
    ∃ result, Realize E ![result] finiteFormula ∧
      (∀ x, E x result ↔ ∃ point pair out, E point source ∧ OrderedPairSpec E pair label point ∧
        EdgeSpec E transitions pair out ∧ E x out) ∧
      ∀ x, E x result → E x points := by
  have total (point : M) (hp : E point source) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![label, transitions] point) result) transitionAt := by
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model label point
    have pairIn := ((realize_cartesian E ![product, labels, points] 0 1 2).mp cart pair).mpr
      ⟨label, point, labelIn, sourceSub point hp, pairSpec⟩
    obtain ⟨out, edge, unique⟩ := ((realize_functionOn E ![transitions, product] 0 1).mp transitionOn).2 pair pairIn
    refine ⟨out, (realize_transitionAt E label transitions point out).mpr ⟨pair, pairSpec, edge⟩, ?_⟩
    intro other h
    obtain ⟨otherPair, otherPairSpec, otherEdge⟩ := (realize_transitionAt E label transitions point other).mp h
    have same := orderedPair_unique E model otherPairSpec pairSpec
    subst otherPair
    exact unique other otherEdge
  obtain ⟨family, familyOn, edgesRaw⟩ := exists_functionGraph E model transitionAt ![label, transitions] source total
  have edges (point out : M) : EdgeSpec E family point out ↔ E point source ∧ ∃ pair,
      OrderedPairSpec E pair label point ∧ EdgeSpec E transitions pair out :=
    (realize_edge E ![family, point, out] 0 1 2).symm.trans
      ((edgesRaw point out).trans (and_congr_right fun _ => realize_transitionAt E label transitions point out))
  obtain ⟨range, rangeSpec⟩ := exists_image E model familyOn (fun _ h => h)
  obtain ⟨result, resultSpec⟩ := exists_union E model range
  have resultEdges (x : M) : E x result ↔ ∃ point pair out, E point source ∧ OrderedPairSpec E pair label point ∧
      EdgeSpec E transitions pair out ∧ E x out := by
    rw [resultSpec x]
    constructor
    · rintro ⟨out, rangeIn, hx⟩
      obtain ⟨point, hp, edge⟩ := (rangeSpec out).mp rangeIn
      obtain ⟨_, pair, ordered, transitionEdge⟩ := (edges point out).mp edge
      exact ⟨point, pair, out, hp, ordered, transitionEdge, hx⟩
    · rintro ⟨point, pair, out, hp, ordered, transitionEdge, hx⟩
      exact ⟨out, (rangeSpec out).mpr ⟨point, hp, (edges point out).mpr ⟨hp, pair, ordered, transitionEdge⟩⟩, hx⟩
  have finiteResult := finite_union_of_finite_family E model finite familyOn
    (fun point out hp edge => by obtain ⟨_, pair, _, e⟩ := (edges point out).mp edge; exact (transitionFinite pair out e).1)
    (fun x => (resultSpec x).trans (by
      constructor
      · rintro ⟨out, rangeIn, hx⟩
        obtain ⟨point, hp, edge⟩ := (rangeSpec out).mp rangeIn
        exact ⟨point, out, hp, edge, hx⟩
      · rintro ⟨point, out, hp, edge, hx⟩
        exact ⟨out, (rangeSpec out).mpr ⟨point, hp, edge⟩, hx⟩))
  refine ⟨result, finiteResult, resultEdges, ?_⟩
  intro x hx
  obtain ⟨point, pair, out, _, _, edge, member⟩ := (resultEdges x).mp hx
  exact (transitionFinite pair out edge).2 x member

#print axioms exists_finiteTransitionStep

end OAI.PartitionConsistency.InternalFiniteTransitionStep
