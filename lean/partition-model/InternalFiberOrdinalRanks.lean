import InternalFiberPrefixes
import InternalWellOrderCodes

/-!
# Ordinal ranks of fiber prefixes

Each earlier-fiber set has a unique ordinal order type. Replacement assembles
these order types into an internal rank graph. Finiteness of these ordinals
and strict growth of the rank graph are separate obligations.
-/

namespace OAI.PartitionConsistency.InternalFiberOrdinalRanks

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalOrdinalBounds InternalOrdinalOrder InternalWellOrderCodes
open InternalFiberPrefixes

variable {M : Type*} (E : M → M → Prop)

private def membershipPair : Formula 1 :=
  .ex (.ex ((orderedPair 0 1 2).conj (Formula.mem 1 2)))

private theorem realize_membershipPair (pair : M) :
    Realize E (Fin.snoc Fin.elim0 pair) membershipPair ↔
      ∃ x y, OrderedPairSpec E pair x y ∧ E x y := by
  simp [membershipPair, Realize, realize_orderedPair, Fin.snoc, Fin.castPred, Fin.castLT]

/-- The membership order restricted to an internal ordinal is an internal
binary relation. -/
theorem exists_ordinalMembershipRelation (model : Models E ZF) (theta : M) :
    ∃ relation, ∀ x y, EdgeSpec E relation x y ↔ E x theta ∧ E y theta ∧ E x y := by
  obtain ⟨square, hs⟩ := exists_cartesian E model theta theta
  have squareSpec := (realize_cartesian E ![square, theta, theta] 0 1 2).mp hs
  obtain ⟨relation, hr⟩ := (realize_separation E membershipPair).mp
    (model _ (IsZFAxiom.separation membershipPair)) Fin.elim0 square
  have relationSpec (p : M) : E p relation ↔ E p square ∧
      ∃ x y, OrderedPairSpec E p x y ∧ E x y :=
    (hr p).trans (and_congr_right fun _ => realize_membershipPair E p)
  refine ⟨relation, ?_⟩
  intro x y
  constructor
  · rintro ⟨pair, hp, hPair⟩
    obtain ⟨inSquare, u, v, huv, uv⟩ := (relationSpec pair).mp hp
    obtain ⟨a, b, ha, hb, hab⟩ := squareSpec pair |>.mp inSquare
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair huv
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hab
    exact ⟨ha, hb, uv⟩
  · rintro ⟨hx, hy, hxy⟩
    obtain ⟨pair, hPair⟩ := orderedPair_exists E model x y
    exact ⟨pair, (relationSpec pair).mpr ⟨(squareSpec pair).mpr ⟨x, y, hx, hy, hPair⟩,
      x, y, hPair, hxy⟩, hPair⟩

def fiberOrderRank : Formula 4 :=
  .ex (.ex ((edge 0 2 4).conj (ordinalPresentation 4 1 3 5)))

theorem realize_fiberOrderRank (prefixes relation i rank : M) :
    Realize E (Fin.snoc (Fin.snoc ![prefixes, relation] i) rank) fiberOrderRank ↔
      ∃ initialSet g, EdgeSpec E prefixes i initialSet ∧
        OrdinalPresentation E initialSet relation rank g := by
  simp only [fiberOrderRank, Realize, realize_edge, realize_ordinalPresentation]
  constructor
  · rintro ⟨initialSet, g, edge, presentation⟩
    exact ⟨initialSet, g, edge, presentation⟩
  · rintro ⟨initialSet, g, edge, presentation⟩
    exact ⟨initialSet, g, edge, presentation⟩

/-- Any internal family of subsets of an ordinal has a definable, uniquely
determined ordinal order type at each index. -/
theorem exists_ordinalOrderRankGraph (model : Models E ZF)
    {theta prefixes : M} (ordinalTheta : Realize E ![theta] (ordinal 0))
    (prefixGraph : Realize E ![prefixes, theta] (functionOn 0 1))
    (prefixSub : ∀ i initialSet, E i theta → EdgeSpec E prefixes i initialSet →
      ∀ x, E x initialSet → E x theta) :
    ∃ relation ranks, Realize E ![ranks, theta] (functionOn 0 1) ∧
      (∀ x y, EdgeSpec E relation x y ↔ E x theta ∧ E y theta ∧ E x y) ∧
      ∀ i rank, EdgeSpec E ranks i rank ↔ E i theta ∧
        ∃ initialSet g, EdgeSpec E prefixes i initialSet ∧
          OrdinalPresentation E initialSet relation rank g := by
  obtain ⟨relation, rel⟩ := exists_ordinalMembershipRelation E model theta
  have thetaLinear := (realize_membershipLinear E ![theta] 0).mp ordinalTheta.2.1
  have values := ((realize_functionOn E ![prefixes, theta] 0 1).mp prefixGraph).2
  have wellOrdered (i initialSet : M) (hi : E i theta) (edge : EdgeSpec E prefixes i initialSet) :
      WellOrderCode E initialSet relation := by
    have sub := prefixSub i initialSet hi edge
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx before
      exact thetaLinear.1 x (sub x hx) ((rel x x).mp before).2.2
    · intro x y z hx hy hz xy yz
      exact (rel x z).mpr ⟨sub x hx, sub z hz,
        thetaLinear.2.1 x y z (sub x hx) (sub y hy) (sub z hz) ((rel x y).mp xy).2.2 ((rel y z).mp yz).2.2⟩
    · intro x y hx hy
      rcases thetaLinear.2.2 x y (sub x hx) (sub y hy) with eq | lt | gt
      · exact .inl eq
      · exact .inr (.inl ((rel x y).mpr ⟨sub x hx, sub y hy, lt⟩))
      · exact .inr (.inr ((rel y x).mpr ⟨sub y hy, sub x hx, gt⟩))
    · intro a aSub nonempty
      obtain ⟨m, hm, minimal⟩ := foundation_minimal E model nonempty
      exact ⟨m, hm, fun w hw before => minimal w hw ((rel w m).mp before).2.2⟩
  have total (i : M) (hi : E i theta) :
      ∃! rank, Realize E (Fin.snoc (Fin.snoc ![prefixes, relation] i) rank) fiberOrderRank := by
    obtain ⟨initialSet, edge, unique⟩ := values i hi
    obtain ⟨rank, g, presentation⟩ := exists_ordinalPresentation E model (wellOrdered i initialSet hi edge)
    refine ⟨rank, (realize_fiberOrderRank E prefixes relation i rank).mpr ⟨initialSet, g, edge, presentation⟩, ?_⟩
    intro other hOther
    obtain ⟨otherSet, otherGraph, otherEdge, otherPresentation⟩ :=
      (realize_fiberOrderRank E prefixes relation i other).mp hOther
    have eq := (unique otherSet otherEdge).trans (unique initialSet edge).symm
    subst otherSet
    exact ordinalPresentation_unique E model otherPresentation presentation
  obtain ⟨ranks, graph, edges⟩ := exists_functionGraph E model fiberOrderRank ![prefixes, relation] theta total
  refine ⟨relation, ranks, graph, rel, ?_⟩
  intro i rank
  simpa using (realize_edge E ![ranks, i, rank] 0 1 2).symm.trans
    ((edges i rank).trans (and_congr_right fun _ => realize_fiberOrderRank E prefixes relation i rank))

/-- The canonical ordinal order types of earlier label-fiber segments form an
internal graph. This does not yet prove that those ordinals lie in omega. -/
theorem exists_fiberOrdinalRanks (model : Models E ZF)
    {theta labels : M} (ordinalTheta : Realize E ![theta] (ordinal 0)) :
    ∃ prefixes relation ranks, Realize E ![prefixes, theta] (functionOn 0 1) ∧
      Realize E ![ranks, theta] (functionOn 0 1) ∧
      (∀ i initialSet, EdgeSpec E prefixes i initialSet ↔ E i theta ∧
        ∀ j, E j initialSet ↔ E j i ∧ ∃ a, EdgeSpec E labels i a ∧ EdgeSpec E labels j a) ∧
      (∀ x y, EdgeSpec E relation x y ↔ E x theta ∧ E y theta ∧ E x y) ∧
      ∀ i rank, EdgeSpec E ranks i rank ↔ E i theta ∧
        ∃ initialSet g, EdgeSpec E prefixes i initialSet ∧ OrdinalPresentation E initialSet relation rank g := by
  obtain ⟨prefixes, graph, spec⟩ := exists_fiberPrefixGraph E model ordinalTheta
  have sub (i initialSet : M) (hi : E i theta) (edge : EdgeSpec E prefixes i initialSet) :
      ∀ x, E x initialSet → E x theta := by
    intro x hx
    exact ordinal_transitive E ordinalTheta hi (((spec i initialSet).mp edge).2 x |>.mp hx |>.1)
  obtain ⟨relation, ranks, rankGraph, relSpec, rankSpec⟩ :=
    exists_ordinalOrderRankGraph E model ordinalTheta graph sub
  exact ⟨prefixes, relation, ranks, graph, rankGraph, spec, relSpec, rankSpec⟩

end OAI.PartitionConsistency.InternalFiberOrdinalRanks
