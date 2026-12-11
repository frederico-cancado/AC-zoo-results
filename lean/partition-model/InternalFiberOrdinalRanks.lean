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
open InternalFiberPrefixes InternalFiniteFiberRanks InternalHartogs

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

/-- An initial segment of a presented well-order has the ordinal type that
the presentation assigns to its first excluded point. -/
theorem ordinalPresentation_initialSegment (model : Models E ZF)
    {large small relation o g x u : M}
    (presentation : OrdinalPresentation E large relation o g)
    (hx : E x large) (gx : EdgeSpec E g x u)
    (initial : ∀ t, E t small ↔ E t large ∧ EdgeSpec E relation t x) :
    ∃ h, OrdinalPresentation E small relation u h := by
  have inj := (realize_injection E ![g, large, o] 0 1 2).mp presentation.injection
  have gm := (realize_mapsTo E ![g, large, o] 0 1 2).mp inj.1
  have onto := (realize_surjection E ![g, large, o] 0 1 2).mp presentation.surjection
  have sub : ∀ t, E t small → E t large := fun t ht => ((initial t).mp ht).1
  have uIn : E u o := gm.2 x u hx gx
  have ordU := ordinal_of_mem E model presentation.ordinal uIn
  obtain ⟨h, hGraph, hEdge⟩ := exists_graphRestriction E model gm.1 sub
  have hMaps : Realize E ![h, small, u] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![h, small, u] 0 1 2).mpr ⟨hGraph, ?_⟩
    intro t z ht edge
    exact (presentation.order t x z u (sub t ht) hx ((hEdge t z).mp edge).2 gx).mp
      ((initial t).mp ht).2
  have hInj : Realize E ![h, small, u] (injection 0 1 2) := by
    refine (realize_injection E ![h, small, u] 0 1 2).mpr ⟨hMaps, ?_⟩
    intro t v z ht hv et ev
    exact inj.2 t v z (sub t ht) (sub v hv) ((hEdge t z).mp et).2 ((hEdge v z).mp ev).2
  have hSurj : Realize E ![h, small, u] (surjection 0 1 2) := by
    refine (realize_surjection E ![h, small, u] 0 1 2).mpr ⟨hMaps, ?_⟩
    intro z hz
    have zo := ordinal_transitive E presentation.ordinal uIn hz
    obtain ⟨t, ht, gt⟩ := onto.2 z zo
    have before := (presentation.order t x z u ht hx gt gx).mpr hz
    have tSmall := (initial t).mpr ⟨ht, before⟩
    exact ⟨t, tSmall, (hEdge t z).mpr ⟨tSmall, gt⟩⟩
  refine ⟨h, ⟨ordU, hInj, hSurj, ?_⟩⟩
  intro t v z w ht hv htZ hvW
  exact presentation.order t v z w (sub t ht) (sub v hv) ((hEdge t z).mp htZ).2 ((hEdge v w).mp hvW).2

/-- The ordinal rank of an earlier index in a label fiber is strictly below
that of the later index. -/
theorem fiberOrdinalRank_strict (model : Models E ZF)
    {theta labels prefixes relation ranks i j a ki kj : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (labelGraph : Realize E ![labels, theta] (functionOn 0 1))
    (prefixSpec : ∀ i initialSet, EdgeSpec E prefixes i initialSet ↔ E i theta ∧
      ∀ j, E j initialSet ↔ E j i ∧ ∃ b, EdgeSpec E labels i b ∧ EdgeSpec E labels j b)
    (rel : ∀ x y, EdgeSpec E relation x y ↔ E x theta ∧ E y theta ∧ E x y)
    (rankSpec : ∀ i rank, EdgeSpec E ranks i rank ↔ E i theta ∧
      ∃ initialSet g, EdgeSpec E prefixes i initialSet ∧ OrdinalPresentation E initialSet relation rank g)
    (before : E i j) (li : EdgeSpec E labels i a) (lj : EdgeSpec E labels j a)
    (ri : EdgeSpec E ranks i ki) (rj : EdgeSpec E ranks j kj) : E ki kj := by
  obtain ⟨hi, pi, gi, epi, presI⟩ := (rankSpec i ki).mp ri
  obtain ⟨hj, pj, gj, epj, presJ⟩ := (rankSpec j kj).mp rj
  have si := ((prefixSpec i pi).mp epi).2
  have sj := ((prefixSpec j pj).mp epj).2
  obtain ⟨_, _, uniqueI⟩ := ((realize_functionOn E ![labels, theta] 0 1).mp labelGraph).2 i hi
  obtain ⟨_, _, uniqueJ⟩ := ((realize_functionOn E ![labels, theta] 0 1).mp labelGraph).2 j hj
  have iIn : E i pj := (sj i).mpr ⟨before, a, lj, li⟩
  have initial (t : M) : E t pi ↔ E t pj ∧ EdgeSpec E relation t i := by
    constructor
    · intro ht
      obtain ⟨ti, b, ib, tb⟩ := (si t).mp ht
      have eq := (uniqueI b ib).trans (uniqueI a li).symm
      have tj := ordinal_transitive E (ordinal_of_mem E model ordinalTheta hj) before ti
      exact ⟨(sj t).mpr ⟨tj, a, lj, eq ▸ tb⟩,
        (rel t i).mpr ⟨ordinal_transitive E ordinalTheta hi ti, hi, ti⟩⟩
    · rintro ⟨ht, ti⟩
      obtain ⟨_, b, jb, tb⟩ := (sj t).mp ht
      have eq := (uniqueJ b jb).trans (uniqueJ a lj).symm
      exact (si t).mpr ⟨((rel t i).mp ti).2.2, a, li, eq ▸ tb⟩
  have jMap := (realize_mapsTo E ![gj, pj, kj] 0 1 2).mp
    ((realize_injection E ![gj, pj, kj] 0 1 2).mp presJ.injection).1
  obtain ⟨u, gu, _⟩ := ((realize_functionOn E ![gj, pj] 0 1).mp jMap.1).2 i iIn
  obtain ⟨h, presInitial⟩ := ordinalPresentation_initialSegment E model presJ iIn gu initial
  have same := ordinalPresentation_unique E model presI presInitial
  exact same.symm ▸ jMap.2 i u iIn gu

/-- A finite-fiber map from a Hartogs ordinal is impossible once the stated
finite-order-type lemma is supplied. The only remaining rank obligation is
that an internally finite well-order has its order type in `omegaSet`. -/
theorem no_finiteFiberMap_at_hartogs_of_finiteOrderTypes (model : Models E ZF)
    {theta labels labelSet omegaSet target : M}
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (labelMap : Realize E ![labels, theta, labelSet] (mapsTo 0 1 2))
    (product : Realize E ![target, labelSet, omegaSet] (cartesian 0 1 2))
    (finiteFibers : ∀ a, E a labelSet → ∃ fiber, Realize E ![fiber] finiteFormula ∧
      ∀ j, E j fiber ↔ E j theta ∧ EdgeSpec E labels j a)
    (finiteOrderType : ∀ initialSet relation rank g,
      Realize E ![initialSet] finiteFormula → OrdinalPresentation E initialSet relation rank g → E rank omegaSet) :
    False := by
  have ordinalTheta := ((realize_hartogsFor E ![target, theta] 0 1).mp hartogs).1
  have map := (realize_mapsTo E ![labels, theta, labelSet] 0 1 2).mp labelMap
  obtain ⟨prefixes, relation, ranks, prefixGraph, rankGraph, prefixSpec, rel, rankSpec⟩ :=
    exists_fiberOrdinalRanks E model ordinalTheta
  have total (i : M) (hi : E i theta) :
      ∃! rank, Realize E (Fin.snoc (Fin.snoc ![prefixes, relation] i) rank) fiberOrderRank := by
    obtain ⟨rank, edge, unique⟩ := ((realize_functionOn E ![ranks, theta] 0 1).mp rankGraph).2 i hi
    refine ⟨rank, (realize_fiberOrderRank E prefixes relation i rank).mpr ((rankSpec i rank).mp edge).2, ?_⟩
    intro other ho
    exact unique other ((rankSpec i other).mpr ⟨hi, (realize_fiberOrderRank E prefixes relation i other).mp ho⟩)
  have bounded (i rank : M) (hi : E i theta)
      (hr : Realize E (Fin.snoc (Fin.snoc ![prefixes, relation] i) rank) fiberOrderRank) : E rank omegaSet := by
    obtain ⟨initialSet, g, edge, presentation⟩ := (realize_fiberOrderRank E prefixes relation i rank).mp hr
    obtain ⟨a, la, _⟩ := ((realize_functionOn E ![labels, theta] 0 1).mp map.1).2 i hi
    obtain ⟨fiber, finite, fiberSpec⟩ := finiteFibers a (map.2 i a hi la)
    have prefixFinite := prefix_finite_of_finiteFiber E model prefixSpec map.1 edge la finite fiberSpec ordinalTheta
    exact finiteOrderType initialSet relation rank g prefixFinite presentation
  have strict (i j a ki kj : M) (hi : E i theta) (hj : E j theta) (before : E i j)
      (li : EdgeSpec E labels i a) (lj : EdgeSpec E labels j a)
      (kiRank : Realize E (Fin.snoc (Fin.snoc ![prefixes, relation] i) ki) fiberOrderRank)
      (kjRank : Realize E (Fin.snoc (Fin.snoc ![prefixes, relation] j) kj) fiberOrderRank) : E ki kj := by
    exact fiberOrdinalRank_strict E model ordinalTheta map.1 prefixSpec rel rankSpec before li lj
      ((rankSpec i ki).mpr ⟨hi, (realize_fiberOrderRank E prefixes relation i ki).mp kiRank⟩)
      ((rankSpec j kj).mpr ⟨hj, (realize_fiberOrderRank E prefixes relation j kj).mp kjRank⟩)
  exact no_fiberRanks_at_hartogs E model fiberOrderRank ![prefixes, relation] hartogs labelMap product total bounded strict

end OAI.PartitionConsistency.InternalFiberOrdinalRanks
