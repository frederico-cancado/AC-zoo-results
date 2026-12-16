module

public import ACZoo.Part01
public import ACZoo.Part02
public import ACZoo.Part03
public import ACZoo.Part04
public import ACZoo.Part05
public import ACZoo.Part06

@[expose] public section

/- InternalFiniteFiberRanks · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Ranking fibers and Hartogs

This module assembles the injection used in the fixed-field allocation
argument once a definable natural-valued strict rank on each label fiber is
available. Constructing such ranks from finite fibers is a separate open step.
-/

namespace OAI.PartitionConsistency.InternalFiniteFiberRanks

open Formula SetLanguage InternalGraphs InternalAntichains InternalGraphOperations InternalSlices
open InternalSetOperations InternalOrdinalOrder InternalOrdinalBounds InternalFiniteSets
open InternalCardinalMinima InternalHartogs

variable {M : Type*} (E : M → M → Prop)

def pairedValues : Formula 4 :=
  .ex (.ex ((edge 0 2 4).conj ((edge 1 2 5).conj (orderedPair 3 4 5))))

private theorem realize_pairedValues (labels ranks i pair : M) :
    Realize E (Fin.snoc (Fin.snoc ![labels, ranks] i) pair) pairedValues ↔
      ∃ label rank, EdgeSpec E labels i label ∧ EdgeSpec E ranks i rank ∧
        OrderedPairSpec E pair label rank := by
  simp [pairedValues, Realize, realize_edge, realize_orderedPair]

/-- A definable strictly increasing rank on each label fiber produces an
internal injection from the ordinal index set into `labels × ranks`. -/
theorem exists_fiberRankInjection {n : ℕ} (model : Models E ZF)
    (rankFormula : Formula (n + 2)) (params : Fin n → M)
    {theta labels labelSet ranks target : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (labelMap : Realize E ![labels, theta, labelSet] (mapsTo 0 1 2))
    (product : Realize E ![target, labelSet, ranks] (cartesian 0 1 2))
    (rankTotal : ∀ i, E i theta → ∃! k, Realize E (Fin.snoc (Fin.snoc params i) k) rankFormula)
    (rankBound : ∀ i k, E i theta → Realize E (Fin.snoc (Fin.snoc params i) k) rankFormula → E k ranks)
    (rankStrict : ∀ i j a ki kj, E i theta → E j theta → E i j →
      EdgeSpec E labels i a → EdgeSpec E labels j a →
      Realize E (Fin.snoc (Fin.snoc params i) ki) rankFormula →
      Realize E (Fin.snoc (Fin.snoc params j) kj) rankFormula → E ki kj) :
    ∃ f, Realize E ![f, theta, target] (injection 0 1 2) ∧
      ∀ i pair, EdgeSpec E f i pair ↔ E i theta ∧
        ∃ a k, EdgeSpec E labels i a ∧ Realize E (Fin.snoc (Fin.snoc params i) k) rankFormula ∧
          OrderedPairSpec E pair a k := by
  obtain ⟨rankGraph, rankFunc, rankEdges⟩ := exists_functionGraph E model rankFormula params theta rankTotal
  have rankSpec (i k : M) : EdgeSpec E rankGraph i k ↔ E i theta ∧
      Realize E (Fin.snoc (Fin.snoc params i) k) rankFormula := by
    simpa using (realize_edge E ![rankGraph, i, k] 0 1 2).symm.trans (rankEdges i k)
  have labelMap' := (realize_mapsTo E ![labels, theta, labelSet] 0 1 2).mp labelMap
  have labelValues := ((realize_functionOn E ![labels, theta] 0 1).mp labelMap'.1).2
  have rankValues := ((realize_functionOn E ![rankGraph, theta] 0 1).mp rankFunc).2
  have total (i : M) (hi : E i theta) :
      ∃! pair, Realize E (Fin.snoc (Fin.snoc ![labels, rankGraph] i) pair) pairedValues := by
    obtain ⟨a, ha, uniqueA⟩ := labelValues i hi
    obtain ⟨k, hk, uniqueK⟩ := rankValues i hi
    obtain ⟨pair, hp⟩ := orderedPair_exists E model a k
    refine ⟨pair, (realize_pairedValues E labels rankGraph i pair).mpr ⟨a, k, ha, hk, hp⟩, ?_⟩
    intro other ho
    obtain ⟨b, l, hb, hl, hOther⟩ := (realize_pairedValues E labels rankGraph i other).mp ho
    have eqA := (uniqueA b hb).trans (uniqueA a ha).symm
    have eqK := (uniqueK l hl).trans (uniqueK k hk).symm
    subst b; subst l
    exact orderedPair_unique E model hOther hp
  obtain ⟨f, graph, edges⟩ := exists_functionGraph E model pairedValues ![labels, rankGraph] theta total
  have spec (i pair : M) : EdgeSpec E f i pair ↔ E i theta ∧
      ∃ a k, EdgeSpec E labels i a ∧ Realize E (Fin.snoc (Fin.snoc params i) k) rankFormula ∧
        OrderedPairSpec E pair a k := by
    rw [← (show Realize E ![f, i, pair] (edge 0 1 2) ↔ EdgeSpec E f i pair by
      simpa using realize_edge E ![f, i, pair] 0 1 2), edges i pair]
    constructor
    · rintro ⟨hi, h⟩
      obtain ⟨a, k, ha, hk, hp⟩ := (realize_pairedValues E labels rankGraph i pair).mp h
      exact ⟨hi, a, k, ha, ((rankSpec i k).mp hk).2, hp⟩
    · rintro ⟨hi, a, k, ha, hk, hp⟩
      exact ⟨hi, (realize_pairedValues E labels rankGraph i pair).mpr
        ⟨a, k, ha, (rankSpec i k).mpr ⟨hi, hk⟩, hp⟩⟩
  have productSpec := (realize_cartesian E ![target, labelSet, ranks] 0 1 2).mp product
  have maps : Realize E ![f, theta, target] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![f, theta, target] 0 1 2).mpr ⟨graph, ?_⟩
    intro i pair hi edge
    obtain ⟨_, a, k, ha, hk, hp⟩ := (spec i pair).mp edge
    exact (productSpec pair).mpr ⟨a, k, labelMap'.2 i a hi ha, rankBound i k hi hk, hp⟩
  refine ⟨f, (realize_injection E ![f, theta, target] 0 1 2).mpr ⟨maps, ?_⟩, spec⟩
  intro i j pair hi hj edgeI edgeJ
  obtain ⟨_, a, k, ai, ki, pi⟩ := (spec i pair).mp edgeI
  obtain ⟨_, b, l, bj, lj, pj⟩ := (spec j pair).mp edgeJ
  obtain ⟨eqA, eqK⟩ := orderedPair_injective E pi pj
  subst b; subst l
  have ordI := ordinal_of_mem E model ordinalTheta hi
  have ordJ := ordinal_of_mem E model ordinalTheta hj
  rcases ordinal_trichotomy E model ordI ordJ with equal | before | after
  · exact equal
  · exact (mem_irrefl E model k (rankStrict i j a k k hi hj before ai bj ki lj)).elim
  · exact (mem_irrefl E model k (rankStrict j i a k k hj hi after bj ai lj ki)).elim

/-- Hartogs forbids the supplied rank data when its product target is the
set whose Hartogs ordinal is the index set. -/
theorem no_fiberRanks_at_hartogs {n : ℕ} (model : Models E ZF)
    (rankFormula : Formula (n + 2)) (params : Fin n → M)
    {theta labels labelSet ranks target : M}
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (labelMap : Realize E ![labels, theta, labelSet] (mapsTo 0 1 2))
    (product : Realize E ![target, labelSet, ranks] (cartesian 0 1 2))
    (rankTotal : ∀ i, E i theta → ∃! k, Realize E (Fin.snoc (Fin.snoc params i) k) rankFormula)
    (rankBound : ∀ i k, E i theta → Realize E (Fin.snoc (Fin.snoc params i) k) rankFormula → E k ranks)
    (rankStrict : ∀ i j a ki kj, E i theta → E j theta → E i j →
      EdgeSpec E labels i a → EdgeSpec E labels j a →
      Realize E (Fin.snoc (Fin.snoc params i) ki) rankFormula →
      Realize E (Fin.snoc (Fin.snoc params j) kj) rankFormula → E ki kj) : False := by
  have h := (realize_hartogsFor E ![target, theta] 0 1).mp hartogs
  obtain ⟨f, inj, _⟩ := exists_fiberRankInjection E model rankFormula params h.1 labelMap product
    rankTotal rankBound rankStrict
  exact mem_irrefl E model theta ((h.2 theta).mpr ⟨h.1, ⟨f, inj⟩⟩)

end OAI.PartitionConsistency.InternalFiniteFiberRanks

end

/- InternalFiberPrefixes · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Earlier members of a label fiber

For an internal function on an ordinal, construct the internal graph whose
value at an index is the set of earlier indices with the same label. These
sets are finite when their label fibers are finite, and strictly increase
along each fiber. Their natural-number cardinalities are the intended ranks;
the cardinality construction is not supplied in this module.
-/

namespace OAI.PartitionConsistency.InternalFiberPrefixes

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOrdinalOrder InternalOrdinalBounds InternalOrdinalChoice InternalFiniteSets InternalFiniteRanges

variable {M : Type*} (E : M → M → Prop)

def prefixMember : Formula 3 :=
  (Formula.mem 2 1).conj (.ex ((edge 0 1 3).conj (edge 0 2 3)))

theorem realize_prefixMember (labels i j : M) :
    Realize E (Fin.snoc (Fin.snoc ![labels] i) j) prefixMember ↔
      E j i ∧ ∃ a, EdgeSpec E labels i a ∧ EdgeSpec E labels j a := by
  simp [prefixMember, Realize, realize_edge]

/-- Replacement collects every earlier part of every label fiber. -/
theorem exists_fiberPrefixGraph (model : Models E ZF)
    {theta labels : M} (ordinalTheta : Realize E ![theta] (ordinal 0)) :
    ∃ prefixes, Realize E ![prefixes, theta] (functionOn 0 1) ∧
      ∀ i initialSet, EdgeSpec E prefixes i initialSet ↔ E i theta ∧
        ∀ j, E j initialSet ↔ E j i ∧ ∃ a, EdgeSpec E labels i a ∧ EdgeSpec E labels j a := by
  let params : Fin 2 → M := Fin.snoc ![labels] theta
  let p : Formula 4 := boundedCandidates (n := 1) prefixMember
  have meaning (i initialSet : M) : Realize E (Fin.snoc (Fin.snoc params i) initialSet) p ↔
      ∀ j, E j initialSet ↔ E j theta ∧ E j i ∧
        ∃ a, EdgeSpec E labels i a ∧ EdgeSpec E labels j a := by
    exact (realize_boundedCandidates E (n := 1) prefixMember ![labels] theta i initialSet).trans
      (forall_congr' fun j => iff_congr Iff.rfl
        (and_congr_right fun _ => realize_prefixMember E labels i j))
  have total (i : M) (_ : E i theta) :
      ∃! initialSet, Realize E (Fin.snoc (Fin.snoc params i) initialSet) p := by
    obtain ⟨initialSet, hp⟩ := (realize_separation E prefixMember).mp
      (model _ (IsZFAxiom.separation prefixMember)) (Fin.snoc ![labels] i) theta
    have spec (j : M) : E j initialSet ↔ E j theta ∧ E j i ∧
        ∃ a, EdgeSpec E labels i a ∧ EdgeSpec E labels j a :=
      (hp j).trans (and_congr_right fun _ => realize_prefixMember E labels i j)
    have hPrefix := (meaning i initialSet).mpr spec
    exact ⟨initialSet, hPrefix, fun other ho => model_extensionality E model fun j =>
      ((meaning i other).mp ho j).trans (spec j).symm⟩
  obtain ⟨prefixes, graph, edges⟩ := exists_functionGraph E (n := 2) model p params theta total
  have spec (i initialSet : M) : EdgeSpec E prefixes i initialSet ↔ E i theta ∧
      ∀ j, E j initialSet ↔ E j theta ∧ E j i ∧
        ∃ a, EdgeSpec E labels i a ∧ EdgeSpec E labels j a := by
    simpa using (realize_edge E ![prefixes, i, initialSet] 0 1 2).symm.trans
      ((edges i initialSet).trans (and_congr_right fun _ => meaning i initialSet))
  refine ⟨prefixes, graph, ?_⟩
  intro i initialSet
  rw [spec]
  apply and_congr_right
  intro hi
  apply forall_congr'
  intro j
  refine iff_congr Iff.rfl ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ?_⟩
  exact ⟨ordinal_transitive E ordinalTheta hi h.1, h.1, h.2⟩

/-- Finite label fibers give finite earlier-fiber sets. -/
theorem prefix_finite_of_finiteFiber (model : Models E ZF)
    {theta labels prefixes i initialSet a fiber : M}
    (spec : ∀ i initialSet, EdgeSpec E prefixes i initialSet ↔ E i theta ∧
      ∀ j, E j initialSet ↔ E j i ∧ ∃ b, EdgeSpec E labels i b ∧ EdgeSpec E labels j b)
    (labelGraph : Realize E ![labels, theta] (functionOn 0 1))
    (edge : EdgeSpec E prefixes i initialSet) (label : EdgeSpec E labels i a)
    (finite : Realize E ![fiber] finiteFormula)
    (fiberSpec : ∀ j, E j fiber ↔ E j theta ∧ EdgeSpec E labels j a)
    (ordinalTheta : Realize E ![theta] (ordinal 0)) : Realize E ![initialSet] finiteFormula := by
  have info := (spec i initialSet).mp edge
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![labels, theta] 0 1).mp labelGraph).2 i info.1
  apply finite_of_subset E model finite
  intro j hj
  obtain ⟨ji, b, ib, jb⟩ := (info.2 j).mp hj
  have eq := (unique b ib).trans (unique a label).symm
  exact (fiberSpec j).mpr ⟨ordinal_transitive E ordinalTheta info.1 ji, eq ▸ jb⟩

/-- Earlier indices with the same label have strictly smaller initialSet sets. -/
theorem prefix_strict_of_same_label (model : Models E ZF)
    {theta labels prefixes i j pi pj a : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (labelGraph : Realize E ![labels, theta] (functionOn 0 1))
    (spec : ∀ i initialSet, EdgeSpec E prefixes i initialSet ↔ E i theta ∧
      ∀ j, E j initialSet ↔ E j i ∧ ∃ b, EdgeSpec E labels i b ∧ EdgeSpec E labels j b)
    (piEdge : EdgeSpec E prefixes i pi) (pjEdge : EdgeSpec E prefixes j pj)
    (before : E i j) (li : EdgeSpec E labels i a) (lj : EdgeSpec E labels j a) :
    (∀ x, E x pi → E x pj) ∧ E i pj ∧ ¬ E i pi := by
  have si := (spec i pi).mp piEdge
  have sj := (spec j pj).mp pjEdge
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![labels, theta] 0 1).mp labelGraph).2 i si.1
  refine ⟨?_, (sj.2 i).mpr ⟨before, a, lj, li⟩, ?_⟩
  · intro x hx
    obtain ⟨xi, b, ib, xb⟩ := (si.2 x).mp hx
    have eq := (unique b ib).trans (unique a li).symm
    have xj := ordinal_transitive E (ordinal_of_mem E model ordinalTheta sj.1) before xi
    exact (sj.2 x).mpr ⟨xj, a, lj, eq ▸ xb⟩
  · intro h
    exact mem_irrefl E model i ((si.2 i).mp h).1

end OAI.PartitionConsistency.InternalFiberPrefixes

end

/- InternalFiberOrdinalRanks · Frederico Cançado, CC BY 4.0. -/
section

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

def membershipPair : Formula 1 :=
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

end

/- InternalFiniteOwnerSets · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Finite owner sets of proposal blocks

For a supplied internal owner function and an internal family of finite
nonempty proposal blocks, Replacement constructs the corresponding family of
finite nonempty owner sets. No choice of an owner for each point is made here:
the owner graph is an explicit hypothesis.
-/

namespace OAI.PartitionConsistency.InternalFiniteOwnerSets

open Formula SetLanguage InternalGraphs InternalAntichains InternalGraphOperations
open InternalPowerSets InternalFiniteRanges InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def ownerSet : Formula 4 :=
  .ex ((edge 0 2 4).conj (subsetImage 1 4 3))

private theorem realize_ownerSet (blocks owner i owners : M) :
    Realize E (Fin.snoc (Fin.snoc ![blocks, owner] i) owners) ownerSet ↔
      ∃ block, EdgeSpec E blocks i block ∧
        ∀ a, E a owners ↔ ∃ c, E c block ∧ EdgeSpec E owner c a := by
  simp [ownerSet, Realize, realize_edge, realize_subsetImage]

/-- The image of each finite nonempty block under the supplied owner graph
is a finite nonempty set, and all such images are collected in one internal
function graph. -/
theorem exists_finiteOwnerSetGraph (model : Models E ZF)
    {indices points blocks owner : M}
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (ownerGraph : Realize E ![owner, points] (functionOn 0 1))
    (blockSub : ∀ i block, E i indices → EdgeSpec E blocks i block → ∀ c, E c block → E c points)
    (blockFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockNonempty : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ c, E c block) :
    ∃ f, Realize E ![f, indices] (functionOn 0 1) ∧
      (∀ i owners, EdgeSpec E f i owners ↔ E i indices ∧
        ∃ block, EdgeSpec E blocks i block ∧
          ∀ a, E a owners ↔ ∃ c, E c block ∧ EdgeSpec E owner c a) ∧
      ∀ i owners, E i indices → EdgeSpec E f i owners →
        Realize E ![owners] finiteFormula ∧ ∃ a, E a owners := by
  have blockValues := ((realize_functionOn E ![blocks, indices] 0 1).mp blocksGraph).2
  have total (i : M) (hi : E i indices) :
      ∃! owners, Realize E (Fin.snoc (Fin.snoc ![blocks, owner] i) owners) ownerSet := by
    obtain ⟨block, edge, uniqueBlock⟩ := blockValues i hi
    obtain ⟨owners, img⟩ := exists_image E model ownerGraph (blockSub i block hi edge)
    refine ⟨owners, (realize_ownerSet E blocks owner i owners).mpr ⟨block, edge, img⟩, ?_⟩
    intro other hOther
    obtain ⟨otherBlock, otherEdge, otherImg⟩ := (realize_ownerSet E blocks owner i other).mp hOther
    have same := (uniqueBlock otherBlock otherEdge).trans (uniqueBlock block edge).symm
    subst otherBlock
    exact model_extensionality E model fun a => (otherImg a).trans (img a).symm
  obtain ⟨f, graph, edges⟩ := exists_functionGraph E model ownerSet ![blocks, owner] indices total
  have spec (i owners : M) : EdgeSpec E f i owners ↔ E i indices ∧
      ∃ block, EdgeSpec E blocks i block ∧
        ∀ a, E a owners ↔ ∃ c, E c block ∧ EdgeSpec E owner c a := by
    simpa using (realize_edge E ![f, i, owners] 0 1 2).symm.trans
      ((edges i owners).trans (and_congr_right fun _ => realize_ownerSet E blocks owner i owners))
  refine ⟨f, graph, spec, ?_⟩
  intro i owners hi edge
  obtain ⟨_, block, hBlock, image⟩ := (spec i owners).mp edge
  obtain ⟨restricted, graphRestricted, edgesRestricted⟩ :=
    exists_graphRestriction E model ownerGraph (blockSub i block hi hBlock)
  have range (a : M) : E a owners ↔ RangeAt E restricted block a := by
    rw [image a]
    constructor
    · rintro ⟨c, hc, he⟩
      exact ⟨c, hc, (edgesRestricted c a).mpr ⟨hc, he⟩⟩
    · rintro ⟨c, hc, he⟩
      exact ⟨c, hc, ((edgesRestricted c a).mp he).2⟩
  refine ⟨finite_image_of_finite_domain E model graphRestricted (blockFinite i block hi hBlock) range, ?_⟩
  obtain ⟨c, hc⟩ := blockNonempty i block hi hBlock
  obtain ⟨a, ha, _⟩ := ((realize_functionOn E ![owner, points] 0 1).mp ownerGraph).2
    c (blockSub i block hi hBlock c hc)
  exact ⟨a, (image a).mpr ⟨c, hc, ha⟩⟩

def pointIndex : Formula 4 :=
  (Formula.mem 3 1).conj (.ex ((edge 0 3 4).conj (Formula.mem 2 4)))

private theorem realize_pointIndex (blocks indices point i : M) :
    Realize E (Fin.snoc (Fin.snoc ![blocks, indices] point) i) pointIndex ↔
      E i indices ∧ ∃ block, EdgeSpec E blocks i block ∧ E point block := by
  simp [pointIndex, Realize, realize_edge]

def inAnyBlock : Formula 3 := .ex (pointIndex)

private theorem realize_inAnyBlock (blocks indices point : M) :
    Realize E (Fin.snoc ![blocks, indices] point) inAnyBlock ↔
      ∃ i, E i indices ∧ ∃ block, EdgeSpec E blocks i block ∧ E point block := by
  simp only [inAnyBlock, Realize, realize_pointIndex]

/-- A finite set of points meets only finitely many pairwise disjoint blocks
of an internal block family. -/
theorem finite_indices_meeting_finite_set (model : Models E ZF)
    {indices blocks points : M}
    (finitePoints : Realize E ![points] finiteFormula)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j) :
    ∃ met, Realize E ![met] finiteFormula ∧
      ∀ i, E i met ↔ E i indices ∧
        ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ E c points := by
  obtain ⟨used, hUsed⟩ := (realize_separation E inAnyBlock).mp
    (model _ (IsZFAxiom.separation inAnyBlock)) ![blocks, indices] points
  have usedSpec (c : M) : E c used ↔ E c points ∧
      ∃ i, E i indices ∧ ∃ block, EdgeSpec E blocks i block ∧ E c block :=
    (hUsed c).trans (and_congr_right fun _ => realize_inAnyBlock E blocks indices c)
  have usedFinite : Realize E ![used] finiteFormula :=
    finite_of_subset E model finitePoints fun c hc => ((usedSpec c).mp hc).1
  have total (c : M) (hc : E c used) :
      ∃! i, Realize E (Fin.snoc (Fin.snoc ![blocks, indices] c) i) pointIndex := by
    obtain ⟨_, i, hi, block, edge, member⟩ := (usedSpec c).mp hc
    refine ⟨i, (realize_pointIndex E blocks indices c i).mpr ⟨hi, block, edge, member⟩, ?_⟩
    intro j hj
    obtain ⟨hj, bj, ej, cj⟩ := (realize_pointIndex E blocks indices c j).mp hj
    exact disjoint j i bj block c hj hi ej edge cj member
  obtain ⟨g, graph, edges⟩ := exists_functionGraph E model pointIndex ![blocks, indices] used total
  have gSpec (c i : M) : EdgeSpec E g c i ↔ E c used ∧ E i indices ∧
      ∃ block, EdgeSpec E blocks i block ∧ E c block := by
    simpa using (realize_edge E ![g, c, i] 0 1 2).symm.trans
      ((edges c i).trans (and_congr_right fun _ => realize_pointIndex E blocks indices c i))
  obtain ⟨met, image⟩ := exists_image E model graph (fun c hc => hc)
  have range (i : M) : E i met ↔ RangeAt E g used i := image i
  refine ⟨met, finite_image_of_finite_domain E model graph usedFinite range, ?_⟩
  intro i
  rw [image i]
  constructor
  · rintro ⟨c, hc, edge⟩
    obtain ⟨_, hi, block, hb, hcb⟩ := (gSpec c i).mp edge
    exact ⟨hi, block, c, hb, hcb, ((usedSpec c).mp hc).1⟩
  · rintro ⟨hi, block, c, edge, hc, hp⟩
    have usedC : E c used := (usedSpec c).mpr ⟨hp, i, hi, block, edge, hc⟩
    exact ⟨c, usedC, (gSpec c i).mpr ⟨usedC, hi, block, edge, hc⟩⟩

def equalOwnerSetIndex : Formula 3 := edge 0 2 1

/-- If a nonempty owner set is repeated, all its occurrences lie among the
finitely many blocks meeting the finite holdings of one of its owners. -/
theorem finite_repeated_ownerSet_indices (model : Models E ZF)
    {indices blocks owner labels owners holdings a : M}
    (nonempty : E a owners)
    (finiteHoldings : Realize E ![holdings] finiteFormula)
    (holdingSpec : ∀ c, EdgeSpec E owner c a → E c holdings)
    (labelsSpec : ∀ i, E i indices → EdgeSpec E labels i owners →
      ∃ block, EdgeSpec E blocks i block ∧
        ∀ b, E b owners ↔ ∃ c, E c block ∧ EdgeSpec E owner c b)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j) :
    ∃ fiber, Realize E ![fiber] finiteFormula ∧
      ∀ i, E i fiber ↔ E i indices ∧ EdgeSpec E labels i owners := by
  obtain ⟨met, finiteMet, metSpec⟩ := finite_indices_meeting_finite_set E model finiteHoldings disjoint
  obtain ⟨fiber, hFiber⟩ := (realize_separation E equalOwnerSetIndex).mp
    (model _ (IsZFAxiom.separation equalOwnerSetIndex)) ![labels, owners] indices
  have spec (i : M) : E i fiber ↔ E i indices ∧ EdgeSpec E labels i owners := by
    simpa [equalOwnerSetIndex, realize_edge] using hFiber i
  refine ⟨fiber, finite_of_subset E model finiteMet ?_, spec⟩
  intro i hi
  obtain ⟨inIndices, label⟩ := (spec i).mp hi
  obtain ⟨block, blockEdge, image⟩ := labelsSpec i inIndices label
  obtain ⟨c, hc, ownerEdge⟩ := (image a).mp nonempty
  exact (metSpec i).mpr ⟨inIndices, block, c, blockEdge, hc, holdingSpec c ownerEdge⟩

end OAI.PartitionConsistency.InternalFiniteOwnerSets

end

/- InternalFiniteOrdinalTypes · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Finite ordinal order types

The internal omega is not finite: a map into omega from a finite ordinal has
bounded range. Thus an internally finite ordinal belongs to omega, and the
order type of an internally finite well-order is an internal natural number.
This discharges the finite-order-type assumption in the fiber Hartogs lemma.
-/

namespace OAI.PartitionConsistency.InternalFiniteOrdinalTypes

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteRanges InternalOrdinalBounds InternalOrdinalOrder
open InternalOmegaBounds InternalWellOrderCodes InternalFiberOrdinalRanks InternalHartogs
open InternalFiniteOwnerSets

variable {M : Type*} (E : M → M → Prop)

/-- Any two internal sets satisfying the omega specification are equal. -/
theorem omega_unique (model : Models E ZF) {w w' : M}
    (hw : Realize E ![w] (omega 0)) (hw' : Realize E ![w'] (omega 0)) : w = w' := by
  have wSpec := (realize_omega E ![w] 0).mp hw
  have w'Spec := (realize_omega E ![w'] 0).mp hw'
  exact model_extensionality E model fun x =>
    ⟨fun hx => wSpec.2 w' w'Spec.1 x hx, fun hx => w'Spec.2 w wSpec.1 x hx⟩

/-- Omega is not internally finite, by the finite-range bound. -/
theorem omega_not_finite (model : Models E ZF) {w : M} (hw : Realize E ![w] (omega 0)) :
    ¬ Realize E ![w] finiteFormula := by
  intro finite
  obtain ⟨w', hw', n, hn, f, _, surj⟩ := (realize_finiteFormula E w).mp finite
  have same := omega_unique E model hw' hw
  subst w'
  have onto := (realize_surjection E ![f, n, w] 0 1 2).mp surj
  obtain ⟨bound, boundIn, bounds⟩ := exists_bound_for_omegaMap E model hw hn onto.1
  obtain ⟨i, hi, edge⟩ := onto.2 bound boundIn
  exact mem_irrefl E model bound (bounds i bound hi edge)

/-- Every internally finite ordinal belongs to the model's omega. -/
theorem finiteOrdinal_mem_omega (model : Models E ZF) {w o : M}
    (hw : Realize E ![w] (omega 0)) (ord : Realize E ![o] (ordinal 0))
    (finite : Realize E ![o] finiteFormula) : E o w := by
  have ordW := omega_is_ordinal E model hw
  rcases ordinal_trichotomy E model ord ordW with same | before | after
  · exact (omega_not_finite E model hw (same ▸ finite)).elim
  · exact before
  · have wFinite := finite_of_subset E model finite (fun x hx => ordinal_transitive E ord after hx)
    exact (omega_not_finite E model hw wFinite).elim

/-- The order type of an internally finite well-order belongs to omega. -/
theorem finiteOrderType_mem_omega (model : Models E ZF) {w domain relation o f : M}
    (hw : Realize E ![w] (omega 0)) (finite : Realize E ![domain] finiteFormula)
    (presentation : OrdinalPresentation E domain relation o f) : E o w := by
  have onto := (realize_surjection E ![f, domain, o] 0 1 2).mp presentation.surjection
  have maps := (realize_mapsTo E ![f, domain, o] 0 1 2).mp onto.1
  have range (x : M) : E x o ↔ RangeAt E f domain x := by
    exact ⟨onto.2 x, fun ⟨i, hi, edge⟩ => maps.2 i x hi edge⟩
  have finiteO := finite_image_of_finite_domain E model maps.1 finite range
  exact finiteOrdinal_mem_omega E model hw presentation.ordinal finiteO

/-- A Hartogs ordinal cannot map to labels with all fibers internally finite,
when its Hartogs target is the product of the label set and omega. -/
theorem no_finiteFiberMap_at_hartogs (model : Models E ZF)
    {theta labels labelSet w target : M}
    (hw : Realize E ![w] (omega 0))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (labelMap : Realize E ![labels, theta, labelSet] (mapsTo 0 1 2))
    (product : Realize E ![target, labelSet, w] (cartesian 0 1 2))
    (finiteFibers : ∀ a, E a labelSet → ∃ fiber, Realize E ![fiber] finiteFormula ∧
      ∀ j, E j fiber ↔ E j theta ∧ EdgeSpec E labels j a) : False := by
  apply no_finiteFiberMap_at_hartogs_of_finiteOrderTypes E model hartogs labelMap product finiteFibers
  intro initialSet relation rank g finite presentation
  exact finiteOrderType_mem_omega E model hw finite presentation

/-- Pairwise disjoint proposal blocks cannot yield nonempty owner-set labels
along a Hartogs ordinal when every owner has finite holdings. The owner and
label graphs and their stated specifications are supplied hypotheses. -/
theorem no_ownerSetLabels_at_hartogs (model : Models E ZF)
    {theta labels labelSet w target blocks owner characters : M}
    (hw : Realize E ![w] (omega 0))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (labelMap : Realize E ![labels, theta, labelSet] (mapsTo 0 1 2))
    (product : Realize E ![target, labelSet, w] (cartesian 0 1 2))
    (labelsNonempty : ∀ a, E a labelSet → ∃ b, E b a ∧ E b characters)
    (finiteHoldings : ∀ b, E b characters → ∃ holdings, Realize E ![holdings] finiteFormula ∧
      ∀ c, EdgeSpec E owner c b → E c holdings)
    (labelSpec : ∀ i a, E i theta → EdgeSpec E labels i a →
      ∃ block, EdgeSpec E blocks i block ∧
        ∀ b, E b a ↔ ∃ c, E c block ∧ EdgeSpec E owner c b)
    (disjoint : ∀ i j bi bj c, E i theta → E j theta →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j) : False := by
  apply no_finiteFiberMap_at_hartogs E model hw hartogs labelMap product
  intro a ha
  obtain ⟨b, inA, inCharacters⟩ := labelsNonempty a ha
  obtain ⟨holdings, finite, contains⟩ := finiteHoldings b inCharacters
  exact finite_repeated_ownerSet_indices E model inA finite contains
    (fun i hi edge => labelSpec i a hi edge) disjoint

end OAI.PartitionConsistency.InternalFiniteOrdinalTypes

end

/- InternalMonotoneFixedPoint · Frederico Cançado, CC BY 4.0. -/
section

/-! Least fixed points of definable monotone operations on internal powersets. -/

namespace OAI.PartitionConsistency.InternalMonotoneFixedPoint

open Formula SetLanguage InternalGraphs InternalAntichains InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def prefixed {n : ℕ} (p : Formula (n + 2)) : Formula (n + 1) :=
  .ex ((relation p (fun j => j.castSucc.castSucc) (Fin.last n).castSucc (Fin.last (n + 1))).conj
    (subset (Fin.last (n + 1)) (Fin.last n).castSucc))

theorem realize_prefixed {n : ℕ} (p : Formula (n + 2)) (v : Fin n → M) (x : M) :
    Realize E (Fin.snoc v x) (prefixed p) ↔
      ∃ y, Realize E (Fin.snoc (Fin.snoc v x) y) p ∧ ∀ t, E t y → E t x := by
  have env (y : M) : Fin.snoc (Fin.snoc v x) y ∘
      (fun j : Fin n => j.castSucc.castSucc) = v := by
    funext j
    simp
  simp [prefixed, Realize, realize_relation, realize_subset, env]

def intersectionMember : Formula 2 :=
  .all ((Formula.mem 2 0).imp (Formula.mem 1 2))

theorem exists_leastFixedPoint {n : ℕ} (model : Models E ZF)
    (p : Formula (n + 2)) (v : Fin n → M) (s : M)
    (total : ∀ x, (∀ t, E t x → E t s) →
      ∃! y, Realize E (Fin.snoc (Fin.snoc v x) y) p)
    (bounded : ∀ x y, (∀ t, E t x → E t s) →
      Realize E (Fin.snoc (Fin.snoc v x) y) p → ∀ t, E t y → E t s)
    (monotone : ∀ x y fx fy, (∀ t, E t x → E t s) →
      (∀ t, E t y → E t s) → (∀ t, E t x → E t y) →
      Realize E (Fin.snoc (Fin.snoc v x) fx) p →
      Realize E (Fin.snoc (Fin.snoc v y) fy) p → ∀ t, E t fx → E t fy) :
    ∃ x, (∀ t, E t x → E t s) ∧ Realize E (Fin.snoc (Fin.snoc v x) x) p ∧
      ∀ y fy, (∀ t, E t y → E t s) → Realize E (Fin.snoc (Fin.snoc v y) fy) p →
        (∀ t, E t fy → E t y) → ∀ t, E t x → E t y := by
  obtain ⟨power, hp⟩ := exists_powerSet E model s
  obtain ⟨family, hf⟩ := (realize_separation E (prefixed p)).mp
    (model _ (IsZFAxiom.separation (prefixed p))) v power
  have familySpec (x : M) : E x family ↔ (∀ t, E t x → E t s) ∧
      ∃ y, Realize E (Fin.snoc (Fin.snoc v x) y) p ∧ ∀ t, E t y → E t x :=
    (hf x).trans (and_congr (hp x) (realize_prefixed E p v x))
  obtain ⟨least, hl⟩ := (realize_separation E intersectionMember).mp
    (model _ (IsZFAxiom.separation intersectionMember)) ![family] s
  have leastSpec (x : M) : E x least ↔ E x s ∧ ∀ y, E y family → E x y := by
    simpa [intersectionMember, Realize] using hl x
  have leastSub : ∀ t, E t least → E t s := fun t ht => ((leastSpec t).mp ht).1
  have leastBelow : ∀ y, E y family → ∀ t, E t least → E t y :=
    fun y hy t ht => ((leastSpec t).mp ht).2 y hy
  obtain ⟨f, hF, unique⟩ := total least leastSub
  have fSub : ∀ t, E t f → E t s := bounded least f leastSub hF
  have fBelow : ∀ t, E t f → E t least := by
    intro t ht
    apply (leastSpec t).mpr
    refine ⟨fSub t ht, ?_⟩
    intro y hy
    obtain ⟨ySub, fy, hFY, fyBelow⟩ := (familySpec y).mp hy
    exact fyBelow t (monotone least y f fy leastSub ySub (leastBelow y hy) hF hFY t ht)
  obtain ⟨ff, hFF, _⟩ := total f fSub
  have ffBelow : ∀ t, E t ff → E t f :=
    monotone f least ff f fSub leastSub fBelow hFF hF
  have fFamily : E f family := (familySpec f).mpr ⟨fSub, ff, hFF, ffBelow⟩
  have leastBelowF := leastBelow f fFamily
  have eq : f = least := model_extensionality E model fun t => ⟨fBelow t, leastBelowF t⟩
  refine ⟨least, leastSub, eq ▸ hF, ?_⟩
  intro y fy ySub hFY fyBelow
  exact leastBelow y ((familySpec y).mpr ⟨ySub, fy, hFY, fyBelow⟩)

end OAI.PartitionConsistency.InternalMonotoneFixedPoint

end

/- InternalRejectionFixedPoint · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The allocation rejection operator

For an internal set of proposals, `earlier y z` means that `z` is an earlier
proposal of the same character; `block x c` means that element `c` is in the
block proposed by `x`; `better x c y` means that proposal `y` contains `c`
and its character has priority over the character of `x`. All three relations
are first-order definable with common parameters. This file constructs the
least fixed point used by the allocation argument. It does not yet establish
the existence of the proposal blocks or the final allocation.
-/

namespace OAI.PartitionConsistency.InternalRejectionFixedPoint

open Formula SetLanguage InternalGraphs InternalAntichains InternalSetOperations
open InternalMonotoneFixedPoint

variable {M : Type*} (E : M → M → Prop)

def relation3 {n m : ℕ} (p : Formula (n + 3)) (params : Fin n → Fin m)
    (x y z : Fin m) : Formula m :=
  rename (Fin.lastCases z (Fin.lastCases y (Fin.lastCases x params))) p

theorem realize_relation3 {n m : ℕ} (p : Formula (n + 3)) (r : Fin n → Fin m)
    (x y z : Fin m) (v : Fin m → M) : Realize E v (relation3 p r x y z) ↔
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (v ∘ r) (v x)) (v y)) (v z)) p := by
  rw [relation3, realize_rename]
  have hv : v ∘ Fin.lastCases z (Fin.lastCases y (Fin.lastCases x r)) =
      Fin.snoc (Fin.snoc (Fin.snoc (v ∘ r) (v x)) (v y)) (v z) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · simp
      · refine Fin.lastCases ?_ (fun l => ?_) k <;> simp [Function.comp_def]
  rw [hv]

def offer {n : ℕ} (earlier : Formula (n + 2)) : Formula (n + 3) :=
  let r : Fin (n + 4) := (Fin.last (n + 1)).castSucc.castSucc
  let y : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let z : Fin (n + 4) := Fin.last (n + 3)
  (Formula.mem (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc).conj
    (.all ((relation earlier (fun j => j.castSucc.castSucc.castSucc.castSucc) y z).imp
      (Formula.mem z r)))

theorem realize_offer {n : ℕ} (earlier : Formula (n + 2)) (v : Fin n → M)
    (s r y : M) : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) r) y) (offer earlier) ↔
      E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r := by
  have env (z : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) y) z ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j
    simp
  simp [offer, Realize, realize_relation, env]

def rejected {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3)) :
    Formula (n + 3) :=
  let x : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let c : Fin (n + 5) := (Fin.last (n + 3)).castSucc
  let y : Fin (n + 5) := Fin.last (n + 4)
  .all ((relation block (fun j => j.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (n + 2)).castSucc (Fin.last (n + 3))).imp
    (.ex ((rename (Fin.lastCases y (fun j : Fin (n + 2) => j.castSucc.castSucc.castSucc))
      (offer earlier)).conj
      (relation3 better (fun j => j.castSucc.castSucc.castSucc.castSucc.castSucc) x c y))))

theorem realize_rejected {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r x : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) (rejected earlier block better) ↔
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
        ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
          Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better := by
  have env4 (c : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j; simp
  have env5 (c y : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c) y ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j; simp
  have offerEnv (c y : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c) y ∘
        Fin.lastCases (Fin.last (n + 4)) (fun j : Fin (n + 2) => j.castSucc.castSucc.castSucc) =
      Fin.snoc (Fin.snoc (Fin.snoc v s) r) y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  simp only [rejected, Realize, realize_relation, realize_relation3, realize_rename,
    Fin.snoc_castSucc, Fin.snoc_last, env4, env5, offerEnv, realize_offer]

def rejectionOp {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3)) :
    Formula (n + 3) :=
  .all ((Formula.mem (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc).iff
    ((Formula.mem (Fin.last (n + 3)) (Fin.last n).castSucc.castSucc.castSucc).conj
      (rename (Fin.lastCases (Fin.last (n + 3))
        (fun j : Fin (n + 2) => j.castSucc.castSucc)) (rejected earlier block better))))

theorem realize_rejectionOp {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r out : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) r) out) (rejectionOp earlier block better) ↔
      ∀ x, E x out ↔ E x s ∧
        ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
          ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
            Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better := by
  have env (x : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) out) x ∘
      Fin.lastCases (Fin.last (n + 3)) (fun j : Fin (n + 2) => j.castSucc.castSucc) =
      Fin.snoc (Fin.snoc (Fin.snoc v s) r) x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  simp only [rejectionOp, Realize, realize_rename, Fin.snoc_castSucc, Fin.snoc_last, env,
    realize_rejected]
  exact forall_congr' fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-- The paper's rejection rule has a least fixed point, for any definable
proposal, block and priority relations. No choice principle for the model is
assumed; the final allocation needs additional hypotheses and arguments. -/
theorem exists_leastRejectionFixedPoint {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s : M) :
    ∃ r, (∀ t, E t r → E t s) ∧
      (∀ x, E x r ↔ E x s ∧
        ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
          ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
            Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better) ∧
      ∀ q, (∀ t, E t q → E t s) →
        (∀ x, E x s →
          (∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
            ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z q) ∧
              Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better) → E x q) →
        ∀ t, E t r → E t q := by
  let op := rejectionOp earlier block better
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) x) y) op ↔
      ∀ t, E t y ↔ E t s ∧
        ∀ c, Realize E (Fin.snoc (Fin.snoc v t) c) block →
          ∃ u, (E u s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v u) z) earlier → E z x) ∧
            Realize E (Fin.snoc (Fin.snoc (Fin.snoc v t) c) u) better :=
    realize_rejectionOp E earlier block better v s x y
  have total (x : M) (_ : ∀ t, E t x → E t s) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) x) y) op := by
    obtain ⟨y, hy⟩ := (realize_separation E (rejected earlier block better)).mp
      (model _ (IsZFAxiom.separation (rejected earlier block better))) (Fin.snoc (Fin.snoc v s) x) s
    have ys : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) x) y) op := by
      apply (meaning x y).mpr
      intro t
      exact (hy t).trans (and_congr_right fun _ => realize_rejected E earlier block better v s x t)
    refine ⟨y, ys, fun z hz => model_extensionality E model fun t => ?_⟩
    exact ((meaning x z).mp hz t).trans (((meaning x y).mp ys t).symm)
  have bounded (x y : M) (_ : ∀ t, E t x → E t s)
      (h : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) x) y) op) :
      ∀ t, E t y → E t s := fun t ht => ((meaning x y).mp h t).1 ht |>.1
  have mono (x y fx fy : M) (_ : ∀ t, E t x → E t s) (_ : ∀ t, E t y → E t s)
      (sub : ∀ t, E t x → E t y)
      (hx : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) x) fx) op)
      (hy : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) y) fy) op) :
      ∀ t, E t fx → E t fy := by
    intro t ht
    obtain ⟨ts, rejected⟩ := ((meaning x fx).mp hx t).mp ht
    apply ((meaning y fy).mp hy t).mpr
    refine ⟨ts, ?_⟩
    intro c hc
    obtain ⟨u, ⟨us, offered⟩, priority⟩ := rejected c hc
    exact ⟨u, ⟨us, fun z hz => sub z (offered z hz)⟩, priority⟩
  obtain ⟨r, rSub, fixed, least⟩ := exists_leastFixedPoint E model op (Fin.snoc v s) s total bounded mono
  refine ⟨r, rSub, (meaning r r).mp fixed, ?_⟩
  intro q qSub prefixed
  obtain ⟨fq, hfq, _⟩ := total q qSub
  apply least q fq qSub hfq
  intro t ht
  obtain ⟨ts, rejected⟩ := ((meaning q fq).mp hfq t).mp ht
  exact prefixed t ts rejected

end OAI.PartitionConsistency.InternalRejectionFixedPoint

end

/- InternalBlockSupport · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Finite support of blockwise maps

For pairwise disjoint blocks, only finitely many blocks meet a finite set of
coordinates. Consequently any definable blockwise output which vanishes away
from that set is finitely supported. The existence and algebraic properties of
the manuscript's particular weighted sums are separate obligations.
-/

namespace OAI.PartitionConsistency.InternalBlockSupport

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteOwnerSets InternalFiniteRanges InternalVectorSupports InternalFunctionSpaces
open InternalRejectionFixedPoint InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- A coefficient graph is finitely supported if its nonzero values occur
only at blocks meeting a supplied finite coordinate set. -/
theorem finiteSupport_of_blockLocal (model : Models E ZF)
    {indices blocks support zero result : M}
    (finiteSupport : Realize E ![support] finiteFormula)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (locality : ∀ i a, E i indices → EdgeSpec E result i a → a ≠ zero →
      ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ E c support) :
    ∃ resultSupport, Realize E ![resultSupport] finiteFormula ∧ SupportSpec E indices zero result resultSupport := by
  obtain ⟨met, metFinite, metSpec⟩ := finite_indices_meeting_finite_set E model finiteSupport disjoint
  obtain ⟨resultSupport, supportSpec⟩ := exists_vectorSupport E model result zero indices
  refine ⟨resultSupport, finite_of_subset E model metFinite ?_, supportSpec⟩
  intro i hi
  obtain ⟨iIn, a, edge, nonzero⟩ := (supportSpec i).mp hi
  obtain ⟨block, c, blockEdge, cBlock, cSupport⟩ := locality i a iIn edge nonzero
  exact (metSpec i).mpr ⟨iIn, block, c, blockEdge, cBlock, cSupport⟩

/-- Replacement assembles any total, single-valued definable blockwise
coefficient rule satisfying the locality condition into a finitely
supported output vector. -/
theorem exists_finitelySupportedBlockOutput {n : ℕ} (model : Models E ZF)
    (value : Formula (n + 2)) (params : Fin n → M)
    {indices blocks support scalars zero outputSpace : M}
    (finiteSupport : Realize E ![support] finiteFormula)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (total : ∀ i, E i indices → ∃! a, Realize E (Fin.snoc (Fin.snoc params i) a) value)
    (scalarBound : ∀ i a, E i indices → Realize E (Fin.snoc (Fin.snoc params i) a) value → E a scalars)
    (locality : ∀ i a, E i indices → Realize E (Fin.snoc (Fin.snoc params i) a) value → a ≠ zero →
      ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ E c support)
    (space : ∀ f, E f outputSpace ↔ Realize E ![f, indices, scalars] (mapsTo 0 1 2) ∧
      ∃ resultSupport, Realize E ![resultSupport] finiteFormula ∧ SupportSpec E indices zero f resultSupport) :
    ∃ result, E result outputSpace ∧
      ∀ i a, EdgeSpec E result i a ↔ E i indices ∧ Realize E (Fin.snoc (Fin.snoc params i) a) value := by
  obtain ⟨result, graph, edges⟩ := exists_functionGraph E model value params indices total
  have spec (i a : M) : EdgeSpec E result i a ↔ E i indices ∧
      Realize E (Fin.snoc (Fin.snoc params i) a) value := by
    simpa using (realize_edge E ![result, i, a] 0 1 2).symm.trans (edges i a)
  have maps : Realize E ![result, indices, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![result, indices, scalars] 0 1 2).mpr
      ⟨graph, fun i a hi edge => scalarBound i a hi ((spec i a).mp edge).2⟩
  obtain ⟨resultSupport, finite, supportSpec⟩ := finiteSupport_of_blockLocal E model finiteSupport disjoint
    (fun i a hi edge nonzero => locality i a hi ((spec i a).mp edge).2 nonzero)
  exact ⟨result, (space result).mpr ⟨maps, resultSupport, finite, supportSpec⟩, spec⟩

def localOutput {n : ℕ} (value : Formula (n + 3)) : Formula (n + 3) :=
  let indices : Fin (n + 5) := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let source : Fin (n + 5) := (Fin.last (n + 1)).castSucc.castSucc.castSucc
  let result : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let i : Fin (n + 5) := (Fin.last (n + 3)).castSucc
  let a : Fin (n + 5) := Fin.last (n + 4)
  (functionOn (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc).conj
    (.all (.all ((edge result i a).iff ((Formula.mem i indices).conj
      (relation3 value (fun j => j.castSucc.castSucc.castSucc.castSucc.castSucc) source i a)))))

theorem realize_localOutput {n : ℕ} (value : Formula (n + 3)) (params : Fin n → M)
    (indices source result : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc params indices) source) result) (localOutput value) ↔
      Realize E ![result, indices] (functionOn 0 1) ∧
      ∀ i a, EdgeSpec E result i a ↔ E i indices ∧
        Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) i) a) value := by
  have env (i a : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params indices) source) result) i) a ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc.castSucc) = params := by
    funext j; simp
  simp only [localOutput, Realize, realize_functionOn, realize_edge, realize_relation3,
    Fin.snoc_castSucc, Fin.snoc_last, env]
  constructor
  · rintro ⟨graph, h⟩
    exact ⟨graph, fun i a => ⟨(h i a).1, (h i a).2⟩⟩
  · rintro ⟨graph, h⟩
    exact ⟨graph, fun i a => ⟨(h i a).mp, (h i a).mpr⟩⟩

/-- A uniformly definable local coefficient rule assembles into an internal
map between finite-support spaces. No linearity or splitting equation is
asserted without additional hypotheses. -/
theorem exists_blockLocalMap {n : ℕ} (model : Models E ZF)
    (value : Formula (n + 3)) (params : Fin n → M)
    {inputs sourceDomain indices blocks scalars zero outputSpace : M}
    (sourceSupports : ∀ source, E source inputs → ∃ support,
      Realize E ![support] finiteFormula ∧ SupportSpec E sourceDomain zero source support)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (total : ∀ source, E source inputs → ∀ i, E i indices →
      ∃! a, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) i) a) value)
    (scalarBound : ∀ source i a, E source inputs → E i indices →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) i) a) value → E a scalars)
    (locality : ∀ source support i a, E source inputs → SupportSpec E sourceDomain zero source support →
      E i indices → Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) i) a) value → a ≠ zero →
      ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ E c support)
    (space : ∀ f, E f outputSpace ↔ Realize E ![f, indices, scalars] (mapsTo 0 1 2) ∧
      ∃ resultSupport, Realize E ![resultSupport] finiteFormula ∧ SupportSpec E indices zero f resultSupport) :
    ∃ map, Realize E ![map, inputs, outputSpace] (mapsTo 0 1 2) ∧
      ∀ source result, EdgeSpec E map source result ↔ E source inputs ∧
        Realize E ![result, indices] (functionOn 0 1) ∧
        ∀ i a, EdgeSpec E result i a ↔ E i indices ∧
          Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) i) a) value := by
  let p := localOutput value
  let env : Fin (n + 1) → M := Fin.snoc params indices
  have meaning (source result : M) : Realize E (Fin.snoc (Fin.snoc env source) result) p ↔
      Realize E ![result, indices] (functionOn 0 1) ∧
      ∀ i a, EdgeSpec E result i a ↔ E i indices ∧
        Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) i) a) value :=
    realize_localOutput E value params indices source result
  have totalMap (source : M) (hs : E source inputs) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc env source) result) p := by
    obtain ⟨support, supportFinite, supportSpec⟩ := sourceSupports source hs
    obtain ⟨result, inSpace, edgeSpec⟩ := exists_finitelySupportedBlockOutput E model value
      (Fin.snoc params source) supportFinite disjoint (total source hs)
      (fun i a hi hv => scalarBound source i a hs hi hv)
      (fun i a hi hv hn => locality source support i a hs supportSpec hi hv hn) space
    have graph := ((realize_mapsTo E ![result, indices, scalars] 0 1 2).mp ((space result).mp inSpace).1).1
    refine ⟨result, (meaning source result).mpr ⟨graph, edgeSpec⟩, ?_⟩
    intro other ho
    obtain ⟨otherGraph, otherEdges⟩ := (meaning source other).mp ho
    exact graph_eq_of_edges E model otherGraph graph fun i a => (otherEdges i a).trans (edgeSpec i a).symm
  obtain ⟨map, graph, edges⟩ := exists_functionGraph E model p env inputs totalMap
  have mapSpec (source result : M) : EdgeSpec E map source result ↔ E source inputs ∧
      Realize E ![result, indices] (functionOn 0 1) ∧
      ∀ i a, EdgeSpec E result i a ↔ E i indices ∧
        Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) i) a) value := by
    simpa using (realize_edge E ![map, source, result] 0 1 2).symm.trans
      ((edges source result).trans (and_congr_right fun _ => meaning source result))
  refine ⟨map, (realize_mapsTo E ![map, inputs, outputSpace] 0 1 2).mpr ⟨graph, ?_⟩, mapSpec⟩
  intro source result hs edge
  obtain ⟨support, finite, supportSpec⟩ := sourceSupports source hs
  have resultInfo := (mapSpec source result).mp edge
  have resultMap : Realize E ![result, indices, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![result, indices, scalars] 0 1 2).mpr
      ⟨resultInfo.2.1, fun i a hi h => scalarBound source i a hs hi ((resultInfo.2.2 i a).mp h).2⟩
  obtain ⟨rs, rsFinite, rsSpec⟩ := finiteSupport_of_blockLocal E model finite disjoint
    (fun i a hi h nz => locality source support i a hs supportSpec hi ((resultInfo.2.2 i a).mp h).2 nz)
  exact (space result).mpr ⟨resultMap, rs, rsFinite, rsSpec⟩

end OAI.PartitionConsistency.InternalBlockSupport

end

/- InternalFiniteIndexedFold · Frederico Cançado, CC BY 4.0. -/
section

/-! A fold over a finite set, presented by an internal enumeration. Equality
of results is conditional on the still-open reordering-invariance theorem. -/

namespace OAI.PartitionConsistency.InternalFiniteIndexedFold

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalWordInduction InternalGroupTable
open InternalFiniteSets InternalFiniteOrdinalTypes InternalEnumerationReordering InternalZeroWordFold
open InternalFields InternalFunctionSpaces InternalBlockSupport

variable {M : Type*} (E : M → M → Prop)

def FiniteIndexedFold (w carrier op zero indexSet values result : M) : Prop :=
  ∃ n enumeration letters code, E n w ∧
    Realize E ![enumeration, n, indexSet] (injection 0 1 2) ∧
    Realize E ![enumeration, n, indexSet] (surjection 0 1 2) ∧
    Realize E ![letters, n, carrier] (mapsTo 0 1 2) ∧
    (∀ i a, EdgeSpec E letters i a ↔ E i n ∧ ∃ x, EdgeSpec E enumeration i x ∧ EdgeSpec E values x a) ∧
    OrderedPairSpec E code n letters ∧ WordFold E w carrier op carrier zero code result

def finiteIndexedFold {n : ℕ} (w carrier op zero indexSet values result : Fin n) : Formula n :=
  let letters : Formula 11 := .all (.all ((edge 9 11 12).iff
    ((mem 11 7).conj (.ex ((edge 8 11 13).conj (edge 5 13 12))))))
  let body : Formula 11 := (mem 7 0).conj ((injection 8 7 4).conj ((surjection 8 7 4).conj
    ((mapsTo 9 7 1).conj (letters.conj ((orderedPair 10 7 9).conj
      (wordFold 0 1 2 1 3 10 6))))))
  rename ![w, carrier, op, zero, indexSet, values, result] (.ex (.ex (.ex (.ex body))))

theorem realize_finiteIndexedFold {n : ℕ} (v : Fin n → M)
    (w carrier op zero indexSet values result : Fin n) :
    Realize E v (finiteIndexedFold w carrier op zero indexSet values result) ↔
      FiniteIndexedFold E (v w) (v carrier) (v op) (v zero) (v indexSet) (v values) (v result) := by
  simp [finiteIndexedFold, FiniteIndexedFold, Realize, realize_injection, realize_surjection,
    realize_mapsTo, realize_edge, realize_orderedPair, realize_wordFold, iff_def,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Every finite index set has an enumerated fold. -/
theorem exists_finiteIndexedFold (model : Models E ZF)
    {w carrier square op zero indexSet values : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (finite : Realize E ![indexSet] finiteFormula)
    (valuesMap : Realize E ![values, indexSet, carrier] (mapsTo 0 1 2)) :
    ∃ result, E result carrier ∧ FiniteIndexedFold E w carrier op zero indexSet values result := by
  obtain ⟨w', hw', n, hn, enumeration, enumInj, enumSurj⟩ := (realize_finiteFormula E indexSet).mp finite
  have same := omega_unique E model hw' omegaSpec
  subst w'
  have enumMap := ((realize_injection E ![enumeration, n, indexSet] 0 1 2).mp enumInj).1
  obtain ⟨letters, lettersMap, letterEdge⟩ := exists_composition E model enumMap valuesMap
  obtain ⟨code, pair⟩ := orderedPair_exists E model n letters
  have wordCode : Realize E ![w, carrier, code] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, code] 0 1 2).mpr ⟨n, hn, letters, lettersMap, pair⟩
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  obtain ⟨result, ⟨resultIn, fold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 wordCode
  exact ⟨result, resultIn, n, enumeration, letters, code, hn, enumInj, enumSurj, lettersMap, letterEdge, pair,
    (realize_wordFold E ![w, carrier, op, carrier, zero, code, result] 0 1 2 3 4 5 6).mp fold⟩

/-- An enumerated fold of zero values is zero, without any reordering
invariance assumption. -/
theorem finiteIndexedFold_zero_of_zeroValues (model : Models E ZF)
    {w carrier square op zero indexSet values result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (fold : FiniteIndexedFold E w carrier op zero indexSet values result)
    (zeros : ∀ x a, E x indexSet → EdgeSpec E values x a → a = zero) : result = zero := by
  obtain ⟨n, en, letters, code, hn, enInj, _, lettersMap, edges, pair, resultFold⟩ := fold
  have enMap := (realize_mapsTo E ![en, n, indexSet] 0 1 2).mp
    ((realize_injection E ![en, n, indexSet] 0 1 2).mp enInj).1
  have allZero : Realize E (Fin.snoc ![zero] code) zeroWord :=
    (realize_zeroWord E zero code).mpr ⟨n, letters, pair, fun i a edge => by
      obtain ⟨hi, x, ex, val⟩ := (edges i a).mp edge
      exact zeros x a (enMap.2 i x hi ex) val⟩
  have codeSpec := (realize_wordCode E ![w, carrier, code] 0 1 2).mpr
    ⟨n, hn, letters, lettersMap, pair⟩
  have zeroFold := wordFold_zeroLetters E model omegaSpec group codeSpec allZero
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  obtain ⟨_, _, unique⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeSpec
  have value (x : M) (h : WordFold E w carrier op carrier zero code x) :
      E x carrier ∧ Realize E ![w, carrier, op, carrier, zero, code, x] (wordFold 0 1 2 3 4 5 6) :=
    ⟨wordFold_result_mem E h, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr h⟩
  exact (unique result (value result resultFold)).trans (unique zero (value zero zeroFold)).symm

/-- A nonzero finite-indexed fold contains a nonzero input value. -/
theorem finiteIndexedFold_nonzero_has_input (model : Models E ZF)
    {w carrier square op zero indexSet values result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (fold : FiniteIndexedFold E w carrier op zero indexSet values result)
    (nonzero : result ≠ zero) : ∃ x a, E x indexSet ∧ EdgeSpec E values x a ∧ a ≠ zero := by
  classical
  by_contra noInput
  apply nonzero
  exact finiteIndexedFold_zero_of_zeroValues E model omegaSpec group fold (by
    intro x a hx edge
    by_contra ha
    exact noInput ⟨x, a, hx, edge, ha⟩)

/-- A nonzero weighted block fold meets the source support, for every
chosen enumeration and without assuming enumeration independence. -/
theorem weightedFiniteIndexedFold_nonzero_meetsSupport (model : Models E ZF)
    {w scalars square add mul zero one domain block source support weights values result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (supportSpec : SupportSpec E domain zero source support)
    (terms : ∀ c a, E c block → EdgeSpec E values c a →
      ∃ coefficient weight, E c domain ∧ EdgeSpec E source c coefficient ∧
        EdgeSpec E weights c weight ∧ StepValue E mul weight coefficient a)
    (fold : FiniteIndexedFold E w scalars add zero block values result)
    (nonzero : result ≠ zero) : ∃ c, E c block ∧ E c support := by
  obtain ⟨c, a, cBlock, edge, aNonzero⟩ :=
    finiteIndexedFold_nonzero_has_input E model omegaSpec field.scalarLaws.addGroup fold nonzero
  obtain ⟨coefficient, weight, cDomain, cSource, cWeight, product⟩ := terms c a cBlock edge
  have weightIn := ((realize_mapsTo E ![weights, domain, scalars] 0 1 2).mp weightMap).2 c weight cDomain cWeight
  have coefficientNonzero : coefficient ≠ zero := by
    intro eq
    subst coefficient
    have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
    have inCarrier : E a scalars := by
      obtain ⟨pair, pairSpec, mulEdge⟩ := product
      have map := (realize_mapsTo E ![mul, square, scalars] 0 1 2).mp field.scalarLaws.mulMap
      exact map.2 pair a (edge_mem_domain E map.1 mulEdge) mulEdge
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap weightIn field.scalarLaws.addGroup.1
    have same := (unique a ⟨inCarrier, product⟩).trans
      (unique zero ⟨field.scalarLaws.addGroup.1, field.scalarLaws.zeroAbsorbs weight weightIn⟩).symm
    exact aNonzero same
  exact ⟨c, cBlock, (supportSpec c).mpr ⟨cDomain, coefficient, cSource, coefficientNonzero⟩⟩

/-- A graph whose entries are such weighted block folds has finite support
when the source support is finite and the blocks are disjoint. -/
theorem weightedBlockFold_has_finiteSupport (model : Models E ZF)
    {w scalars square add mul zero one domain indices blocks source support weights result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (sourceSupport : SupportSpec E domain zero source support)
    (finiteSupport : Realize E ![support] finiteFormula)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (entries : ∀ i a, E i indices → EdgeSpec E result i a → ∃ block values,
      EdgeSpec E blocks i block ∧ FiniteIndexedFold E w scalars add zero block values a ∧
      ∀ c v, E c block → EdgeSpec E values c v →
        ∃ coefficient weight, E c domain ∧ EdgeSpec E source c coefficient ∧
          EdgeSpec E weights c weight ∧ StepValue E mul weight coefficient v) :
    ∃ resultSupport, Realize E ![resultSupport] finiteFormula ∧ SupportSpec E indices zero result resultSupport := by
  apply finiteSupport_of_blockLocal E model finiteSupport disjoint
  intro i a hi edge nonzero
  obtain ⟨block, values, blockEdge, fold, terms⟩ := entries i a hi edge
  obtain ⟨c, cBlock, cSupport⟩ := weightedFiniteIndexedFold_nonzero_meetsSupport E model omegaSpec
    field weightMap sourceSupport terms fold nonzero
  exact ⟨block, c, blockEdge, cBlock, cSupport⟩








/-- All enumerated folds agree if commutative folds respect the explicitly
stated first-order word-reordering relation. -/
theorem finiteIndexedFold_unique_of_reordering (model : Models E ZF)
    {w carrier op zero indexSet values a b : M}
    (invariant : ∀ x y out out', WordReordering E w carrier x y →
      WordFold E w carrier op carrier zero x out → WordFold E w carrier op carrier zero y out' → out = out')
    (ha : FiniteIndexedFold E w carrier op zero indexSet values a)
    (hb : FiniteIndexedFold E w carrier op zero indexSet values b) : a = b := by
  obtain ⟨n, en, f, x, hn, enInj, enSurj, fMap, fEdge, xPair, xFold⟩ := ha
  obtain ⟨m, em, g, y, hm, emInj, emSurj, gMap, gEdge, yPair, yFold⟩ := hb
  have enS := (realize_surjection E ![en, n, indexSet] 0 1 2).mp enSurj
  have emS := (realize_surjection E ![em, m, indexSet] 0 1 2).mp emSurj
  have enM := (realize_mapsTo E ![en, n, indexSet] 0 1 2).mp enS.1
  have emM := (realize_mapsTo E ![em, m, indexSet] 0 1 2).mp emS.1
  have ranges (z : M) : (∃ i, E i n ∧ EdgeSpec E en i z) ↔
      (∃ j, E j m ∧ EdgeSpec E em j z) := by
    constructor
    · rintro ⟨i, hi, ei⟩
      exact emS.2 z (enM.2 i z hi ei)
    · rintro ⟨j, hj, ej⟩
      exact enS.2 z (emM.2 j z hj ej)
  obtain ⟨p, pInj, pSurj, pEdge⟩ := exists_matchingBijection E model enInj emInj ranges
  have reordering : WordReordering E w carrier x y := by
    refine ⟨n, m, f, g, p, hn, hm, xPair, yPair, fMap, gMap, pInj, pSurj, ?_⟩
    intro i j value ep ef
    obtain ⟨hi, z, eni, emj⟩ := (pEdge i j).mp ep
    obtain ⟨_, z', eni', val⟩ := (fEdge i value).mp ef
    obtain ⟨t, _, unique⟩ := ((realize_functionOn E ![en, n] 0 1).mp enM.1).2 i hi
    have eq := (unique z' eni').trans (unique z eni).symm
    have jDom := edge_mem_domain E emM.1 emj
    exact (gEdge j value).mpr ⟨jDom, z, emj, eq ▸ val⟩
  exact invariant x y a b reordering xFold yFold

/-- Conditional on reordering invariance, the encoded finite-indexed fold is
first-order definable and single-valued in every ZF model. -/
theorem existsUnique_finiteIndexedFold_of_reordering (model : Models E ZF)
    {w carrier square op zero indexSet values : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (finite : Realize E ![indexSet] finiteFormula)
    (valuesMap : Realize E ![values, indexSet, carrier] (mapsTo 0 1 2))
    (invariant : ∀ x y out out', WordReordering E w carrier x y →
      WordFold E w carrier op carrier zero x out → WordFold E w carrier op carrier zero y out' → out = out') :
    ∃! result, Realize E ![w, carrier, op, zero, indexSet, values, result]
      (finiteIndexedFold 0 1 2 3 4 5 6) := by
  obtain ⟨result, _, fold⟩ := exists_finiteIndexedFold E model omegaSpec group finite valuesMap
  refine ⟨result, (realize_finiteIndexedFold E _ 0 1 2 3 4 5 6).mpr fold, ?_⟩
  intro other ho
  exact finiteIndexedFold_unique_of_reordering E model invariant
    ((realize_finiteIndexedFold E _ 0 1 2 3 4 5 6).mp ho) fold






end OAI.PartitionConsistency.InternalFiniteIndexedFold

end

/- InternalAlignedWordFolds · Frederico Cançado, CC BY 4.0. -/
section

/-! Simulation of folds over different, positionwise-related internal words. -/

namespace OAI.PartitionConsistency.InternalAlignedWordFolds

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold
open InternalGroupTable InternalFiniteIndexedFold InternalZeroWordFold

variable {M : Type*} (E : M → M → Prop)

theorem wordRuns_simulate_aligned (model : Models E ZF)
    {w alphabetA alphabetB opA opB statesA statesB initialA initialB n wordA wordB k traceA traceB relationGraph : M}
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w)
    (hWordA : Realize E ![wordA, n, alphabetA] (mapsTo 0 1 2))
    (hWordB : Realize E ![wordB, n, alphabetB] (mapsTo 0 1 2))
    (letterRelation : M → M → Prop)
    (aligned : ∀ i la lb, E i n → EdgeSpec E wordA i la → EdgeSpec E wordB i lb → letterRelation la lb)
    (hA : RunOn E opA statesA initialA n wordA k traceA)
    (hB : RunOn E opB statesB initialB n wordB k traceB)
    (base : EdgeSpec E relationGraph initialA initialB)
    (step : ∀ a b la lb a' b', E a statesA → E b statesB → E la alphabetA → E lb alphabetB →
      letterRelation la lb → EdgeSpec E relationGraph a b → StepValue E opA a la a' → StepValue E opB b lb b' →
      EdgeSpec E relationGraph a' b') :
    ∀ i, E i k → ∀ a b, EdgeSpec E traceA i a → EdgeSpec E traceB i b → EdgeSpec E relationGraph a b := by
  obtain ⟨j, hj, hSucc⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 n hn
  have hk : E k w := (successor_unique E model hA.1 hSucc).symm ▸ hj
  have ordW := omega_is_ordinal E model hOmega
  have ordK := ordinal_of_mem E model ordW hk
  have wordMapA := (realize_mapsTo E ![wordA, n, alphabetA] 0 1 2).mp hWordA
  have wordMapB := (realize_mapsTo E ![wordB, n, alphabetB] 0 1 2).mp hWordB
  have wordTotalA := ((realize_functionOn E ![wordA, n] 0 1).mp wordMapA.1).2
  have wordTotalB := ((realize_functionOn E ![wordB, n] 0 1).mp wordMapB.1).2
  have aMap := (realize_mapsTo E ![traceA, k, statesA] 0 1 2).mp hA.2.1
  have bMap := (realize_mapsTo E ![traceB, k, statesB] 0 1 2).mp hB.2.1
  have aTotal := ((realize_functionOn E ![traceA, k] 0 1).mp aMap.1).2
  have bTotal := ((realize_functionOn E ![traceB, k] 0 1).mp bMap.1).2
  let invariant : Formula 5 := .all (.all ((Formula.mem 4 0).imp
    ((edge 1 4 5).imp ((edge 2 4 6).imp (edge 3 5 6)))))
  have calibrated (i : M) : Realize E (Fin.snoc (![k, traceA, traceB, relationGraph] : Fin 4 → M) i) invariant ↔
      ∀ a b, E i k → EdgeSpec E traceA i a → EdgeSpec E traceB i b → EdgeSpec E relationGraph a b := by
    simp [invariant, Realize, realize_edge, Fin.snoc, Fin.castPred, Fin.castLT]
  have all := omega_induction E model hOmega invariant ![k, traceA, traceB, relationGraph] (by
    intro i _ hi
    apply (calibrated i).mpr
    intro a b hiK ha hb
    obtain ⟨u, _, uniqueA⟩ := aTotal i hiK
    obtain ⟨v, _, uniqueB⟩ := bTotal i hiK
    have ea : a = initialA := (uniqueA a ha).trans (uniqueA initialA (hA.2.2.1 i hi)).symm
    have eb : b = initialB := (uniqueB b hb).trans (uniqueB initialB (hB.2.2.1 i hi)).symm
    exact ea.symm ▸ eb.symm ▸ base) (by
    intro i j _ _ hNext ih
    apply (calibrated j).mpr
    intro a' b' hjK ha' hb'
    have hiK := ordinal_transitive E ordK hjK ((hNext i).mpr (.inr rfl))
    have hiN : E i n := ((hA.1 i).mp hiK).elim id (fun eq => by
      subst n
      have eq := successor_unique E model hNext hA.1
      exact (mem_irrefl E model k (eq ▸ hjK)).elim)
    obtain ⟨a, ha, _⟩ := aTotal i hiK
    obtain ⟨b, hb, _⟩ := bTotal i hiK
    obtain ⟨la, hla, _⟩ := wordTotalA i hiN
    obtain ⟨lb, hlb, _⟩ := wordTotalB i hiN
    have related := (calibrated i).mp ih a b hiK ha hb
    exact step a b la lb a' b' (aMap.2 i a hiK ha) (bMap.2 i b hiK hb)
      (wordMapA.2 i la hiN hla) (wordMapB.2 i lb hiN hlb) (aligned i la lb hiN hla hlb) related
      (hA.2.2.2 i j a la a' hiN hNext ha hla ha')
      (hB.2.2.2 i j b lb b' hiN hNext hb hlb hb'))
  intro i hi a b ha hb
  exact (calibrated i).mp (all i (ordinal_transitive E ordW hk hi)) a b hi ha hb


/-- Corresponding final values are related for two equal-length word codes
whose letters are related position by position. -/
theorem wordFold_simulate_aligned (model : Models E ZF)
    {w alphabetA alphabetB opA opB statesA statesB initialA initialB n wordA wordB codeA codeB
      resultA resultB relationGraph : M}
    (hOmega : Realize E ![w] (omega 0))
    (pairA : OrderedPairSpec E codeA n wordA) (pairB : OrderedPairSpec E codeB n wordB)
    (foldA : WordFold E w alphabetA opA statesA initialA codeA resultA)
    (foldB : WordFold E w alphabetB opB statesB initialB codeB resultB)
    (letterRelation : M → M → Prop)
    (aligned : ∀ i la lb, E i n → EdgeSpec E wordA i la → EdgeSpec E wordB i lb → letterRelation la lb)
    (base : EdgeSpec E relationGraph initialA initialB)
    (step : ∀ a b la lb a' b', E a statesA → E b statesB → E la alphabetA → E lb alphabetB →
      letterRelation la lb → EdgeSpec E relationGraph a b → StepValue E opA a la a' → StepValue E opB b lb b' →
      EdgeSpec E relationGraph a' b') : EdgeSpec E relationGraph resultA resultB := by
  obtain ⟨na, wa, traceA, runA, pA, resultEdgeA⟩ := foldA
  obtain ⟨lenEqA, wordEqA⟩ := orderedPair_injective E pA pairA
  subst na
  subst wa
  obtain ⟨nb, wb, traceB, runB, pB, resultEdgeB⟩ := foldB
  obtain ⟨lenEqB, wordEqB⟩ := orderedPair_injective E pB pairB
  subst nb
  subst wb
  obtain ⟨na, wa, k, hn, pA, wordMapA, runA⟩ := runA
  obtain ⟨lenEqA, wordEqA⟩ := orderedPair_injective E pA pairA
  subst na
  subst wa
  obtain ⟨nb, wb, k', _, pB, wordMapB, runB⟩ := runB
  obtain ⟨lenEqB, wordEqB⟩ := orderedPair_injective E pB pairB
  subst nb
  subst wb
  have eqK := successor_unique E model runB.1 runA.1
  subst k'
  have inK : E n k := (runA.1 n).mpr (.inr rfl)
  exact wordRuns_simulate_aligned E model hOmega hn wordMapA wordMapB letterRelation aligned runA runB base step
    n inK resultA resultB resultEdgeA resultEdgeB

/-- An operation-preserving internal graph carries an aligned finite fold
to the fold of the image letters. This is the homomorphism calculation
needed to normalize weights using a scalar functional. -/
theorem wordFold_operationHom (model : Models E ZF)
    {w carrierA carrierB opA opB zeroA zeroB n wordA wordB codeA codeB outA outB hom : M}
    (hOmega : Realize E ![w] (omega 0))
    (pairA : OrderedPairSpec E codeA n wordA) (pairB : OrderedPairSpec E codeB n wordB)
    (foldA : WordFold E w carrierA opA carrierA zeroA codeA outA)
    (foldB : WordFold E w carrierB opB carrierB zeroB codeB outB)
    (letterImages : ∀ i x y, E i n → EdgeSpec E wordA i x → EdgeSpec E wordB i y → EdgeSpec E hom x y)
    (zeroImage : EdgeSpec E hom zeroA zeroB)
    (operationImage : ∀ x y x' y' z z', E x carrierA → E y carrierA → E x' carrierB → E y' carrierB →
      EdgeSpec E hom x x' → EdgeSpec E hom y y' → StepValue E opA x y z → StepValue E opB x' y' z' →
      EdgeSpec E hom z z') : EdgeSpec E hom outA outB := by
  apply wordFold_simulate_aligned E model hOmega pairA pairB foldA foldB (EdgeSpec E hom) letterImages zeroImage
  intro x x' y y' z z' hx hx' hy hy' hyImage hxImage stepA stepB
  exact operationImage x y x' y' z z' hx hy hx' hy' hxImage hyImage stepA stepB

/-- If an operation homomorphism sends a finite vector fold to one, its
pointwise images form a normalized finite-indexed scalar fold. -/
theorem exists_normalizedImageFold (model : Models E ZF)
    {w carrierA carrierB squareB opA opB zeroA zeroB one indexSet units vectorSum hom : M}
    (hOmega : Realize E ![w] (omega 0)) (groupB : GroupTable E carrierB squareB opB zeroB)
    (unitsMap : Realize E ![units, indexSet, carrierA] (mapsTo 0 1 2))
    (homMap : Realize E ![hom, carrierA, carrierB] (mapsTo 0 1 2))
    (vectorFold : FiniteIndexedFold E w carrierA opA zeroA indexSet units vectorSum)
    (zeroImage : EdgeSpec E hom zeroA zeroB) (sumImage : EdgeSpec E hom vectorSum one)
    (operationImage : ∀ x y x' y' z z', E x carrierA → E y carrierA → E x' carrierB → E y' carrierB →
      EdgeSpec E hom x x' → EdgeSpec E hom y y' → StepValue E opA x y z → StepValue E opB x' y' z' →
      EdgeSpec E hom z z') :
    ∃ weights, Realize E ![weights, indexSet, carrierB] (mapsTo 0 1 2) ∧
      (∀ c a, EdgeSpec E weights c a ↔ E c indexSet ∧ ∃ vector,
        EdgeSpec E units c vector ∧ EdgeSpec E hom vector a) ∧
      FiniteIndexedFold E w carrierB opB zeroB indexSet weights one := by
  obtain ⟨n, enumeration, vectorLetters, vectorCode, hn, enumInj, enumSurj, vectorMap,
    vectorEdges, vectorPair, vectorWordFold⟩ := vectorFold
  obtain ⟨weights, weightsMap, weightsEdges⟩ := exists_composition E model unitsMap homMap
  obtain ⟨scalarLetters, scalarMap, scalarEdges⟩ := exists_composition E model vectorMap homMap
  obtain ⟨scalarCode, scalarPair⟩ := orderedPair_exists E model n scalarLetters
  have scalarCodeSpec := (realize_wordCode E ![w, carrierB, scalarCode] 0 1 2).mpr
    ⟨n, hn, scalarLetters, scalarMap, scalarPair⟩
  have cart : Realize E ![squareB, carrierB, carrierB] (cartesian 0 1 2) :=
    (realize_cartesian E ![squareB, carrierB, carrierB] 0 1 2).mpr
      ((realize_cartesian E ![squareB, carrierB] 0 1 1).mp groupB.2.1)
  obtain ⟨out, ⟨_, scalarFold⟩, _⟩ := existsUnique_wordFold E model hOmega cart groupB.2.2.1 groupB.1 scalarCodeSpec
  have scalarFold' : WordFold E w carrierB opB carrierB zeroB scalarCode out :=
    (realize_wordFold E ![w, carrierB, opB, carrierB, zeroB, scalarCode, out] 0 1 2 3 4 5 6).mp scalarFold
  have vectorFunction := ((realize_mapsTo E ![vectorLetters, n, carrierA] 0 1 2).mp vectorMap).1
  have aligned (i x y : M) (hi : E i n) (ex : EdgeSpec E vectorLetters i x)
      (ey : EdgeSpec E scalarLetters i y) : EdgeSpec E hom x y := by
    obtain ⟨_, x', ex', hy⟩ := (scalarEdges i y).mp ey
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vectorLetters, n] 0 1).mp vectorFunction).2 i hi
    have eq := (unique x' ex').trans (unique x ex).symm
    exact eq ▸ hy
  have resultImage := wordFold_operationHom E model hOmega vectorPair scalarPair vectorWordFold scalarFold'
    aligned zeroImage operationImage
  have homFunction := ((realize_mapsTo E ![hom, carrierA, carrierB] 0 1 2).mp homMap).1
  have sumIn := wordFold_result_mem E vectorWordFold
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![hom, carrierA] 0 1).mp homFunction).2 vectorSum sumIn
  have outEq := (unique out resultImage).trans (unique one sumImage).symm
  subst out
  have enumMap := (realize_mapsTo E ![enumeration, n, indexSet] 0 1 2).mp
    ((realize_injection E ![enumeration, n, indexSet] 0 1 2).mp enumInj).1
  have scalarValues (i a : M) : EdgeSpec E scalarLetters i a ↔ E i n ∧ ∃ c,
      EdgeSpec E enumeration i c ∧ EdgeSpec E weights c a := by
    constructor
    · intro edge
      obtain ⟨hi, vector, ev, ea⟩ := (scalarEdges i a).mp edge
      obtain ⟨_, c, ec, eu⟩ := (vectorEdges i vector).mp ev
      exact ⟨hi, c, ec, (weightsEdges c a).mpr ⟨enumMap.2 i c hi ec, vector, eu, ea⟩⟩
    · rintro ⟨hi, c, ec, ea⟩
      obtain ⟨_, vector, eu, eh⟩ := (weightsEdges c a).mp ea
      exact (scalarEdges i a).mpr ⟨hi, vector, (vectorEdges i vector).mpr ⟨hi, c, ec, eu⟩, eh⟩
  exact ⟨weights, weightsMap, weightsEdges, n, enumeration, scalarLetters, scalarCode, hn,
    enumInj, enumSurj, scalarMap, scalarValues, scalarPair, scalarFold'⟩







end OAI.PartitionConsistency.InternalAlignedWordFolds

end

/- InternalCombinationReordering · Frederico Cançado, CC BY 4.0. -/
section

/-! Convert linear-combination letters to scaled vector letters. -/

namespace OAI.PartitionConsistency.InternalCombinationReordering

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalGroupTable InternalLinearBasis InternalFunctionVectorSpace InternalAlignedWordFolds
open InternalEnumerationReordering InternalTranspositionInduction

variable {M : Type*} (E : M → M → Prop)

def scaledLetter : Formula 3 :=
  .ex (.ex ((orderedPair 1 3 4).conj (stepValue 0 3 4 2)))

private theorem realize_scaledLetter (action letter value : M) :
    Realize E (Fin.snoc (Fin.snoc ![action] letter) value) scaledLetter ↔
      ∃ scalar vector, OrderedPairSpec E letter scalar vector ∧ StepValue E action scalar vector value := by
  simp [scaledLetter, Realize, realize_orderedPair, realize_stepValue]

/-- The scalar action determines an internal map from encoded scalar-vector
letters to their scaled vector values. -/
theorem exists_scaledLetterMap (model : Models E ZF)
    {scalars vectors product action alphabet : M}
    (alphabetCart : Realize E ![alphabet, scalars, vectors] (cartesian 0 1 2))
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2)) :
    ∃ letterMap, Realize E ![letterMap, alphabet, vectors] (mapsTo 0 1 2) ∧
      ∀ letter value, EdgeSpec E letterMap letter value ↔ E letter alphabet ∧
        ∃ scalar vector, OrderedPairSpec E letter scalar vector ∧ StepValue E action scalar vector value := by
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp actionMap
  have total (letter : M) (hl : E letter alphabet) : ∃! value,
      Realize E (Fin.snoc (Fin.snoc ![action] letter) value) scaledLetter := by
    obtain ⟨a, v, ha, hv, pair⟩ := ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    obtain ⟨p, pp⟩ := orderedPair_exists E model a v
    have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp actionCart p).mpr ⟨a, v, ha, hv, pp⟩
    obtain ⟨value, valueEdge, unique⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 p hp
    refine ⟨value, (realize_scaledLetter E action letter value).mpr ⟨a, v, pair, p, pp, valueEdge⟩, ?_⟩
    intro other h
    obtain ⟨a', v', pair', p', pp', edge'⟩ := (realize_scaledLetter E action letter other).mp h
    obtain ⟨ea, ev⟩ := orderedPair_injective E pair' pair
    subst a'
    subst v'
    have ep := orderedPair_unique E model pp' pp
    subst p'
    exact unique other edge'

  obtain ⟨letterMap, on, edges⟩ := exists_functionGraph E model scaledLetter ![action] alphabet total
  have spec (letter value : M) : EdgeSpec E letterMap letter value ↔ E letter alphabet ∧
      ∃ scalar vector, OrderedPairSpec E letter scalar vector ∧ StepValue E action scalar vector value :=
    (realize_edge E ![letterMap, letter, value] 0 1 2).symm.trans
      ((edges letter value).trans (and_congr_right fun _ => realize_scaledLetter E action letter value))
  have maps : Realize E ![letterMap, alphabet, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![letterMap, alphabet, vectors] 0 1 2).mpr ⟨on, ?_⟩
    intro letter value hl edge
    obtain ⟨_, a, v, pair, p, pp, he⟩ := (spec letter value).mp edge
    obtain ⟨a', v', ha, hv, pair'⟩ := ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    obtain ⟨ea, ev⟩ := orderedPair_injective E pair pair'
    subst a
    subst v
    have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp actionCart p).mpr ⟨a', v', ha, hv, pp⟩
    exact actionInfo.2 p value hp he
  exact ⟨letterMap, maps, spec⟩

private theorem step_deterministic (model : Models E ZF) {op domain a b x y : M}
    (on : Realize E ![op, domain] (functionOn 0 1))
    (left : StepValue E op a b x) (right : StepValue E op a b y) : x = y := by
  obtain ⟨p, pair, ex⟩ := left
  obtain ⟨q, pair', ey⟩ := right
  have pq := orderedPair_unique E model pair' pair
  subst q
  have hp := edge_mem_domain E on ex
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![op, domain] 0 1).mp on).2 p hp
  exact (unique x ex).trans (unique y ey).symm

/-- An aligned vector-addition fold of the scaled letters has the same
value as the original combination fold. -/
theorem combinationFold_eq_scaledFold (model : Models E ZF)
    {w scalars vectors square add zero product action alphabet evalProduct eval letterMap
      n letters scaled code scaledCode x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E vectors square add zero)
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (letterSpec : ∀ letter value, EdgeSpec E letterMap letter value ↔ E letter alphabet ∧
      ∃ a v, OrderedPairSpec E letter a v ∧ StepValue E action a v value)
    (pair : OrderedPairSpec E code n letters) (scaledPair : OrderedPairSpec E scaledCode n scaled)
    (aligned : ∀ i letter value, E i n → EdgeSpec E letters i letter → EdgeSpec E scaled i value →
      EdgeSpec E letterMap letter value)
    (fold : WordFold E w alphabet eval vectors zero code x)
    (scaledFold : WordFold E w vectors add vectors zero scaledCode y) : x = y := by
  let identity : Formula 2 := Formula.equal 0 1
  obtain ⟨idGraph, _, idEdges⟩ := exists_functionGraph E model identity Fin.elim0 vectors (by
    intro x _
    exact ⟨x, rfl, fun y h => h.symm⟩)
  have idSpec (a b : M) : EdgeSpec E idGraph a b ↔ E a vectors ∧ a = b := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 a) b) identity ↔ a = b := by rfl
    exact (realize_edge E ![idGraph, a, b] 0 1 2).symm.trans
      ((idEdges a b).trans (and_congr_right fun _ => meaning))
  have related := wordFold_simulate_aligned E model omegaSpec pair scaledPair fold scaledFold
    (EdgeSpec E letterMap) aligned ((idSpec zero zero).mpr ⟨group.1, rfl⟩) (by
      intro a b letter value a' b' ha hb hl hv image hab stepA stepB
      have eq := ((idSpec a b).mp hab).2
      subst b
      obtain ⟨_, s, v, pairL, actionL⟩ := (letterSpec letter value).mp image
      obtain ⟨_, _, s', v', scaled', pairL', actionL', addition⟩ := (setup.2.2.2 a letter a').mp stepA
      obtain ⟨es, ev⟩ := orderedPair_injective E pairL' pairL
      subst s'
      subst v'
      have sameScaled := step_deterministic E model ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp actionMap).1 actionL' actionL
      subst scaled'
      have sameResult := step_deterministic E model ((realize_mapsTo E ![add, square, vectors] 0 1 2).mp group.2.2.1).1 addition stepB
      have resultIn : E a' vectors := by
        obtain ⟨p, ordered, edge⟩ := addition
        have hp := edge_mem_domain E ((realize_mapsTo E ![add, square, vectors] 0 1 2).mp group.2.2.1).1 edge
        exact ((realize_mapsTo E ![add, square, vectors] 0 1 2).mp group.2.2.1).2 p a' hp edge
      exact (idSpec a' b').mpr ⟨resultIn, sameResult⟩)
  exact ((idSpec x y).mp related).2

/-- Reordering encoded scalar-vector letters preserves the value of their
linear-combination fold. -/
theorem combinationFold_reordering_invariant (model : Models E ZF)
    {w scalars vectors square add zero product action alphabet evalProduct eval left right x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E vectors square add zero)
    (comm : ∀ a b ab ba, E a vectors → E b vectors → StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (reorder : WordReordering E w alphabet left right)
    (leftFold : WordFold E w alphabet eval vectors zero left x)
    (rightFold : WordFold E w alphabet eval vectors zero right y) : x = y := by
  obtain ⟨n, m, f, g, reindex, hn, hm, pairL, pairR, fMap, gMap, reInj, reSurj, matchTags⟩ := reorder
  obtain ⟨letterMap, letterMapSpec, letterSpec⟩ := exists_scaledLetterMap E model setup.1 actionCart actionMap
  obtain ⟨fScaled, fScaledMap, fEdges⟩ := exists_composition E model fMap letterMapSpec
  obtain ⟨gScaled, gScaledMap, gEdges⟩ := exists_composition E model gMap letterMapSpec
  obtain ⟨leftScaled, leftScaledPair⟩ := orderedPair_exists E model n fScaled
  obtain ⟨rightScaled, rightScaledPair⟩ := orderedPair_exists E model m gScaled
  have leftCode : Realize E ![w, vectors, leftScaled] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, vectors, leftScaled] 0 1 2).mpr ⟨n, hn, fScaled, fScaledMap, leftScaledPair⟩
  have rightCode : Realize E ![w, vectors, rightScaled] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, vectors, rightScaled] 0 1 2).mpr ⟨m, hm, gScaled, gScaledMap, rightScaledPair⟩
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp group.2.1)
  obtain ⟨a, ⟨_, fa⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 leftCode
  obtain ⟨b, ⟨_, gb⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 rightCode
  have fa' := (realize_wordFold E ![w, vectors, add, vectors, zero, leftScaled, a] 0 1 2 3 4 5 6).mp fa
  have gb' := (realize_wordFold E ![w, vectors, add, vectors, zero, rightScaled, b] 0 1 2 3 4 5 6).mp gb
  have alignedL (i letter value : M) (hi : E i n) (fl : EdgeSpec E f i letter)
      (fv : EdgeSpec E fScaled i value) : EdgeSpec E letterMap letter value := by
    obtain ⟨_, letter', fl', lv⟩ := (fEdges i value).mp fv
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![f, n] 0 1).mp
      ((realize_mapsTo E ![f, n, alphabet] 0 1 2).mp fMap).1).2 i hi
    have eq := (unique letter' fl').trans (unique letter fl).symm
    exact eq ▸ lv
  have alignedR (i letter value : M) (hi : E i m) (gl : EdgeSpec E g i letter)
      (gv : EdgeSpec E gScaled i value) : EdgeSpec E letterMap letter value := by
    obtain ⟨_, letter', gl', lv⟩ := (gEdges i value).mp gv
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![g, m] 0 1).mp
      ((realize_mapsTo E ![g, m, alphabet] 0 1 2).mp gMap).1).2 i hi
    have eq := (unique letter' gl').trans (unique letter gl).symm
    exact eq ▸ lv
  have xEq := combinationFold_eq_scaledFold E model omegaSpec group actionMap setup letterSpec
    pairL leftScaledPair alignedL leftFold fa'
  have yEq := combinationFold_eq_scaledFold E model omegaSpec group actionMap setup letterSpec
    pairR rightScaledPair alignedR rightFold gb'
  have reMap := (realize_mapsTo E ![reindex, n, m] 0 1 2).mp
    ((realize_injection E ![reindex, n, m] 0 1 2).mp reInj).1
  have scaledReorder : WordReordering E w vectors leftScaled rightScaled := by
    refine ⟨n, m, fScaled, gScaled, reindex, hn, hm, leftScaledPair, rightScaledPair,
      fScaledMap, gScaledMap, reInj, reSurj, ?_⟩
    intro i j value re fv
    have hi := edge_mem_domain E reMap.1 re
    have hj := reMap.2 i j hi re
    obtain ⟨_, letter, fl, lv⟩ := (fEdges i value).mp fv
    exact (gEdges j value).mpr ⟨hj, letter, matchTags i j letter re fl, lv⟩
  exact xEq.trans ((wordFold_reordering_invariant E model omegaSpec group comm
    leftScaled rightScaled a b scaledReorder fa' gb').trans yEq.symm)







end OAI.PartitionConsistency.InternalCombinationReordering

end

/- InternalZeroInsertionChain · Frederico Cançado, CC BY 4.0. -/
section

/-! Internal finite chains of zero-term insertions preserve combination folds. -/

namespace OAI.PartitionConsistency.InternalZeroInsertionChain

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalLinearBasis InternalEnumerationReordering
open InternalZeroInsertion InternalCombinationReordering InternalFiniteChainInvariant

variable {M : Type*} (E : M → M → Prop)

/-- Append a zero-coefficient term and then reorder: the combination fold
has the original value. -/
theorem combinationFold_reordered_append_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval before letter appended after vector x y z : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (letterPair : OrderedPairSpec E letter scalarZero vector) (vectorIn : E vector vectors)
    (append : Realize E ![before, letter, appended] (wordAppend 0 1 2))
    (reorder : WordReordering E w alphabet appended after)
    (beforeFold : WordFold E w alphabet eval vectors zero before x)
    (appendedFold : WordFold E w alphabet eval vectors zero appended y)
    (afterFold : WordFold E w alphabet eval vectors zero after z) : x = z := by
  exact (combinationFold_append_zero E model omegaSpec field space setup letterPair vectorIn append beforeFold appendedFold).trans
    (combinationFold_reordering_invariant E model omegaSpec space.additiveGroup space.addComm
      space.productCart space.actionMap setup reorder appendedFold afterFold)

/-- Any internally finite trace of zero-term insertions followed by
reorderings preserves the initial combination-fold value. -/
theorem combinationFold_zeroInsertionChain (model : Models E ZF)
    {w empty scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval domain trace before final index value : M}
    (omegaSpec : Realize E ![w] (omega 0)) (emptySpec : EmptySpec E empty) (domainIn : E domain w)
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (traceGraph : Realize E ![trace, domain] (functionOn 0 1))
    (startEdge : E empty domain → EdgeSpec E trace empty before)
    (transitions : ∀ i j old new, E i domain → E j domain → SuccessorSpec E j i →
      EdgeSpec E trace i old → EdgeSpec E trace j new →
      ∃ letter intermediate vector, E vector vectors ∧ OrderedPairSpec E letter scalarZero vector ∧
        Realize E ![old, letter, intermediate] (wordAppend 0 1 2) ∧
        WordReordering E w alphabet intermediate new)
    (beforeFold : WordFold E w alphabet eval vectors zero before value)
    (indexIn : E index domain) (endEdge : EdgeSpec E trace index final) :
    WordFold E w alphabet eval vectors zero final value := by
  let p : Formula 7 := wordFold 0 1 2 3 4 6 5
  let params : Fin 6 → M := ![w, alphabet, eval, vectors, zero, value]
  have meaning (code : M) : Realize E (Fin.snoc params code) p ↔
      WordFold E w alphabet eval vectors zero code value := by
    rw [show p = wordFold 0 1 2 3 4 6 5 from rfl, realize_wordFold]
    rfl
  have preserved := finiteChain_invariant E model omegaSpec emptySpec domainIn traceGraph startEdge p params
    ((meaning before).mpr beforeFold) (by
      intro i j old new hi hj succ oldEdge newEdge oldProp
      obtain ⟨letter, intermediate, vector, vectorIn, pair, append, reorder⟩ :=
        transitions i j old new hi hj succ oldEdge newEdge
      have oldFold := (meaning old).mp oldProp
      obtain ⟨n, m, f, g, reindex, hn, hm, pairA, pairB, mapA, mapB, ri, rs, matching⟩ := reorder
      have reorder' : WordReordering E w alphabet intermediate new :=
        ⟨n, m, f, g, reindex, hn, hm, pairA, pairB, mapA, mapB, ri, rs, matching⟩
      have intCode : Realize E ![w, alphabet, intermediate] (wordCode 0 1 2) :=
        (realize_wordCode E ![w, alphabet, intermediate] 0 1 2).mpr ⟨n, hn, f, mapA, pairA⟩
      have newCode : Realize E ![w, alphabet, new] (wordCode 0 1 2) :=
        (realize_wordCode E ![w, alphabet, new] 0 1 2).mpr ⟨m, hm, g, mapB, pairB⟩
      obtain ⟨u, ⟨_, intFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 intCode
      obtain ⟨v, ⟨_, newFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 newCode
      have intFold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, intermediate, u] 0 1 2 3 4 5 6).mp intFold
      have newFold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, new, v] 0 1 2 3 4 5 6).mp newFold
      have eq := combinationFold_reordered_append_zero E model omegaSpec field space setup pair vectorIn append reorder'
        oldFold intFold' newFold'
      exact (meaning new).mpr (eq.symm ▸ newFold'))
  exact (meaning final).mp (preserved index indexIn final endEdge)



end OAI.PartitionConsistency.InternalZeroInsertionChain

end

/- InternalZeroSuffix · Frederico Cançado, CC BY 4.0. -/
section

/-! A suffix consisting of zero-coefficient terms does not change a fold. -/

namespace OAI.PartitionConsistency.InternalZeroSuffix

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalLinearBasis InternalEnumerationReordering
open InternalZeroInsertionChain InternalWordConcatenation InternalOrdinalBounds InternalOrdinalOrder InternalOmegaBounds

variable {M : Type*} (E : M → M → Prop)

/-- Concatenating an internally finite word of zero-coefficient terms does
not change the value of an encoded linear combination. -/
theorem combinationFold_zeroSuffix (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval words before suffix after n suffixWord x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (suffixPair : OrderedPairSpec E suffix n suffixWord)
    (zeroTerms : ∀ i letter, EdgeSpec E suffixWord i letter →
      ∃ vector, E vector vectors ∧ OrderedPairSpec E letter scalarZero vector)
    (concat : WordConcatenation E w alphabet words before suffix after)
    (beforeFold : WordFold E w alphabet eval vectors zero before x)
    (afterFold : WordFold E w alphabet eval vectors zero after y) : x = y := by
  obtain ⟨appendProduct, appendOp, appendSpec, concatFold⟩ := concat
  obtain ⟨len, word, trace, run, pair, finalEdge⟩ := concatFold
  obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair suffixPair
  subst len
  subst word
  obtain ⟨len, word, domain, hn, pair', wordMap, runOn⟩ := run
  obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair' suffixPair
  subst len
  subst word
  obtain ⟨domain', domainIn, successor⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
  have eqDomain := successor_unique E model runOn.1 successor
  subst domain'
  obtain ⟨empty, _, emptySpec⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.1
  have traceInfo := (realize_mapsTo E ![trace, domain, words] 0 1 2).mp runOn.2.1
  have wordInfo := (realize_mapsTo E ![suffixWord, n, alphabet] 0 1 2).mp wordMap
  have ordN := InternalOrdinalBounds.ordinal_of_mem E model (InternalOmegaBounds.omega_is_ordinal E model omegaSpec) hn
  have transitions (i j old new : M) (hi : E i domain) (hj : E j domain) (succ : SuccessorSpec E j i)
      (oldEdge : EdgeSpec E trace i old) (newEdge : EdgeSpec E trace j new) :
      ∃ letter intermediate vector, E vector vectors ∧ OrderedPairSpec E letter scalarZero vector ∧
        Realize E ![old, letter, intermediate] (wordAppend 0 1 2) ∧
        WordReordering E w alphabet intermediate new := by
    have iInJ : E i j := (succ i).mpr (.inr rfl)
    have iInN : E i n := by
      rcases (runOn.1 j).mp hj with jIn | eq
      · exact InternalOrdinalOrder.ordinal_transitive E ordN jIn iInJ
      · exact eq ▸ iInJ
    obtain ⟨letter, letterEdge, _⟩ := ((realize_functionOn E ![suffixWord, n] 0 1).mp wordInfo.1).2 i iInN
    obtain ⟨vector, vectorIn, letterPair⟩ := zeroTerms i letter letterEdge
    have step := runOn.2.2.2 i j old letter new iInN succ oldEdge letterEdge newEdge
    obtain ⟨p, pair, edge⟩ := step
    obtain ⟨_, code, l, pair', append⟩ := (appendSpec.2.2 p new).mp edge
    obtain ⟨eqOld, eqLetter⟩ := orderedPair_injective E pair' pair
    subst code
    subst l
    have newIn := traceInfo.2 j new hj newEdge
    have newCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec new).mp newIn
    exact ⟨letter, new, vector, vectorIn, letterPair, append, wordReordering_refl E model newCode⟩
  have nInDomain := (runOn.1 n).mpr (.inr rfl)
  have sameFold := combinationFold_zeroInsertionChain E model omegaSpec emptySpec domainIn field space setup
    traceInfo.1 (fun _ => runOn.2.2.1 empty emptySpec) transitions beforeFold nInDomain finalEdge
  have uniqueFold := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1
    (((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec after).mp
      (traceInfo.2 n after nInDomain finalEdge))
  obtain ⟨_, _, unique⟩ := uniqueFold
  exact (unique x ⟨wordFold_result_mem E sameFold, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr sameFold⟩).trans
    (unique y ⟨wordFold_result_mem E afterFold, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr afterFold⟩).symm

/-- A zero-only suffix may be reordered arbitrarily after concatenation
without changing the combination fold. -/
theorem combinationFold_reordered_zeroSuffix (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval words before suffix intermediate after n suffixWord x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (suffixPair : OrderedPairSpec E suffix n suffixWord)
    (zeroTerms : ∀ i letter, EdgeSpec E suffixWord i letter →
      ∃ vector, E vector vectors ∧ OrderedPairSpec E letter scalarZero vector)
    (concat : WordConcatenation E w alphabet words before suffix intermediate)
    (reorder : WordReordering E w alphabet intermediate after)
    (beforeFold : WordFold E w alphabet eval vectors zero before x)
    (afterFold : WordFold E w alphabet eval vectors zero after y) : x = y := by
  have reorderCopy := reorder
  obtain ⟨len, _, word, _, _, hn, _, pair, _, map, _, _, _, _⟩ := reorder
  have code : Realize E ![w, alphabet, intermediate] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, intermediate] 0 1 2).mpr ⟨len, hn, word, map, pair⟩
  obtain ⟨z, ⟨_, fold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 code
  have middleFold := (realize_wordFold E ![w, alphabet, eval, vectors, zero, intermediate, z] 0 1 2 3 4 5 6).mp fold
  exact (combinationFold_zeroSuffix E model omegaSpec field space setup wordsSpec suffixPair zeroTerms concat beforeFold middleFold).trans
    (InternalCombinationReordering.combinationFold_reordering_invariant E model omegaSpec space.additiveGroup space.addComm
      space.productCart space.actionMap setup reorderCopy middleFold afterFold)





end OAI.PartitionConsistency.InternalZeroSuffix

end

/- InternalWordPadding · Frederico Cançado, CC BY 4.0. -/
section

/-! Construct a finite word containing the letters added by padding. -/

namespace OAI.PartitionConsistency.InternalWordPadding

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordConcatenation
open InternalFiniteSets InternalFiniteRanges InternalFiniteOrdinalTypes InternalWordConcatenationRange
open InternalWordInjectivity InternalEnumerationReordering InternalFunctionVectorSpace InternalLinearBasis
open InternalZeroSuffix

variable {M : Type*} (E : M → M → Prop)

/-- The letters appearing in a finite word but not another form a finite,
injectively enumerated word inside the model. -/
theorem exists_wordDifference (model : Models E ZF)
    {w alphabet original padded : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (paddedInj : WordInjective E w alphabet padded) :
    ∃ suffix n f, WordInjective E w alphabet suffix ∧ OrderedPairSpec E suffix n f ∧
      Realize E ![f, n, alphabet] (injection 0 1 2) ∧
      ∀ letter, WordOccurs E suffix letter ↔ WordOccurs E padded letter ∧ ¬ WordOccurs E original letter := by
  obtain ⟨n, word, hn, inj, pair⟩ := paddedInj
  have info := (realize_injection E ![word, n, alphabet] 0 1 2).mp inj
  have map := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp info.1
  obtain ⟨range, rangeSpec⟩ := exists_image E model map.1 (fun _ h => h)
  have finite := finite_subrange E model omegaSpec hn map.1 (fun a ha => (rangeSpec a).mp ha)
  have rangeMeaning (a : M) : E a range ↔ WordOccurs E padded a := by
    rw [rangeSpec]
    constructor
    · rintro ⟨i, hi, edge⟩
      exact ⟨n, word, i, pair, hi, edge⟩
    · rintro ⟨n', word', i, pair', hi, edge⟩
      obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair' pair
      subst n'
      subst word'
      exact ⟨i, hi, edge⟩
  let p : Formula 2 := (wordOccurs 0 1).neg
  obtain ⟨difference, differenceRaw⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![original] range
  have differenceSpec (a : M) : E a difference ↔ E a range ∧ ¬ WordOccurs E original a := by
    simpa [p, Realize, realize_wordOccurs, Fin.snoc, Fin.castLT, Fin.castPred] using differenceRaw a
  have diffFinite := finite_of_subset E model finite (fun a ha => ((differenceSpec a).mp ha).1)
  obtain ⟨w', omega', m, hm, enumeration, enInj, enSurj⟩ := (realize_finiteFormula E difference).mp diffFinite
  have eqW := omega_unique E model omega' omegaSpec
  subst w'
  have enInfo := (realize_injection E ![enumeration, m, difference] 0 1 2).mp enInj
  have enMap := (realize_mapsTo E ![enumeration, m, difference] 0 1 2).mp enInfo.1
  have subAlphabet (a : M) (ha : E a difference) : E a alphabet := by
    obtain ⟨i, hi, edge⟩ := (rangeSpec a).mp ((differenceSpec a).mp ha).1
    exact map.2 i a hi edge
  have enAlphabet : Realize E ![enumeration, m, alphabet] (injection 0 1 2) :=
    (realize_injection E ![enumeration, m, alphabet] 0 1 2).mpr
      ⟨(realize_mapsTo E ![enumeration, m, alphabet] 0 1 2).mpr
        ⟨enMap.1, fun i a hi edge => subAlphabet a (enMap.2 i a hi edge)⟩, enInfo.2⟩
  obtain ⟨suffix, suffixPair⟩ := orderedPair_exists E model m enumeration
  have onto := (realize_surjection E ![enumeration, m, difference] 0 1 2).mp enSurj
  refine ⟨suffix, m, enumeration, ⟨m, enumeration, hm, enAlphabet, suffixPair⟩, suffixPair, enAlphabet, ?_⟩
  intro a
  have occurSuffix : WordOccurs E suffix a ↔ E a difference := by
    constructor
    · rintro ⟨k, f, i, pair', hi, edge⟩
      obtain ⟨ek, ef⟩ := orderedPair_injective E pair' suffixPair
      subst k
      subst f
      exact enMap.2 i a hi edge
    · intro ha
      obtain ⟨i, hi, edge⟩ := onto.2 a ha
      exact ⟨m, enumeration, i, suffixPair, hi, edge⟩
  exact occurSuffix.trans ((differenceSpec a).trans (and_congr_left fun _ => Iff.rfl) |>.trans
    (and_congr (rangeMeaning a) Iff.rfl))

/-- If an injective padded word retains every original letter and all
additional letters have coefficient zero, their combination folds agree. -/
theorem combinationFold_padding_invariant (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval original padded x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (originalInj : WordInjective E w alphabet original) (paddedInj : WordInjective E w alphabet padded)
    (retained : ∀ letter, WordOccurs E original letter → WordOccurs E padded letter)
    (addedZero : ∀ letter, WordOccurs E padded letter → ¬ WordOccurs E original letter →
      ∃ vector, E vector vectors ∧ OrderedPairSpec E letter scalarZero vector)
    (originalFold : WordFold E w alphabet eval vectors zero original x)
    (paddedFold : WordFold E w alphabet eval vectors zero padded y) : x = y := by
  classical
  obtain ⟨suffix, n, f, suffixInj, suffixPair, fInj, suffixRange⟩ :=
    exists_wordDifference E model omegaSpec paddedInj
  obtain ⟨words, wordSet⟩ := exists_wordCodes E model w alphabet
  have wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2) :=
    (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mpr wordSet
  have originalCode : Realize E ![w, alphabet, original] (wordCode 0 1 2) := by
    obtain ⟨n, word, hn, inj, pair⟩ := originalInj
    exact (realize_wordCode E ![w, alphabet, original] 0 1 2).mpr
      ⟨n, hn, word, ((realize_injection E ![word, n, alphabet] 0 1 2).mp inj).1, pair⟩
  have suffixCode : Realize E ![w, alphabet, suffix] (wordCode 0 1 2) := by
    obtain ⟨n, word, hn, inj, pair⟩ := suffixInj
    exact (realize_wordCode E ![w, alphabet, suffix] 0 1 2).mpr
      ⟨n, hn, word, ((realize_injection E ![word, n, alphabet] 0 1 2).mp inj).1, pair⟩
  have originalMem := (wordSet original).mpr originalCode
  have suffixMem := (wordSet suffix).mpr suffixCode
  obtain ⟨intermediate, ⟨_, concat⟩, _⟩ := existsUnique_wordConcatenation E model omegaSpec wordsSpec originalMem suffixMem
  have concat' := (realize_wordConcatenation E ![w, alphabet, words, original, suffix, intermediate] 0 1 2 3 4 5).mp concat
  have disjoint (letter : M) (left : WordOccurs E original letter) (right : WordOccurs E suffix letter) : False :=
    ((suffixRange letter).mp right).2 left
  have targetRange (letter : M) : WordOccurs E padded letter ↔
      WordOccurs E original letter ∨ WordOccurs E suffix letter := by
    constructor
    · intro occurs
      by_cases old : WordOccurs E original letter
      · exact .inl old
      · exact .inr ((suffixRange letter).mpr ⟨occurs, old⟩)
    · rintro (old | extra)
      · exact retained letter old
      · exact ((suffixRange letter).mp extra).1
  have reorder := wordConcatenation_reordering_of_range E model omegaSpec originalInj suffixInj paddedInj
    disjoint concat' targetRange
  have suffixOn := ((realize_mapsTo E ![f, n, alphabet] 0 1 2).mp
    ((realize_injection E ![f, n, alphabet] 0 1 2).mp fInj).1).1
  have zeroTerms (i letter : M) (edge : EdgeSpec E f i letter) :
      ∃ vector, E vector vectors ∧ OrderedPairSpec E letter scalarZero vector := by
    have hi := edge_mem_domain E suffixOn edge
    have occurs : WordOccurs E suffix letter := ⟨n, f, i, suffixPair, hi, edge⟩
    exact addedZero letter ((suffixRange letter).mp occurs).1 ((suffixRange letter).mp occurs).2
  exact combinationFold_reordered_zeroSuffix E model omegaSpec field space setup wordsSpec suffixPair zeroTerms
    concat' reorder originalFold paddedFold





end OAI.PartitionConsistency.InternalWordPadding

end

/- InternalBasisCoefficientGraph · Frederico Cançado, CC BY 4.0. -/
section

/-! Construct the finite-support coefficient graph of a supplied combination. -/

namespace OAI.PartitionConsistency.InternalBasisCoefficientGraph

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalLinearBasis InternalFiniteRanges InternalVectorSupports InternalFunctionSpaces

variable {M : Type*} (E : M → M → Prop)

def CoefficientValue (tags coefficients zero vector value : M) : Prop :=
  (∃ i, EdgeSpec E tags i vector ∧ EdgeSpec E coefficients i value) ∨
    ((¬ ∃ i, EdgeSpec E tags i vector) ∧ value = zero)

def coefficientValue : Formula 5 :=
  (Formula.ex ((edge 0 5 3).conj (edge 1 5 4))).disj
    (((Formula.ex (edge 0 5 3)).neg).conj (Formula.equal 4 2))

theorem realize_coefficientValue (tags coefficients zero vector value : M) :
    Realize E (Fin.snoc (Fin.snoc ![tags, coefficients, zero] vector) value) coefficientValue ↔
      CoefficientValue E tags coefficients zero vector value := by
  simp [coefficientValue, CoefficientValue, Realize, realize_edge]

def CoefficientAssignment (tags coefficients zero basis graph : M) : Prop :=
  Realize E ![graph, basis] (functionOn 0 1) ∧
  ∀ vector value, EdgeSpec E graph vector value ↔ E vector basis ∧ CoefficientValue E tags coefficients zero vector value

def coefficientAssignment : Formula 5 :=
  (functionOn 4 3).conj (.all (.all ((edge 4 5 6).iff
    ((mem 5 3).conj (rename ![0, 1, 2, 5, 6] coefficientValue)))))

theorem realize_coefficientAssignment (tags coefficients zero basis graph : M) :
    Realize E ![tags, coefficients, zero, basis, graph] coefficientAssignment ↔
      CoefficientAssignment E tags coefficients zero basis graph := by
  simp [coefficientAssignment, CoefficientAssignment, coefficientValue, CoefficientValue, Realize,
    realize_functionOn, realize_edge, iff_def, Fin.snoc, Fin.castPred, Fin.castLT, Function.comp_def]

/-- A finite injectively tagged coefficient list extends by zero to a
finitely supported graph on the entire basis. -/
theorem exists_coefficientAssignment (model : Models E ZF)
    {w n scalars basis scalarZero tags coefficients : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w) (zeroIn : E scalarZero scalars)
    (tagsInj : Realize E ![tags, n, basis] (injection 0 1 2))
    (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2)) :
    ∃ graph, Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      (∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) ∧
      CoefficientAssignment E tags coefficients scalarZero basis graph := by
  classical
  have ti := (realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj
  have tm := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp ti.1
  have cm := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tagDomain {i vector : M} (edge : EdgeSpec E tags i vector) : E i n := edge_mem_domain E tm.1 edge
  have total (vector : M) (_ : E vector basis) : ∃! value,
      Realize E (Fin.snoc (Fin.snoc ![tags, coefficients, scalarZero] vector) value) coefficientValue := by
    by_cases appears : ∃ i, EdgeSpec E tags i vector
    · obtain ⟨i, tag⟩ := appears
      have hi := tagDomain tag
      obtain ⟨value, cv, uniqueValue⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp cm.1).2 i hi
      refine ⟨value, (realize_coefficientValue E tags coefficients scalarZero vector value).mpr (.inl ⟨i, tag, cv⟩), ?_⟩
      intro other h
      rcases (realize_coefficientValue E tags coefficients scalarZero vector other).mp h with ⟨j, tj, cj⟩ | ⟨absent, _⟩
      · have eq := ti.2 j i vector (tagDomain tj) hi tj tag
        subst j
        exact uniqueValue other cj
      · exact (absent ⟨i, tag⟩).elim
    · refine ⟨scalarZero, (realize_coefficientValue E tags coefficients scalarZero vector scalarZero).mpr (.inr ⟨appears, rfl⟩), ?_⟩
      intro other h
      rcases (realize_coefficientValue E tags coefficients scalarZero vector other).mp h with ⟨i, tag, _⟩ | ⟨_, eq⟩
      · exact (appears ⟨i, tag⟩).elim
      · exact eq
  obtain ⟨graph, graphOn, graphEdges⟩ :=
    exists_functionGraph E model coefficientValue ![tags, coefficients, scalarZero] basis total
  have edges (vector value : M) : EdgeSpec E graph vector value ↔
      E vector basis ∧ CoefficientValue E tags coefficients scalarZero vector value :=
    (realize_edge E ![graph, vector, value] 0 1 2).symm.trans
      ((graphEdges vector value).trans (and_congr_right fun _ => realize_coefficientValue E tags coefficients scalarZero vector value))
  have maps : Realize E ![graph, basis, scalars] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![graph, basis, scalars] 0 1 2).mpr ⟨graphOn, ?_⟩
    intro vector value _ edge
    rcases ((edges vector value).mp edge).2 with ⟨i, tag, coefficient⟩ | ⟨_, eq⟩
    · exact cm.2 i value (tagDomain tag) coefficient
    · exact eq.symm ▸ zeroIn
  obtain ⟨range, rangeSpec⟩ := exists_image E model tm.1 (fun _ h => h)
  have rangeFinite : Realize E ![range] finiteFormula :=
    finite_subrange E model omegaSpec hn tm.1 (fun vector hv => (rangeSpec vector).mp hv)
  obtain ⟨support, supportSpec⟩ := exists_vectorSupport E model graph scalarZero basis
  have supportFinite : Realize E ![support] finiteFormula := finite_of_subset E model rangeFinite (by
    intro vector hv
    obtain ⟨_, value, edge, nonzero⟩ := (supportSpec vector).mp hv
    rcases ((edges vector value).mp edge).2 with ⟨i, tag, _⟩ | ⟨_, eq⟩
    · exact (rangeSpec vector).mpr ⟨i, tagDomain tag, tag⟩
    · exact (nonzero eq).elim)
  exact ⟨graph, maps, ⟨support, supportFinite, supportSpec⟩, graphOn, edges⟩

/-- Every supplied basis combination has a finitely supported coefficient
graph realizing its tagged list. -/
theorem combination_has_coefficientAssignment (model : Models E ZF)
    {w scalars basis scalarZero alphabet code coefficients : M}
    (omegaSpec : Realize E ![w] (omega 0)) (zeroIn : E scalarZero scalars)
    (combination : Combination E w scalars basis alphabet code coefficients) :
    ∃ n tags word graph, E n w ∧
      Realize E ![coefficients, n, scalars] (mapsTo 0 1 2) ∧
      Realize E ![tags, n, basis] (injection 0 1 2) ∧
      Realize E ![word, n, alphabet] (mapsTo 0 1 2) ∧
      OrderedPairSpec E code n word ∧
      (∀ i, E i n → ∃ scalar vector letter, EdgeSpec E coefficients i scalar ∧
        EdgeSpec E tags i vector ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter scalar vector) ∧
      Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      (∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) ∧
      CoefficientAssignment E tags coefficients scalarZero basis graph := by
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
  obtain ⟨graph, maps, finite, assignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn zeroIn tagsInj coeffMap
  exact ⟨n, tags, word, graph, hn, coeffMap, tagsInj, wordMap, pair, terms, maps, finite, assignment⟩

/-- For a basis expansion, its coefficient assignment is the zero graph
exactly when the expansion has value zero. The tagged list, coefficient
map, and graph are supplied explicitly. -/
theorem basis_fold_zero_iff_coefficientAssignment_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval code coefficients result n tags graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : InternalFunctionVectorSpace.VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (combination : Combination E w scalars basis alphabet code coefficients)
    (fold : WordFold E w alphabet eval vectors zero code result)
    (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tagsMap : Realize E ![tags, n, basis] (mapsTo 0 1 2))
    (assignment : CoefficientAssignment E tags coefficients scalarZero basis graph) :
    result = zero ↔ ∀ vector value, EdgeSpec E graph vector value → value = scalarZero := by
  have cm := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tm := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp tagsMap
  constructor
  · intro eq vector value graphEdge
    subst result
    rcases ((assignment.2 vector value).mp graphEdge).2 with ⟨i, _, coefficient⟩ | ⟨_, eq⟩
    · exact basisSpec.2.2 code coefficients combination fold i value coefficient
    · exact eq
  · intro graphZero
    apply InternalBasisNonzero.combination_allZero_value E model omegaSpec field space setup combination fold
    intro i value coefficient
    have hi : E i n := edge_mem_domain E cm.1 coefficient
    obtain ⟨vector, tag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 i hi
    have vectorIn := tm.2 i vector hi tag
    exact graphZero vector value ((assignment.2 vector value).mpr ⟨vectorIn, .inl ⟨i, tag, coefficient⟩⟩)






end OAI.PartitionConsistency.InternalBasisCoefficientGraph

end

/- InternalPaddedCombination · Frederico Cançado, CC BY 4.0. -/
section

/-! Form an encoded combination from an enumerated coefficient graph. -/

namespace OAI.PartitionConsistency.InternalPaddedCombination

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalLinearBasis InternalBasisCoefficientGraph

variable {M : Type*} (E : M → M → Prop)

def pairedTerm : Formula 4 :=
  .ex (.ex ((edge 0 2 4).conj ((edge 1 2 5).conj (orderedPair 3 4 5))))

private theorem realize_pairedTerm (coefficients tags i letter : M) :
    Realize E (Fin.snoc (Fin.snoc ![coefficients, tags] i) letter) pairedTerm ↔
      ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v := by
  simp [pairedTerm, Realize, realize_edge, realize_orderedPair]

/-- An injective enumeration and a scalar-valued coefficient graph define
an encoded linear combination over that enumeration. Coefficients are read
pointwise from the graph; no assertion about its fold is made here. -/
theorem exists_combination_of_coefficientGraph (model : Models E ZF)
    {w scalars vectors basis alphabet n tags graph : M}
    (hn : E n w)
    (alphabetCart : Realize E ![alphabet, scalars, vectors] (cartesian 0 1 2))
    (basisSub : ∀ v, E v basis → E v vectors)
    (tagsInj : Realize E ![tags, n, basis] (injection 0 1 2))
    (graphMap : Realize E ![graph, basis, scalars] (mapsTo 0 1 2)) :
    ∃ code coefficients word, Combination E w scalars basis alphabet code coefficients ∧
      OrderedPairSpec E code n word ∧
      (∀ i a, EdgeSpec E coefficients i a ↔ E i n ∧
        ∃ v, EdgeSpec E tags i v ∧ EdgeSpec E graph v a) ∧
      (∀ i letter, EdgeSpec E word i letter ↔ E i n ∧
        ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v) := by
  have tagMap := ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have tagInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp tagMap
  obtain ⟨coefficients, coeffMap, coeffEdges⟩ := exists_composition E model tagMap graphMap
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have total (i : M) (hi : E i n) : ∃! letter,
      Realize E (Fin.snoc (Fin.snoc ![coefficients, tags] i) letter) pairedTerm := by
    obtain ⟨a, ca, uniqueA⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp coeffInfo.1).2 i hi
    obtain ⟨v, tv, uniqueV⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i hi
    obtain ⟨letter, pair⟩ := orderedPair_exists E model a v
    refine ⟨letter, (realize_pairedTerm E coefficients tags i letter).mpr ⟨a, v, ca, tv, pair⟩, ?_⟩
    intro other h
    obtain ⟨a', v', ca', tv', pair'⟩ := (realize_pairedTerm E coefficients tags i other).mp h
    have eqA := (uniqueA a' ca').trans (uniqueA a ca).symm
    have eqV := (uniqueV v' tv').trans (uniqueV v tv).symm
    subst a'
    subst v'
    exact orderedPair_unique E model pair' pair
  obtain ⟨word, wordOn, wordEdges'⟩ := exists_functionGraph E model pairedTerm ![coefficients, tags] n total
  have wordEdges (i letter : M) : EdgeSpec E word i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v :=
    (realize_edge E ![word, i, letter] 0 1 2).symm.trans
      ((wordEdges' i letter).trans (and_congr_right fun _ => realize_pairedTerm E coefficients tags i letter))
  have wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![word, n, alphabet] 0 1 2).mpr ⟨wordOn, ?_⟩
    intro i letter hi edge
    obtain ⟨_, a, v, ca, tv, pair⟩ := (wordEdges i letter).mp edge
    exact ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mpr
      ⟨a, v, coeffInfo.2 i a hi ca, basisSub v (tagInfo.2 i v hi tv), pair⟩
  obtain ⟨code, codePair⟩ := orderedPair_exists E model n word
  have terms (i : M) (hi : E i n) : ∃ a v letter, EdgeSpec E coefficients i a ∧
      EdgeSpec E tags i v ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v := by
    obtain ⟨letter, edge, _⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordOn).2 i hi
    obtain ⟨_, a, v, ca, tv, pair⟩ := (wordEdges i letter).mp edge
    exact ⟨a, v, letter, ca, tv, edge, pair⟩
  exact ⟨code, coefficients, word, ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, codePair, terms⟩,
    codePair, coeffEdges, wordEdges⟩

/-- Reading a coefficient assignment at a tag absent from the original
list yields scalar zero. -/
theorem padded_coefficient_zero {basis zero originalTags originalCoefficients graph tags n i vector : M}
    (tagsInj : Realize E ![tags, n, basis] (injection 0 1 2))
    (assignment : CoefficientAssignment E originalTags originalCoefficients zero basis graph)
    (hi : E i n) (tag : EdgeSpec E tags i vector)
    (absent : ¬ ∃ j, EdgeSpec E originalTags j vector)
    {coefficients : M}
    (coeffEdges : ∀ i a, EdgeSpec E coefficients i a ↔ E i n ∧
      ∃ v, EdgeSpec E tags i v ∧ EdgeSpec E graph v a) :
    EdgeSpec E coefficients i zero := by
  have tagMap := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have vectorIn := tagMap.2 i vector hi tag
  have graphZero := (assignment.2 vector zero).mpr ⟨vectorIn, .inr ⟨absent, rfl⟩⟩
  exact (coeffEdges i zero).mpr ⟨hi, vector, tag, graphZero⟩

/-- Reading a coefficient assignment at a tag from the original list
preserves that tag's original coefficient. -/
theorem padded_coefficient_original {basis zero originalTags originalCoefficients graph tags n i vector j value : M}
    (tagsInj : Realize E ![tags, n, basis] (injection 0 1 2))
    (assignment : CoefficientAssignment E originalTags originalCoefficients zero basis graph)
    (hi : E i n) (tag : EdgeSpec E tags i vector)
    (oldTag : EdgeSpec E originalTags j vector)
    (oldCoefficient : EdgeSpec E originalCoefficients j value)
    {coefficients : M}
    (coeffEdges : ∀ i a, EdgeSpec E coefficients i a ↔ E i n ∧
      ∃ v, EdgeSpec E tags i v ∧ EdgeSpec E graph v a) :
    EdgeSpec E coefficients i value := by
  have tagMap := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have vectorIn := tagMap.2 i vector hi tag
  have graphValue := (assignment.2 vector value).mpr ⟨vectorIn, .inl ⟨j, oldTag, oldCoefficient⟩⟩
  exact (coeffEdges i value).mpr ⟨hi, vector, tag, graphValue⟩






end OAI.PartitionConsistency.InternalPaddedCombination

end

/- InternalCommonTagEnumeration · Frederico Cançado, CC BY 4.0. -/
section

/-! Common finite enumerations for two injectively tagged lists. -/

namespace OAI.PartitionConsistency.InternalCommonTagEnumeration

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalEnumerationReordering InternalFiniteSets
open InternalFiniteUnions InternalFiniteRanges InternalFiniteOrdinalTypes InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- An injection whose range is included in that of another injection has
an internally defined injective reindexing into the second domain. -/
theorem exists_matchingInjection (model : Models E ZF) {alphabet leftIndex rightIndex leftGraph rightGraph : M}
    (leftInj : Realize E ![leftGraph, leftIndex, alphabet] (injection 0 1 2))
    (rightInj : Realize E ![rightGraph, rightIndex, alphabet] (injection 0 1 2))
    (subRange : ∀ a, (∃ i, E i leftIndex ∧ EdgeSpec E leftGraph i a) →
      ∃ j, E j rightIndex ∧ EdgeSpec E rightGraph j a) :
    ∃ reindex, Realize E ![reindex, leftIndex, rightIndex] (injection 0 1 2) ∧
      ∀ i j, EdgeSpec E reindex i j ↔ E i leftIndex ∧
        ∃ a, EdgeSpec E leftGraph i a ∧ EdgeSpec E rightGraph j a := by
  have li := (realize_injection E ![leftGraph, leftIndex, alphabet] 0 1 2).mp leftInj
  have ri := (realize_injection E ![rightGraph, rightIndex, alphabet] 0 1 2).mp rightInj
  have lm := (realize_mapsTo E ![leftGraph, leftIndex, alphabet] 0 1 2).mp li.1
  have rm := (realize_mapsTo E ![rightGraph, rightIndex, alphabet] 0 1 2).mp ri.1
  have lt := ((realize_functionOn E ![leftGraph, leftIndex] 0 1).mp lm.1).2
  have rt := ((realize_functionOn E ![rightGraph, rightIndex] 0 1).mp rm.1).2
  have domR {j a : M} (h : EdgeSpec E rightGraph j a) : E j rightIndex := edge_mem_domain E rm.1 h
  have total (i : M) (hi : E i leftIndex) :
      ∃! j, Realize E (Fin.snoc (Fin.snoc ![leftGraph, rightGraph] i) j) matchingValue := by
    obtain ⟨a, ea, ua⟩ := lt i hi
    obtain ⟨j, hj, ej⟩ := subRange a ⟨i, hi, ea⟩
    refine ⟨j, (realize_matchingValue E leftGraph rightGraph i j).mpr ⟨a, ea, ej⟩, ?_⟩
    intro k hk
    obtain ⟨b, eb, ek⟩ := (realize_matchingValue E leftGraph rightGraph i k).mp hk
    have same := (ua b eb).trans (ua a ea).symm
    exact ri.2 k j a (domR ek) hj (same ▸ ek) ej
  obtain ⟨reindex, graph, hEdge⟩ := exists_functionGraph E model matchingValue ![leftGraph, rightGraph] leftIndex total
  have edge (i j : M) : EdgeSpec E reindex i j ↔ E i leftIndex ∧
      ∃ a, EdgeSpec E leftGraph i a ∧ EdgeSpec E rightGraph j a :=
    (realize_edge E ![reindex, i, j] 0 1 2).symm.trans
      ((hEdge i j).trans (and_congr_right fun _ => realize_matchingValue E leftGraph rightGraph i j))
  have maps : Realize E ![reindex, leftIndex, rightIndex] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![reindex, leftIndex, rightIndex] 0 1 2).mpr
      ⟨graph, fun i j _ h => by obtain ⟨_, a, _, ej⟩ := (edge i j).mp h; exact domR ej⟩
  refine ⟨reindex, (realize_injection E ![reindex, leftIndex, rightIndex] 0 1 2).mpr ⟨maps, ?_⟩, edge⟩
  intro i k j hi hk eij ekj
  obtain ⟨_, a, eia, eja⟩ := (edge i j).mp eij
  obtain ⟨_, b, ekb, ejb⟩ := (edge k j).mp ekj
  obtain ⟨v, _, unique⟩ := rt j (domR eja)
  have same := (unique a eja).trans (unique b ejb).symm
  exact li.2 i k a hi hk eia (same.symm ▸ ekb)

/-- Two finite injective tag lists admit one common finite enumeration and
internal injective reindexings preserving the tags. -/
theorem exists_commonTagEnumeration (model : Models E ZF)
    {w basis nA nB tagsA tagsB : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hnA : E nA w) (hnB : E nB w)
    (injA : Realize E ![tagsA, nA, basis] (injection 0 1 2))
    (injB : Realize E ![tagsB, nB, basis] (injection 0 1 2)) :
    ∃ cover n enumeration reindexA reindexB,
      Realize E ![cover] finiteFormula ∧ E n w ∧
      Realize E ![enumeration, n, cover] (injection 0 1 2) ∧
      Realize E ![enumeration, n, cover] (surjection 0 1 2) ∧
      (∀ vector, E vector cover ↔ (∃ i, E i nA ∧ EdgeSpec E tagsA i vector) ∨
        (∃ i, E i nB ∧ EdgeSpec E tagsB i vector)) ∧
      Realize E ![reindexA, nA, n] (injection 0 1 2) ∧
      Realize E ![reindexB, nB, n] (injection 0 1 2) ∧
      (∀ i j, EdgeSpec E reindexA i j ↔ E i nA ∧ ∃ v, EdgeSpec E tagsA i v ∧ EdgeSpec E enumeration j v) ∧
      (∀ i j, EdgeSpec E reindexB i j ↔ E i nB ∧ ∃ v, EdgeSpec E tagsB i v ∧ EdgeSpec E enumeration j v) := by
  have mapA := ((realize_injection E ![tagsA, nA, basis] 0 1 2).mp injA).1
  have mapB := ((realize_injection E ![tagsB, nB, basis] 0 1 2).mp injB).1
  have infoA := (realize_mapsTo E ![tagsA, nA, basis] 0 1 2).mp mapA
  have infoB := (realize_mapsTo E ![tagsB, nB, basis] 0 1 2).mp mapB
  obtain ⟨rangeA, specA⟩ := exists_image E model infoA.1 (fun _ h => h)
  obtain ⟨rangeB, specB⟩ := exists_image E model infoB.1 (fun _ h => h)
  have finiteA := finite_subrange E model omegaSpec hnA infoA.1 (fun v hv => (specA v).mp hv)
  have finiteB := finite_subrange E model omegaSpec hnB infoB.1 (fun v hv => (specB v).mp hv)
  obtain ⟨cover, union⟩ := exists_binaryUnion E model rangeA rangeB
  have finite := finite_union E model finiteA finiteB union
  have coverSpec (v : M) : E v cover ↔ (∃ i, E i nA ∧ EdgeSpec E tagsA i v) ∨
      (∃ i, E i nB ∧ EdgeSpec E tagsB i v) := (union v).trans (or_congr (specA v) (specB v))
  have coverSub (v : M) (hv : E v cover) : E v basis := by
    rcases (coverSpec v).mp hv with ⟨i, hi, edge⟩ | ⟨i, hi, edge⟩
    · exact infoA.2 i v hi edge
    · exact infoB.2 i v hi edge
  obtain ⟨w', omega', n, hn, enumeration, enInj, enSurj⟩ := (realize_finiteFormula E cover).mp finite
  have eqW := omega_unique E model omega' omegaSpec
  subst w'
  have enInfo := (realize_injection E ![enumeration, n, cover] 0 1 2).mp enInj
  have enMap := (realize_mapsTo E ![enumeration, n, cover] 0 1 2).mp enInfo.1
  have enBasis : Realize E ![enumeration, n, basis] (injection 0 1 2) :=
    (realize_injection E ![enumeration, n, basis] 0 1 2).mpr
      ⟨(realize_mapsTo E ![enumeration, n, basis] 0 1 2).mpr
        ⟨enMap.1, fun i v hi ev => coverSub v (enMap.2 i v hi ev)⟩, enInfo.2⟩
  have onto := (realize_surjection E ![enumeration, n, cover] 0 1 2).mp enSurj
  obtain ⟨reindexA, ra, raEdges⟩ := exists_matchingInjection E model injA enBasis (by
    intro v hv
    exact onto.2 v ((coverSpec v).mpr (.inl hv)))
  obtain ⟨reindexB, rb, rbEdges⟩ := exists_matchingInjection E model injB enBasis (by
    intro v hv
    exact onto.2 v ((coverSpec v).mpr (.inr hv)))
  exact ⟨cover, n, enumeration, reindexA, reindexB, finite, hn, enInj, enSurj, coverSpec, ra, rb, raEdges, rbEdges⟩



end OAI.PartitionConsistency.InternalCommonTagEnumeration

end
