module

public import ACZoo.Part01
public import ACZoo.Part03
public import ACZoo.Part04
public import ACZoo.Part05
public import ACZoo.Part06
public import ACZoo.Part07
public import ACZoo.Part08
public import ACZoo.Part09
public import ACZoo.Part10
public import ACZoo.Part11
public import ACZoo.Part14
public import ACZoo.Part15
public import ACZoo.Part16
public import ACZoo.Part20
public import ACZoo.Part21

@[expose] public section

/- InternalOrderedOwnerAllocation · Frederico Cançado, CC BY 4.0. -/
section

/-! Allocation using linearly ordered owners and their product Hartogs bound. -/

namespace OAI.PartitionConsistency.InternalOrderedOwnerAllocation

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOrdinalBounds InternalOrdinalOrder InternalOrdinalChoice InternalFiniteRanges
open InternalHartogs InternalRejectionFixedPoint InternalWinningOffers InternalOwnerGraph
open InternalOfferedPoints InternalOwnerHoldings InternalTerminalProposal InternalBlockAllocation
open InternalFiniteLinearOrder InternalLeastOwnerHartogs

variable {M : Type*} (E : M → M → Prop)

def ownerMember : Formula 3 := edge 0 2 1

/-- Given all proposal lists and per-point priorities, the model contains one
graph assigning each character a nonempty finite set, with different
characters assigned disjoint sets. -/
theorem exists_allocatedBlocks_orderedOwners {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3)) (v : Fin n → M)
    (s theta projection carrier characters finiteSets w target relation : M)
    (hw : Realize E ![w] (omega 0))
    (finiteSpec : ∀ a, E a finiteSets ↔ (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (product : Realize E ![target, characters, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (order : LinearOn E relation characters)
    (projectionMap : Realize E ![projection, s, characters] (mapsTo 0 1 2))
    (lists : ∀ a, E a characters → ∃ proposals blocks,
      CharacterProposals E earlier block v s theta projection carrier a proposals blocks)
    (priorities : ∀ r c, E c carrier →
      (∃ x, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) c) x) (offersPoint earlier block)) →
      ∃ eligible priority, PriorityAt E earlier block better v s r projection c eligible priority) :
    ∃ allocation, Realize E ![allocation, characters] (functionOn 0 1) ∧
      (∀ a set, E a characters → EdgeSpec E allocation a set →
        Realize E ![set] finiteFormula ∧ (∃ c, E c set) ∧ ∀ c, E c set → E c carrier) ∧
      ∀ a b as bs c, E a characters → E b characters →
        EdgeSpec E allocation a as → EdgeSpec E allocation b bs → E c as → E c bs → a = b := by
  have ordTheta := ((realize_hartogsFor E ![target, theta] 0 1).mp hartogs).1
  have projectionInfo := (realize_mapsTo E ![projection, s, characters] 0 1 2).mp projectionMap
  obtain ⟨r, _, fixed, _⟩ := exists_leastRejectionFixedPoint E model earlier block better v s
  obtain ⟨points, pointSpec⟩ := exists_offeredPoints E model earlier block v s r carrier
  have offerAt (c : M) (hc : E c points) := ((pointSpec c).mp hc).2
  obtain ⟨owner, ownerGraph, ownerSpec⟩ := exists_ownerGraph_from_wellorders E model earlier block better
    v s r projection points projectionInfo.1
    (fun c hc => priorities r c ((pointSpec c).mp hc).1 (offerAt c hc)) offerAt
  have ownerMap : Realize E ![owner, points, characters] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![owner, points, characters] 0 1 2).mpr ⟨ownerGraph, ?_⟩
    intro c a hc edge
    obtain ⟨_, x, win, proj⟩ := (ownerSpec c a).mp edge
    have inS := ((realize_winning E earlier block better v s r x c).mp win).1.1
    exact projectionInfo.2 x a inS proj
  have finiteHoldings (a : M) (ha : E a characters) :
      ∃ holdings, Realize E ![holdings] finiteFormula ∧ ∀ c, EdgeSpec E owner c a → E c holdings := by
    obtain ⟨proposals, blocks, d⟩ := lists a ha
    apply exists_finiteHoldings E model earlier block better v s r theta proposals blocks projection owner points a
      ordTheta d.proposalGraph d.blockGraph ownerGraph d.member d.indexOf d.earlierSpec d.blockSpec d.finite
    · intro c edge
      exact ((ownerSpec c a).mp edge).2
    · exact fixed
  have unrejected (a : M) (ha : E a characters) (proposals blocks : M)
      (d : CharacterProposals E earlier block v s theta projection carrier a proposals blocks) :
      ∃ i x, E i theta ∧ EdgeSpec E proposals i x ∧ ¬ E x r := by
    apply exists_unrejected_of_orderedOwnerCoverage E model hw finiteSpec product hartogs d.blockGraph ownerMap
    · intro allRejected
      apply blocks_offered_of_all_rejected E earlier block v s r theta proposals blocks carrier points
        d.member d.earlierSpec (fun i j hi hji => ordinal_transitive E ordTheta hi hji)
        d.blockSpec d.blockSub
      · intro i hi
        obtain ⟨x, edge, _⟩ := ((realize_functionOn E ![proposals, theta] 0 1).mp d.proposalGraph).2 i hi
        exact ⟨x, edge⟩
      · exact pointSpec
      · exact allRejected
    · exact d.finite
    · exact d.nonempty
    · exact finiteHoldings
    · exact d.disjoint
    · exact order
  have inhabited (a : M) (ha : E a characters) : ∃ c, E c points ∧ EdgeSpec E owner c a := by
    obtain ⟨proposals, blocks, d⟩ := lists a ha
    obtain ⟨i, x, hi, hx, hNot, previous⟩ :=
      exists_first_unrejected E model ordTheta (unrejected a ha proposals blocks d)
    have offered : E x s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v x) z) earlier → E z r := by
      refine ⟨d.member i x hi hx, ?_⟩
      intro z before
      obtain ⟨j, ji, jz⟩ := (d.earlierSpec i x z hi hx).mp before
      exact previous j z ji jz
    obtain ⟨c, hc, best⟩ := exists_winner_of_offered_not_rejected E earlier block better v s r x fixed offered hNot
    have win := (realize_winning E earlier block better v s r x c).mpr ⟨offered, hc, best⟩
    obtain ⟨set, setEdge, _⟩ := ((realize_functionOn E ![blocks, theta] 0 1).mp d.blockGraph).2 i hi
    have cSet := (d.blockSpec i x set hi hx setEdge c).mp hc
    have cPoints : E c points := (pointSpec c).mpr ⟨d.blockSub i set hi setEdge c cSet, x,
      (realize_offersPoint E earlier block v s r c x).mpr ⟨offered, hc⟩⟩
    exact ⟨c, cPoints, (ownerSpec c a).mpr ⟨cPoints, x, win, d.characterOf i x hi hx⟩⟩
  let p : Formula 4 := boundedCandidates (n := 1) ownerMember
  have meaning (a set : M) : Realize E (Fin.snoc (Fin.snoc ![owner, points] a) set) p ↔
      ∀ c, E c set ↔ E c points ∧ EdgeSpec E owner c a := by
    have h := realize_boundedCandidates E (n := 1) ownerMember ![owner] points a set
    simpa [p, ownerMember, realize_edge] using h
  have total (a : M) (_ : E a characters) : ∃! set,
      Realize E (Fin.snoc (Fin.snoc ![owner, points] a) set) p := by
    obtain ⟨set, h⟩ := (realize_separation E ownerMember).mp
      (model _ (IsZFAxiom.separation ownerMember)) ![owner, a] points
    have spec (c : M) : E c set ↔ E c points ∧ EdgeSpec E owner c a := by
      simpa [ownerMember, realize_edge] using h c
    exact ⟨set, (meaning a set).mpr spec, fun other ho => model_extensionality E model fun c =>
      ((meaning a other).mp ho c).trans (spec c).symm⟩
  obtain ⟨allocation, allocGraph, edges⟩ := exists_functionGraph E model p ![owner, points] characters total
  have allocSpec (a set : M) : EdgeSpec E allocation a set ↔ E a characters ∧
      ∀ c, E c set ↔ E c points ∧ EdgeSpec E owner c a := by
    simpa using (realize_edge E ![allocation, a, set] 0 1 2).symm.trans
      ((edges a set).trans (and_congr_right fun _ => meaning a set))
  refine ⟨allocation, allocGraph, ?_, ?_⟩
  · intro a set ha edge
    obtain ⟨holdings, finite, contains⟩ := finiteHoldings a ha
    refine ⟨finite_of_subset E model finite (fun c hc => contains c (((allocSpec a set).mp edge).2 c |>.mp hc |>.2)), ?_, ?_⟩
    · obtain ⟨c, cp, own⟩ := inhabited a ha
      exact ⟨c, (((allocSpec a set).mp edge).2 c).mpr ⟨cp, own⟩⟩
    · intro c hc
      exact ((pointSpec c).mp ((((allocSpec a set).mp edge).2 c).mp hc).1).1
  · intro a b as bs c ha hb ea eb ca cb
    have ownA := (((allocSpec a as).mp ea).2 c |>.mp ca).2
    have ownB := (((allocSpec b bs).mp eb).2 c |>.mp cb).2
    have cPoints := (((allocSpec a as).mp ea).2 c |>.mp ca).1
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![owner, points] 0 1).mp ownerGraph).2 c cPoints
    exact (unique a ownA).trans (unique b ownB).symm


/-- The owner order is constructed when characters are subsets of an ordinal. -/
theorem exists_allocatedBlocks_ordinalCharacters {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3)) (v : Fin n → M)
    (s theta projection carrier characters finiteSets w target indices : M)
    (hw : Realize E ![w] (omega 0))
    (finiteSpec : ∀ a, E a finiteSets ↔ (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (product : Realize E ![target, characters, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ a, E a characters → ∀ i, E i a → E i indices)
    (projectionMap : Realize E ![projection, s, characters] (mapsTo 0 1 2))
    (lists : ∀ a, E a characters → ∃ proposals blocks,
      CharacterProposals E earlier block v s theta projection carrier a proposals blocks)
    (priorities : ∀ r c, E c carrier →
      (∃ x, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) c) x) (offersPoint earlier block)) →
      ∃ eligible priority, PriorityAt E earlier block better v s r projection c eligible priority) :
    ∃ allocation, Realize E ![allocation, characters] (functionOn 0 1) ∧
      (∀ a set, E a characters → EdgeSpec E allocation a set →
        Realize E ![set] finiteFormula ∧ (∃ c, E c set) ∧ ∀ c, E c set → E c carrier) ∧
      ∀ a b as bs c, E a characters → E b characters →
        EdgeSpec E allocation a as → EdgeSpec E allocation b bs → E c as → E c bs → a = b := by
  obtain ⟨relation, order⟩ := ordinalCharacters_linearOrder E model ordinalIndices charactersSub
  exact exists_allocatedBlocks_orderedOwners E model earlier block better v s theta projection carrier characters
    finiteSets w target relation hw finiteSpec product hartogs order projectionMap lists priorities




end OAI.PartitionConsistency.InternalOrderedOwnerAllocation

end

/- InternalProposalAllocationLanguage · Frederico Cançado, CC BY 4.0. -/
section

/-! First-order allocation language for character-indexed proposal runs. -/

namespace OAI.PartitionConsistency.InternalProposalAllocationLanguage

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalBlockAllocation InternalOwnerGraph InternalWellOrderCodes
open InternalOrdinalOrder InternalHartogs InternalOwnerHartogs InternalOrderedOwnerAllocation
open InternalHartogsInitial InternalCountableWellOrders InternalConstructedCharacterHartogsProposals
open InternalFixedFieldBasis InternalCardinalMinima

variable {M : Type*} (E : M → M → Prop)

/-- A proposal is a pair of its character and its ordinal stage. -/
def earlier : Formula 4 := .ex (.ex (.ex ((orderedPair 2 4 5).conj
  ((orderedPair 3 4 6).conj (Formula.mem 6 5)))))

theorem realize_earlier (runs priorities x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![runs, priorities] x) y) earlier ↔
      ∃ a i j, OrderedPairSpec E x a i ∧ OrderedPairSpec E y a j ∧ E j i := by
  simp [earlier, Realize, realize_orderedPair, Fin.snoc, Fin.castPred, Fin.castLT]

/-- The block of a proposal is read from its character's run graph. -/
def block : Formula 4 := .ex (.ex (.ex (.ex ((orderedPair 2 4 5).conj
  ((edge 0 4 6).conj ((edge 6 5 7).conj (Formula.mem 3 7)))))))

theorem realize_block (runs priorities proposal point : M) :
    Realize E (Fin.snoc (Fin.snoc ![runs, priorities] proposal) point) block ↔
      ∃ a i graph set, OrderedPairSpec E proposal a i ∧ EdgeSpec E runs a graph ∧
        EdgeSpec E graph i set ∧ E point set := by
  simp [block, Realize, realize_orderedPair, realize_edge, Fin.snoc, Fin.castPred, Fin.castLT]

/-- A better proposal contains the point and has a preferred character at it. -/
def better : Formula 5 := (rename ![0, 1, 4, 3] block).conj
  (.ex (.ex (.ex (.ex (.ex ((orderedPair 2 5 7).conj ((orderedPair 4 6 8).conj
    ((edge 1 3 9).conj (edge 9 6 5)))))))))

theorem realize_better (runs priorities x point y : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc ![runs, priorities] x) point) y) better ↔
      (∃ a i graph set, OrderedPairSpec E y a i ∧ EdgeSpec E runs a graph ∧
        EdgeSpec E graph i set ∧ E point set) ∧
      ∃ a b i j priority, OrderedPairSpec E x a i ∧ OrderedPairSpec E y b j ∧
        EdgeSpec E priorities point priority ∧ EdgeSpec E priority b a := by
  have env : (Fin.snoc (Fin.snoc (Fin.snoc ![runs, priorities] x) point) y) ∘
      ![(0 : Fin 5), 1, 4, 3] = Fin.snoc (Fin.snoc ![runs, priorities] y) point := by
    funext i; fin_cases i <;> rfl
  simp only [better, Realize, realize_rename, env, realize_block, realize_orderedPair, realize_edge]
  rfl

def firstCoordinate : Formula 2 := .ex (orderedPair 0 1 2)

private theorem realize_firstCoordinate (proposal a : M) :
    Realize E (Fin.snoc (Fin.snoc Fin.elim0 proposal) a) firstCoordinate ↔
      ∃ i, OrderedPairSpec E proposal a i := by
  simp [firstCoordinate, Realize, realize_orderedPair, Fin.snoc, Fin.castPred, Fin.castLT]

/-- A product proposal space has an internal character projection. -/
theorem exists_proposalCharacterProjection (model : Models E ZF) {characters bound proposals : M}
    (cart : Realize E ![proposals, characters, bound] (cartesian 0 1 2)) :
    ∃ projection, Realize E ![projection, proposals, characters] (mapsTo 0 1 2) ∧
      ∀ proposal a, EdgeSpec E projection proposal a ↔ E proposal proposals ∧
        ∃ i, OrderedPairSpec E proposal a i := by
  have total (p : M) (hp : E p proposals) :
      ∃! a, Realize E (Fin.snoc (Fin.snoc Fin.elim0 p) a) firstCoordinate := by
    obtain ⟨a, i, _, _, pair⟩ := ((realize_cartesian E ![proposals, characters, bound] 0 1 2).mp cart p).mp hp
    refine ⟨a, (realize_firstCoordinate E p a).mpr ⟨i, pair⟩, ?_⟩
    intro b hb
    obtain ⟨j, other⟩ := (realize_firstCoordinate E p b).mp hb
    exact (orderedPair_injective E other pair).1
  obtain ⟨projection, on, edges⟩ := exists_functionGraph E model firstCoordinate Fin.elim0 proposals total
  have spec (p a : M) : EdgeSpec E projection p a ↔ E p proposals ∧
      ∃ i, OrderedPairSpec E p a i :=
    (realize_edge E ![projection, p, a] 0 1 2).symm.trans
      ((edges p a).trans (and_congr_right fun _ => realize_firstCoordinate E p a))
  refine ⟨projection, (realize_mapsTo E ![projection, proposals, characters] 0 1 2).mpr ⟨on, ?_⟩, spec⟩
  intro p a hp edge
  obtain ⟨_, i, pair⟩ := (spec p a).mp edge
  obtain ⟨b, j, hb, _, other⟩ := ((realize_cartesian E ![proposals, characters, bound] 0 1 2).mp cart p).mp hp
  have same := (orderedPair_injective E pair other).1
  exact same.symm ▸ hb

/-- Each character has a definable graph of its stage-tagged proposals. -/
theorem exists_characterProposalGraph (model : Models E ZF) {characters bound proposals a : M}
    (cart : Realize E ![proposals, characters, bound] (cartesian 0 1 2)) (ha : E a characters) :
    ∃ graph, Realize E ![graph, bound, proposals] (mapsTo 0 1 2) ∧
      ∀ i p, EdgeSpec E graph i p ↔ E i bound ∧ OrderedPairSpec E p a i := by
  let φ : Formula 3 := orderedPair 2 0 1
  have meaning (i p : M) : Realize E (Fin.snoc (Fin.snoc ![a] i) p) φ ↔ OrderedPairSpec E p a i :=
    realize_orderedPair E _ 2 0 1
  have total (i : M) (_ : E i bound) : ∃! p, Realize E (Fin.snoc (Fin.snoc ![a] i) p) φ := by
    obtain ⟨p, pair⟩ := orderedPair_exists E model a i
    exact ⟨p, (meaning i p).mpr pair, fun q hq => orderedPair_unique E model ((meaning i q).mp hq) pair⟩
  obtain ⟨graph, on, edges⟩ := exists_functionGraph E model φ ![a] bound total
  have spec (i p : M) : EdgeSpec E graph i p ↔ E i bound ∧ OrderedPairSpec E p a i :=
    (realize_edge E ![graph, i, p] 0 1 2).symm.trans
      ((edges i p).trans (and_congr_right fun _ => meaning i p))
  refine ⟨graph, (realize_mapsTo E ![graph, bound, proposals] 0 1 2).mpr ⟨on, ?_⟩, spec⟩
  intro i p hi edge
  exact ((realize_cartesian E ![proposals, characters, bound] 0 1 2).mp cart p).mpr
    ⟨a, i, ha, hi, ((spec i p).mp edge).2⟩

/-- A uniform graph of good runs supplies the allocation interface for each
character over the same product proposal space. -/
theorem characterProposals_of_uniformRuns (model : Models E ZF)
    {characters bound proposals projection carrier eligibles priorities runs a : M}
    (ordinalBound : Realize E ![bound] (ordinal 0))
    (cart : Realize E ![proposals, characters, bound] (cartesian 0 1 2))
    (projectionSpec : ∀ p b, EdgeSpec E projection p b ↔ E p proposals ∧ ∃ i, OrderedPairSpec E p b i)
    (runsOn : Realize E ![runs, characters] (functionOn 0 1))
    (runOn : ∀ c graph, E c characters → EdgeSpec E runs c graph → Realize E ![graph, bound] (functionOn 0 1))
    (good : ∀ c graph i set, E c characters → EdgeSpec E runs c graph → E i bound → EdgeSpec E graph i set →
      Realize E ![set] finiteFormula ∧ (∃ b, E b set) ∧
      (∀ b, E b set → E b carrier ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E c eligible) ∧
      ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b set)
    (ha : E a characters) :
    ∃ proposalGraph blocks, CharacterProposals E earlier block ![runs, priorities]
      proposals bound projection carrier a proposalGraph blocks := by
  obtain ⟨proposalGraph, proposalMap, proposalSpec⟩ := exists_characterProposalGraph E model cart ha
  obtain ⟨blocks, blocksEdge, uniqueBlocks⟩ := ((realize_functionOn E ![runs, characters] 0 1).mp runsOn).2 a ha
  have blocksOn := runOn a blocks ha blocksEdge
  have proposalOn := ((realize_mapsTo E ![proposalGraph, bound, proposals] 0 1 2).mp proposalMap).1
  have goodBlock (i set : M) (hi : E i bound) (edge : EdgeSpec E blocks i set) :=
    good a blocks i set ha blocksEdge hi edge
  refine ⟨proposalGraph, blocks, ⟨proposalOn, blocksOn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i x hi edge
    exact ((realize_mapsTo E ![proposalGraph, bound, proposals] 0 1 2).mp proposalMap).2 i x hi edge
  · intro i x hi edge
    have px := ((realize_mapsTo E ![proposalGraph, bound, proposals] 0 1 2).mp proposalMap).2 i x hi edge
    exact (projectionSpec x a).mpr ⟨px, i, ((proposalSpec i x).mp edge).2⟩
  · intro x hx proj
    obtain ⟨i, pair⟩ := ((projectionSpec x a).mp proj).2
    obtain ⟨b, j, _, hj, other⟩ := ((realize_cartesian E ![proposals, characters, bound] 0 1 2).mp cart x).mp hx
    have ei := (orderedPair_injective E pair other).2
    have hi : E i bound := ei.symm ▸ hj
    exact ⟨i, hi, (proposalSpec i x).mpr ⟨hi, pair⟩⟩
  · intro i x y hi edge
    have px := ((proposalSpec i x).mp edge).2
    rw [realize_earlier]
    constructor
    · rintro ⟨b, k, j, xp, yp, before⟩
      obtain ⟨eb, ek⟩ := orderedPair_injective E xp px
      rw [eb] at yp
      rw [ek] at before
      have hj : E j bound := ordinal_transitive E ordinalBound hi before
      exact ⟨j, before, (proposalSpec j y).mpr ⟨hj, yp⟩⟩
    · rintro ⟨j, before, jy⟩
      exact ⟨a, i, j, px, ((proposalSpec j y).mp jy).2, before⟩
  · intro i x set hi xe se c
    have px := ((proposalSpec i x).mp xe).2
    rw [realize_block]
    constructor
    · rintro ⟨b, j, graph, otherSet, otherPair, otherRun, otherEdge, member⟩
      obtain ⟨eb, ej⟩ := orderedPair_injective E otherPair px
      subst b; subst j
      have sameGraph := (uniqueBlocks graph otherRun).trans (uniqueBlocks blocks blocksEdge).symm
      subst graph
      obtain ⟨_, _, uniqueSet⟩ := ((realize_functionOn E ![blocks, bound] 0 1).mp blocksOn).2 i hi
      have sameSet := (uniqueSet otherSet otherEdge).trans (uniqueSet set se).symm
      exact sameSet ▸ member
    · intro member
      exact ⟨a, i, blocks, set, px, blocksEdge, se, member⟩
  · intro i set hi edge c hc
    exact (goodBlock i set hi edge).2.2.1 c hc |>.1
  · intro i set hi edge
    exact (goodBlock i set hi edge).1
  · intro i set hi edge
    exact (goodBlock i set hi edge).2.1
  · intro i j bi bj c hi hj ei ej ci cj
    rcases ordinal_comparable E ![bound] 0 ordinalBound hi hj with equal | ij | ji
    · exact equal
    · exact (((goodBlock j bj hj ej).2.2.2 i bi c ij ei ci) cj).elim
    · exact (((goodBlock i bi hi ei).2.2.2 j bj c ji ej cj) ci).elim

/-- Uniform pointwise eligibility orders provide the allocation priority
interface for the tagged-proposal language. -/
theorem priorityAt_of_uniformRuns
    {characters bound proposals projection carrier eligibles priorities runs r point : M}
    (projectionSpec : ∀ p b, EdgeSpec E projection p b ↔ E p proposals ∧ ∃ i, OrderedPairSpec E p b i)
    (eligiblesOn : Realize E ![eligibles, carrier] (functionOn 0 1))
    (prioritiesOn : Realize E ![priorities, carrier] (functionOn 0 1))
    (priorityOrder : ∀ p eligible priority, EdgeSpec E eligibles p eligible → EdgeSpec E priorities p priority →
      WellOrderCode E eligible priority)
    (goodEligibility : ∀ c graph i set, E c characters → EdgeSpec E runs c graph → E i bound → EdgeSpec E graph i set →
      ∀ b, E b set → ∃ eligible, EdgeSpec E eligibles b eligible ∧ E c eligible)
    (cart : Realize E ![proposals, characters, bound] (cartesian 0 1 2))
    (pointIn : E point carrier) :
    ∃ eligible priority, PriorityAt E earlier block better ![runs, priorities]
      proposals r projection point eligible priority := by
  obtain ⟨eligible, eligibleEdge, uniqueEligible⟩ :=
    ((realize_functionOn E ![eligibles, carrier] 0 1).mp eligiblesOn).2 point pointIn
  obtain ⟨priority, priorityEdge, uniquePriority⟩ :=
    ((realize_functionOn E ![priorities, carrier] 0 1).mp prioritiesOn).2 point pointIn
  refine ⟨eligible, priority, ⟨priorityOrder point eligible priority eligibleEdge priorityEdge, ?_, ?_, ?_⟩⟩
  · intro x a offered proj
    have blockX := ((realize_offersPoint E earlier block ![runs, priorities] proposals r point x).mp offered).2
    obtain ⟨c, i, graph, set, pair, runEdge, blockEdge, member⟩ := (realize_block E runs priorities x point).mp blockX
    obtain ⟨_, j, projPair⟩ := (projectionSpec x a).mp proj
    have same := (orderedPair_injective E pair projPair).1
    have xIn := ((projectionSpec x a).mp proj).1
    obtain ⟨d, k, hd, hk, cartPair⟩ := ((realize_cartesian E ![proposals, characters, bound] 0 1 2).mp cart x).mp xIn
    obtain ⟨ec, ei⟩ := orderedPair_injective E pair cartPair
    have hc : E c characters := ec.symm ▸ hd
    have hi : E i bound := ei.symm ▸ hk
    obtain ⟨other, edgeOther, memberA⟩ := goodEligibility c graph i set hc runEdge hi blockEdge point member
    have sameEligible := (uniqueEligible other edgeOther).trans (uniqueEligible eligible eligibleEdge).symm
    exact same ▸ sameEligible ▸ memberA
  · intro x y a b offeredX offeredY projX projY betterXY
    obtain ⟨blockY, c, d, i, j, chosenPriority, pairX, pairY, chosenEdge, before⟩ :=
      (realize_better E runs priorities x point y).mp betterXY
    obtain ⟨_, ix, projPairX⟩ := (projectionSpec x a).mp projX
    obtain ⟨_, iy, projPairY⟩ := (projectionSpec y b).mp projY
    have ca := (orderedPair_injective E pairX projPairX).1
    have db := (orderedPair_injective E pairY projPairY).1
    have samePriority := (uniquePriority chosenPriority chosenEdge).trans (uniquePriority priority priorityEdge).symm
    refine ⟨(realize_offersPoint E earlier block ![runs, priorities] proposals r point y).mpr ⟨offeredY, ?_⟩, ?_⟩
    · exact (realize_block E runs priorities y point).mpr blockY
    · rw [ca, db, samePriority] at before
      exact before
  · intro x y a b offeredX offeredY projX projY before
    have blockY := ((realize_offersPoint E earlier block ![runs, priorities] proposals r point y).mp offeredY).2
    obtain ⟨_, i, pairX⟩ := (projectionSpec x a).mp projX
    obtain ⟨_, j, pairY⟩ := (projectionSpec y b).mp projY
    exact (realize_better E runs priorities x point y).mpr
      ⟨(realize_block E runs priorities y point).mp blockY, a, b, i, j, priority, pairX, pairY, priorityEdge, before⟩

/-- Uniform good runs and their pointwise priority orders yield the internal
allocation at the owner-product Hartogs bound. -/
theorem allocation_of_uniformRuns (model : Models E ZF)
    {characters indices bound w ownerTarget carrier eligibles priorities runs : M}
    (hw : Realize E ![w] (omega 0))
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ c, E c characters → ∀ i, E i c → E i indices)
    (product : Realize E ![ownerTarget, characters, w] (cartesian 0 1 2))
    (hartogs : Realize E ![ownerTarget, bound] (hartogsFor 0 1))
    (runsOn : Realize E ![runs, characters] (functionOn 0 1))
    (runOn : ∀ c graph, E c characters → EdgeSpec E runs c graph → Realize E ![graph, bound] (functionOn 0 1))
    (eligiblesOn : Realize E ![eligibles, carrier] (functionOn 0 1))
    (prioritiesOn : Realize E ![priorities, carrier] (functionOn 0 1))
    (priorityOrder : ∀ p eligible priority, EdgeSpec E eligibles p eligible → EdgeSpec E priorities p priority →
      WellOrderCode E eligible priority)
    (good : ∀ c graph i set, E c characters → EdgeSpec E runs c graph → E i bound → EdgeSpec E graph i set →
      Realize E ![set] finiteFormula ∧ (∃ b, E b set) ∧
      (∀ b, E b set → E b carrier ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E c eligible) ∧
      ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b set) :
    ∃ allocation, Realize E ![allocation, characters] (functionOn 0 1) ∧
      (∀ c set, E c characters → EdgeSpec E allocation c set →
        Realize E ![set] finiteFormula ∧ (∃ b, E b set) ∧ ∀ b, E b set → E b carrier) ∧
      ∀ a b as bs x, E a characters → E b characters →
        EdgeSpec E allocation a as → EdgeSpec E allocation b bs → E x as → E x bs → a = b := by
  have ordBound := ((realize_hartogsFor E ![ownerTarget, bound] 0 1).mp hartogs).1
  obtain ⟨finiteSets, finiteSpec⟩ := exists_finiteSubsetSet E model characters
  obtain ⟨proposals, cart⟩ := exists_cartesian E model characters bound
  obtain ⟨projection, projectionMap, projectionSpec⟩ := exists_proposalCharacterProjection E model cart
  apply exists_allocatedBlocks_ordinalCharacters E model earlier block better ![runs, priorities]
    proposals bound projection carrier characters finiteSets w ownerTarget indices hw finiteSpec product hartogs
    ordinalIndices charactersSub projectionMap
  · intro a ha
    exact characterProposals_of_uniformRuns E model ordBound cart projectionSpec runsOn runOn good ha
  · intro r point hp _
    apply priorityAt_of_uniformRuns E projectionSpec eligiblesOn prioritiesOn priorityOrder
      (fun c graph i set hc edge hi be b hb => (good c graph i set hc edge hi be).2.2.1 b hb |>.2) cart hp

/-- If the character set absorbs its product with omega, its Hartogs ordinal
is also the Hartogs ordinal of that product. -/
theorem characterHartogs_of_absorption (model : Models E ZF)
    {characters w target bound : M} (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, characters, w] (cartesian 0 1 2))
    (characterHartogs : Realize E ![characters, bound] (hartogsFor 0 1))
    (absorbs : Injects E target characters) : Realize E ![target, bound] (hartogsFor 0 1) := by
  obtain ⟨zero, zeroIn, _⟩ := ((realize_omega E ![w] 0).mp hw).1.1
  obtain ⟨swapped, swappedCart⟩ := exists_cartesian E model w characters
  have charsIntoTarget : Injects E characters target :=
    injects_trans E model (injects_right_factor E model swappedCart zeroIn)
      (product_injects_swapped E model swappedCart product)
  have spec := (realize_hartogsFor E ![characters, bound] 0 1).mp characterHartogs
  apply (realize_hartogsFor E ![target, bound] 0 1).mpr
  refine ⟨spec.1, fun o => (spec.2 o).trans ?_⟩
  exact and_congr_right fun _ => ⟨fun h => injects_trans E model h charsIntoTarget,
    fun h => injects_trans E model h absorbs⟩

/-- Under an explicit character-set absorption hypothesis, the encoded basis
assumption yields the finite disjoint allocation for ordinal characters. -/
theorem bases_allocate_of_character_absorption (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one indices characters : M}
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ c, E c characters → ∀ i, E i c → E i indices)
    (absorption : ∀ w target, Realize E ![w] (omega 0) →
      Realize E ![target, characters, w] (cartesian 0 1 2) → Injects E target characters) :
    ∃ basis allocation, Realize E ![allocation, characters] (functionOn 0 1) ∧
      (∀ c set, E c characters → EdgeSpec E allocation c set →
        Realize E ![set] finiteFormula ∧ (∃ b, E b set) ∧ ∀ b, E b set → E b basis) ∧
      ∀ a b as bs x, E a characters → E b characters →
        EdgeSpec E allocation a as → EdgeSpec E allocation b bs → E x as → E x bs → a = b := by
  obtain ⟨w, theta, finiteSets, hartogsTarget, bound, basis, eligibles, priorities, runs,
    finiteSpec, hw, hartogsProduct, hartogs, characterHartogs, eligiblesOn, prioritiesOn, runsOn,
    priorityOrder, good⟩ := bases_construct_uniformCharacterHartogsProposals E model field bases ordinalIndices charactersSub
  obtain ⟨ownerTarget, ownerProduct⟩ := exists_cartesian E model characters w
  have ownerHartogs := characterHartogs_of_absorption E model hw ownerProduct characterHartogs
    (absorption w ownerTarget hw ownerProduct)
  obtain ⟨allocation, on, properties, disjoint⟩ := allocation_of_uniformRuns E model hw ordinalIndices charactersSub
    ownerProduct ownerHartogs runsOn (fun c graph hc edge => (good c graph hc edge).1)
    eligiblesOn prioritiesOn priorityOrder
    (fun c graph i set hc edge hi blockEdge => (good c graph hc edge).2 i set hi blockEdge)
  exact ⟨basis, allocation, on, properties, disjoint⟩












end OAI.PartitionConsistency.InternalProposalAllocationLanguage

end

/- InternalProductAssociativity · Frederico Cançado, CC BY 4.0. -/
section

/-! Reassociation of internal Cartesian products and omega absorption. -/

namespace OAI.PartitionConsistency.InternalProductAssociativity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalCardinalMinima InternalOmegaSquareCountable
open InternalCountableWellOrders
open InternalFiniteOrdinalTypes InternalFixedFieldBasis InternalProposalAllocationLanguage

variable {M : Type*} (E : M → M → Prop)

def reassociate : Formula 2 := .ex (.ex (.ex (.ex (.ex
  ((orderedPair 0 5 4).conj ((orderedPair 5 2 3).conj
    ((orderedPair 6 3 4).conj (orderedPair 1 2 6))))))))

private theorem realize_reassociate (x y : M) :
    Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) reassociate ↔
      ∃ a b c left right, OrderedPairSpec E x left c ∧ OrderedPairSpec E left a b ∧
        OrderedPairSpec E right b c ∧ OrderedPairSpec E y a right := by
  simp [reassociate, Realize, realize_orderedPair, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Reassociation is an internal injection from `(A × B) × C` to
`A × (B × C)`, without any choice assumption on the factors. -/
theorem product_reassociate_injection (model : Models E ZF) {a b c ab bc left right : M}
    (abCart : Realize E ![ab, a, b] (cartesian 0 1 2))
    (bcCart : Realize E ![bc, b, c] (cartesian 0 1 2))
    (leftCart : Realize E ![left, ab, c] (cartesian 0 1 2))
    (rightCart : Realize E ![right, a, bc] (cartesian 0 1 2)) : Injects E left right := by
  have total (x : M) (hx : E x left) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) reassociate := by
    obtain ⟨p, c', hp, _, xp⟩ := ((realize_cartesian E ![left, ab, c] 0 1 2).mp leftCart x).mp hx
    obtain ⟨a', b', _, _, pp⟩ := ((realize_cartesian E ![ab, a, b] 0 1 2).mp abCart p).mp hp
    obtain ⟨q, qp⟩ := orderedPair_exists E model b' c'
    obtain ⟨y, yp⟩ := orderedPair_exists E model a' q
    refine ⟨y, (realize_reassociate E x y).mpr ⟨a', b', c', p, q, xp, pp, qp, yp⟩, ?_⟩
    intro z hz
    obtain ⟨u, v, w, p', q', xp', pp', qp', zp⟩ := (realize_reassociate E x z).mp hz
    obtain ⟨ep, ec⟩ := orderedPair_injective E xp' xp
    subst p'; subst w
    obtain ⟨ea, eb⟩ := orderedPair_injective E pp' pp
    subst u; subst v
    have eqQ := orderedPair_unique E model qp' qp
    subst q'
    exact orderedPair_unique E model zp yp
  obtain ⟨f, on, edges⟩ := exists_functionGraph E model reassociate Fin.elim0 left total
  have spec (x y : M) : EdgeSpec E f x y ↔ E x left ∧
      ∃ a b c l r, OrderedPairSpec E x l c ∧ OrderedPairSpec E l a b ∧
        OrderedPairSpec E r b c ∧ OrderedPairSpec E y a r :=
    (realize_edge E ![f, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_reassociate E x y))
  have coords (x a' b' c' p : M) (hx : E x left)
      (xp : OrderedPairSpec E x p c') (pp : OrderedPairSpec E p a' b') :
      E a' a ∧ E b' b ∧ E c' c := by
    obtain ⟨p', c'', hp', hc, xp'⟩ := ((realize_cartesian E ![left, ab, c] 0 1 2).mp leftCart x).mp hx
    obtain ⟨ep, ec⟩ := orderedPair_injective E xp' xp
    subst p'; subst c''
    obtain ⟨a'', b'', ha, hb, pp'⟩ := ((realize_cartesian E ![ab, a, b] 0 1 2).mp abCart p).mp hp'
    obtain ⟨ea, eb⟩ := orderedPair_injective E pp' pp
    exact ⟨ea ▸ ha, eb ▸ hb, hc⟩
  refine ⟨f, (realize_injection E ![f, left, right] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · refine (realize_mapsTo E ![f, left, right] 0 1 2).mpr ⟨on, ?_⟩
    intro x y hx edge
    obtain ⟨_, a', b', c', p, q, xp, pp, qp, yp⟩ := (spec x y).mp edge
    obtain ⟨ha, hb, hc⟩ := coords x a' b' c' p hx xp pp
    have hq := ((realize_cartesian E ![bc, b, c] 0 1 2).mp bcCart q).mpr ⟨b', c', hb, hc, qp⟩
    exact ((realize_cartesian E ![right, a, bc] 0 1 2).mp rightCart y).mpr ⟨a', q, ha, hq, yp⟩
  · intro x z y _ _ ex ez
    obtain ⟨_, a', b', c', p, q, xp, pp, qp, yp⟩ := (spec x y).mp ex
    obtain ⟨_, a'', b'', c'', p', q', zp, pp', qp', yp'⟩ := (spec z y).mp ez
    obtain ⟨ea, eq⟩ := orderedPair_injective E yp' yp
    subst a''; subst q'
    obtain ⟨eb, ec⟩ := orderedPair_injective E qp' qp
    subst b''; subst c''
    have ep := orderedPair_unique E model pp' pp
    subst p'
    exact orderedPair_unique E model xp zp

/-- For every internal set A, `(A × omega) × omega` injects into `A × omega`. -/
theorem omegaProduct_absorbs_omega (model : Models E ZF) {w a aw outer : M}
    (hw : Realize E ![w] (omega 0))
    (awCart : Realize E ![aw, a, w] (cartesian 0 1 2))
    (outerCart : Realize E ![outer, aw, w] (cartesian 0 1 2)) : Injects E outer aw := by
  obtain ⟨square, squareCart⟩ := exists_cartesian E model w w
  obtain ⟨reassociated, reassociatedCart⟩ := exists_cartesian E model a square
  obtain ⟨q, qInj⟩ := omegaSquare_injects_omega E model hw squareCart
  exact injects_trans E model
    (product_reassociate_injection E model awCart squareCart outerCart reassociatedCart)
    (product_injects_of_right E model qInj reassociatedCart awCart)

/-- Absorption of a product with omega is preserved under internal bijection. -/
theorem absorption_of_bijection (model : Models E ZF) {w a b f aw bw : M}
    (inject : Realize E ![f, a, b] (injection 0 1 2))
    (surject : Realize E ![f, a, b] (surjection 0 1 2))
    (awCart : Realize E ![aw, a, w] (cartesian 0 1 2))
    (bwCart : Realize E ![bw, b, w] (cartesian 0 1 2))
    (absorbsA : Injects E aw a) : Injects E bw b := by
  obtain ⟨inverse, inverseInj, _, _⟩ := exists_inverse_bijection E model inject surject
  obtain ⟨wb, wbCart⟩ := exists_cartesian E model w b
  obtain ⟨wa, waCart⟩ := exists_cartesian E model w a
  exact injects_trans E model (product_injects_swapped E model bwCart wbCart)
    (injects_trans E model (product_injects_of_right E model inverseInj wbCart waCart)
      (injects_trans E model (product_injects_swapped E model waCart awCart)
        (injects_trans E model absorbsA ⟨f, inject⟩)))

/-- Restrict a disjoint finite nonempty allocation along an internal
injection of index sets. -/
theorem allocation_pullback (model : Models E ZF)
    {a b carrier f allocation : M}
    (inject : Realize E ![f, a, b] (injection 0 1 2))
    (allocationOn : Realize E ![allocation, b] (functionOn 0 1))
    (properties : ∀ x s, E x b → EdgeSpec E allocation x s →
      Realize E ![s] finiteFormula ∧ (∃ c, E c s) ∧ ∀ c, E c s → E c carrier)
    (disjoint : ∀ x y xs ys c, E x b → E y b →
      EdgeSpec E allocation x xs → EdgeSpec E allocation y ys → E c xs → E c ys → x = y) :
    ∃ pullback, Realize E ![pullback, a] (functionOn 0 1) ∧
      (∀ x s, E x a → EdgeSpec E pullback x s →
        Realize E ![s] finiteFormula ∧ (∃ c, E c s) ∧ ∀ c, E c s → E c carrier) ∧
      ∀ x y xs ys c, E x a → E y a → EdgeSpec E pullback x xs → EdgeSpec E pullback y ys →
        E c xs → E c ys → x = y := by
  have fi := (realize_injection E ![f, a, b] 0 1 2).mp inject
  obtain ⟨range, rangeSpec⟩ := exists_image E model allocationOn (fun x hx => hx)
  have allocationMap : Realize E ![allocation, b, range] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![allocation, b, range] 0 1 2).mpr
      ⟨allocationOn, fun x y hx edge => (rangeSpec y).mpr ⟨x, hx, edge⟩⟩
  obtain ⟨pullback, composed, edgeSpec⟩ := exists_composition E model fi.1 allocationMap
  have on := ((realize_mapsTo E ![pullback, a, range] 0 1 2).mp composed).1
  have fMap := (realize_mapsTo E ![f, a, b] 0 1 2).mp fi.1
  refine ⟨pullback, on, ?_, ?_⟩
  · intro x s hx edge
    obtain ⟨_, y, fy, ay⟩ := (edgeSpec x s).mp edge
    exact properties y s (fMap.2 x y hx fy) ay
  · intro x y xs ys c hx hy ex ey cx cy
    obtain ⟨_, u, fu, au⟩ := (edgeSpec x xs).mp ex
    obtain ⟨_, v, fv, av⟩ := (edgeSpec y ys).mp ey
    have eq := disjoint u v xs ys c (fMap.2 x u hx fu) (fMap.2 y v hy fv) au av cx cy
    exact fi.2 x y u hx hy fu (eq.symm ▸ fv)

/-- A coded copy of `characters × omega` removes the absorption hypothesis:
the resulting allocation pulls back to the original character set. -/
theorem bases_allocate_of_coded_padding (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one w characters padded codes indices f : M}
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (hw : Realize E ![w] (omega 0))
    (paddedCart : Realize E ![padded, characters, w] (cartesian 0 1 2))
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (codesSub : ∀ code, E code codes → ∀ i, E i code → E i indices)
    (codeInj : Realize E ![f, padded, codes] (injection 0 1 2))
    (codeSurj : Realize E ![f, padded, codes] (surjection 0 1 2)) :
    ∃ basis allocation, Realize E ![allocation, characters] (functionOn 0 1) ∧
      (∀ c set, E c characters → EdgeSpec E allocation c set →
        Realize E ![set] finiteFormula ∧ (∃ b, E b set) ∧ ∀ b, E b set → E b basis) ∧
      ∀ a b as bs x, E a characters → E b characters →
        EdgeSpec E allocation a as → EdgeSpec E allocation b bs → E x as → E x bs → a = b := by
  have absorption (otherW target : M) (otherOmega : Realize E ![otherW] (omega 0))
      (targetCart : Realize E ![target, codes, otherW] (cartesian 0 1 2)) : Injects E target codes := by
    have sameW := omega_unique E model otherOmega hw
    subst otherW
    obtain ⟨outer, outerCart⟩ := exists_cartesian E model padded w
    have absorbsPadded := omegaProduct_absorbs_omega E model hw paddedCart outerCart
    exact absorption_of_bijection E model codeInj codeSurj outerCart targetCart absorbsPadded
  obtain ⟨basis, allocation, allocOn, props, disjoint⟩ :=
    bases_allocate_of_character_absorption E model field bases ordinalIndices codesSub absorption
  obtain ⟨zero, zeroIn, _⟩ := ((realize_omega E ![w] 0).mp hw).1.1
  obtain ⟨swapped, swappedCart⟩ := exists_cartesian E model w characters
  have intoPadded : Injects E characters padded :=
    injects_trans E model (InternalHartogsInitial.injects_right_factor E model swappedCart zeroIn)
      (product_injects_swapped E model swappedCart paddedCart)
  obtain ⟨g, gInj⟩ := injects_trans E model intoPadded ⟨f, codeInj⟩
  obtain ⟨pulled, pulledOn, pulledProps, pulledDisjoint⟩ :=
    allocation_pullback E model gInj allocOn props disjoint
  exact ⟨basis, pulled, pulledOn, pulledProps, pulledDisjoint⟩







end OAI.PartitionConsistency.InternalProductAssociativity

end

/- InternalPaddedCharacterCodes · Frederico Cançado, CC BY 4.0. -/
section

/-! Coding an omega-padded family of ordinal subsets by ordinal subsets. -/

namespace OAI.PartitionConsistency.InternalPaddedCharacterCodes

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalOrdinalOrder InternalOrdinalBounds InternalOmegaBounds
open InternalPowerSets InternalCardinalMinima InternalEmbeddingOrdinals InternalLeastCodes
open InternalFixedFieldBasis InternalProductAssociativity

variable {M : Type*} (E : M → M → Prop)

def taggedMember {n : ℕ} (a number zero one element : Fin n) : Formula n :=
  rename ![a, number, zero, one, element] (.ex (.ex ((orderedPair 4 5 6).conj
    (((Formula.equal 6 2).conj (Formula.mem 5 0)).disj
      ((Formula.equal 6 3).conj (Formula.equal 5 1))))))

private theorem realize_taggedMember {n : ℕ} (v : Fin n → M) (a number zero one element : Fin n) :
    Realize E v (taggedMember a number zero one element) ↔
      ∃ x tag, OrderedPairSpec E (v element) x tag ∧
        ((tag = v zero ∧ E x (v a)) ∨ (tag = v one ∧ x = v number)) := by
  simp [taggedMember, Realize, realize_orderedPair, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def pairCode : Formula 5 := .ex (.ex ((orderedPair 3 5 6).conj
  (.all ((Formula.mem 7 4).iff ((Formula.mem 7 0).conj (taggedMember 5 6 1 2 7))))))

private theorem realize_pairCode (columns zero one pair code : M) :
    Realize E (Fin.snoc (Fin.snoc ![columns, zero, one] pair) code) pairCode ↔
      ∃ a number, OrderedPairSpec E pair a number ∧ ∀ element,
        E element code ↔ E element columns ∧ ∃ x tag, OrderedPairSpec E element x tag ∧
          ((tag = zero ∧ E x a) ∨ (tag = one ∧ x = number)) := by
  simp only [pairCode, Realize, realize_orderedPair, realize_taggedMember,
    Fin.snoc, Fin.castLT]
  constructor
  · rintro ⟨a, n, pairSpec, spec⟩
    exact ⟨a, n, pairSpec, fun z => ⟨(spec z).1, fun ⟨h, x, tag, pair, value⟩ => (spec z).2 ⟨h, x, tag, pair, value⟩⟩⟩
  · rintro ⟨a, n, pairSpec, spec⟩
    exact ⟨a, n, pairSpec, fun z => ⟨(spec z).mp, (spec z).mpr⟩⟩

/-- Every padded pair has a unique finite-tag code inside the supplied column
space; the input subsets need not themselves be finite. -/
theorem exists_paddedPairCodeGraph (model : Models E ZF)
    {characters w padded indices base columns zero one : M}
    (paddedCart : Realize E ![padded, characters, w] (cartesian 0 1 2))
    (columnsCart : Realize E ![columns, base, base] (cartesian 0 1 2))
    (charactersSub : ∀ a, E a characters → ∀ x, E x a → E x indices)
    (indicesSub : ∀ x, E x indices → E x base) (omegaSub : ∀ x, E x w → E x base)
    (zeroIn : E zero base) (oneIn : E one base) (distinct : zero ≠ one) :
    ∃ codePower graph, PowerSetSpec E columns codePower ∧
      Realize E ![graph, padded, codePower] (injection 0 1 2) := by
  obtain ⟨codePower, power⟩ := exists_powerSet E model columns
  let φ : Formula 5 := taggedMember 0 1 2 3 4
  have tagged (a number z : M) : Realize E (Fin.snoc ![a, number, zero, one] z) φ ↔
      ∃ x tag, OrderedPairSpec E z x tag ∧
        ((tag = zero ∧ E x a) ∨ (tag = one ∧ x = number)) :=
    realize_taggedMember E _ 0 1 2 3 4
  have total (pair : M) (hp : E pair padded) :
      ∃! code, Realize E (Fin.snoc (Fin.snoc ![columns, zero, one] pair) code) pairCode := by
    obtain ⟨a, number, _, _, pairSpec⟩ := ((realize_cartesian E ![padded, characters, w] 0 1 2).mp paddedCart pair).mp hp
    obtain ⟨code, sep⟩ := (realize_separation E φ).mp (model _ (IsZFAxiom.separation φ)) ![a, number, zero, one] columns
    have codeSpec (z : M) : E z code ↔ E z columns ∧ ∃ x tag, OrderedPairSpec E z x tag ∧
        ((tag = zero ∧ E x a) ∨ (tag = one ∧ x = number)) :=
      (sep z).trans (and_congr_right fun _ => tagged a number z)
    refine ⟨code, (realize_pairCode E columns zero one pair code).mpr ⟨a, number, pairSpec, codeSpec⟩, ?_⟩
    intro other h
    obtain ⟨b, m, otherPair, otherSpec⟩ := (realize_pairCode E columns zero one pair other).mp h
    obtain ⟨ea, en⟩ := orderedPair_injective E otherPair pairSpec
    subst b; subst m
    exact model_extensionality E model fun z => (otherSpec z).trans (codeSpec z).symm
  obtain ⟨graph, on, edges⟩ := exists_functionGraph E model pairCode ![columns, zero, one] padded total
  have codeSpec (pair code : M) (edge : EdgeSpec E graph pair code) : E pair padded ∧
      ∃ a number, OrderedPairSpec E pair a number ∧ ∀ element,
        E element code ↔ E element columns ∧ ∃ x tag, OrderedPairSpec E element x tag ∧
          ((tag = zero ∧ E x a) ∨ (tag = one ∧ x = number)) :=
    ((edges pair code).mp ((realize_edge E ![graph, pair, code] 0 1 2).mpr edge)).imp_right
      ((realize_pairCode E columns zero one pair code).mp)
  have into : Realize E ![graph, padded, codePower] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![graph, padded, codePower] 0 1 2).mpr ⟨on, ?_⟩
    intro pair code hp edge
    obtain ⟨_, a, n, _, spec⟩ := codeSpec pair code edge
    exact (power code).mpr fun z hz => ((spec z).mp hz).1
  refine ⟨codePower, graph, power, (realize_injection E ![graph, padded, codePower] 0 1 2).mpr ⟨into, ?_⟩⟩
  intro p q code hp hq ep eq
  obtain ⟨_, a, n, pp, sp⟩ := codeSpec p code ep
  obtain ⟨_, b, m, qp, sq⟩ := codeSpec q code eq
  obtain ⟨a', n', ha, hn, pp'⟩ := ((realize_cartesian E ![padded, characters, w] 0 1 2).mp paddedCart p).mp hp
  obtain ⟨b', m', hb, hm, qp'⟩ := ((realize_cartesian E ![padded, characters, w] 0 1 2).mp paddedCart q).mp hq
  obtain ⟨ea, en⟩ := orderedPair_injective E pp' pp
  obtain ⟨eb, em⟩ := orderedPair_injective E qp' qp
  subst a'; subst n'; subst b'; subst m'
  have tagColumn (x tag : M) (hx : E x base) (ht : E tag base) :
      ∃ z, OrderedPairSpec E z x tag ∧ E z columns := by
    obtain ⟨z, hz⟩ := orderedPair_exists E model x tag
    exact ⟨z, hz, ((realize_cartesian E ![columns, base, base] 0 1 2).mp columnsCart z).mpr ⟨x, tag, hx, ht, hz⟩⟩
  have sameN : n = m := by
    obtain ⟨z, zp, zIn⟩ := tagColumn n one (omegaSub n hn) oneIn
    have zCode := (sp z).mpr ⟨zIn, n, one, zp, .inr ⟨rfl, rfl⟩⟩
    obtain ⟨_, x, tag, other, branch⟩ := (sq z).mp zCode
    obtain ⟨ex, et⟩ := orderedPair_injective E other zp
    rcases branch with ⟨tagZero, _⟩ | ⟨_, xEq⟩
    · exact (distinct (tagZero.symm.trans et)).elim
    · exact ex.symm.trans xEq
  have sameA : a = b := by
    apply model_extensionality E model
    intro x
    constructor
    · intro hx
      obtain ⟨z, zp, zIn⟩ := tagColumn x zero (indicesSub x (charactersSub a ha x hx)) zeroIn
      have zCode := (sp z).mpr ⟨zIn, x, zero, zp, .inl ⟨rfl, hx⟩⟩
      obtain ⟨_, y, tag, other, branch⟩ := (sq z).mp zCode
      obtain ⟨ey, et⟩ := orderedPair_injective E other zp
      rcases branch with ⟨_, hy⟩ | ⟨tagOne, _⟩
      · exact ey ▸ hy
      · exact (distinct (et.symm.trans tagOne)).elim
    · intro hx
      obtain ⟨z, zp, zIn⟩ := tagColumn x zero (indicesSub x (charactersSub b hb x hx)) zeroIn
      have zCode := (sq z).mpr ⟨zIn, x, zero, zp, .inl ⟨rfl, hx⟩⟩
      obtain ⟨_, y, tag, other, branch⟩ := (sp z).mp zCode
      obtain ⟨ey, et⟩ := orderedPair_injective E other zp
      rcases branch with ⟨_, hy⟩ | ⟨tagOne, _⟩
      · exact ey ▸ hy
      · exact (distinct (et.symm.trans tagOne)).elim
  subst b; subst m
  exact orderedPair_unique E model pp qp

/-- The omega-padded family of subsets of an ordinal has a bijective copy
whose members are subsets of one internally constructed ordinal. -/
theorem exists_ordinalCodedPadding (model : Models E ZF)
    {characters w padded indices : M}
    (hw : Realize E ![w] (omega 0))
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ a, E a characters → ∀ x, E x a → E x indices)
    (paddedCart : Realize E ![padded, characters, w] (cartesian 0 1 2)) :
    ∃ codeOrdinal codes f, Realize E ![codeOrdinal] (ordinal 0) ∧
      (∀ code, E code codes → ∀ x, E x code → E x codeOrdinal) ∧
      Realize E ![f, padded, codes] (injection 0 1 2) ∧
      Realize E ![f, padded, codes] (surjection 0 1 2) := by
  have ordinalW := omega_is_ordinal E model hw
  obtain ⟨family, familySpec⟩ := unorderedPair_exists E model indices w
  obtain ⟨base, ordinalBase, cover⟩ := exists_ordinalCover E model (s := family) (by
    intro x hx
    rcases (familySpec x).mp hx with eq | eq
    · exact eq.symm ▸ ordinalIndices
    · exact eq.symm ▸ ordinalW)
  have indicesIn : E indices base := cover indices ((familySpec indices).mpr (.inl rfl))
  have wIn : E w base := cover w ((familySpec w).mpr (.inr rfl))
  have indicesSub (x : M) (hx : E x indices) : E x base := ordinal_transitive E ordinalBase indicesIn hx
  have omegaSub (x : M) (hx : E x w) : E x base := ordinal_transitive E ordinalBase wIn hx
  obtain ⟨zero, zeroIn, zeroEmpty⟩ := ((realize_omega E ![w] 0).mp hw).1.1
  obtain ⟨one, oneIn, oneSpec⟩ := ((realize_omega E ![w] 0).mp hw).1.2 zero zeroIn
  have distinct : zero ≠ one := by
    intro eq
    exact zeroEmpty zero (eq.symm ▸ (oneSpec zero).mpr (.inr rfl))
  obtain ⟨columns, columnsCart⟩ := exists_cartesian E model base base
  obtain ⟨columnPower, codeGraph, columnPowerSpec, codeInjection⟩ :=
    exists_paddedPairCodeGraph E model paddedCart columnsCart charactersSub indicesSub omegaSub
      (omegaSub zero zeroIn) (omegaSub one oneIn) distinct
  have columnWO := wellorderable_ordinalProduct E model ordinalBase ordinalBase columnsCart
  obtain ⟨codeOrdinal, ordinalSpec, embedding, embeddingInj⟩ :=
    (realize_wellorderable E ![columns] 0).mp columnWO
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model codeOrdinal
  obtain ⟨lift, liftInj, _⟩ := powerSet_imageInjection E model columnPowerSpec powerSpec embeddingInj
  obtain ⟨g, gInj⟩ := injects_trans E model ⟨codeGraph, codeInjection⟩ ⟨lift, liftInj⟩
  have gi := (realize_injection E ![g, padded, power] 0 1 2).mp gInj
  have gm := (realize_mapsTo E ![g, padded, power] 0 1 2).mp gi.1
  obtain ⟨codes, codesSpec⟩ := exists_image E model gm.1 (fun x hx => hx)
  have into : Realize E ![g, padded, codes] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![g, padded, codes] 0 1 2).mpr
      ⟨gm.1, fun x y hx edge => (codesSpec y).mpr ⟨x, hx, edge⟩⟩
  have gCodesInj : Realize E ![g, padded, codes] (injection 0 1 2) :=
    (realize_injection E ![g, padded, codes] 0 1 2).mpr ⟨into, gi.2⟩
  have gCodesSurj : Realize E ![g, padded, codes] (surjection 0 1 2) :=
    (realize_surjection E ![g, padded, codes] 0 1 2).mpr ⟨into, fun y hy => (codesSpec y).mp hy⟩
  refine ⟨codeOrdinal, codes, g, ordinalSpec, ?_, gCodesInj, gCodesSurj⟩
  intro code hc x hx
  obtain ⟨p, hp, edge⟩ := (codesSpec code).mp hc
  exact (powerSpec code).mp (gm.2 p code hp edge) x hx

/-- The encoded field-basis hypothesis yields finite disjoint nonempty
allocations for every internal family of subsets of an ordinal. -/
theorem bases_allocate_ordinalCharacters (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one indices characters : M}
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ c, E c characters → ∀ i, E i c → E i indices) :
    ∃ basis allocation, Realize E ![allocation, characters] (functionOn 0 1) ∧
      (∀ c set, E c characters → EdgeSpec E allocation c set →
        Realize E ![set] finiteFormula ∧ (∃ b, E b set) ∧ ∀ b, E b set → E b basis) ∧
      ∀ a b as bs x, E a characters → E b characters →
        EdgeSpec E allocation a as → EdgeSpec E allocation b bs → E x as → E x bs → a = b := by
  obtain ⟨w, wInductive, least⟩ := exists_omega E model
  have hw := (realize_omega E ![w] 0).mpr ⟨wInductive, least⟩
  obtain ⟨padded, paddedCart⟩ := exists_cartesian E model characters w
  obtain ⟨ordinal, codes, f, ordinalSpec, codesSub, codeInj, codeSurj⟩ :=
    exists_ordinalCodedPadding E model hw ordinalIndices charactersSub paddedCart
  exact bases_allocate_of_coded_padding E model field bases hw paddedCart ordinalSpec codesSub codeInj codeSurj





end OAI.PartitionConsistency.InternalPaddedCharacterCodes

end

/- InternalFunctionVectorSpaceSpecs · Frederico Cançado, CC BY 4.0. -/
section

/-! Vector-space constructions retaining their pointwise specifications. -/

namespace OAI.PartitionConsistency.InternalFunctionVectorSpaceSpecs

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalGroupTable InternalPointwiseLaws
open InternalPointwiseInverses InternalPointwiseOperations InternalScalarActions
open InternalScalarActionLaws InternalFunctionVectorSpace InternalProductVectorSpace

variable {M : Type*} (E : M → M → Prop)

theorem exists_finiteSupportVectorSpaceWithSpecs (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one : M}
    (scalar : ScalarLaws E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) ∧
      (∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = zero) ∧
      PointwiseSpec E domain scalars vectors add addOp ∧
      ActionSpec E domain scalars vectors mul action := by
  obtain ⟨vectors, square, addOp, z, addGroup, finite, zValues, addSpec⟩ :=
    exists_finiteSupportGroup E model scalar.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalar.addGroup.2.1)
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp addGroup.2.1)
  obtain ⟨product, action, cart, maps, actionValues⟩ :=
    exists_finiteSupportAction E model scalar.addGroup.1 scalarCart scalar.mulMap scalar.zeroAbsorbs finite
  have actionSpec : ActionSpec E domain scalars vectors mul action :=
    ⟨fun f hf => ((finite f).mp hf).1, actionValues⟩
  refine ⟨vectors, square, addOp, z, product, action, ?_, finite, zValues, addSpec, actionSpec⟩
  refine ⟨addGroup, ?_, cart, maps, ?_, ?_, ?_, ?_⟩
  · exact fun f g l r hf hg hl hr =>
      pointwise_comm E model addCart addGroup.2.2.1 addSpec scalar.addComm hf hg hl hr
  · exact fun a b ab f bf l r ha hb hab hf hs hbf hl hr =>
      action_assoc E model cart maps actionSpec scalar.mulAssoc ha hb hab hf hs hbf hl hr
  · exact fun f r hf hr =>
      action_identity E model scalarCart scalar.mulMap cart maps actionSpec scalar.oneIn scalar.mulUnit hf hr
  · exact fun a f g fg af ag l r ha hf hg hfg haf hag hl hr =>
      action_distributes_vector_add E model cart maps addCart addGroup.2.2.1
        actionSpec addSpec scalar.vectorDistrib ha hf hg hfg haf hag hl hr
  · exact fun a b ab f af bf l r ha hb hab hf hs haf hbf hl hr =>
      action_distributes_scalar_add E model cart maps addCart addGroup.2.2.1
        actionSpec addSpec scalar.scalarDistrib ha hb hab hf hs haf hbf hl hr

theorem exists_productVectorSpaceWithZeroSpec (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one : M}
    (scalar : ScalarLaws E scalars scalarSquare add mul zero one) :
    ∃ vectors square addOp z product action,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      (∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = zero) ∧
      PointwiseSpec E domain scalars vectors add addOp ∧
      ActionSpec E domain scalars vectors mul action := by
  obtain ⟨vectors, square, addOp, z, addGroup, full, zValues, addSpec⟩ :=
    exists_productGroup E model (domain := domain) scalar.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalar.addGroup.2.1)
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp addGroup.2.1)
  obtain ⟨product, action, cart, maps, actionValues⟩ :=
    exists_functionAction E model scalarCart scalar.mulMap full
  have actionSpec : ActionSpec E domain scalars vectors mul action :=
    ⟨fun f hf => (full f).mp hf, actionValues⟩
  refine ⟨vectors, square, addOp, z, product, action, ?_, full, zValues, addSpec, actionSpec⟩
  refine ⟨addGroup, ?_, cart, maps, ?_, ?_, ?_, ?_⟩
  · exact fun f g l r hf hg hl hr =>
      pointwise_comm E model addCart addGroup.2.2.1 addSpec scalar.addComm hf hg hl hr
  · exact fun a b ab f bf l r ha hb hab hf hs hbf hl hr =>
      action_assoc E model cart maps actionSpec scalar.mulAssoc ha hb hab hf hs hbf hl hr
  · exact fun f r hf hr =>
      action_identity E model scalarCart scalar.mulMap cart maps actionSpec scalar.oneIn scalar.mulUnit hf hr
  · exact fun a f g fg af ag l r ha hf hg hfg haf hag hl hr =>
      action_distributes_vector_add E model cart maps addCart addGroup.2.2.1
        actionSpec addSpec scalar.vectorDistrib ha hf hg hfg haf hag hl hr
  · exact fun a b ab f af bf l r ha hb hab hf hs haf hbf hl hr =>
      action_distributes_scalar_add E model cart maps addCart addGroup.2.2.1
        actionSpec addSpec scalar.scalarDistrib ha hb hab hf hs haf hbf hl hr





end OAI.PartitionConsistency.InternalFunctionVectorSpaceSpecs

end

/- InternalBlockIndicators · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Indicator vectors of allocated blocks

Replacement constructs the 0–1 indicator of every block in a supplied internal
family. Nonempty pairwise disjoint blocks give an injective family of
finitely supported vectors without choosing a point from each block.
-/

namespace OAI.PartitionConsistency.InternalBlockIndicators

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

def indicatorValue : Formula 5 :=
  ((Formula.mem 3 0).conj (Formula.equal 4 2)).disj
    (((Formula.mem 3 0).neg).conj (Formula.equal 4 1))

private theorem realize_indicatorValue (set zero one x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![set, zero, one] x) y) indicatorValue ↔
      (E x set ∧ y = one) ∨ (¬ E x set ∧ y = zero) := by
  simp only [indicatorValue, Realize]
  rfl

def IndicatorSpec (domain zero one selected vector : M) : Prop :=
  Realize E ![vector, domain] (functionOn 0 1) ∧
  ∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
    ((E x selected ∧ y = one) ∨ (¬ E x selected ∧ y = zero))

def indicatorSpec : Formula 5 := (functionOn 4 0).conj
  (.all (.all ((edge 4 5 6).iff ((Formula.mem 5 0).conj
    (rename ![3, 1, 2, 5, 6] indicatorValue)))))

theorem realize_indicatorSpec (domain zero one selected vector : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, zero, one] selected) vector) indicatorSpec ↔
      IndicatorSpec E domain zero one selected vector := by
  simp [indicatorSpec, indicatorValue, IndicatorSpec, Realize, realize_functionOn, realize_edge,
    Fin.snoc, Fin.castLT, Fin.castPred]
  intro _ _
  constructor
  · intro h x y
    refine ⟨(h x y).1, ?_⟩
    rintro ⟨hx, out⟩
    exact (h x y).2 hx out
  · intro h x y
    exact ⟨(h x y).mp, fun hx out => (h x y).mpr ⟨hx, out⟩⟩

/-- The indicator of a supplied internal subset exists as an internal
function into the scalars. -/
theorem exists_indicator (model : Models E ZF) {domain scalars zero one selected : M}
    (zeroIn : E zero scalars) (oneIn : E one scalars) :
    ∃ vector, Realize E ![vector, domain, scalars] (mapsTo 0 1 2) ∧
      IndicatorSpec E domain zero one selected vector := by
  classical
  have total (x : M) (_ : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![selected, zero, one] x) y) indicatorValue := by
    by_cases hx : E x selected
    · exact ⟨one, (realize_indicatorValue E selected zero one x one).mpr (.inl ⟨hx, rfl⟩),
        fun y hy => ((realize_indicatorValue E selected zero one x y).mp hy).elim And.right
          (fun h => (h.1 hx).elim)⟩
    · exact ⟨zero, (realize_indicatorValue E selected zero one x zero).mpr (.inr ⟨hx, rfl⟩),
        fun y hy => ((realize_indicatorValue E selected zero one x y).mp hy).elim
          (fun h => (hx h.1).elim) And.right⟩
  obtain ⟨vector, graph, edges⟩ := exists_functionGraph E model indicatorValue ![selected, zero, one] domain total
  have value (x y : M) : EdgeSpec E vector x y ↔ E x domain ∧
      ((E x selected ∧ y = one) ∨ (¬ E x selected ∧ y = zero)) := by
    simpa using (realize_edge E ![vector, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_indicatorValue E selected zero one x y))
  have maps : Realize E ![vector, domain, scalars] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mpr ⟨graph, ?_⟩
    intro x y _ edge
    rcases ((value x y).mp edge).2 with ⟨_, eq⟩ | ⟨_, eq⟩
    · exact eq.symm ▸ oneIn
    · exact eq.symm ▸ zeroIn
  exact ⟨vector, maps, graph, value⟩

def blockIndicator : Formula 6 :=
  .ex ((edge 3 4 6).conj (rename ![0, 1, 2, 6, 5] indicatorSpec))

private theorem realize_blockIndicator (domain zero one blocks index vector : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, zero, one, blocks] index) vector) blockIndicator ↔
      ∃ selected, EdgeSpec E blocks index selected ∧ IndicatorSpec E domain zero one selected vector := by
  have env (selected : M) : Fin.snoc (Fin.snoc (Fin.snoc ![domain, zero, one, blocks] index) vector) selected ∘
      ![0, 1, 2, 6, 5] = Fin.snoc (Fin.snoc ![domain, zero, one] selected) vector := by
    funext i; fin_cases i <;> rfl
  simp only [blockIndicator, Realize, realize_edge, realize_rename, env, realize_indicatorSpec]
  simp [Fin.snoc, Fin.castLT, Fin.castPred]

/-- A disjoint family of nonempty finite blocks has an injective internal
family of indicators in the finitely supported function space. -/
theorem exists_blockIndicatorInjection (model : Models E ZF)
    {indices domain scalars zero one blocks vectors : M}
    (zeroIn : E zero scalars) (oneIn : E one scalars) (distinct : one ≠ zero)
    (blockGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blockSub : ∀ i set, E i indices → EdgeSpec E blocks i set → ∀ c, E c set → E c domain)
    (blockFinite : ∀ i set, E i indices → EdgeSpec E blocks i set → Realize E ![set] finiteFormula)
    (blockNonempty : ∀ i set, E i indices → EdgeSpec E blocks i set → ∃ c, E c set)
    (disjoint : ∀ i j si sj c, E i indices → E j indices → EdgeSpec E blocks i si →
      EdgeSpec E blocks j sj → E c si → E c sj → i = j)
    (finiteSpace : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) :
    ∃ indicators, Realize E ![indicators, indices, vectors] (injection 0 1 2) ∧
      ∀ i vector, EdgeSpec E indicators i vector ↔ E i indices ∧
        ∃ selected, EdgeSpec E blocks i selected ∧ IndicatorSpec E domain zero one selected vector := by
  have blockValues := ((realize_functionOn E ![blocks, indices] 0 1).mp blockGraph).2
  have total (i : M) (hi : E i indices) : ∃! vector,
      Realize E (Fin.snoc (Fin.snoc ![domain, zero, one, blocks] i) vector) blockIndicator := by
    obtain ⟨set, edge, uniqueSet⟩ := blockValues i hi
    obtain ⟨vector, _, indicator⟩ := exists_indicator E model zeroIn oneIn (selected := set) (domain := domain)
    refine ⟨vector, (realize_blockIndicator E domain zero one blocks i vector).mpr ⟨set, edge, indicator⟩, ?_⟩
    intro other ho
    obtain ⟨otherSet, otherEdge, otherIndicator⟩ := (realize_blockIndicator E domain zero one blocks i other).mp ho
    have same := (uniqueSet otherSet otherEdge).trans (uniqueSet set edge).symm
    subst otherSet
    exact graph_eq_of_edges E model otherIndicator.1 indicator.1 (fun x y => (otherIndicator.2 x y).trans (indicator.2 x y).symm)
  obtain ⟨indicators, graph, edges⟩ := exists_functionGraph E model blockIndicator ![domain, zero, one, blocks] indices total
  have spec (i vector : M) : EdgeSpec E indicators i vector ↔ E i indices ∧
      ∃ selected, EdgeSpec E blocks i selected ∧ IndicatorSpec E domain zero one selected vector := by
    simpa using (realize_edge E ![indicators, i, vector] 0 1 2).symm.trans
      ((edges i vector).trans (and_congr_right fun _ => realize_blockIndicator E domain zero one blocks i vector))
  have maps : Realize E ![indicators, indices, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![indicators, indices, vectors] 0 1 2).mpr ⟨graph, ?_⟩
    intro i vector hi edge
    obtain ⟨_, set, setEdge, indicator⟩ := (spec i vector).mp edge
    have scalarMap : Realize E ![vector, domain, scalars] (mapsTo 0 1 2) := by
      refine (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mpr ⟨indicator.1, ?_⟩
      intro x y _ val
      rcases ((indicator.2 x y).mp val).2 with ⟨_, eq⟩ | ⟨_, eq⟩
      · exact eq.symm ▸ oneIn
      · exact eq.symm ▸ zeroIn
    refine (finiteSpace vector).mpr ⟨scalarMap, set, blockFinite i set hi setEdge, ?_⟩
    intro x
    constructor
    · intro hx
      exact ⟨blockSub i set hi setEdge x hx, one,
        (indicator.2 x one).mpr ⟨blockSub i set hi setEdge x hx, .inl ⟨hx, rfl⟩⟩, distinct⟩
    · rintro ⟨_, y, val, nonzero⟩
      rcases ((indicator.2 x y).mp val).2 with ⟨hx, _⟩ | ⟨_, eq⟩
      · exact hx
      · exact (nonzero eq).elim
  refine ⟨indicators, (realize_injection E ![indicators, indices, vectors] 0 1 2).mpr ⟨maps, ?_⟩, spec⟩
  intro i j vector hi hj ei ej
  obtain ⟨_, si, esi, vi⟩ := (spec i vector).mp ei
  obtain ⟨_, sj, esj, vj⟩ := (spec j vector).mp ej
  obtain ⟨c, hc⟩ := blockNonempty i si hi esi
  have val := (vi.2 c one).mpr ⟨blockSub i si hi esi c hc, .inl ⟨hc, rfl⟩⟩
  have cj : E c sj := by
    rcases ((vj.2 c one).mp val).2 with ⟨h, _⟩ | ⟨_, eq⟩
    · exact h
    · exact (distinct eq).elim
  exact disjoint i j si sj c hi hj esi esj hc cj

end OAI.PartitionConsistency.InternalBlockIndicators

end

/- InternalCoordinateBlockFold · Frederico Cançado, CC BY 4.0. -/
section

/-! Coordinate-unit folds over finite blocks give their indicator functions. -/

namespace OAI.PartitionConsistency.InternalCoordinateBlockFold

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionSpaces
open InternalPointwiseLaws InternalPointwiseOperations InternalCoordinateEvaluation InternalBlockIndicators InternalPrefixTracker
open InternalFiniteIndexedFold InternalAlignedWordFolds InternalAdditiveFunctional InternalOneHotFold InternalZeroWordFold

variable {M : Type*} (E : M → M → Prop)

/-- Evaluation at a coordinate is additive for a pointwise internal sum. -/
theorem coordinateEvaluation_additive (model : Models E ZF)
    {domain scalars scalarSquare add zero vectors vectorAdd target evaluation : M}
    (targetIn : E target domain) (scalarGroup : GroupTable E scalars scalarSquare add zero)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (evalMap : Realize E ![evaluation, vectors, scalars] (mapsTo 0 1 2))
    (evalEdges : ∀ v a, EdgeSpec E evaluation v a ↔ E v vectors ∧ EdgeSpec E v target a) :
    AdditiveFunctional E vectors scalars vectorAdd add evaluation := by
  refine ⟨evalMap, ?_⟩
  intro f g fg a b c sum hf hg fgStep fa gb fgc sumStep
  have eval := (realize_mapsTo E ![evaluation, vectors, scalars] 0 1 2).mp evalMap
  have fa' := ((evalEdges f a).mp fa).2
  have gb' := ((evalEdges g b).mp gb).2
  have fgc' := ((evalEdges fg c).mp fgc).2
  have actual := pointwise_value E pointwise hf hg fgStep targetIn fa' gb' fgc'
  have cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have aIn := eval.2 f a hf fa
  have bIn := eval.2 g b hg gb
  have cIn := eval.2 fg c ((evalEdges fg c).mp fgc).1 fgc
  have sumIn : E sum scalars := by
    obtain ⟨pair, pairSpec, pairEdge⟩ := sumStep
    have pairIn := ((realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mp cart pair).mpr
      ⟨a, b, aIn, bIn, pairSpec⟩
    exact ((realize_mapsTo E ![add, scalarSquare, scalars] 0 1 2).mp scalarGroup.2.2.1).2 pair sum pairIn pairEdge
  obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart scalarGroup.2.2.1 aIn bIn
  exact (unique c ⟨cIn, actual⟩).trans (unique sum ⟨sumIn, sumStep⟩).symm

/-- A finite sum of distinct coordinate units is the indicator of its index
set. It is independent of the enumeration used to construct the fold. -/
theorem coordinateBlockFold_is_indicator (model : Models E ZF)
    {w domain block scalars scalarSquare add zero one vectors vectorSquare vectorAdd zeroVector units result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (scalarGroup : GroupTable E scalars scalarSquare add zero)
    (oneIn : E one scalars) (vectorGroup : GroupTable E vectors vectorSquare vectorAdd zeroVector)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (subset : ∀ c, E c block → E c domain)
    (unitValues : ∀ c unit, EdgeSpec E units c unit → ∀ target a,
      EdgeSpec E unit target a ↔ E target domain ∧
        ((target = c ∧ a = one) ∨ (target ≠ c ∧ a = zero)))
    (fold : FiniteIndexedFold E w vectors vectorAdd zeroVector block units result) :
    IndicatorSpec E domain zero one block result := by
  classical
  have resultIn : E result vectors := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, wordFold⟩ := fold
    exact wordFold_result_mem E wordFold
  have resultMap := (realize_mapsTo E ![result, domain, scalars] 0 1 2).mp ((full result).mp resultIn)
  have forward (target value : M) (resultEdge : EdgeSpec E result target value) :
      E target domain ∧ ((E target block ∧ value = one) ∨ (¬ E target block ∧ value = zero)) := by
    have targetIn := edge_mem_domain E resultMap.1 resultEdge
    obtain ⟨n, tags, vectorLetters, vectorCode, hn, tagInj, tagSurj, vectorMap, vectorEdges, vectorPair, vectorFold⟩ := fold
    have tagsInjDomain := injection_of_codomain_subset E tagInj subset
    obtain ⟨evaluation, evalMap, evalEdges⟩ := exists_coordinateEvaluation E model targetIn (fun f hf => (full f).mp hf)
    have evalAdditive := coordinateEvaluation_additive E model targetIn scalarGroup pointwise evalMap evalEdges
    obtain ⟨scalarLetters, scalarMap, scalarEdges⟩ := exists_composition E model vectorMap evalMap
    obtain ⟨scalarCode, scalarPair⟩ := orderedPair_exists E model n scalarLetters
    have scalarCodeSpec := (realize_wordCode E ![w, scalars, scalarCode] 0 1 2).mpr
      ⟨n, hn, scalarLetters, scalarMap, scalarPair⟩
    have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
    obtain ⟨scalarResult, ⟨_, scalarFold⟩, _⟩ :=
      existsUnique_wordFold E model omegaSpec scalarCart scalarGroup.2.2.1 scalarGroup.1 scalarCodeSpec
    have scalarFold' : WordFold E w scalars add scalars zero scalarCode scalarResult :=
      (realize_wordFold E ![w, scalars, add, scalars, zero, scalarCode, scalarResult] 0 1 2 3 4 5 6).mp scalarFold
    have vectorFunction := ((realize_mapsTo E ![vectorLetters, n, vectors] 0 1 2).mp vectorMap).1
    have aligned (i u a : M) (hi : E i n) (eu : EdgeSpec E vectorLetters i u)
        (ea : EdgeSpec E scalarLetters i a) : EdgeSpec E evaluation u a := by
      obtain ⟨_, u', eu', ev⟩ := (scalarEdges i a).mp ea
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vectorLetters, n] 0 1).mp vectorFunction).2 i hi
      have eq := (unique u' eu').trans (unique u eu).symm
      exact eq ▸ ev
    have evaluated := wordFold_operationHom E model omegaSpec vectorPair scalarPair vectorFold scalarFold'
      aligned (additiveFunctional_zero E model vectorGroup scalarGroup evalAdditive) (by
        intro x y x' y' z z' hx hy _ _ ex ey vx sx
        exact additiveFunctional_operationImage E vectorGroup evalAdditive hx hy ex ey vx sx)
    have sameValue : scalarResult = value := by
      have evResult := (evalEdges result value).mpr ⟨resultIn, resultEdge⟩
      have graph := ((realize_mapsTo E ![evaluation, vectors, scalars] 0 1 2).mp evalMap).1
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![evaluation, vectors] 0 1).mp graph).2 result resultIn
      exact (unique scalarResult evaluated).trans (unique value evResult).symm
    have letterValue (i tag a : M) (hi : E i n) (tagEdge : EdgeSpec E tags i tag)
        (scalarEdge : EdgeSpec E scalarLetters i a) :
        (tag = target → a = one) ∧ (tag ≠ target → a = zero) := by
      obtain ⟨_, unit, vectorEdge, evalEdge⟩ := (scalarEdges i a).mp scalarEdge
      obtain ⟨_, tag', tagEdge', unitEdge⟩ := (vectorEdges i unit).mp vectorEdge
      have tagGraph := ((realize_mapsTo E ![tags, n, block] 0 1 2).mp
        ((realize_injection E ![tags, n, block] 0 1 2).mp tagInj).1).1
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagGraph).2 i hi
      have tagEq := (unique tag' tagEdge').trans (unique tag tagEdge).symm
      subst tag'
      have unitAt := ((unitValues tag unit unitEdge target a).mp ((evalEdges unit a).mp evalEdge).2).2
      constructor
      · intro eq
        rcases unitAt with h | h
        · exact h.2
        · exact (h.1 eq.symm).elim
      · intro ne
        rcases unitAt with h | h
        · exact (ne h.1.symm).elim
        · exact h.2
    have computed := oneHotFold_value E model omegaSpec hn scalarGroup oneIn tagsInjDomain scalarMap scalarPair letterValue scalarFold'
    have tagRange : HasTag E tags target n ↔ E target block := by
      constructor
      · rintro ⟨i, hi, edge⟩
        exact ((realize_mapsTo E ![tags, n, block] 0 1 2).mp
          ((realize_injection E ![tags, n, block] 0 1 2).mp tagInj).1).2 i target hi edge
      · intro targetBlock
        obtain ⟨i, hi, edge⟩ := ((realize_surjection E ![tags, n, block] 0 1 2).mp tagSurj).2 target targetBlock
        exact ⟨i, hi, edge⟩
    by_cases inBlock : E target block
    · exact ⟨targetIn, .inl ⟨inBlock, sameValue.symm.trans (computed.1 (tagRange.mpr inBlock))⟩⟩
    · exact ⟨targetIn, .inr ⟨inBlock, sameValue.symm.trans (computed.2 (fun h => inBlock (tagRange.mp h)))⟩⟩
  refine ⟨resultMap.1, fun target value => ⟨forward target value, ?_⟩⟩
  rintro ⟨targetIn, wanted⟩
  obtain ⟨actual, actualEdge, _⟩ := ((realize_functionOn E ![result, domain] 0 1).mp resultMap.1).2 target targetIn
  have actualIndicator := forward target actual actualEdge
  rcases actualIndicator.2 with ⟨h, ea⟩ | ⟨h, ea⟩ <;> rcases wanted with ⟨h', ev⟩ | ⟨h', ev⟩
  · exact (ea.trans ev.symm) ▸ actualEdge
  · exact (h' h).elim
  · exact (h h').elim
  · exact (ea.trans ev.symm) ▸ actualEdge

/-- For an internally finite block, the fold of its coordinate units exists
and is its indicator, without selecting an element of the block. -/
theorem exists_coordinateBlockFold (model : Models E ZF)
    {w domain block scalars scalarSquare add zero one vectors vectorSquare vectorAdd zeroVector units : M}
    (omegaSpec : Realize E ![w] (omega 0)) (scalarGroup : GroupTable E scalars scalarSquare add zero)
    (oneIn : E one scalars) (vectorGroup : GroupTable E vectors vectorSquare vectorAdd zeroVector)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (finite : Realize E ![block] finiteFormula) (subset : ∀ c, E c block → E c domain)
    (unitsMap : Realize E ![units, domain, vectors] (mapsTo 0 1 2))
    (unitValues : ∀ c unit, EdgeSpec E units c unit → ∀ target a,
      EdgeSpec E unit target a ↔ E target domain ∧
        ((target = c ∧ a = one) ∨ (target ≠ c ∧ a = zero))) :
    ∃ restricted indicator, Realize E ![restricted, block, vectors] (mapsTo 0 1 2) ∧
      (∀ c unit, EdgeSpec E restricted c unit ↔ E c block ∧ EdgeSpec E units c unit) ∧
      IndicatorSpec E domain zero one block indicator ∧
      FiniteIndexedFold E w vectors vectorAdd zeroVector block restricted indicator := by
  have unitsInfo := (realize_mapsTo E ![units, domain, vectors] 0 1 2).mp unitsMap
  obtain ⟨restricted, graph, edges⟩ := exists_graphRestriction E model unitsInfo.1 subset
  have maps : Realize E ![restricted, block, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, block, vectors] 0 1 2).mpr
      ⟨graph, fun c unit hc edge => unitsInfo.2 c unit (subset c hc) ((edges c unit).mp edge).2⟩
  obtain ⟨indicator, _, fold⟩ := exists_finiteIndexedFold E model omegaSpec vectorGroup finite maps
  have values (c unit : M) (edge : EdgeSpec E restricted c unit) :=
    unitValues c unit ((edges c unit).mp edge).2
  exact ⟨restricted, indicator, maps, edges,
    coordinateBlockFold_is_indicator E model omegaSpec scalarGroup oneIn vectorGroup full pointwise subset values fold, fold⟩

/-- A supplied additive functional that sends the block indicator to one
induces normalized scalar weights on that block, with no point selection. -/
theorem exists_normalizedBlockWeights (model : Models E ZF)
    {w domain block scalars scalarSquare add zero one vectors vectorSquare vectorAdd zeroVector units hom : M}
    (omegaSpec : Realize E ![w] (omega 0)) (scalarGroup : GroupTable E scalars scalarSquare add zero)
    (oneIn : E one scalars) (vectorGroup : GroupTable E vectors vectorSquare vectorAdd zeroVector)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (finite : Realize E ![block] finiteFormula) (subset : ∀ c, E c block → E c domain)
    (unitsMap : Realize E ![units, domain, vectors] (mapsTo 0 1 2))
    (unitValues : ∀ c unit, EdgeSpec E units c unit → ∀ target a,
      EdgeSpec E unit target a ↔ E target domain ∧
        ((target = c ∧ a = one) ∨ (target ≠ c ∧ a = zero)))
    (functional : AdditiveFunctional E vectors scalars vectorAdd add hom)
    (indicatorOne : ∀ indicator, IndicatorSpec E domain zero one block indicator → EdgeSpec E hom indicator one) :
    ∃ restricted indicator weights, Realize E ![restricted, block, vectors] (mapsTo 0 1 2) ∧
      (∀ c unit, EdgeSpec E restricted c unit ↔ E c block ∧ EdgeSpec E units c unit) ∧
      IndicatorSpec E domain zero one block indicator ∧
      Realize E ![weights, block, scalars] (mapsTo 0 1 2) ∧
      (∀ c a, EdgeSpec E weights c a ↔ E c block ∧ ∃ unit,
        EdgeSpec E restricted c unit ∧ EdgeSpec E hom unit a) ∧
      FiniteIndexedFold E w scalars add zero block weights one := by
  obtain ⟨restricted, indicator, restrictedMap, restrictedEdges, indicatorSpec, vectorFold⟩ :=
    exists_coordinateBlockFold E model omegaSpec scalarGroup oneIn vectorGroup full pointwise finite subset unitsMap unitValues
  obtain ⟨weights, weightsMap, weightsEdges, scalarFold⟩ :=
    additiveFunctional_normalizes_fold E model omegaSpec vectorGroup scalarGroup functional restrictedMap vectorFold
      (indicatorOne indicator indicatorSpec)
  exact ⟨restricted, indicator, weights, restrictedMap, restrictedEdges, indicatorSpec, weightsMap, weightsEdges, scalarFold⟩

/-- One global weight graph, obtained by composing the coordinate-unit map
with the functional, has normalized restrictions on every supplied finite block. -/
theorem exists_globalWeights_with_normalizedBlocks (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add zero one vectors vectorSquare vectorAdd zeroVector units hom : M}
    (omegaSpec : Realize E ![w] (omega 0)) (scalarGroup : GroupTable E scalars scalarSquare add zero)
    (oneIn : E one scalars) (vectorGroup : GroupTable E vectors vectorSquare vectorAdd zeroVector)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (unitsMap : Realize E ![units, domain, vectors] (mapsTo 0 1 2))
    (unitValues : ∀ c unit, EdgeSpec E units c unit → ∀ target a,
      EdgeSpec E unit target a ↔ E target domain ∧
        ((target = c ∧ a = one) ∨ (target ≠ c ∧ a = zero)))
    (functional : AdditiveFunctional E vectors scalars vectorAdd add hom)
    (indicatorOne : ∀ i block indicator, E i indices → EdgeSpec E blocks i block →
      IndicatorSpec E domain zero one block indicator → EdgeSpec E hom indicator one) :
    ∃ weights, Realize E ![weights, domain, scalars] (mapsTo 0 1 2) ∧
      (∀ c a, EdgeSpec E weights c a ↔ E c domain ∧ ∃ unit,
        EdgeSpec E units c unit ∧ EdgeSpec E hom unit a) ∧
      ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ restricted,
        Realize E ![restricted, block] (functionOn 0 1) ∧
        (∀ c a, EdgeSpec E restricted c a ↔ E c block ∧ EdgeSpec E weights c a) ∧
        FiniteIndexedFold E w scalars add zero block restricted one := by
  obtain ⟨weights, weightsMap, weightsEdges⟩ := exists_composition E model unitsMap functional.1
  refine ⟨weights, weightsMap, weightsEdges, ?_⟩
  intro i block hi blockEdge
  have subset : ∀ c, E c block → E c domain := fun c hc => blocksSubset i block c hi blockEdge hc
  obtain ⟨restrictedUnits, indicator, localWeights, _, unitEdges, indicatorSpec,
    localMap, localEdges, normalized⟩ := exists_normalizedBlockWeights E model omegaSpec scalarGroup oneIn
      vectorGroup full pointwise (blocksFinite i block hi blockEdge) subset unitsMap unitValues functional
      (fun indicator h => indicatorOne i block indicator hi blockEdge h)
  have weightsInfo := (realize_mapsTo E ![weights, domain, scalars] 0 1 2).mp weightsMap
  obtain ⟨restricted, restrictedGraph, restrictedEdges⟩ := exists_graphRestriction E model weightsInfo.1 subset
  have localGraph := ((realize_mapsTo E ![localWeights, block, scalars] 0 1 2).mp localMap).1
  have rEdges (c a : M) : EdgeSpec E restricted c a ↔ E c block ∧ EdgeSpec E weights c a := by
    simpa using restrictedEdges c a
  have same : localWeights = restricted := graph_eq_of_edges E model localGraph restrictedGraph (by
    intro c a
    rw [localEdges c a, rEdges c a, weightsEdges c a]
    constructor
    · rintro ⟨hc, unit, hu, ha⟩
      exact ⟨hc, subset c hc, unit, ((unitEdges c unit).mp hu).2, ha⟩
    · rintro ⟨hc, _, unit, hu, ha⟩
      exact ⟨hc, unit, (unitEdges c unit).mpr ⟨hc, hu⟩, ha⟩)
  subst localWeights
  exact ⟨restricted, restrictedGraph, rEdges, normalized⟩









end OAI.PartitionConsistency.InternalCoordinateBlockFold

end

/- InternalBlockExpansion · Frederico Cançado, CC BY 4.0. -/
section

/-! Expansion of finitely supported coefficients along disjoint finite blocks. -/

namespace OAI.PartitionConsistency.InternalBlockExpansion

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteRanges InternalFiniteFamilyUnion InternalSetOperations
open InternalVectorSupports InternalFunctionSpaces InternalBlockSupport InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

def BlockOwner (indices blocks point : M) : Prop :=
  ∃ i block, E i indices ∧ EdgeSpec E blocks i block ∧ E point block

def blockOwner {n : ℕ} (indices blocks point : Fin n) : Formula n :=
  rename ![indices, blocks, point] (.ex (.ex ((mem 3 0).conj
    ((edge 1 3 4).conj (mem 2 4)))) : Formula 3)

theorem realize_blockOwner {n : ℕ} (v : Fin n → M) (indices blocks point : Fin n) :
    Realize E v (blockOwner indices blocks point) ↔ BlockOwner E (v indices) (v blocks) (v point) := by
  simp [blockOwner, BlockOwner, Realize, realize_edge, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def expansionValue : Formula 6 :=
  (.ex (.ex ((mem 6 0).conj ((edge 1 6 7).conj ((mem 4 7).conj (edge 3 6 5))))) : Formula 6).disj
    (((blockOwner 0 1 4).neg).conj (Formula.equal 5 2))

theorem realize_expansionValue (indices blocks zero source point value : M) :
    Realize E (Fin.snoc (Fin.snoc ![indices, blocks, zero, source] point) value) expansionValue ↔
      (∃ i block, E i indices ∧ EdgeSpec E blocks i block ∧ E point block ∧ EdgeSpec E source i value) ∨
      (¬ BlockOwner E indices blocks point ∧ value = zero) := by
  simp [expansionValue, Realize, realize_edge, realize_blockOwner, Fin.snoc, Fin.castPred, Fin.castLT]

def Expansion (indices blocks zero source domain result : M) : Prop :=
  Realize E ![result, domain] (functionOn 0 1) ∧
  ∀ point value, EdgeSpec E result point value ↔ E point domain ∧
    ((∃ i block, E i indices ∧ EdgeSpec E blocks i block ∧ E point block ∧ EdgeSpec E source i value) ∨
      (¬ BlockOwner E indices blocks point ∧ value = zero))

/-- Expand a coefficient function along a disjoint block family. -/
theorem exists_blockExpansion (model : Models E ZF)
    {indices blocks domain scalars zero source : M}
    (zeroIn : E zero scalars)
    (sourceMap : Realize E ![source, indices, scalars] (mapsTo 0 1 2))
    (disjoint : ∀ i j bi bj c, E i indices → E j indices → EdgeSpec E blocks i bi →
      EdgeSpec E blocks j bj → E c bi → E c bj → i = j) :
    ∃ result, Realize E ![result, domain, scalars] (mapsTo 0 1 2) ∧
      Expansion E indices blocks zero source domain result := by
  classical
  have sourceInfo := (realize_mapsTo E ![source, indices, scalars] 0 1 2).mp sourceMap
  have sourceValues := ((realize_functionOn E ![source, indices] 0 1).mp sourceInfo.1).2
  have total (point : M) (_ : E point domain) : ∃! value,
      Realize E (Fin.snoc (Fin.snoc ![indices, blocks, zero, source] point) value) expansionValue := by
    by_cases owns : BlockOwner E indices blocks point
    · obtain ⟨i, block, hi, hedge, hp⟩ := owns
      obtain ⟨a, ha, unique⟩ := sourceValues i hi
      refine ⟨a, (realize_expansionValue E indices blocks zero source point a).mpr (.inl ⟨i, block, hi, hedge, hp, ha⟩), ?_⟩
      intro b hb
      rcases (realize_expansionValue E indices blocks zero source point b).mp hb with ⟨j, other, hj, edge, hpoint, hb⟩ | ⟨none, _⟩
      · have same := disjoint j i other block point hj hi edge hedge hpoint hp
        subst j
        exact unique b hb
      · exact (none ⟨i, block, hi, hedge, hp⟩).elim
    · refine ⟨zero, (realize_expansionValue E indices blocks zero source point zero).mpr (.inr ⟨owns, rfl⟩), ?_⟩
      intro b hb
      rcases (realize_expansionValue E indices blocks zero source point b).mp hb with ⟨i, block, hi, edge, hp, _⟩ | ⟨_, eq⟩
      · exact (owns ⟨i, block, hi, edge, hp⟩).elim
      · exact eq
  obtain ⟨result, graph, edges⟩ := exists_functionGraph E model expansionValue ![indices, blocks, zero, source] domain total
  have spec (point value : M) : EdgeSpec E result point value ↔ E point domain ∧
      ((∃ i block, E i indices ∧ EdgeSpec E blocks i block ∧ E point block ∧ EdgeSpec E source i value) ∨
      (¬ BlockOwner E indices blocks point ∧ value = zero)) := by
    simpa using (realize_edge E ![result, point, value] 0 1 2).symm.trans
      ((edges point value).trans (and_congr_right fun _ => realize_expansionValue E indices blocks zero source point value))
  have maps : Realize E ![result, domain, scalars] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![result, domain, scalars] 0 1 2).mpr ⟨graph, ?_⟩
    intro point value _ edge
    rcases ((spec point value).mp edge).2 with ⟨i, _, hi, _, _, coeff⟩ | ⟨_, eq⟩
    · exact sourceInfo.2 i value hi coeff
    · exact eq.symm ▸ zeroIn
  exact ⟨result, maps, graph, spec⟩

/-- Expanding a finitely supported coefficient graph over finite blocks has
finite support. -/
theorem finiteSupport_of_expansion (model : Models E ZF)
    {indices blocks domain zero source result support : M}
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (supportFinite : Realize E ![support] finiteFormula)
    (sourceSupport : SupportSpec E indices zero source support)
    (expansion : Expansion E indices blocks zero source domain result) :
    ∃ outputSupport, Realize E ![outputSupport] finiteFormula ∧ SupportSpec E domain zero result outputSupport := by
  have sub : ∀ i, E i support → E i indices := fun i hi => ((sourceSupport i).mp hi).1
  obtain ⟨restricted, restrictedGraph, restrictedEdges⟩ := exists_graphRestriction E model blocksGraph sub
  obtain ⟨range, rangeSpec⟩ := exists_image E model restrictedGraph (fun _ h => h)
  obtain ⟨union, unionSpec⟩ := exists_union E model range
  have unionMeaning (x : M) : E x union ↔ ∃ i block,
      E i support ∧ EdgeSpec E restricted i block ∧ E x block := by
    rw [unionSpec x]
    constructor
    · rintro ⟨block, hb, hx⟩
      obtain ⟨i, hi, edge⟩ := (rangeSpec block).mp hb
      exact ⟨i, block, hi, edge, hx⟩
    · rintro ⟨i, block, hi, edge, hx⟩
      exact ⟨block, (rangeSpec block).mpr ⟨i, hi, edge⟩, hx⟩
  have unionFinite : Realize E ![union] finiteFormula :=
    finite_union_of_finite_family E model supportFinite restrictedGraph
      (fun i block hi edge => blocksFinite i block (sub i hi) ((restrictedEdges i block).mp edge).2) unionMeaning
  obtain ⟨outputSupport, outputSpec⟩ := exists_vectorSupport E model result zero domain
  refine ⟨outputSupport, finite_of_subset E model unionFinite ?_, outputSpec⟩
  intro point hp
  obtain ⟨_, value, edge, nonzero⟩ := (outputSpec point).mp hp
  rcases ((expansion.2 point value).mp edge).2 with ⟨i, block, hi, blockEdge, pointIn, coeff⟩ | ⟨_, eq⟩
  · have iSupport : E i support := (sourceSupport i).mpr ⟨hi, value, coeff, nonzero⟩
    exact (unionMeaning point).mpr ⟨i, block, iSupport, (restrictedEdges i block).mpr ⟨iSupport, blockEdge⟩, pointIn⟩
  · exact (nonzero eq).elim

set_option maxHeartbeats 200000 in
/-- Replacement assembles expansion into one internal map between the two
finitely supported function spaces. -/
theorem exists_blockExpansionMap (model : Models E ZF)
    {indices blocks domain scalars zero inputs outputs : M}
    (zeroIn : E zero scalars)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices → EdgeSpec E blocks i bi →
      EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (inputSpace : ∀ f, E f inputs ↔ Realize E ![f, indices, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E indices zero f support)
    (outputSpace : ∀ f, E f outputs ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) :
    ∃ map, Realize E ![map, inputs, outputs] (mapsTo 0 1 2) ∧
      ∀ source result, EdgeSpec E map source result ↔ E source inputs ∧ Expansion E indices blocks zero source domain result := by
  let params : Fin 3 → M := ![indices, blocks, zero]
  let p : Formula 6 := localOutput expansionValue
  let env : Fin 4 → M := Fin.snoc params domain
  have meaning (source result : M) : Realize E (Fin.snoc (Fin.snoc env source) result) p ↔
      Expansion E indices blocks zero source domain result := by
    have envEq (point value : M) : (Fin.snoc (Fin.snoc (Fin.snoc params source) point) value : Fin 6 → M) =
        (Fin.snoc (Fin.snoc (![indices, blocks, zero, source] : Fin 4 → M) point) value : Fin 6 → M) := by
      funext j
      fin_cases j <;> rfl
    have h := realize_localOutput E expansionValue params domain source result
    rw [h]
    change (Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ point value, EdgeSpec E result point value ↔ E point domain ∧
        Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) point) value) expansionValue) ↔ _
    simp only [Expansion, envEq, realize_expansionValue]

  have total (source : M) (hs : E source inputs) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc env source) result) p := by
    have info := (inputSpace source).mp hs
    obtain ⟨result, _, expansion⟩ := exists_blockExpansion E model zeroIn info.1 disjoint
    refine ⟨result, (meaning source result).mpr expansion, ?_⟩
    intro other ho
    have otherSpec := (meaning source other).mp ho
    exact graph_eq_of_edges E model otherSpec.1 expansion.1 fun point value =>
      (otherSpec.2 point value).trans (expansion.2 point value).symm
  obtain ⟨map, graph, edges⟩ := exists_functionGraph E (n := 4) model p env inputs total
  have mapSpec (source result : M) : EdgeSpec E map source result ↔
      E source inputs ∧ Expansion E indices blocks zero source domain result := by
    simpa using (realize_edge E ![map, source, result] 0 1 2).symm.trans
      ((edges source result).trans (and_congr_right fun _ => meaning source result))
  refine ⟨map, (realize_mapsTo E ![map, inputs, outputs] 0 1 2).mpr ⟨graph, ?_⟩, mapSpec⟩
  intro source result hs edge
  have info := (inputSpace source).mp hs
  have expansion := ((mapSpec source result).mp edge).2
  obtain ⟨canonical, canonicalMaps, canonicalSpec⟩ := exists_blockExpansion E model zeroIn info.1 disjoint
  have same : result = canonical := graph_eq_of_edges E model expansion.1 canonicalSpec.1
    (fun point value => (expansion.2 point value).trans (canonicalSpec.2 point value).symm)
  obtain ⟨support, supportFinite, supportSpec⟩ := info.2
  obtain ⟨outputSupport, outputFinite, outputSpec⟩ :=
    finiteSupport_of_expansion E model blocksGraph blocksFinite supportFinite supportSpec expansion
  exact (outputSpace result).mpr ⟨same.symm ▸ canonicalMaps, outputSupport, outputFinite, outputSpec⟩





end OAI.PartitionConsistency.InternalBlockExpansion

end

/- InternalBlockExpansionLinearity · Frederico Cançado, CC BY 4.0. -/
section

/-! Pointwise linearity of expansion along disjoint blocks. -/

namespace OAI.PartitionConsistency.InternalBlockExpansionLinearity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFields InternalFunctionSpaces
open InternalPointwiseLaws InternalPointwiseOperations InternalScalarActionLaws
open InternalWeightedBlockAdditivity InternalBlockExpansion

variable {M : Type*} (E : M → M → Prop)

/-- Two total internal graphs are equal when their values agree at every
point of their common domain. -/
theorem graphs_eq_of_pointwise (model : Models E ZF) {domain left right : M}
    (leftGraph : Realize E ![left, domain] (functionOn 0 1))
    (rightGraph : Realize E ![right, domain] (functionOn 0 1))
    (equal : ∀ c a b, E c domain → EdgeSpec E left c a → EdgeSpec E right c b → a = b) : left = right := by
  apply graph_eq_of_edges E model leftGraph rightGraph
  intro c a
  constructor <;> intro edge
  all_goals
    have hc : E c domain := by
      first | exact edge_mem_domain E leftGraph edge | exact edge_mem_domain E rightGraph edge
    obtain ⟨l, hl, ul⟩ := ((realize_functionOn E ![left, domain] 0 1).mp leftGraph).2 c hc
    obtain ⟨r, hr, ur⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rightGraph).2 c hc
    have same := equal c l r hc hl hr
    first
    | have eq := (ul a edge).trans (ul l hl).symm
      exact eq.symm ▸ same.symm ▸ hr
    | have eq := (ur a edge).trans (ur r hr).symm
      exact eq.symm ▸ same ▸ hl

/-- At a point in a block, expansion has that block's coefficient. -/
theorem expansion_owner_value {indices blocks zero source domain expanded i block point a b : M}
    (expansion : Expansion E indices blocks zero source domain expanded)
    (hi : E i indices) (edge : EdgeSpec E blocks i block) (hp : E point block)
    (hd : E point domain) (sourceEdge : EdgeSpec E source i a) (expandedEdge : EdgeSpec E expanded point b) : b = a := by
  have expected := (expansion.2 point a).mpr ⟨hd, .inl ⟨i, block, hi, edge, hp, sourceEdge⟩⟩
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![expanded, domain] 0 1).mp expansion.1).2 point hd
  exact (unique b expandedEdge).trans (unique a expected).symm

theorem expansion_unowned_value {indices blocks zero source domain expanded point b : M}
    (expansion : Expansion E indices blocks zero source domain expanded)
    (unowned : ¬ BlockOwner E indices blocks point) (edge : EdgeSpec E expanded point b) : b = zero := by
  rcases ((expansion.2 point b).mp edge).2 with ⟨i, block, hi, hb, hp, _⟩ | ⟨_, eq⟩
  · exact (unowned ⟨i, block, hi, hb, hp⟩).elim
  · exact eq

/-- Expansion commutes with a pointwise binary operation that sends two
zeros to zero. -/
theorem expansion_preserves_binary (model : Models E ZF)
    {domain indices blocks scalars square scalarOp zero inputs outputs inputOp outputOp
      f g fg ef eg efg expected : M}
    (scalarCart : Realize E ![square, scalars, scalars] (cartesian 0 1 2))
    (scalarMap : Realize E ![scalarOp, square, scalars] (mapsTo 0 1 2))
    (zeroIn : E zero scalars) (zeroStep : StepValue E scalarOp zero zero zero)
    (inputSpec : PointwiseSpec E indices scalars inputs scalarOp inputOp)
    (outputSpec : PointwiseSpec E domain scalars outputs scalarOp outputOp)
    (hf : E f inputs) (hg : E g inputs) (hfg : E fg inputs)
    (hef : E ef outputs) (heg : E eg outputs) (hefg : E efg outputs) (hexpected : E expected outputs)
    (sourceStep : StepValue E inputOp f g fg) (outputStep : StepValue E outputOp ef eg expected)
    (expF : Expansion E indices blocks zero f domain ef)
    (expG : Expansion E indices blocks zero g domain eg)
    (expFG : Expansion E indices blocks zero fg domain efg) : efg = expected := by
  classical
  have fm := (realize_mapsTo E ![f, indices, scalars] 0 1 2).mp (inputSpec.1 f hf)
  have gm := (realize_mapsTo E ![g, indices, scalars] 0 1 2).mp (inputSpec.1 g hg)
  have fgm := (realize_mapsTo E ![fg, indices, scalars] 0 1 2).mp (inputSpec.1 fg hfg)
  have em := (realize_mapsTo E ![efg, domain, scalars] 0 1 2).mp (outputSpec.1 efg hefg)
  have xm := (realize_mapsTo E ![expected, domain, scalars] 0 1 2).mp (outputSpec.1 expected hexpected)
  have efm := (realize_mapsTo E ![ef, domain, scalars] 0 1 2).mp (outputSpec.1 ef hef)
  have egm := (realize_mapsTo E ![eg, domain, scalars] 0 1 2).mp (outputSpec.1 eg heg)
  apply graphs_eq_of_pointwise E model em.1 xm.1
  intro c u v hc eu ev
  obtain ⟨p, ep, _⟩ := ((realize_functionOn E ![ef, domain] 0 1).mp efm.1).2 c hc
  obtain ⟨q, eq, _⟩ := ((realize_functionOn E ![eg, domain] 0 1).mp egm.1).2 c hc
  have outStep := pointwise_value E outputSpec hef heg outputStep hc ep eq ev
  have uIn := em.2 c u hc eu
  have vIn := xm.2 c v hc ev
  by_cases owner : BlockOwner E indices blocks c
  · obtain ⟨i, block, hi, bi, cb⟩ := owner
    obtain ⟨a, ea, _⟩ := ((realize_functionOn E ![f, indices] 0 1).mp fm.1).2 i hi
    obtain ⟨b, eb, _⟩ := ((realize_functionOn E ![g, indices] 0 1).mp gm.1).2 i hi
    obtain ⟨d, ed, _⟩ := ((realize_functionOn E ![fg, indices] 0 1).mp fgm.1).2 i hi
    have hp := expansion_owner_value E expF hi bi cb hc ea ep
    have hq := expansion_owner_value E expG hi bi cb hc eb eq
    have hu := expansion_owner_value E expFG hi bi cb hc ed eu
    have inStep := pointwise_value E inputSpec hf hg sourceStep hi ea eb ed
    have aIn := fm.2 i a hi ea
    have bIn := gm.2 i b hi eb
    subst p; subst q; subst u
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarMap aIn bIn
    exact (unique d ⟨uIn, inStep⟩).trans (unique v ⟨vIn, outStep⟩).symm
  · have hp := expansion_unowned_value E expF owner ep
    have hq := expansion_unowned_value E expG owner eq
    have hu := expansion_unowned_value E expFG owner eu
    subst p; subst q; subst u
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarMap zeroIn zeroIn
    exact (unique zero ⟨zeroIn, zeroStep⟩).trans (unique v ⟨vIn, outStep⟩).symm

/-- Expansion commutes with a pointwise scalar action that sends zero to zero. -/
theorem expansion_preserves_action (model : Models E ZF)
    {domain indices blocks scalars square scalarOp zero inputs outputs inputAction outputAction
      scalar f sf ef esf expected : M}
    (scalarCart : Realize E ![square, scalars, scalars] (cartesian 0 1 2))
    (scalarMap : Realize E ![scalarOp, square, scalars] (mapsTo 0 1 2))
    (zeroIn : E zero scalars) (scalarIn : E scalar scalars)
    (zeroStep : StepValue E scalarOp scalar zero zero)
    (inputSpec : ActionSpec E indices scalars inputs scalarOp inputAction)
    (outputSpec : ActionSpec E domain scalars outputs scalarOp outputAction)
    (hf : E f inputs) (hsf : E sf inputs)
    (hef : E ef outputs) (hesf : E esf outputs) (hexpected : E expected outputs)
    (sourceStep : StepValue E inputAction scalar f sf) (outputStep : StepValue E outputAction scalar ef expected)
    (expF : Expansion E indices blocks zero f domain ef)
    (expSF : Expansion E indices blocks zero sf domain esf) : esf = expected := by
  classical
  have fm := (realize_mapsTo E ![f, indices, scalars] 0 1 2).mp (inputSpec.1 f hf)
  have sfm := (realize_mapsTo E ![sf, indices, scalars] 0 1 2).mp (inputSpec.1 sf hsf)
  have em := (realize_mapsTo E ![esf, domain, scalars] 0 1 2).mp (outputSpec.1 esf hesf)
  have xm := (realize_mapsTo E ![expected, domain, scalars] 0 1 2).mp (outputSpec.1 expected hexpected)
  have efm := (realize_mapsTo E ![ef, domain, scalars] 0 1 2).mp (outputSpec.1 ef hef)
  apply graphs_eq_of_pointwise E model em.1 xm.1
  intro c u v hc eu ev
  obtain ⟨p, ep, _⟩ := ((realize_functionOn E ![ef, domain] 0 1).mp efm.1).2 c hc
  have outStep := action_value E outputSpec scalarIn hef outputStep hc ep ev
  have uIn := em.2 c u hc eu
  have vIn := xm.2 c v hc ev
  by_cases owner : BlockOwner E indices blocks c
  · obtain ⟨i, block, hi, bi, cb⟩ := owner
    obtain ⟨a, ea, _⟩ := ((realize_functionOn E ![f, indices] 0 1).mp fm.1).2 i hi
    obtain ⟨d, ed, _⟩ := ((realize_functionOn E ![sf, indices] 0 1).mp sfm.1).2 i hi
    have hp := expansion_owner_value E expF hi bi cb hc ea ep
    have hu := expansion_owner_value E expSF hi bi cb hc ed eu
    have inStep := action_value E inputSpec scalarIn hf sourceStep hi ea ed
    have aIn := fm.2 i a hi ea
    subst p; subst u
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarMap scalarIn aIn
    exact (unique d ⟨uIn, inStep⟩).trans (unique v ⟨vIn, outStep⟩).symm
  · have hp := expansion_unowned_value E expF owner ep
    have hu := expansion_unowned_value E expSF owner eu
    subst p; subst u
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarMap scalarIn zeroIn
    exact (unique zero ⟨zeroIn, zeroStep⟩).trans (unique v ⟨vIn, outStep⟩).symm

/-- The internal block expansion map is linear for the supplied pointwise
vector-space operations. -/
theorem blockExpansionMap_is_linear (model : Models E ZF)
    {domain indices blocks scalars scalarSquare add mul zero one inputs outputs inputSquare outputSquare
      inputAdd outputAdd inputZero outputZero inputProduct outputProduct inputAction outputAction map : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (inputGroup : GroupTable E inputs inputSquare inputAdd inputZero)
    (outputGroup : GroupTable E outputs outputSquare outputAdd outputZero)
    (inputAddSpec : PointwiseSpec E indices scalars inputs add inputAdd)
    (outputAddSpec : PointwiseSpec E domain scalars outputs add outputAdd)
    (inputActionSpec : ActionSpec E indices scalars inputs mul inputAction)
    (outputActionSpec : ActionSpec E domain scalars outputs mul outputAction)
    (inputCart : Realize E ![inputProduct, scalars, inputs] (cartesian 0 1 2))
    (outputCart : Realize E ![outputProduct, scalars, outputs] (cartesian 0 1 2))
    (inputActionMap : Realize E ![inputAction, inputProduct, inputs] (mapsTo 0 1 2))
    (outputActionMap : Realize E ![outputAction, outputProduct, outputs] (mapsTo 0 1 2))
    (mapSpec : Realize E ![map, inputs, outputs] (mapsTo 0 1 2))
    (mapEdges : ∀ source result, EdgeSpec E map source result → Expansion E indices blocks zero source domain result) :
    LinearBetween E scalars inputs outputs inputAdd outputAdd inputAction outputAction map := by
  have outputMem (source result : M) (hs : E source inputs) (edge : EdgeSpec E map source result) : E result outputs :=
    ((realize_mapsTo E ![map, inputs, outputs] 0 1 2).mp mapSpec).2 source result hs edge
  have stepMem {left right product op result : M}
      (cart : Realize E ![product, left, right] (cartesian 0 1 2))
      (maps : Realize E ![op, product, right] (mapsTo 0 1 2))
      {x y : M} (hx : E x left) (hy : E y right) (step : StepValue E op x y result) : E result right := by
    obtain ⟨pair, spec, edge⟩ := step
    have inProduct := ((realize_cartesian E ![product, left, right] 0 1 2).mp cart pair).mpr ⟨x, y, hx, hy, spec⟩
    exact ((realize_mapsTo E ![op, product, right] 0 1 2).mp maps).2 pair result inProduct edge
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have inputAddCart : Realize E ![inputSquare, inputs, inputs] (cartesian 0 1 2) :=
    (realize_cartesian E ![inputSquare, inputs, inputs] 0 1 2).mpr
      ((realize_cartesian E ![inputSquare, inputs] 0 1 1).mp inputGroup.2.1)
  have outputAddCart : Realize E ![outputSquare, outputs, outputs] (cartesian 0 1 2) :=
    (realize_cartesian E ![outputSquare, outputs, outputs] 0 1 2).mpr
      ((realize_cartesian E ![outputSquare, outputs] 0 1 1).mp outputGroup.2.1)
  refine ⟨mapSpec, ?_, ?_⟩
  · intro f g fg pf pg pfg sum hf hg fgStep fEdge gEdge fgEdge sumStep
    have hfg := stepMem inputAddCart inputGroup.2.2.1 hf hg fgStep
    have hpf := outputMem f pf hf fEdge
    have hpg := outputMem g pg hg gEdge
    have hpfg := outputMem fg pfg hfg fgEdge
    have hsum := stepMem outputAddCart outputGroup.2.2.1 hpf hpg sumStep
    exact expansion_preserves_binary E model scalarCart field.scalarLaws.addGroup.2.2.1
      field.scalarLaws.addGroup.1 ((field.scalarLaws.addGroup.2.2.2.2.1 zero field.scalarLaws.addGroup.1).1)
      inputAddSpec outputAddSpec hf hg hfg hpf hpg hpfg hsum fgStep sumStep
      (mapEdges f pf fEdge) (mapEdges g pg gEdge) (mapEdges fg pfg fgEdge)
  · intro scalar f sf pf ps scaled hScalar hf sfStep fEdge sfEdge scaledStep
    have hsf := stepMem inputCart inputActionMap hScalar hf sfStep
    have hpf := outputMem f pf hf fEdge
    have hps := outputMem sf ps hsf sfEdge
    have hscaled := stepMem outputCart outputActionMap hScalar hpf scaledStep
    exact expansion_preserves_action E model scalarCart field.scalarLaws.mulMap field.scalarLaws.addGroup.1 hScalar
      (field.scalarLaws.zeroAbsorbs scalar hScalar) inputActionSpec outputActionSpec hf hsf hpf hps hscaled
      sfStep scaledStep (mapEdges f pf fEdge) (mapEdges sf ps sfEdge)







end OAI.PartitionConsistency.InternalBlockExpansionLinearity

end

/- InternalBlockRetraction · Frederico Cançado, CC BY 4.0. -/
section

/-! The weighted map retracts block expansion under normalized weights and
finite-fold reordering invariance. -/

namespace OAI.PartitionConsistency.InternalBlockRetraction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFields InternalFunctionSpaces
open InternalEnumerationReordering InternalFiniteIndexedFold InternalFiniteFoldScaling
open InternalWeightedBlockOutput InternalWeightedBlockMap InternalWeightedBlockHomogeneity
open InternalBlockExpansion InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- A normalized weighted fold of an expanded function recovers the original
coefficient at that block. -/
theorem weightedExpansion_coordinate (model : Models E ZF)
    {w domain indices blocks scalars square add mul zero one weights source expanded result i block normalized a b : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (sourceMap : Realize E ![source, indices, scalars] (mapsTo 0 1 2))
    (expandedMap : Realize E ![expanded, domain, scalars] (mapsTo 0 1 2))
    (expansion : Expansion E indices blocks zero source domain expanded)
    (output : WeightedOutput E w scalars add zero domain indices blocks weights mul expanded result)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (hi : E i indices) (blockEdge : EdgeSpec E blocks i block)
    (subset : ∀ c, E c block → E c domain)
    (normalizedGraph : Realize E ![normalized, block] (functionOn 0 1))
    (normalizedEdges : ∀ c x, EdgeSpec E normalized c x ↔ E c block ∧ EdgeSpec E weights c x)
    (normalizedFold : FiniteIndexedFold E w scalars add zero block normalized one)
    (sourceEdge : EdgeSpec E source i a) (resultEdge : EdgeSpec E result i b)
    (invariant : ∀ x y u v, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x u → WordFold E w scalars add scalars zero y v → u = v) : b = a := by
  obtain ⟨weighted, product, _, outputEdges⟩ := output
  obtain ⟨otherBlock, values, otherEdge, valuesGraph, valuesEdges, fold⟩ :=
    (realize_weightedBlockValue E ![w, scalars, add, zero, blocks, weighted, i, b] 0 1 2 3 4 5 6 7).mp
      ((outputEdges i b).mp resultEdge).2
  obtain ⟨_, _, uniqueBlock⟩ := ((realize_functionOn E ![blocks, indices] 0 1).mp blocksGraph).2 i hi
  have sameBlock := (uniqueBlock otherBlock otherEdge).trans (uniqueBlock block blockEdge).symm
  subst otherBlock
  have weightInfo := (realize_mapsTo E ![weights, domain, scalars] 0 1 2).mp weightsMap
  have sourceInfo := (realize_mapsTo E ![source, indices, scalars] 0 1 2).mp sourceMap
  have aIn := sourceInfo.2 i a hi sourceEdge
  have normalizedMap : Realize E ![normalized, block, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![normalized, block, scalars] 0 1 2).mpr ⟨normalizedGraph, by
      intro c x hc edge
      exact weightInfo.2 c x (subset c hc) ((normalizedEdges c x).mp edge).2⟩
  have valuesMap : Realize E ![values, block, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![values, block, scalars] 0 1 2).mpr ⟨valuesGraph, by
      intro c x _ edge
      exact weightedProduct_value_mem E field weightsMap expandedMap product ((valuesEdges c x).mp edge).2⟩
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have pointwise (c x y : M) (hc : E c block) (ex : EdgeSpec E normalized c x)
      (ey : EdgeSpec E values c y) : StepValue E mul a x y := by
    have inDomain := subset c hc
    have ew := ((normalizedEdges c x).mp ex).2
    have expandedAt : EdgeSpec E expanded c a :=
      (expansion.2 c a).mpr ⟨inDomain, .inl ⟨i, block, hi, blockEdge, hc, sourceEdge⟩⟩
    obtain ⟨_, weight, coeff, weightEdge, coeffEdge, step⟩ :=
      (product.2 c y).mp ((valuesEdges c y).mp ey).2
    obtain ⟨_, _, uniqueWeight⟩ := ((realize_functionOn E ![weights, domain] 0 1).mp weightInfo.1).2 c inDomain
    have sameWeight := (uniqueWeight weight weightEdge).trans (uniqueWeight x ew).symm
    subst weight
    obtain ⟨_, _, uniqueCoeff⟩ := ((realize_functionOn E ![expanded, domain] 0 1).mp expansion.1).2 c inDomain
    have sameCoeff := (uniqueCoeff coeff coeffEdge).trans (uniqueCoeff a expandedAt).symm
    subst coeff
    have xIn := weightInfo.2 c x inDomain ew
    obtain ⟨z, ⟨_, reverse⟩, _⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap aIn xIn
    have same := field.mulComm x a y z xIn aIn step reverse
    exact same.symm ▸ reverse
  have scale := finiteIndexedFold_scale_of_pointwise E model omegaSpec field.scalarLaws aIn
    normalizedMap valuesMap pointwise normalizedFold fold invariant
  exact field.mulComm a one b a aIn field.scalarLaws.oneIn scale (field.scalarLaws.mulUnit a aIn)

/-- Normalized weighted output after expansion is the original coefficient
graph. The fold-reordering premise remains explicit. -/
theorem weightedExpansion_retraction (model : Models E ZF)
    {w domain indices blocks scalars square add mul zero one weights source expanded result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (sourceMap : Realize E ![source, indices, scalars] (mapsTo 0 1 2))
    (expandedMap : Realize E ![expanded, domain, scalars] (mapsTo 0 1 2))
    (expansion : Expansion E indices blocks zero source domain expanded)
    (output : WeightedOutput E w scalars add zero domain indices blocks weights mul expanded result)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (subset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (normalized : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ restricted,
      Realize E ![restricted, block] (functionOn 0 1) ∧
      (∀ c x, EdgeSpec E restricted c x ↔ E c block ∧ EdgeSpec E weights c x) ∧
      FiniteIndexedFold E w scalars add zero block restricted one)
    (invariant : ∀ x y u v, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x u → WordFold E w scalars add scalars zero y v → u = v) :
    result = source := by
  have sourceGraph := ((realize_mapsTo E ![source, indices, scalars] 0 1 2).mp sourceMap).1
  have resultGraph : Realize E ![result, indices] (functionOn 0 1) := by
    obtain ⟨_, _, graph, _⟩ := output
    exact graph
  apply graph_eq_of_edges E model resultGraph sourceGraph
  intro i a
  constructor <;> intro edge
  all_goals
    have hi : E i indices := by
      first
      | exact edge_mem_domain E resultGraph edge
      | exact edge_mem_domain E sourceGraph edge
    obtain ⟨block, blockEdge, _⟩ := ((realize_functionOn E ![blocks, indices] 0 1).mp blocksGraph).2 i hi
    obtain ⟨restricted, restrictedGraph, restrictedEdges, restrictedFold⟩ := normalized i block hi blockEdge
    obtain ⟨sourceValue, sourceEdge, sourceUnique⟩ := ((realize_functionOn E ![source, indices] 0 1).mp sourceGraph).2 i hi
    obtain ⟨resultValue, resultEdge, resultUnique⟩ := ((realize_functionOn E ![result, indices] 0 1).mp resultGraph).2 i hi
    have same := weightedExpansion_coordinate E model omegaSpec field weightsMap sourceMap expandedMap expansion output
      blocksGraph hi blockEdge (fun c hc => subset i block c hi blockEdge hc)
      restrictedGraph restrictedEdges restrictedFold sourceEdge resultEdge invariant
    first
    | have eq := (resultUnique a edge).trans (resultUnique resultValue resultEdge).symm
      exact eq.symm ▸ same.symm ▸ sourceEdge
    | have eq := (sourceUnique a edge).trans (sourceUnique sourceValue sourceEdge).symm
      exact eq.symm ▸ same ▸ resultEdge

/-- For supplied internal expansion and weighted maps, their composite fixes
every member of the coefficient space. -/
theorem blockMaps_compose_identity (model : Models E ZF)
    {w domain indices blocks scalars square add mul zero one weights inputs outputs expand retract : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (inputSpace : ∀ f, E f inputs → Realize E ![f, indices, scalars] (mapsTo 0 1 2))
    (outputSpace : ∀ f, E f outputs → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (expansionMap : Realize E ![expand, inputs, outputs] (mapsTo 0 1 2))
    (expansionEdges : ∀ source result, EdgeSpec E expand source result →
      Expansion E indices blocks zero source domain result)
    (retractionEdges : ∀ source result, EdgeSpec E retract source result →
      WeightedOutput E w scalars add zero domain indices blocks weights mul source result)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (subset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (normalized : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ restricted,
      Realize E ![restricted, block] (functionOn 0 1) ∧
      (∀ c x, EdgeSpec E restricted c x ↔ E c block ∧ EdgeSpec E weights c x) ∧
      FiniteIndexedFold E w scalars add zero block restricted one)
    (invariant : ∀ x y u v, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x u → WordFold E w scalars add scalars zero y v → u = v) :
    ∀ source expanded result, E source inputs → EdgeSpec E expand source expanded →
      EdgeSpec E retract expanded result → result = source := by
  intro source expanded result hs he hr
  have expandedIn := ((realize_mapsTo E ![expand, inputs, outputs] 0 1 2).mp expansionMap).2 source expanded hs he
  exact weightedExpansion_retraction E model omegaSpec field weightsMap (inputSpace source hs)
    (outputSpace expanded expandedIn) (expansionEdges source expanded he) (retractionEdges expanded result hr)
    blocksGraph subset normalized invariant







end OAI.PartitionConsistency.InternalBlockRetraction

end

/- InternalConditionalLinearSplitting · Frederico Cançado, CC BY 4.0. -/
section

/-! A conditional internal linear splitting from a supplied functional. -/

namespace OAI.PartitionConsistency.InternalConditionalLinearSplitting

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFields InternalPointwiseLaws
open InternalScalarActionLaws InternalEnumerationReordering InternalBlockIndicators
open InternalCoordinateBlockFold InternalAdditiveFunctional InternalWeightedBlockMap
open InternalWeightedBlockAdditivity InternalBlockExpansion InternalBlockExpansionLinearity InternalBlockRetraction
open InternalTranspositionInduction

variable {M : Type*} (E : M → M → Prop)

/-- An additive functional taking block indicators to one yields two linear
internal maps whose composite is the identity. -/
theorem exists_conditionalLinearSplitting (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector
      units hom big small bigSquare smallSquare bigAdd smallAdd bigZero smallZero
      bigProduct smallProduct bigAction smallAction : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars scalarSquare add mul zero one)
    (vectorGroup : GroupTable E vectors vectorSquare vectorAdd zeroVector)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (bigSpace : ∀ f, E f big ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (smallSpace : ∀ f, E f small ↔ Realize E ![f, indices, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E indices zero f support)
    (bigGroup : GroupTable E big bigSquare bigAdd bigZero)
    (smallGroup : GroupTable E small smallSquare smallAdd smallZero)
    (bigAddSpec : PointwiseSpec E domain scalars big add bigAdd)
    (smallAddSpec : PointwiseSpec E indices scalars small add smallAdd)
    (bigActionSpec : ActionSpec E domain scalars big mul bigAction)
    (smallActionSpec : ActionSpec E indices scalars small mul smallAction)
    (bigCart : Realize E ![bigProduct, scalars, big] (cartesian 0 1 2))
    (smallCart : Realize E ![smallProduct, scalars, small] (cartesian 0 1 2))
    (bigActionMap : Realize E ![bigAction, bigProduct, big] (mapsTo 0 1 2))
    (smallActionMap : Realize E ![smallAction, smallProduct, small] (mapsTo 0 1 2))
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (unitsMap : Realize E ![units, domain, vectors] (mapsTo 0 1 2))
    (unitValues : ∀ c unit, EdgeSpec E units c unit → ∀ target a,
      EdgeSpec E unit target a ↔ E target domain ∧
        ((target = c ∧ a = one) ∨ (target ≠ c ∧ a = zero)))
    (functional : AdditiveFunctional E vectors scalars vectorAdd add hom)
    (indicatorOne : ∀ i block indicator, E i indices → EdgeSpec E blocks i block →
      IndicatorSpec E domain zero one block indicator → EdgeSpec E hom indicator one) :
    ∃ expand retract,
      LinearBetween E scalars small big smallAdd bigAdd smallAction bigAction expand ∧
      LinearBetween E scalars big small bigAdd smallAdd bigAction smallAction retract ∧
      ∀ source expanded result, E source small → EdgeSpec E expand source expanded →
        EdgeSpec E retract expanded result → result = source := by
  have invariant := wordFold_reordering_invariant E model omegaSpec field.scalarLaws.addGroup field.scalarLaws.addComm
  obtain ⟨weights, weightsMap, _, normalized⟩ := exists_globalWeights_with_normalizedBlocks E model omegaSpec
    field.scalarLaws.addGroup field.scalarLaws.oneIn vectorGroup full pointwise blocksFinite blocksSubset unitsMap
    unitValues functional indicatorOne
  obtain ⟨expand, expandMap, expandEdges⟩ := exists_blockExpansionMap E model field.scalarLaws.addGroup.1
    blocksGraph blocksFinite disjoint smallSpace bigSpace
  obtain ⟨retract, retractMap, retractEdges⟩ := exists_weightedBlockMap_of_reordering E model omegaSpec field weightsMap
    bigSpace smallSpace blocksGraph blocksFinite blocksSubset disjoint invariant
  have expandLinear := blockExpansionMap_is_linear E model field smallGroup bigGroup smallAddSpec bigAddSpec
    smallActionSpec bigActionSpec smallCart bigCart smallActionMap bigActionMap expandMap
    (fun source result edge => ((expandEdges source result).mp edge).2)
  have retractLinear := weightedBlockMap_is_linear E model omegaSpec field weightsMap bigGroup smallGroup bigAddSpec smallAddSpec
    bigActionSpec smallActionSpec bigCart smallCart bigActionMap smallActionMap blocksGraph retractMap
    (fun source result edge => ((retractEdges source result).mp edge).2) invariant
  refine ⟨expand, retract, expandLinear, retractLinear, ?_⟩
  exact blockMaps_compose_identity E model omegaSpec field weightsMap
    (fun f hf => ((smallSpace f).mp hf).1) (fun f hf => ((bigSpace f).mp hf).1)
    expandMap (fun source result edge => ((expandEdges source result).mp edge).2)
    (fun source result edge => ((retractEdges source result).mp edge).2) blocksGraph blocksSubset normalized invariant



end OAI.PartitionConsistency.InternalConditionalLinearSplitting

end

/- InternalSpanCoefficientSum · Frederico Cançado, CC BY 4.0. -/
section

/-! The sum of coefficients as an internal function on an independent span. -/

namespace OAI.PartitionConsistency.InternalSpanCoefficientSum

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalIndependentSubsets InternalLinearSpan InternalBasisCoordinates InternalIndependentSpanCoordinates
open InternalFiniteCoefficientSum InternalSingletonCoefficientSum InternalGeneratorCombination

variable {M : Type*} (E : M → M → Prop)

def spanSumValue : Formula 8 :=
  .ex ((edge 5 6 8).conj (rename ![0, 1, 2, 3, 4, 8, 7] coefficientSum))

private theorem realize_spanSumValue (w scalars add zero generating coefficientMap vector value : M) :
    Realize E (Fin.snoc (Fin.snoc ![w, scalars, add, zero, generating, coefficientMap] vector) value) spanSumValue ↔
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ CoefficientSum E w scalars add zero generating graph value := by
  have env (graph : M) : Fin.snoc (Fin.snoc (Fin.snoc ![w, scalars, add, zero, generating, coefficientMap] vector) value) graph ∘
      ![0, 1, 2, 3, 4, 8, 7] = ![w, scalars, add, zero, generating, graph, value] := by
    funext i; fin_cases i <;> rfl
  simp only [spanSumValue, Realize, realize_edge, realize_rename, env, realize_coefficientSum]
  rfl

/-- On the span of an independent set, the sum of its uniquely determined
coefficients is an internally defined scalar-valued function. -/
theorem exists_spanCoefficientSum (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval span : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (spanSpec : ∀ x, E x span ↔ E x vectors ∧ Spanned E w scalars vectors generating zero alphabet eval x) :
    ∃ coefficientMap sumMap,
      Realize E ![coefficientMap, span] (functionOn 0 1) ∧
      Realize E ![sumMap, span, scalars] (mapsTo 0 1 2) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector span ∧
        VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph) ∧
      (∀ vector value, EdgeSpec E sumMap vector value ↔ E vector span ∧
        ∃ graph, EdgeSpec E coefficientMap vector graph ∧ CoefficientSum E w scalars scalarAdd scalarZero generating graph value) := by
  obtain ⟨coefficientMap, coeffOn, coeffSpec, graphProperties⟩ :=
    exists_spanCoefficientMap E model omegaSpec field space setup independent spanSpec
  have group := field.scalarLaws.addGroup
  have total (vector : M) (hv : E vector span) : ∃! value,
      Realize E (Fin.snoc (Fin.snoc ![w, scalars, scalarAdd, scalarZero, generating, coefficientMap] vector) value) spanSumValue := by
    obtain ⟨graph, graphEdge, graphUnique⟩ := ((realize_functionOn E ![coefficientMap, span] 0 1).mp coeffOn).2 vector hv
    obtain ⟨graphMap, support, finite, supportSpec⟩ := graphProperties vector graph graphEdge
    obtain ⟨value, ⟨_, sum⟩, sumUnique⟩ :=
      existsUnique_coefficientSum E model omegaSpec group field.scalarLaws.addComm graphMap finite supportSpec
    refine ⟨value, (realize_spanSumValue E w scalars scalarAdd scalarZero generating coefficientMap vector value).mpr
      ⟨graph, graphEdge, sum⟩, ?_⟩
    intro other h
    obtain ⟨graph', graphEdge', sum'⟩ :=
      (realize_spanSumValue E w scalars scalarAdd scalarZero generating coefficientMap vector other).mp h
    have eq := graphUnique graph' graphEdge'
    subst graph'
    have otherIn : E other scalars := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, fold⟩ := sum'
      exact InternalZeroWordFold.wordFold_result_mem E fold
    exact sumUnique other ⟨otherIn, sum'⟩
  obtain ⟨sumMap, on, edges⟩ := exists_functionGraph E model spanSumValue
    ![w, scalars, scalarAdd, scalarZero, generating, coefficientMap] span total
  have spec (vector value : M) : EdgeSpec E sumMap vector value ↔ E vector span ∧
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ CoefficientSum E w scalars scalarAdd scalarZero generating graph value :=
    (realize_edge E ![sumMap, vector, value] 0 1 2).symm.trans
      ((edges vector value).trans (and_congr_right fun _ =>
        realize_spanSumValue E w scalars scalarAdd scalarZero generating coefficientMap vector value))
  have maps : Realize E ![sumMap, span, scalars] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![sumMap, span, scalars] 0 1 2).mpr ⟨on, ?_⟩
    intro vector value _ edge
    obtain ⟨_, graph, graphEdge, sum⟩ := (spec vector value).mp edge
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, fold⟩ := sum
    exact InternalZeroWordFold.wordFold_result_mem E fold
  exact ⟨coefficientMap, sumMap, coeffOn, maps, coeffSpec, spec⟩

/-- The coefficient-sum function sends every member of an independent
generating set to one. -/
theorem spanCoefficientSum_generator_one (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval span coefficientMap sumMap generator : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (spanSpec : ∀ x, E x span ↔ E x vectors ∧ Spanned E w scalars vectors generating zero alphabet eval x)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector span ∧
      VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph)
    (sumSpec : ∀ vector value, EdgeSpec E sumMap vector value ↔ E vector span ∧
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ CoefficientSum E w scalars scalarAdd scalarZero generating graph value)
    (generatorIn : E generator generating) : EdgeSpec E sumMap generator one := by
  obtain ⟨graph, graphSpec, graphMap, graphValues, support, finite, supportSpec⟩ :=
    generator_has_oneHotCoefficients E model omegaSpec field space setup independent.1 generatorIn
  have generatorSpan : E generator span := by
    obtain ⟨code, ⟨coefficients, n, tags, word, hn, cm, ti, wm, pair, terms, assignment⟩, fold⟩ := graphSpec
    have combination : Combination E w scalars generating alphabet code coefficients :=
      ⟨n, tags, word, hn, cm, ti, wm, pair, terms⟩
    exact (spanSpec generator).mpr ⟨independent.1 generator generatorIn, code, coefficients, combination, fold⟩
  have graphEdge := (coeffSpec generator graph).mpr ⟨generatorSpan, graphSpec⟩
  have sumOne := oneHot_coefficientSum E model omegaSpec field generatorIn graphMap graphValues finite supportSpec
  exact (sumSpec generator one).mpr ⟨generatorSpan, graph, graphEdge, sumOne⟩





end OAI.PartitionConsistency.InternalSpanCoefficientSum

end

/- InternalSpanSumLinearity · Frederico Cançado, CC BY 4.0. -/
section

/-! Linearity of the sum-of-coefficients function on an independent span. -/

namespace OAI.PartitionConsistency.InternalSpanSumLinearity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalIndependentSubsets InternalLinearSpan InternalBasisCoordinates InternalIndependentSpanCoordinates
open InternalFiniteCoefficientSum InternalSpanCoefficientSum InternalIndependentCoefficientLaws
open InternalCoefficientSumLinearity InternalAdditiveFunctional

variable {M : Type*} (E : M → M → Prop)

/-- Coefficient graphs attached to independent-span vectors are scalar maps
with finite support. -/
theorem spanCoefficientGraph_properties (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval span vector graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (spanSpec : ∀ x, E x span ↔ E x vectors ∧ Spanned E w scalars vectors generating zero alphabet eval x)
    (vectorIn : E vector span)
    (graphSpec : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph) :
    Realize E ![graph, generating, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E generating scalarZero graph support := by
  obtain ⟨canonical, ⟨spec, maps, finite⟩, unique⟩ :=
    existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent ((spanSpec vector).mp vectorIn).2
  obtain ⟨code, graphCode, fold⟩ := graphSpec
  obtain ⟨canonicalCode, canonicalGraph, canonicalFold⟩ := spec
  have same := InternalBasisCoordinateUniqueness.basisCombinationGraph_unique_of_independent E model omegaSpec field space setup
    independent.1 independent.2 graphCode canonicalGraph fold canonicalFold
  exact same.symm ▸ ⟨maps, finite⟩

/-- On the span of an independent set, the coefficient-sum function
preserves addition. -/
theorem spanCoefficientSum_add (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval span coefficientMap sumMap x y z a b c : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (spanSpec : ∀ x, E x span ↔ E x vectors ∧ Spanned E w scalars vectors generating zero alphabet eval x)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector span ∧
      VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph)
    (sumSpec : ∀ vector value, EdgeSpec E sumMap vector value ↔ E vector span ∧
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ CoefficientSum E w scalars scalarAdd scalarZero generating graph value)
    (sum : StepValue E add x y z)
    (edgeA : EdgeSpec E sumMap x a) (edgeB : EdgeSpec E sumMap y b) (edgeC : EdgeSpec E sumMap z c) :
    StepValue E scalarAdd a b c := by
  obtain ⟨hx, gx, ex, sx⟩ := (sumSpec x a).mp edgeA
  obtain ⟨hy, gy, ey, sy⟩ := (sumSpec y b).mp edgeB
  obtain ⟨hz, gz, ez, sz⟩ := (sumSpec z c).mp edgeC
  have gxSpec := ((coeffSpec x gx).mp ex).2
  have gySpec := ((coeffSpec y gy).mp ey).2
  have gzSpec := ((coeffSpec z gz).mp ez).2
  have px := spanCoefficientGraph_properties E model omegaSpec field space setup independent spanSpec hx gxSpec
  have py := spanCoefficientGraph_properties E model omegaSpec field space setup independent spanSpec hy gySpec
  have pz := spanCoefficientGraph_properties E model omegaSpec field space setup independent spanSpec hz gzSpec
  apply coefficientSum_add E model omegaSpec field.scalarLaws.addGroup field.scalarLaws.addComm
    px.1 py.1 pz.1 ?_ sx sy sz px.2 py.2 pz.2
  intro i v1 v2 v3 hi e1 e2 e3
  exact independentCoefficientGraph_add E model omegaSpec field space setup independent.1 independent.2
    gxSpec gySpec gzSpec sum hi e1 e2 e3

/-- On the span of an independent set, the coefficient-sum function
preserves scalar multiplication. -/
theorem spanCoefficientSum_scale (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval span coefficientMap sumMap scalar x y a b : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (spanSpec : ∀ x, E x span ↔ E x vectors ∧ Spanned E w scalars vectors generating zero alphabet eval x)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector span ∧
      VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph)
    (sumSpec : ∀ vector value, EdgeSpec E sumMap vector value ↔ E vector span ∧
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ CoefficientSum E w scalars scalarAdd scalarZero generating graph value)
    (scalarIn : E scalar scalars) (scale : StepValue E action scalar x y)
    (edgeA : EdgeSpec E sumMap x a) (edgeB : EdgeSpec E sumMap y b) :
    StepValue E scalarMul scalar a b := by
  obtain ⟨hx, gx, ex, sx⟩ := (sumSpec x a).mp edgeA
  obtain ⟨hy, gy, ey, sy⟩ := (sumSpec y b).mp edgeB
  have gxSpec := ((coeffSpec x gx).mp ex).2
  have gySpec := ((coeffSpec y gy).mp ey).2
  have px := spanCoefficientGraph_properties E model omegaSpec field space setup independent spanSpec hx gxSpec
  have py := spanCoefficientGraph_properties E model omegaSpec field space setup independent spanSpec hy gySpec
  apply coefficientSum_scale E model omegaSpec field.scalarLaws scalarIn px.1 py.1 ?_ sx sy px.2 py.2
  intro i v1 v2 hi e1 e2
  exact independentCoefficientGraph_scale E model omegaSpec field space setup independent.1 independent.2
    scalarIn hi gxSpec gySpec scale e1 e2

/-- Every independent set has a scalar linear functional on its span
that sends each generator to one. -/
theorem exists_spanSumFunctional (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval span : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (spanSpec : ∀ x, E x span ↔ E x vectors ∧ Spanned E w scalars vectors generating zero alphabet eval x) :
    ∃ hom, AdditiveFunctional E span scalars add scalarAdd hom ∧
      (∀ scalar x z value result, E scalar scalars → E x span → StepValue E action scalar x z →
        EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result) ∧
      ∀ generator, E generator generating → EdgeSpec E hom generator one := by
  obtain ⟨coeffMap, sumMap, _, sumMapSpec, coeffSpec, sumSpec⟩ :=
    exists_spanCoefficientSum E model omegaSpec field space setup independent spanSpec
  refine ⟨sumMap, ⟨sumMapSpec, ?_⟩, ?_, ?_⟩
  · intro x y z a b c total hx hy sum ex ey ez sumStep
    have sameStep := spanCoefficientSum_add E model omegaSpec field space setup independent spanSpec coeffSpec sumSpec sum ex ey ez
    have group := field.scalarLaws.addGroup
    obtain ⟨p, pp, ep⟩ := sameStep
    obtain ⟨q, qq, eq⟩ := sumStep
    have pq := orderedPair_unique E model qq pp
    subst q
    have opOn := ((realize_mapsTo E ![scalarAdd, scalarSquare, scalars] 0 1 2).mp group.2.2.1).1
    have hp := edge_mem_domain E opOn ep
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![scalarAdd, scalarSquare] 0 1).mp opOn).2 p hp
    exact (unique c ep).trans (unique total eq).symm
  · intro scalar x z value result scalarIn hx scale ex ez
    exact spanCoefficientSum_scale E model omegaSpec field space setup independent spanSpec coeffSpec sumSpec scalarIn scale ex ez
  · intro generator h
    exact spanCoefficientSum_generator_one E model omegaSpec field space setup independent spanSpec coeffSpec sumSpec h






end OAI.PartitionConsistency.InternalSpanSumLinearity

end

/- InternalIndependentFunctionalExtension · Frederico Cançado, CC BY 4.0. -/
section

/-! Extending the normalized functional of an independent set. -/

namespace OAI.PartitionConsistency.InternalIndependentFunctionalExtension

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalLinearBasis
open InternalIndependentSubsets InternalLinearSpan InternalSpanSumLinearity
open InternalAdditiveFunctional InternalFixedFieldBasis InternalNormalizeFunctional

variable {M : Type*} (E : M → M → Prop)

/-- Under the basis hypothesis for a fixed field, an independent set has
an ambient scalar linear functional taking the value one on every member. -/
theorem independent_has_normalized_functional_of_bases (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval) :
    ∃ hom, AdditiveFunctional E vectors scalars add scalarAdd hom ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result) ∧
      ∀ generator, E generator generating → EdgeSpec E hom generator one := by
  obtain ⟨span, sub, spanSpec⟩ := exists_linearSpanSubspace E model omegaSpec field space setup independent.1
  obtain ⟨spanHom, functional, scale, values⟩ :=
    exists_spanSumFunctional E model omegaSpec field space setup independent spanSpec
  obtain ⟨hom, homFunctional, homScale, extensionEdges⟩ :=
    scalarFunctional_extension_of_bases E model field bases space sub functional scale
  refine ⟨hom, homFunctional, homScale, ?_⟩
  intro generator h
  have edge := values generator h
  have inSpan := edge_mem_domain E ((realize_mapsTo E ![spanHom, span, scalars] 0 1 2).mp functional.1).1 edge
  exact extensionEdges generator one inSpan edge



end OAI.PartitionConsistency.InternalIndependentFunctionalExtension

end

/- InternalBlockTags · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Tags for a finite list of block indicators

Only the internally finite list being tested is tagged. Finite choice picks
one coordinate in each listed block, and disjointness makes the tags
injective. No selector for the full family of blocks is constructed.
-/

namespace OAI.PartitionConsistency.InternalBlockTags

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalBlockIndicators InternalCoordinateTags InternalFiniteChoice InternalFiniteRanges InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

def chosenCoordinate : Formula 5 :=
  .ex (.ex (.ex ((edge 0 3 5).conj ((edge 1 6 5).conj
    ((edge 2 6 7).conj (Formula.mem 4 7))))))

private theorem realize_chosenCoordinate (list indicators blocks i c : M) :
    Realize E (Fin.snoc (Fin.snoc ![list, indicators, blocks] i) c) chosenCoordinate ↔
      ∃ vector label set, EdgeSpec E list i vector ∧ EdgeSpec E indicators label vector ∧
        EdgeSpec E blocks label set ∧ E c set := by
  simp [chosenCoordinate, Realize, realize_edge]

/-- Finite choice and disjointness give injective coordinate tags for a
finite injective list of block indicators. -/
theorem exists_blockTags (model : Models E ZF)
    {w n domain indices blocks indicators indicatorImage vectorList : M}
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w)
    (indicatorInj : Realize E ![indicators, indices, indicatorImage] (injection 0 1 2))
    (listInj : Realize E ![vectorList, n, indicatorImage] (injection 0 1 2))
    (indicatorSpec : ∀ a vector, EdgeSpec E indicators a vector → ∃ set, EdgeSpec E blocks a set)
    (blockSub : ∀ a set, E a indices → EdgeSpec E blocks a set → ∀ c, E c set → E c domain)
    (blockNonempty : ∀ a set, E a indices → EdgeSpec E blocks a set → ∃ c, E c set)
    (disjoint : ∀ a b sa sb c, E a indices → E b indices → EdgeSpec E blocks a sa →
      EdgeSpec E blocks b sb → E c sa → E c sb → a = b)
    (imageSpec : ∀ vector, E vector indicatorImage ↔
      ∃ a, E a indices ∧ EdgeSpec E indicators a vector) :
    ∃ tags, Realize E ![tags, n, domain] (injection 0 1 2) ∧
      ∀ i c, E i n → EdgeSpec E tags i c →
        ∃ vector label set, EdgeSpec E vectorList i vector ∧ EdgeSpec E indicators label vector ∧
          EdgeSpec E blocks label set ∧ E c set := by
  have list := (realize_injection E ![vectorList, n, indicatorImage] 0 1 2).mp listInj
  have lm := (realize_mapsTo E ![vectorList, n, indicatorImage] 0 1 2).mp list.1
  have im := (realize_mapsTo E ![indicators, indices, indicatorImage] 0 1 2).mp
    ((realize_injection E ![indicators, indices, indicatorImage] 0 1 2).mp indicatorInj).1
  have candidates (i : M) (hi : E i n) : ∃ c, E c domain ∧
      Realize E (Fin.snoc (Fin.snoc ![vectorList, indicators, blocks] i) c) chosenCoordinate := by
    obtain ⟨vector, listEdge, _⟩ := ((realize_functionOn E ![vectorList, n] 0 1).mp lm.1).2 i hi
    obtain ⟨label, labelIn, indicatorEdge⟩ := (imageSpec vector).mp (lm.2 i vector hi listEdge)
    obtain ⟨set, setEdge⟩ := indicatorSpec label vector indicatorEdge
    obtain ⟨c, hc⟩ := blockNonempty label set labelIn setEdge
    exact ⟨c, blockSub label set labelIn setEdge c hc,
      (realize_chosenCoordinate E vectorList indicators blocks i c).mpr ⟨vector, label, set, listEdge, indicatorEdge, setEdge, hc⟩⟩
  obtain ⟨tags, graph, chosen⟩ := exists_bounded_finiteChoiceGraph E model hOmega hn
    chosenCoordinate ![vectorList, indicators, blocks] candidates
  have maps : Realize E ![tags, n, domain] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, n, domain] 0 1 2).mpr
      ⟨graph, fun i c hi edge => (chosen i c hi edge).1⟩
  have chosenSpec (i c : M) (hi : E i n) (edge : EdgeSpec E tags i c) :=
    (realize_chosenCoordinate E vectorList indicators blocks i c).mp (chosen i c hi edge).2
  refine ⟨tags, (realize_injection E ![tags, n, domain] 0 1 2).mpr ⟨maps, ?_⟩, chosenSpec⟩
  intro i j c hi hj it jt
  obtain ⟨vi, ai, si, iv, ia, ib, ci⟩ := chosenSpec i c hi it
  obtain ⟨vj, aj, sj, jv, ja, jb, cj⟩ := chosenSpec j c hj jt
  have aiIn := edge_mem_domain E im.1 ia
  have ajIn := edge_mem_domain E im.1 ja
  have sameLabel := disjoint ai aj si sj c aiIn ajIn ib jb ci cj
  subst aj
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![indicators, indices] 0 1).mp im.1).2 ai aiIn
  have sameVector := (unique vi ia).trans (unique vj ja).symm
  exact list.2 i j vi hi hj iv (sameVector.symm ▸ jv)

end OAI.PartitionConsistency.InternalBlockTags

end

/- InternalBlockIndependence · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Independence of disjoint block indicators

Finite choice tags the blocks in one finite combination. Evaluation at a tag
then isolates its coefficient. This does not choose a coordinate for every
block in the family.
-/

namespace OAI.PartitionConsistency.InternalBlockIndependence

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalFields InternalFunctionVectorSpace
open InternalPointwiseLaws InternalScalarActionLaws InternalCoordinateEvaluation
open InternalCoordinateTags InternalCoordinateTrackerFold InternalBlockIndicators InternalBlockTags
open InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

/-- The image of a disjoint block-indicator injection is linearly independent
in the internal finite-list sense. -/
theorem block_indicators_independent (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add mul zero one vectors vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector indicators indicatorImage code coefficients : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (blockGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (indicatorInj : Realize E ![indicators, indices, vectors] (injection 0 1 2))
    (indicatorValues : ∀ a vector, EdgeSpec E indicators a vector → ∃ set,
      EdgeSpec E blocks a set ∧ IndicatorSpec E domain zero one set vector)
    (blockSub : ∀ a set, E a indices → EdgeSpec E blocks a set → ∀ c, E c set → E c domain)
    (blockNonempty : ∀ a set, E a indices → EdgeSpec E blocks a set → ∃ c, E c set)
    (disjoint : ∀ a b sa sb c, E a indices → E b indices → EdgeSpec E blocks a sa →
      EdgeSpec E blocks b sb → E c sa → E c sb → a = b)
    (imageSpec : ∀ vector, E vector indicatorImage ↔
      ∃ a, E a indices ∧ EdgeSpec E indicators a vector)
    (combination : Combination E w scalars indicatorImage alphabet code coefficients)
    (zeroFold : WordFold E w alphabet vectorEval vectors zeroVector code zeroVector) :
    ∀ i c, EdgeSpec E coefficients i c → c = zero := by
  intro targetIndex targetCoefficient coefficientEdge
  obtain ⟨n, vectorList, word, hn, coefMap, vectorInj, wordMap, codePair, terms⟩ := combination
  have cm := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coefMap
  have targetIndexIn := edge_mem_domain E cm.1 coefficientEdge
  have injImage : Realize E ![indicators, indices, indicatorImage] (injection 0 1 2) := by
    have imgMap := (realize_injection E ![indicators, indices, vectors] 0 1 2).mp indicatorInj
    refine (realize_injection E ![indicators, indices, indicatorImage] 0 1 2).mpr ⟨?_, imgMap.2⟩
    have m := (realize_mapsTo E ![indicators, indices, vectors] 0 1 2).mp imgMap.1
    exact (realize_mapsTo E ![indicators, indices, indicatorImage] 0 1 2).mpr
      ⟨m.1, fun a vector ha edge => (imageSpec vector).mpr ⟨a, ha, edge⟩⟩
  obtain ⟨tags, tagInj, tagValues⟩ := exists_blockTags E model hOmega hn injImage vectorInj
    (fun a vector edge => by obtain ⟨set, h, _⟩ := indicatorValues a vector edge; exact ⟨set, h⟩)
    blockSub blockNonempty disjoint imageSpec
  obtain ⟨tagImage, tagInverse, tagImageSpec, tagInverseInj, tagInverseEdges⟩ := exists_injectionImageInverse E model tagInj
  have inverseMap := ((realize_injection E ![tagInverse, tagImage, n] 0 1 2).mp tagInverseInj).1
  have listMap := ((realize_injection E ![vectorList, n, indicatorImage] 0 1 2).mp vectorInj).1
  obtain ⟨units, _, unitEdges⟩ := exists_composition E model inverseMap listMap
  have tm := (realize_mapsTo E ![tags, n, domain] 0 1 2).mp
    ((realize_injection E ![tags, n, domain] 0 1 2).mp tagInj).1
  obtain ⟨target, targetTag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 targetIndex targetIndexIn
  have targetIn := tm.2 targetIndex target targetIndexIn targetTag
  obtain ⟨targetVector, targetLabel, targetSet, targetList, targetIndicator, targetBlock, targetMember⟩ :=
    tagValues targetIndex target targetIndexIn targetTag
  have list := (realize_injection E ![vectorList, n, indicatorImage] 0 1 2).mp vectorInj
  have listM := (realize_mapsTo E ![vectorList, n, indicatorImage] 0 1 2).mp list.1
  have indicatorM := (realize_mapsTo E ![indicators, indices, vectors] 0 1 2).mp
    ((realize_injection E ![indicators, indices, vectors] 0 1 2).mp indicatorInj).1
  have targetLabelIn := edge_mem_domain E indicatorM.1 targetIndicator
  have valueAtTarget (coordinate unit : M) (edge : EdgeSpec E units coordinate unit) (y : M) :
      EdgeSpec E unit target y ↔ E target domain ∧
        ((target = coordinate ∧ y = one) ∨ (target ≠ coordinate ∧ y = zero)) := by
    obtain ⟨_, i, invEdge, listEdge⟩ := (unitEdges coordinate unit).mp edge
    obtain ⟨_, hi, tagEdge⟩ := (tagInverseEdges coordinate i).mp invEdge
    obtain ⟨vec, label, set, listEdge', indicatorEdge, blockEdge, member⟩ := tagValues i coordinate hi tagEdge
    obtain ⟨_, _, uniqueVec⟩ := ((realize_functionOn E ![vectorList, n] 0 1).mp listM.1).2 i hi
    have eqVec := (uniqueVec vec listEdge').trans (uniqueVec unit listEdge).symm
    subst vec
    obtain ⟨otherSet, otherBlock, indicator⟩ := indicatorValues label unit indicatorEdge
    have labelIn := edge_mem_domain E indicatorM.1 indicatorEdge
    obtain ⟨_, _, uniqueBlock⟩ := ((realize_functionOn E ![blocks, indices] 0 1).mp blockGraph).2 label labelIn
    have sameSet := (uniqueBlock otherSet otherBlock).trans (uniqueBlock set blockEdge).symm
    subst otherSet
    have inSetIff : E target set ↔ target = coordinate := by
      constructor
      · intro h
        have eqLabel := disjoint targetLabel label targetSet set target targetLabelIn labelIn targetBlock blockEdge targetMember h
        subst label
        obtain ⟨_, _, indicatorUnique⟩ := ((realize_functionOn E ![indicators, indices] 0 1).mp indicatorM.1).2 targetLabel targetLabelIn
        have equalVector := (indicatorUnique targetVector targetIndicator).trans (indicatorUnique unit indicatorEdge).symm
        have equalIndex := list.2 targetIndex i targetVector targetIndexIn hi targetList (equalVector ▸ listEdge)
        subst i
        obtain ⟨_, _, tagUnique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 targetIndex targetIndexIn
        exact (tagUnique target targetTag).trans (tagUnique coordinate tagEdge).symm
      · intro eq
        exact eq.symm ▸ member
    rw [indicator.2 target y, inSetIff]
  have wordTerms (i : M) (hi : E i n) : ∃ coefficient coordinate unit letter,
      EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i coordinate ∧
      EdgeSpec E units coordinate unit ∧ EdgeSpec E word i letter ∧
      OrderedPairSpec E letter coefficient unit := by
    obtain ⟨coefficient, vector, letter, coefEdge, vectorEdge, wordEdge, letterPair⟩ := terms i hi
    obtain ⟨coordinate, tagEdge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 i hi
    have inverseEdge := (tagInverseEdges coordinate i).mpr
      ⟨(tagImageSpec coordinate).mpr ⟨i, hi, tagEdge⟩, hi, tagEdge⟩
    exact ⟨coefficient, coordinate, vector, letter, coefEdge, tagEdge,
      (unitEdges coordinate vector).mpr ⟨(tagImageSpec coordinate).mpr ⟨i, hi, tagEdge⟩, i, inverseEdge, vectorEdge⟩,
      wordEdge, letterPair⟩
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨evaluation, _, evaluationValues⟩ := exists_coordinateEvaluation E model targetIn (fun f hf => (full f).mp hf)
  obtain ⟨scalarProduct, scalarEval, scalarProductCart, scalarEvalMap, scalarValues⟩ :=
    exists_scalarCombinationStep E model targetIn (fun f hf => (full f).mp hf) scalarCart field.scalarLaws.addGroup.2.2.1
      field.scalarLaws.mulMap setup.1
  obtain ⟨k, hk, succK⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 n hn
  have scalarFold := tracker_computes_coordinateFold E model hOmega hn succK field scalarCart scalarValues
    wordMap codePair tagInj coefMap targetIn valueAtTarget wordTerms (.inl ⟨_, targetIndexIn, targetTag, coefficientEdge⟩)
  have coordinateValue := coordinate_wordFold_simulation E model hOmega targetIn (fun f hf => (full f).mp hf) scalarCart
    field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap actionCart actionMap addSpec actionSpec setup
    scalarProductCart scalarEvalMap scalarValues evaluationValues zeroIn zeroValues zeroFold scalarFold
  exact ((zeroValues target targetCoefficient).mp coordinateValue).2

end OAI.PartitionConsistency.InternalBlockIndependence

end
