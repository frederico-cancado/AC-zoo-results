import InternalOrderedOwnerAllocation
import InternalUniformProposalRuns
import InternalConstructedCharacterHartogsProposals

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

private def firstCoordinate : Formula 2 := .ex (orderedPair 0 1 2)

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

#print axioms realize_earlier
#print axioms realize_block
#print axioms realize_better
#print axioms exists_proposalCharacterProjection
#print axioms exists_characterProposalGraph
#print axioms characterProposals_of_uniformRuns
#print axioms priorityAt_of_uniformRuns
#print axioms allocation_of_uniformRuns
#print axioms characterHartogs_of_absorption
#print axioms bases_allocate_of_character_absorption

end OAI.PartitionConsistency.InternalProposalAllocationLanguage
