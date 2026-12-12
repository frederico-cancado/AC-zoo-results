import InternalBlockAllocation
import InternalLeastOwnerHartogs

/-! Allocation using linearly ordered owners and their product Hartogs bound. -/

namespace OAI.PartitionConsistency.InternalOrderedOwnerAllocation

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOrdinalBounds InternalOrdinalOrder InternalOrdinalChoice InternalFiniteRanges
open InternalHartogs InternalRejectionFixedPoint InternalWinningOffers InternalOwnerGraph
open InternalOfferedPoints InternalOwnerHoldings InternalTerminalProposal InternalBlockAllocation
open InternalFiniteLinearOrder InternalLeastOwnerHartogs

variable {M : Type*} (E : M → M → Prop)

private def ownerMember : Formula 3 := edge 0 2 1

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

#print axioms exists_allocatedBlocks_orderedOwners
#print axioms exists_allocatedBlocks_ordinalCharacters

end OAI.PartitionConsistency.InternalOrderedOwnerAllocation
