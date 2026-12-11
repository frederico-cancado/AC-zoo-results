import InternalTerminalProposal
import InternalOwnerGraph
import InternalFiniteRanges
import InternalWordInduction
import InternalOwnerHartogs

/-!
# Finite holdings from terminal proposals

For one character, a winning owner graph and ordinal-indexed proposals give
an internal finite set containing all owned points. If an unrejected proposal
exists, its terminal block contains the holdings; otherwise there are no
owned points. The graph correspondences are explicit hypotheses.
-/

namespace OAI.PartitionConsistency.InternalOwnerHoldings

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteRanges InternalTerminalProposal InternalWinningOffers InternalWordInduction
open InternalOwnerHartogs InternalHartogs

variable {M : Type*} (E : M → M → Prop)

private def holdingMember : Formula 3 := edge 0 2 1

/-- A character's holdings form an internal finite set, under the stated
ordinal-proposal and owner-graph specifications. -/
theorem exists_finiteHoldings {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3)) (v : Fin n → M)
    (s r theta proposals blocks projection owner points character : M)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (proposalGraph : Realize E ![proposals, theta] (functionOn 0 1))
    (blockGraph : Realize E ![blocks, theta] (functionOn 0 1))
    (ownerGraph : Realize E ![owner, points] (functionOn 0 1))
    (proposalMember : ∀ i x, E i theta → EdgeSpec E proposals i x → E x s)
    (proposalIndex : ∀ x, E x s → EdgeSpec E projection x character →
      ∃ i, E i theta ∧ EdgeSpec E proposals i x)
    (earlierSpec : ∀ i x y, E i theta → EdgeSpec E proposals i x →
      (Realize E (Fin.snoc (Fin.snoc v x) y) earlier ↔ ∃ j, E j i ∧ EdgeSpec E proposals j y))
    (blockSpec : ∀ i x set, E i theta → EdgeSpec E proposals i x → EdgeSpec E blocks i set →
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block ↔ E c set)
    (blockFinite : ∀ i set, E i theta → EdgeSpec E blocks i set → Realize E ![set] finiteFormula)
    (ownerSound : ∀ c, EdgeSpec E owner c character → ∃ x,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c) (winning earlier block better) ∧
      EdgeSpec E projection x character)
    (fixed : ∀ x, E x r ↔ E x s ∧
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
        ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
          Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better) :
    ∃ holdings, Realize E ![holdings] finiteFormula ∧
      ∀ c, EdgeSpec E owner c character → E c holdings := by
  classical
  obtain ⟨holdings, hHoldings⟩ := (realize_separation E holdingMember).mp
    (model _ (IsZFAxiom.separation holdingMember)) ![owner, character] points
  have spec (c : M) : E c holdings ↔ E c points ∧ EdgeSpec E owner c character := by
    simpa [holdingMember, realize_edge] using hHoldings c
  have contains (c : M) (edge : EdgeSpec E owner c character) : E c holdings :=
    (spec c).mpr ⟨edge_mem_domain E ownerGraph edge, edge⟩
  refine ⟨holdings, ?_, contains⟩
  by_cases has : ∃ i x, E i theta ∧ EdgeSpec E proposals i x ∧ ¬ E x r
  · obtain ⟨i, terminal, hi, terminalEdge, _, _, allWon⟩ :=
      terminal_block_of_unrejected E model earlier block better v s r theta proposals
        ordinalTheta proposalGraph proposalMember earlierSpec fixed has
    obtain ⟨set, setEdge, _⟩ := ((realize_functionOn E ![blocks, theta] 0 1).mp blockGraph).2 i hi
    apply finite_of_subset E model (blockFinite i set hi setEdge)
    intro c hc
    obtain ⟨x, win, proj⟩ := ownerSound c ((spec c).mp hc).2
    have xIn := ((realize_winning E earlier block better v s r x c).mp win).1.1
    have xIndex := proposalIndex x xIn proj
    exact (blockSpec i terminal set hi terminalEdge setEdge c).mp (allWon x c xIndex win)
  · apply empty_is_finite E model
    intro c hc
    obtain ⟨x, win, proj⟩ := ownerSound c ((spec c).mp hc).2
    have xIn := ((realize_winning E earlier block better v s r x c).mp win).1.1
    obtain ⟨i, hi, edge⟩ := proposalIndex x xIn proj
    have rejected : E x r := by
      by_contra notRejected
      exact has ⟨i, x, hi, edge, notRejected⟩
    exact no_winner_of_all_rejected E earlier block better v s r fixed x c rejected win

/-- If all of a character's blocks would be covered by an owner map with
finite holdings, the Hartogs bound forces at least one proposal to escape
rejection. The coverage and block data are supplied explicitly. -/
theorem exists_unrejected_of_ownerCoverage (model : Models E ZF)
    {theta proposals blocks owner points characters finiteSets w target r : M}
    (hw : Realize E ![w] (omega 0))
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (product : Realize E ![target, finiteSets, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (blockGraph : Realize E ![blocks, theta] (functionOn 0 1))
    (ownerMap : Realize E ![owner, points, characters] (mapsTo 0 1 2))
    (coverage : (∀ i x, E i theta → EdgeSpec E proposals i x → E x r) →
      ∀ i set, E i theta → EdgeSpec E blocks i set → ∀ c, E c set → E c points)
    (blockFinite : ∀ i set, E i theta → EdgeSpec E blocks i set → Realize E ![set] finiteFormula)
    (blockNonempty : ∀ i set, E i theta → EdgeSpec E blocks i set → ∃ c, E c set)
    (finiteHoldings : ∀ b, E b characters → ∃ holdings, Realize E ![holdings] finiteFormula ∧
      ∀ c, EdgeSpec E owner c b → E c holdings)
    (disjoint : ∀ i j bi bj c, E i theta → E j theta →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j) :
    ∃ i x, E i theta ∧ EdgeSpec E proposals i x ∧ ¬ E x r := by
  classical
  by_contra none
  have allRejected : ∀ i x, E i theta → EdgeSpec E proposals i x → E x r := by
    intro i x hi edge
    by_contra notRejected
    exact none ⟨i, x, hi, edge, notRejected⟩
  exact no_disjoint_blocks_at_finiteSubsetHartogs E model hw finiteSpec product hartogs blockGraph ownerMap
    (coverage allRejected) blockFinite blockNonempty finiteHoldings disjoint

end OAI.PartitionConsistency.InternalOwnerHoldings
