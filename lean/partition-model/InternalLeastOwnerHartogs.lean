import InternalOwnerHartogs
import InternalFiniteLinearOrder
import InternalSubsetLexOrder

/-! A smaller owner bound when the characters are linearly ordered. -/

namespace OAI.PartitionConsistency.InternalLeastOwnerHartogs

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalFiniteRanges InternalFiniteLinearOrder
open InternalFiniteOwnerSets InternalOwnerHartogs InternalFiniteOrdinalTypes InternalHartogs
open InternalSubsetLexOrder

variable {M : Type*} (E : M → M → Prop)

/-- Any internal family of subsets of an ordinal has a definable linear order. -/
theorem ordinalCharacters_linearOrder (model : Models E ZF) {indices characters : M}
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (subsets : ∀ a, E a characters → ∀ i, E i a → E i indices) :
    ∃ relation, LinearOn E relation characters := by
  obtain ⟨power, hp⟩ := exists_powerSet E model indices
  obtain ⟨relation, order, _⟩ := exists_subsetLexOrder E model ordinalIndices hp
  have inPower (a : M) (ha : E a characters) : E a power := (hp a).mpr (subsets a ha)
  exact ⟨relation, fun x hx => order.1 x (inPower x hx),
    fun x y z hx hy hz => order.2.1 x y z (inPower x hx) (inPower y hy) (inPower z hz),
    fun x y hx hy => order.2.2 x y (inPower x hx) (inPower y hy)⟩

private def leastOwner : Formula 4 := .ex ((edge 0 2 4).conj (least 1 4 3))

private theorem realize_leastOwner (labels relation i a : M) :
    Realize E (Fin.snoc (Fin.snoc ![labels, relation] i) a) leastOwner ↔
      ∃ owners, EdgeSpec E labels i owners ∧ Least E relation owners a := by
  simp [leastOwner, Realize, realize_edge, realize_least]

/-- A definable linear order canonically selects one owner from each finite
nonempty block's owner set. -/
theorem exists_leastOwnerMap (model : Models E ZF)
    {indices points characters finiteSets blocks owner relation : M}
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (ownerMap : Realize E ![owner, points, characters] (mapsTo 0 1 2))
    (blockSub : ∀ i block, E i indices → EdgeSpec E blocks i block → ∀ c, E c block → E c points)
    (blockFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockNonempty : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ c, E c block)
    (order : LinearOn E relation characters) :
    ∃ selected, Realize E ![selected, indices, characters] (mapsTo 0 1 2) ∧
      ∀ i a, E i indices → EdgeSpec E selected i a →
        ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ EdgeSpec E owner c a := by
  obtain ⟨labels, labelMap, labelSpec, nonempty⟩ :=
    exists_finiteOwnerLabelMap E model finiteSpec blocksGraph ownerMap blockSub blockFinite blockNonempty
  have lm := (realize_mapsTo E ![labels, indices, finiteSets] 0 1 2).mp labelMap
  have values := ((realize_functionOn E ![labels, indices] 0 1).mp lm.1).2
  have total (i : M) (hi : E i indices) :
      ∃! a, Realize E (Fin.snoc (Fin.snoc ![labels, relation] i) a) leastOwner := by
    obtain ⟨owners, edge, uniqueOwners⟩ := values i hi
    have ownersIn := lm.2 i owners hi edge
    obtain ⟨a, leastA, uniqueA⟩ := finite_set_has_unique_least E model
      ((finiteSpec owners).mp ownersIn).2 ((finiteSpec owners).mp ownersIn).1 order
      (nonempty i owners hi edge)
    refine ⟨a, (realize_leastOwner E labels relation i a).mpr ⟨owners, edge, leastA⟩, ?_⟩
    intro b hb
    obtain ⟨other, edgeOther, leastB⟩ := (realize_leastOwner E labels relation i b).mp hb
    have same := (uniqueOwners other edgeOther).trans (uniqueOwners owners edge).symm
    subst other
    exact uniqueA b leastB
  obtain ⟨selected, on, edges⟩ := exists_functionGraph E model leastOwner ![labels, relation] indices total
  have spec (i a : M) (edge : EdgeSpec E selected i a) : E i indices ∧
      ∃ owners, EdgeSpec E labels i owners ∧ Least E relation owners a :=
    ((edges i a).mp ((realize_edge E ![selected, i, a] 0 1 2).mpr edge)).imp_right
      ((realize_leastOwner E labels relation i a).mp)
  have chosen (i a : M) (hi : E i indices) (edge : EdgeSpec E selected i a) :
      E a characters ∧ ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ EdgeSpec E owner c a := by
    obtain ⟨_, owners, eo, leastA⟩ := spec i a edge
    have ownersIn := lm.2 i owners hi eo
    obtain ⟨_, block, blockEdge, ownerImage⟩ := (labelSpec i owners).mp eo
    obtain ⟨c, hc, ownerEdge⟩ := (ownerImage a).mp leastA.1
    exact ⟨((finiteSpec owners).mp ownersIn).1 a leastA.1, block, c, blockEdge, hc, ownerEdge⟩
  exact ⟨selected, (realize_mapsTo E ![selected, indices, characters] 0 1 2).mpr
    ⟨on, fun i a hi edge => (chosen i a hi edge).1⟩, fun i a hi edge => (chosen i a hi edge).2⟩

private def fiberMember : Formula 3 := edge 0 2 1

/-- For linearly ordered characters, disjoint blocks covered by finite owner
holdings cannot be indexed by the Hartogs ordinal of characters times omega. -/
theorem no_disjoint_blocks_at_ownerProductHartogs (model : Models E ZF)
    {theta points characters finiteSets w target blocks owner relation : M}
    (hw : Realize E ![w] (omega 0))
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (product : Realize E ![target, characters, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (blocksGraph : Realize E ![blocks, theta] (functionOn 0 1))
    (ownerMap : Realize E ![owner, points, characters] (mapsTo 0 1 2))
    (blockSub : ∀ i block, E i theta → EdgeSpec E blocks i block → ∀ c, E c block → E c points)
    (blockFinite : ∀ i block, E i theta → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockNonempty : ∀ i block, E i theta → EdgeSpec E blocks i block → ∃ c, E c block)
    (finiteHoldings : ∀ b, E b characters → ∃ holdings, Realize E ![holdings] finiteFormula ∧
      ∀ c, EdgeSpec E owner c b → E c holdings)
    (disjoint : ∀ i j bi bj c, E i theta → E j theta →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (order : LinearOn E relation characters) : False := by
  obtain ⟨selected, selectedMap, selectedSpec⟩ :=
    exists_leastOwnerMap E model finiteSpec blocksGraph ownerMap blockSub blockFinite blockNonempty order
  apply no_finiteFiberMap_at_hartogs E model hw hartogs selectedMap product
  intro a ha
  obtain ⟨holdings, finiteHoldingsA, contains⟩ := finiteHoldings a ha
  obtain ⟨met, finiteMet, metSpec⟩ := finite_indices_meeting_finite_set E model finiteHoldingsA disjoint
  obtain ⟨fiber, raw⟩ := (realize_separation E fiberMember).mp
    (model _ (IsZFAxiom.separation fiberMember)) ![selected, a] theta
  have spec (i : M) : E i fiber ↔ E i theta ∧ EdgeSpec E selected i a := by
    simpa [fiberMember, realize_edge] using raw i
  refine ⟨fiber, finite_of_subset E model finiteMet ?_, spec⟩
  intro i hi
  obtain ⟨inTheta, edge⟩ := (spec i).mp hi
  obtain ⟨block, c, blockEdge, inBlock, owned⟩ := selectedSpec i a inTheta edge
  exact (metSpec i).mpr ⟨inTheta, block, c, blockEdge, inBlock, contains c owned⟩

/-- Under the smaller owner-product Hartogs bound, some proposal escapes
rejection whenever rejection would make all its blocks owner-covered. -/
theorem exists_unrejected_of_orderedOwnerCoverage (model : Models E ZF)
    {theta proposals blocks owner points characters finiteSets w target r relation : M}
    (hw : Realize E ![w] (omega 0))
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (product : Realize E ![target, characters, w] (cartesian 0 1 2))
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
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (order : LinearOn E relation characters) :
    ∃ i x, E i theta ∧ EdgeSpec E proposals i x ∧ ¬ E x r := by
  classical
  by_contra none
  have allRejected : ∀ i x, E i theta → EdgeSpec E proposals i x → E x r := by
    intro i x hi edge
    by_contra notRejected
    exact none ⟨i, x, hi, edge, notRejected⟩
  exact no_disjoint_blocks_at_ownerProductHartogs E model hw finiteSpec product hartogs blockGraph ownerMap
    (coverage allRejected) blockFinite blockNonempty finiteHoldings disjoint order

#print axioms exists_leastOwnerMap
#print axioms ordinalCharacters_linearOrder
#print axioms no_disjoint_blocks_at_ownerProductHartogs
#print axioms exists_unrejected_of_orderedOwnerCoverage

end OAI.PartitionConsistency.InternalLeastOwnerHartogs
