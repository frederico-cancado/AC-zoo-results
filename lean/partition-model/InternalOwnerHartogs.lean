import InternalFiniteOrdinalTypes
import InternalPowerSets

/-!
# The finite-subset Hartogs bound for owner blocks

The target is exactly the product of the internal set of finite subsets of
the character set with omega. Given disjoint finite nonempty blocks, an owner
function and finite owner holdings, the associated owner-set map contradicts
the Hartogs property. Construction of these hypotheses from the fixed-field
basis remains separate.
-/

namespace OAI.PartitionConsistency.InternalOwnerHartogs

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteOwnerSets InternalFiniteOrdinalTypes InternalHartogs

variable {M : Type*} (E : M → M → Prop)

/-- ZF constructs the internal set of all finite subsets of a given set. -/
theorem exists_finiteSubsetSet (model : Models E ZF) (characters : M) :
    ∃ finiteSets, ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula := by
  obtain ⟨power, hp⟩ := exists_powerSet E model characters
  let p : Formula 1 := finiteSet 0
  obtain ⟨finiteSets, hs⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) Fin.elim0 power
  exact ⟨finiteSets, fun a => (hs a).trans
    (and_congr (hp a) (realize_finiteSet E (Fin.snoc Fin.elim0 a) 0))⟩

/-- ZF constructs the exact finite-subset product and its Hartogs ordinal. -/
theorem exists_finiteSubsetHartogsSetup (model : Models E ZF) (characters : M) :
    ∃ finiteSets w target theta,
      (∀ a, E a finiteSets ↔ (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula) ∧
      Realize E ![w] (omega 0) ∧ Realize E ![target, finiteSets, w] (cartesian 0 1 2) ∧
      Realize E ![target, theta] (hartogsFor 0 1) := by
  obtain ⟨finiteSets, finiteSpec⟩ := exists_finiteSubsetSet E model characters
  obtain ⟨w, wInd, wLeast⟩ := exists_omega E model
  have hw := (realize_omega E ![w] 0).mpr ⟨wInd, wLeast⟩
  obtain ⟨target, product⟩ := exists_cartesian E model finiteSets w
  obtain ⟨theta, htheta, _⟩ := existsUnique_hartogs E model target
  exact ⟨finiteSets, w, target, theta, finiteSpec, hw, product,
    (realize_hartogsFor E ![target, theta] 0 1).mpr htheta⟩

/-- Finite nonempty blocks and an owner map determine the owner-set map
into the internal finite-subset set. -/
theorem exists_finiteOwnerLabelMap (model : Models E ZF)
    {indices points characters finiteSets blocks owner : M}
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (ownerMap : Realize E ![owner, points, characters] (mapsTo 0 1 2))
    (blockSub : ∀ i block, E i indices → EdgeSpec E blocks i block → ∀ c, E c block → E c points)
    (blockFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockNonempty : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ c, E c block) :
    ∃ labels, Realize E ![labels, indices, finiteSets] (mapsTo 0 1 2) ∧
      (∀ i a, EdgeSpec E labels i a ↔ E i indices ∧
        ∃ block, EdgeSpec E blocks i block ∧
          ∀ b, E b a ↔ ∃ c, E c block ∧ EdgeSpec E owner c b) ∧
      ∀ i a, E i indices → EdgeSpec E labels i a → ∃ b, E b a := by
  have owner := (realize_mapsTo E ![owner, points, characters] 0 1 2).mp ownerMap
  obtain ⟨labels, graph, edges, finiteNonempty⟩ :=
    exists_finiteOwnerSetGraph E model blocksGraph owner.1 blockSub blockFinite blockNonempty
  refine ⟨labels, (realize_mapsTo E ![labels, indices, finiteSets] 0 1 2).mpr ⟨graph, ?_⟩,
    edges, fun i a hi edge => (finiteNonempty i a hi edge).2⟩
  intro i a hi edge
  obtain ⟨_, block, blockEdge, image⟩ := (edges i a).mp edge
  refine (finiteSpec a).mpr ⟨?_, (finiteNonempty i a hi edge).1⟩
  intro b hb
  obtain ⟨c, hc, ownerEdge⟩ := (image b).mp hb
  exact owner.2 c b (blockSub i block hi blockEdge c hc) ownerEdge

private def fiberMember : Formula 3 := edge 0 2 1

/-- Hartogs excludes a disjoint finite nonempty block family covered by
finite owner holdings. The target uses all finite subsets, including the
empty set, exactly as in the manuscript. -/
theorem no_disjoint_blocks_at_finiteSubsetHartogs (model : Models E ZF)
    {theta points characters finiteSets w target blocks owner : M}
    (hw : Realize E ![w] (omega 0))
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (product : Realize E ![target, finiteSets, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (blocksGraph : Realize E ![blocks, theta] (functionOn 0 1))
    (ownerMap : Realize E ![owner, points, characters] (mapsTo 0 1 2))
    (blockSub : ∀ i block, E i theta → EdgeSpec E blocks i block → ∀ c, E c block → E c points)
    (blockFinite : ∀ i block, E i theta → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockNonempty : ∀ i block, E i theta → EdgeSpec E blocks i block → ∃ c, E c block)
    (finiteHoldings : ∀ b, E b characters → ∃ holdings, Realize E ![holdings] finiteFormula ∧
      ∀ c, EdgeSpec E owner c b → E c holdings)
    (disjoint : ∀ i j bi bj c, E i theta → E j theta →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j) : False := by
  classical
  obtain ⟨labels, labelMap, labelSpec, nonempty⟩ :=
    exists_finiteOwnerLabelMap E model finiteSpec blocksGraph ownerMap blockSub blockFinite blockNonempty
  apply no_finiteFiberMap_at_hartogs E model hw hartogs labelMap product
  intro a ha
  by_cases occurs : ∃ i, E i theta ∧ EdgeSpec E labels i a
  · obtain ⟨i, hi, edge⟩ := occurs
    obtain ⟨b, hb⟩ := nonempty i a hi edge
    have bChar := ((finiteSpec a).mp ha).1 b hb
    obtain ⟨holdings, finite, contains⟩ := finiteHoldings b bChar
    exact finite_repeated_ownerSet_indices E model hb finite contains
      (fun i hi edge => ((labelSpec i a).mp edge).2) disjoint
  · obtain ⟨fiber, hf⟩ := (realize_separation E fiberMember).mp
      (model _ (IsZFAxiom.separation fiberMember)) ![labels, a] theta
    have spec (i : M) : E i fiber ↔ E i theta ∧ EdgeSpec E labels i a := by
      simpa [fiberMember, realize_edge] using hf i
    have emptyFiber : EmptySpec E fiber := fun i hi => occurs ⟨i, (spec i).mp hi⟩
    exact ⟨fiber, empty_is_finite E model emptyFiber, spec⟩

end OAI.PartitionConsistency.InternalOwnerHartogs
