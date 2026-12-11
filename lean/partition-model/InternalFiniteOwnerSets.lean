import InternalPowerSets
import InternalFiniteRanges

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

private def ownerSet : Formula 4 :=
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

private def pointIndex : Formula 4 :=
  (Formula.mem 3 1).conj (.ex ((edge 0 3 4).conj (Formula.mem 2 4)))

private theorem realize_pointIndex (blocks indices point i : M) :
    Realize E (Fin.snoc (Fin.snoc ![blocks, indices] point) i) pointIndex ↔
      E i indices ∧ ∃ block, EdgeSpec E blocks i block ∧ E point block := by
  simp [pointIndex, Realize, realize_edge]

private def inAnyBlock : Formula 3 := .ex (pointIndex)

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

private def equalOwnerSetIndex : Formula 3 := edge 0 2 1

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
