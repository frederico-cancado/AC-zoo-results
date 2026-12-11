import InternalFiniteFiberRanks
import InternalOrdinalChoice
import InternalFiniteRanges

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
