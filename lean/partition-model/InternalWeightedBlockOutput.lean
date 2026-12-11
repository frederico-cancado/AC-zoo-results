import InternalFiniteIndexedFold
import InternalPointwiseOperations

/-! Conditional construction of the weighted block output graph. The only
order-independence hypothesis is the explicit word-reordering invariant. -/

namespace OAI.PartitionConsistency.InternalWeightedBlockOutput

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalWordInduction InternalGroupTable
open InternalFiniteSets InternalFunctionSpaces InternalFields InternalPointwiseOperations
open InternalEnumerationReordering InternalFiniteIndexedFold InternalZeroWordFold

variable {M : Type*} (E : M → M → Prop)

def weightedBlockValue {n : ℕ} (w scalars add zero blocks weighted i value : Fin n) : Formula n :=
  let restriction : Formula 10 := (functionOn 9 8).conj (.all (.all
    ((edge 9 10 11).iff ((mem 10 8).conj (edge 5 10 11)))))
  rename ![w, scalars, add, zero, blocks, weighted, i, value]
    (.ex (.ex ((edge 4 6 8).conj (restriction.conj (finiteIndexedFold 0 1 2 3 8 9 7)))))

theorem realize_weightedBlockValue {n : ℕ} (v : Fin n → M)
    (w scalars add zero blocks weighted i value : Fin n) :
    Realize E v (weightedBlockValue w scalars add zero blocks weighted i value) ↔
      ∃ block restricted, EdgeSpec E (v blocks) (v i) block ∧
        Realize E ![restricted, block] (functionOn 0 1) ∧
        (∀ c a, EdgeSpec E restricted c a ↔ E c block ∧ EdgeSpec E (v weighted) c a) ∧
        FiniteIndexedFold E (v w) (v scalars) (v add) (v zero) block restricted (v value) := by
  simp [weightedBlockValue, Realize, realize_edge, realize_functionOn, realize_finiteIndexedFold,
    iff_def, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]
  constructor
  · intro block edge restricted graph total properties fold
    exact ⟨block, edge, restricted, ⟨graph, total⟩, properties, fold⟩
  · intro block edge restricted graph total properties fold
    exact ⟨block, edge, restricted, ⟨⟨graph, total⟩, properties⟩, fold⟩

set_option maxHeartbeats 1200000 in
theorem weightedBlockValue_total (model : Models E ZF)
    {w scalars square add zero domain indices blocks weighted i : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E scalars square add zero)
    (weightedMap : Realize E ![weighted, domain, scalars] (mapsTo 0 1 2))
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (invariant : ∀ x y a b, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x a → WordFold E w scalars add scalars zero y b → a = b)
    (hi : E i indices) : ∃! a, Realize E ![w, scalars, add, zero, blocks, weighted, i, a]
      (weightedBlockValue 0 1 2 3 4 5 6 7) := by
  have wm := (realize_mapsTo E ![weighted, domain, scalars] 0 1 2).mp weightedMap
  have blocksTotal := ((realize_functionOn E ![blocks, indices] 0 1).mp blocksGraph).2
  have meaning (i a : M) := realize_weightedBlockValue E ![w, scalars, add, zero, blocks, weighted, i, a] 0 1 2 3 4 5 6 7
  obtain ⟨block, blockEdge, blockUnique⟩ := blocksTotal i hi
  obtain ⟨restricted, graph, edges⟩ := exists_graphRestriction E model wm.1 (blocksSubset i block · hi blockEdge)
  have restrictedMap : Realize E ![restricted, block, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, block, scalars] 0 1 2).mpr
      ⟨graph, fun c a hc edge => wm.2 c a (blocksSubset i block c hi blockEdge hc) ((edges c a).mp edge).2⟩
  obtain ⟨a, _, fold⟩ := exists_finiteIndexedFold E model omegaSpec group
    (blocksFinite i block hi blockEdge) restrictedMap
  refine ⟨a, (meaning i a).mpr ⟨block, restricted, blockEdge, graph, edges, fold⟩, ?_⟩
  intro b hb
  obtain ⟨block', restricted', blockEdge', graph', edges', fold'⟩ := (meaning i b).mp hb
  have eqBlock := (blockUnique block' blockEdge').trans (blockUnique block blockEdge).symm
  subst block'
  have eqGraph := graph_eq_of_edges E model graph' graph (fun c x => (edges' c x).trans (edges c x).symm)
  subst restricted'
  exact finiteIndexedFold_unique_of_reordering E model invariant fold' fold


#print axioms weightedBlockValue_total

end OAI.PartitionConsistency.InternalWeightedBlockOutput
