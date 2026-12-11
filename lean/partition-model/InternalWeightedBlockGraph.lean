import InternalWeightedBlockOutput

/-! Assemble conditional weighted block values into an internal graph, using
an abstract first-order presentation to avoid unfolding the formula in the
Replacement argument. -/

namespace OAI.PartitionConsistency.InternalWeightedBlockGraph

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFields
open InternalEnumerationReordering InternalFiniteIndexedFold InternalWeightedBlockOutput InternalZeroWordFold
open InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- The block-value rule assembles into a finite-support graph. Its sole
order-related premise is the explicitly stated reordering invariant. -/
theorem exists_weightedBlockGraph_of_reordering {n : ℕ} (model : Models E ZF)
    (p : Formula (n + 2)) (params : Fin n → M)
    {w scalars square add mul zero one domain indices blocks weighted source support weights : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightedMap : Realize E ![weighted, domain, scalars] (mapsTo 0 1 2))
    (weightMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (weightedTerms : ∀ c a, E c domain → EdgeSpec E weighted c a → ∃ weight coefficient,
      EdgeSpec E weights c weight ∧ EdgeSpec E source c coefficient ∧ StepValue E mul weight coefficient a)
    (sourceSupport : SupportSpec E domain zero source support) (finiteSupport : Realize E ![support] finiteFormula)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (invariant : ∀ x y a b, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x a → WordFold E w scalars add scalars zero y b → a = b)
    (meaning : ∀ i a, Realize E (Fin.snoc (Fin.snoc params i) a) p ↔
      ∃ block restricted, EdgeSpec E blocks i block ∧
        Realize E ![restricted, block] (functionOn 0 1) ∧
        (∀ c x, EdgeSpec E restricted c x ↔ E c block ∧ EdgeSpec E weighted c x) ∧
        FiniteIndexedFold E w scalars add zero block restricted a) :
    ∃ result resultSupport, Realize E ![result, indices, scalars] (mapsTo 0 1 2) ∧
      Realize E ![resultSupport] finiteFormula ∧ SupportSpec E indices zero result resultSupport ∧
      ∀ i a, EdgeSpec E result i a ↔ E i indices ∧ Realize E (Fin.snoc (Fin.snoc params i) a) p := by
  have spec (i a : M) : Realize E (Fin.snoc (Fin.snoc params i) a) p ↔
      Realize E ![w, scalars, add, zero, blocks, weighted, i, a] (weightedBlockValue 0 1 2 3 4 5 6 7) :=
    (meaning i a).trans (realize_weightedBlockValue E ![w, scalars, add, zero, blocks, weighted, i, a] 0 1 2 3 4 5 6 7).symm
  have total (i : M) (hi : E i indices) : ∃! a, Realize E (Fin.snoc (Fin.snoc params i) a) p := by
    obtain ⟨a, ha, unique⟩ := weightedBlockValue_total E model omegaSpec field.scalarLaws.addGroup
      weightedMap blocksGraph blocksFinite blocksSubset invariant hi
    exact ⟨a, (spec i a).mpr ha, fun b hb => unique b ((spec i b).mp hb)⟩
  obtain ⟨result, graph, edges⟩ := exists_functionGraph E model p params indices total
  have edge (i a : M) : EdgeSpec E result i a ↔ E i indices ∧ Realize E (Fin.snoc (Fin.snoc params i) a) p :=
    (realize_edge E ![result, i, a] 0 1 2).symm.trans (edges i a)
  have resultMap : Realize E ![result, indices, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![result, indices, scalars] 0 1 2).mpr ⟨graph, by
      intro i a _ h
      obtain ⟨_, _, _, _, _, indexedFold⟩ := (meaning i a).mp ((edge i a).mp h).2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, fold⟩ := indexedFold
      exact wordFold_result_mem E fold⟩
  obtain ⟨resultSupport, rsFinite, rsSpec⟩ := weightedBlockFold_has_finiteSupport E model omegaSpec field weightMap
    sourceSupport finiteSupport disjoint (by
      intro i a hi h
      obtain ⟨block, restricted, blockEdge, _, restrictedEdges, fold⟩ := (meaning i a).mp ((edge i a).mp h).2
      refine ⟨block, restricted, blockEdge, fold, ?_⟩
      intro c v hc ev
      have domainC := blocksSubset i block c hi blockEdge hc
      obtain ⟨weight, coefficient, ew, es, step⟩ := weightedTerms c v domainC ((restrictedEdges c v).mp ev).2
      exact ⟨coefficient, weight, domainC, es, ew, step⟩)
  exact ⟨result, resultSupport, resultMap, rsFinite, rsSpec, edge⟩

/-- Apply the construction to the pointwise product of the supplied weight
and source functions. The output is finite-support conditional on fold
invariance under reordering. -/
theorem exists_weightedBlockOutput_of_reordering (model : Models E ZF)
    {w scalars square add mul zero one domain indices blocks source support weights : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (sourceMap : Realize E ![source, domain, scalars] (mapsTo 0 1 2))
    (weightMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (sourceSupport : SupportSpec E domain zero source support) (finiteSupport : Realize E ![support] finiteFormula)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (invariant : ∀ x y a b, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x a → WordFold E w scalars add scalars zero y b → a = b) :
    ∃ weighted result resultSupport,
      Realize E ![weighted, domain, scalars] (mapsTo 0 1 2) ∧
      Realize E ![result, indices, scalars] (mapsTo 0 1 2) ∧
      Realize E ![resultSupport] finiteFormula ∧ SupportSpec E indices zero result resultSupport ∧
      (∀ c a, EdgeSpec E weighted c a ↔ E c domain ∧ ∃ weight coefficient,
        EdgeSpec E weights c weight ∧ EdgeSpec E source c coefficient ∧ StepValue E mul weight coefficient a) ∧
      ∀ i a, EdgeSpec E result i a ↔ E i indices ∧
        Realize E ![w, scalars, add, zero, blocks, weighted, i, a] (weightedBlockValue 0 1 2 3 4 5 6 7) := by
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨weighted, weightedMap, weightedEdges⟩ := exists_pointwiseFunction E model cart field.scalarLaws.mulMap weightMap sourceMap
  let p : Formula 8 := weightedBlockValue 0 1 2 3 4 5 6 7
  let params : Fin 6 → M := ![w, scalars, add, zero, blocks, weighted]
  have env (i a : M) : Fin.snoc (Fin.snoc params i) a = ![w, scalars, add, zero, blocks, weighted, i, a] := by
    funext j
    fin_cases j <;> rfl
  have meaning (i a : M) : Realize E (Fin.snoc (Fin.snoc params i) a) p ↔
      ∃ block restricted, EdgeSpec E blocks i block ∧
        Realize E ![restricted, block] (functionOn 0 1) ∧
        (∀ c x, EdgeSpec E restricted c x ↔ E c block ∧ EdgeSpec E weighted c x) ∧
        FiniteIndexedFold E w scalars add zero block restricted a := by
    rw [env]
    exact realize_weightedBlockValue E ![w, scalars, add, zero, blocks, weighted, i, a] 0 1 2 3 4 5 6 7
  have terms (c a : M) (hc : E c domain) (edge : EdgeSpec E weighted c a) :
      ∃ weight coefficient, EdgeSpec E weights c weight ∧ EdgeSpec E source c coefficient ∧ StepValue E mul weight coefficient a :=
    ((weightedEdges c a).mp edge).2
  obtain ⟨result, resultSupport, resultMap, rsFinite, rsSpec, edge⟩ :=
    exists_weightedBlockGraph_of_reordering E model p params omegaSpec field weightedMap weightMap terms
      sourceSupport finiteSupport blocksGraph blocksFinite blocksSubset disjoint invariant meaning
  refine ⟨weighted, result, resultSupport, weightedMap, resultMap, rsFinite, rsSpec, weightedEdges, ?_⟩
  intro i a
  rw [edge i a, env]

#print axioms exists_weightedBlockOutput_of_reordering

#print axioms exists_weightedBlockGraph_of_reordering

end OAI.PartitionConsistency.InternalWeightedBlockGraph
