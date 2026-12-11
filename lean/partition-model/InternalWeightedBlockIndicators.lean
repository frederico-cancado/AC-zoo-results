import InternalWeightedBlockMap
import InternalBlockIndicators

/-! Conditional behaviour of the weighted block map on block indicators. -/

namespace OAI.PartitionConsistency.InternalWeightedBlockIndicators

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionSpaces InternalFields
open InternalEnumerationReordering InternalFiniteIndexedFold InternalWeightedBlockOutput InternalWeightedBlockMap
open InternalBlockIndicators InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- The pointwise product of weights and a block indicator agrees with the
weights on the block and is zero outside it. -/
theorem weightedIndicator_value (model : Models E ZF)
    {scalars square add mul zero one domain selected weights source weighted c a : M}
    (field : FieldTable E scalars square add mul zero one)
    (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (indicator : IndicatorSpec E domain zero one selected source)
    (product : WeightedProduct E domain weights source mul weighted)
    (edge : EdgeSpec E weighted c a) :
    ∃ weight, EdgeSpec E weights c weight ∧
      ((E c selected ∧ a = weight) ∨ (¬ E c selected ∧ a = zero)) := by
  obtain ⟨hc, weight, coefficient, ew, es, mulStep⟩ := (product.2 c a).mp edge
  have weightIn := ((realize_mapsTo E ![weights, domain, scalars] 0 1 2).mp weightsMap).2 c weight hc ew
  rcases ((indicator.2 c coefficient).mp es).2 with ⟨inSelected, eq⟩ | ⟨notSelected, eq⟩
  · subst coefficient
    exact ⟨weight, ew, .inl ⟨inSelected, field.mulComm weight one a weight weightIn field.scalarLaws.oneIn
      mulStep (field.scalarLaws.mulUnit weight weightIn)⟩⟩
  · subst coefficient
    have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
    have resultIn : E a scalars := by
      obtain ⟨pair, _, e⟩ := mulStep
      have m := (realize_mapsTo E ![mul, square, scalars] 0 1 2).mp field.scalarLaws.mulMap
      exact m.2 pair a (edge_mem_domain E m.1 e) e
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap weightIn field.scalarLaws.addGroup.1
    have same := (unique a ⟨resultIn, mulStep⟩).trans
      (unique zero ⟨field.scalarLaws.addGroup.1, field.scalarLaws.zeroAbsorbs weight weightIn⟩).symm
    exact ⟨weight, ew, .inr ⟨notSelected, same⟩⟩

/-- An output coordinate for a block disjoint from the indicator's block is
zero. No word-reordering invariance is needed for this off-diagonal case. -/
theorem weightedIndicator_offBlock (model : Models E ZF)
    {w scalars square add mul zero one domain indices blocks weights source selected result i j block a : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (indicator : IndicatorSpec E domain zero one selected source)
    (output : WeightedOutput E w scalars add zero domain indices blocks weights mul source result)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (hi : E i indices) (hj : E j indices) (selectedEdge : EdgeSpec E blocks i selected)
    (blockEdge : EdgeSpec E blocks j block) (different : j ≠ i)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices → EdgeSpec E blocks i bi →
      EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (outputEdge : EdgeSpec E result j a) : a = zero := by
  obtain ⟨weighted, product, _, resultEdges⟩ := output
  have value := ((resultEdges j a).mp outputEdge).2
  obtain ⟨block', restricted, blockEdge', _, restrictedEdges, fold⟩ :=
    (realize_weightedBlockValue E ![w, scalars, add, zero, blocks, weighted, j, a] 0 1 2 3 4 5 6 7).mp value
  have blockTotal := ((realize_functionOn E ![blocks, indices] 0 1).mp blocksGraph).2
  obtain ⟨_, _, unique⟩ := blockTotal j hj
  have sameBlock : block' = block := (unique block' blockEdge').trans (unique block blockEdge).symm
  subst block'
  apply finiteIndexedFold_zero_of_zeroValues E model omegaSpec field.scalarLaws.addGroup fold
  intro c v hc edge
  have notSelected : ¬ E c selected := fun cs => different (disjoint j i block selected c hj hi blockEdge selectedEdge hc cs)
  obtain ⟨_, _, alternative⟩ := weightedIndicator_value E model field weightsMap indicator product ((restrictedEdges c v).mp edge).2
  exact alternative.elim (fun h => (notSelected h.1).elim) And.right

/-- On its own block, an indicator maps to one when the supplied weight
function has normalized finite fold one. Enumeration independence is an
explicit premise used to compare the two folds. -/
theorem weightedIndicator_onBlock (model : Models E ZF)
    {w scalars square add mul zero one domain indices blocks weights source selected result i a normalized : M}
    (field : FieldTable E scalars square add mul zero one)
    (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (indicator : IndicatorSpec E domain zero one selected source)
    (output : WeightedOutput E w scalars add zero domain indices blocks weights mul source result)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1)) (hi : E i indices)
    (selectedEdge : EdgeSpec E blocks i selected) (subset : ∀ c, E c selected → E c domain)
    (normalizedGraph : Realize E ![normalized, selected] (functionOn 0 1))
    (normalizedEdges : ∀ c v, EdgeSpec E normalized c v ↔ E c selected ∧ EdgeSpec E weights c v)
    (normalizedFold : FiniteIndexedFold E w scalars add zero selected normalized one)
    (invariant : ∀ x y u v, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x u → WordFold E w scalars add scalars zero y v → u = v)
    (outputEdge : EdgeSpec E result i a) : a = one := by
  obtain ⟨weighted, product, _, resultEdges⟩ := output
  have value := ((resultEdges i a).mp outputEdge).2
  obtain ⟨block, restricted, blockEdge, restrictedGraph, restrictedEdges, fold⟩ :=
    (realize_weightedBlockValue E ![w, scalars, add, zero, blocks, weighted, i, a] 0 1 2 3 4 5 6 7).mp value
  obtain ⟨_, _, uniqueBlock⟩ := ((realize_functionOn E ![blocks, indices] 0 1).mp blocksGraph).2 i hi
  have sameBlock := (uniqueBlock block blockEdge).trans (uniqueBlock selected selectedEdge).symm
  subst block
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have sameEdges (c v : M) : EdgeSpec E restricted c v ↔ EdgeSpec E normalized c v := by
    constructor
    · intro edge
      obtain ⟨hc, hw⟩ := (restrictedEdges c v).mp edge
      obtain ⟨weight, ew, alt⟩ := weightedIndicator_value E model field weightsMap indicator product hw
      rcases alt with ⟨_, eq⟩ | ⟨notSelected, _⟩
      · exact (normalizedEdges c v).mpr ⟨hc, eq.symm ▸ ew⟩
      · exact (notSelected hc).elim
    · intro edge
      obtain ⟨hc, ew⟩ := (normalizedEdges c v).mp edge
      have cDomain := subset c hc
      have vIn := ((realize_mapsTo E ![weights, domain, scalars] 0 1 2).mp weightsMap).2 c v cDomain ew
      have sourceOne := (indicator.2 c one).mpr ⟨cDomain, .inl ⟨hc, rfl⟩⟩
      obtain ⟨out, ⟨_, step⟩, _⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap vIn field.scalarLaws.oneIn
      have outEq := field.mulComm v one out v vIn field.scalarLaws.oneIn step (field.scalarLaws.mulUnit v vIn)
      have rightUnit : StepValue E mul v one v := outEq ▸ step
      have weightedEdge := (product.2 c v).mpr ⟨cDomain, v, one, ew, sourceOne, rightUnit⟩
      exact (restrictedEdges c v).mpr ⟨hc, weightedEdge⟩
  have same := graph_eq_of_edges E model restrictedGraph normalizedGraph sameEdges
  subst restricted
  exact finiteIndexedFold_unique_of_reordering E model invariant fold normalizedFold

/-- With normalized weights, the weighted output of a block indicator is
the corresponding coordinate vector. -/
theorem weightedIndicator_is_coordinate (model : Models E ZF)
    {w scalars square add mul zero one domain indices blocks weights source selected result i normalized : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (indicator : IndicatorSpec E domain zero one selected source)
    (output : WeightedOutput E w scalars add zero domain indices blocks weights mul source result)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1)) (hi : E i indices)
    (selectedEdge : EdgeSpec E blocks i selected) (subset : ∀ c, E c selected → E c domain)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices → EdgeSpec E blocks i bi →
      EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (normalizedGraph : Realize E ![normalized, selected] (functionOn 0 1))
    (normalizedEdges : ∀ c v, EdgeSpec E normalized c v ↔ E c selected ∧ EdgeSpec E weights c v)
    (normalizedFold : FiniteIndexedFold E w scalars add zero selected normalized one)
    (invariant : ∀ x y u v, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x u → WordFold E w scalars add scalars zero y v → u = v) :
    ∀ j a, EdgeSpec E result j a ↔ E j indices ∧ ((j = i ∧ a = one) ∨ (j ≠ i ∧ a = zero)) := by
  classical
  have resultGraph : Realize E ![result, indices] (functionOn 0 1) := by
    obtain ⟨_, _, graph, _⟩ := output
    exact graph
  have total := ((realize_functionOn E ![result, indices] 0 1).mp resultGraph).2
  have blocksTotal := ((realize_functionOn E ![blocks, indices] 0 1).mp blocksGraph).2
  have expected (j a : M) (hj : E j indices) (edge : EdgeSpec E result j a) :
      (j = i ∧ a = one) ∨ (j ≠ i ∧ a = zero) := by
    by_cases eq : j = i
    · subst j
      exact .inl ⟨rfl, weightedIndicator_onBlock E model field weightsMap indicator output blocksGraph hi
        selectedEdge subset normalizedGraph normalizedEdges normalizedFold invariant edge⟩
    · obtain ⟨block, blockEdge, _⟩ := blocksTotal j hj
      exact .inr ⟨eq, weightedIndicator_offBlock E model omegaSpec field weightsMap indicator output blocksGraph hi hj
        selectedEdge blockEdge eq disjoint edge⟩
  intro j a
  constructor
  · intro edge
    have hj := edge_mem_domain E resultGraph edge
    exact ⟨hj, expected j a hj edge⟩
  · rintro ⟨hj, target⟩
    obtain ⟨actual, edge, unique⟩ := total j hj
    have actualExpected := expected j actual hj edge
    have same : actual = a := by
      rcases actualExpected with ⟨eq, v⟩ | ⟨ne, v⟩ <;> rcases target with ⟨eq', v'⟩ | ⟨ne', v'⟩
      · exact v.trans v'.symm
      · exact (ne' eq).elim
      · exact (ne eq').elim
      · exact v.trans v'.symm
    exact same ▸ edge

#print axioms weightedIndicator_is_coordinate

#print axioms weightedIndicator_offBlock
#print axioms weightedIndicator_onBlock

end OAI.PartitionConsistency.InternalWeightedBlockIndicators
