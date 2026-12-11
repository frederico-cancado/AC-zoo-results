import InternalBlockExpansion
import InternalWeightedBlockHomogeneity

/-! The weighted map retracts block expansion under normalized weights and
finite-fold reordering invariance. -/

namespace OAI.PartitionConsistency.InternalBlockRetraction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFields InternalFunctionSpaces
open InternalEnumerationReordering InternalFiniteIndexedFold InternalFiniteFoldScaling
open InternalWeightedBlockOutput InternalWeightedBlockMap InternalWeightedBlockHomogeneity
open InternalBlockExpansion InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- A normalized weighted fold of an expanded function recovers the original
coefficient at that block. -/
theorem weightedExpansion_coordinate (model : Models E ZF)
    {w domain indices blocks scalars square add mul zero one weights source expanded result i block normalized a b : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (sourceMap : Realize E ![source, indices, scalars] (mapsTo 0 1 2))
    (expandedMap : Realize E ![expanded, domain, scalars] (mapsTo 0 1 2))
    (expansion : Expansion E indices blocks zero source domain expanded)
    (output : WeightedOutput E w scalars add zero domain indices blocks weights mul expanded result)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (hi : E i indices) (blockEdge : EdgeSpec E blocks i block)
    (subset : ∀ c, E c block → E c domain)
    (normalizedGraph : Realize E ![normalized, block] (functionOn 0 1))
    (normalizedEdges : ∀ c x, EdgeSpec E normalized c x ↔ E c block ∧ EdgeSpec E weights c x)
    (normalizedFold : FiniteIndexedFold E w scalars add zero block normalized one)
    (sourceEdge : EdgeSpec E source i a) (resultEdge : EdgeSpec E result i b)
    (invariant : ∀ x y u v, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x u → WordFold E w scalars add scalars zero y v → u = v) : b = a := by
  obtain ⟨weighted, product, _, outputEdges⟩ := output
  obtain ⟨otherBlock, values, otherEdge, valuesGraph, valuesEdges, fold⟩ :=
    (realize_weightedBlockValue E ![w, scalars, add, zero, blocks, weighted, i, b] 0 1 2 3 4 5 6 7).mp
      ((outputEdges i b).mp resultEdge).2
  obtain ⟨_, _, uniqueBlock⟩ := ((realize_functionOn E ![blocks, indices] 0 1).mp blocksGraph).2 i hi
  have sameBlock := (uniqueBlock otherBlock otherEdge).trans (uniqueBlock block blockEdge).symm
  subst otherBlock
  have weightInfo := (realize_mapsTo E ![weights, domain, scalars] 0 1 2).mp weightsMap
  have sourceInfo := (realize_mapsTo E ![source, indices, scalars] 0 1 2).mp sourceMap
  have aIn := sourceInfo.2 i a hi sourceEdge
  have normalizedMap : Realize E ![normalized, block, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![normalized, block, scalars] 0 1 2).mpr ⟨normalizedGraph, by
      intro c x hc edge
      exact weightInfo.2 c x (subset c hc) ((normalizedEdges c x).mp edge).2⟩
  have valuesMap : Realize E ![values, block, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![values, block, scalars] 0 1 2).mpr ⟨valuesGraph, by
      intro c x _ edge
      exact weightedProduct_value_mem E field weightsMap expandedMap product ((valuesEdges c x).mp edge).2⟩
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have pointwise (c x y : M) (hc : E c block) (ex : EdgeSpec E normalized c x)
      (ey : EdgeSpec E values c y) : StepValue E mul a x y := by
    have inDomain := subset c hc
    have ew := ((normalizedEdges c x).mp ex).2
    have expandedAt : EdgeSpec E expanded c a :=
      (expansion.2 c a).mpr ⟨inDomain, .inl ⟨i, block, hi, blockEdge, hc, sourceEdge⟩⟩
    obtain ⟨_, weight, coeff, weightEdge, coeffEdge, step⟩ :=
      (product.2 c y).mp ((valuesEdges c y).mp ey).2
    obtain ⟨_, _, uniqueWeight⟩ := ((realize_functionOn E ![weights, domain] 0 1).mp weightInfo.1).2 c inDomain
    have sameWeight := (uniqueWeight weight weightEdge).trans (uniqueWeight x ew).symm
    subst weight
    obtain ⟨_, _, uniqueCoeff⟩ := ((realize_functionOn E ![expanded, domain] 0 1).mp expansion.1).2 c inDomain
    have sameCoeff := (uniqueCoeff coeff coeffEdge).trans (uniqueCoeff a expandedAt).symm
    subst coeff
    have xIn := weightInfo.2 c x inDomain ew
    obtain ⟨z, ⟨_, reverse⟩, _⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap aIn xIn
    have same := field.mulComm x a y z xIn aIn step reverse
    exact same.symm ▸ reverse
  have scale := finiteIndexedFold_scale_of_pointwise E model omegaSpec field.scalarLaws aIn
    normalizedMap valuesMap pointwise normalizedFold fold invariant
  exact field.mulComm a one b a aIn field.scalarLaws.oneIn scale (field.scalarLaws.mulUnit a aIn)

/-- Normalized weighted output after expansion is the original coefficient
graph. The fold-reordering premise remains explicit. -/
theorem weightedExpansion_retraction (model : Models E ZF)
    {w domain indices blocks scalars square add mul zero one weights source expanded result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (sourceMap : Realize E ![source, indices, scalars] (mapsTo 0 1 2))
    (expandedMap : Realize E ![expanded, domain, scalars] (mapsTo 0 1 2))
    (expansion : Expansion E indices blocks zero source domain expanded)
    (output : WeightedOutput E w scalars add zero domain indices blocks weights mul expanded result)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (subset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (normalized : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ restricted,
      Realize E ![restricted, block] (functionOn 0 1) ∧
      (∀ c x, EdgeSpec E restricted c x ↔ E c block ∧ EdgeSpec E weights c x) ∧
      FiniteIndexedFold E w scalars add zero block restricted one)
    (invariant : ∀ x y u v, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x u → WordFold E w scalars add scalars zero y v → u = v) :
    result = source := by
  have sourceGraph := ((realize_mapsTo E ![source, indices, scalars] 0 1 2).mp sourceMap).1
  have resultGraph : Realize E ![result, indices] (functionOn 0 1) := by
    obtain ⟨_, _, graph, _⟩ := output
    exact graph
  apply graph_eq_of_edges E model resultGraph sourceGraph
  intro i a
  constructor <;> intro edge
  all_goals
    have hi : E i indices := by
      first
      | exact edge_mem_domain E resultGraph edge
      | exact edge_mem_domain E sourceGraph edge
    obtain ⟨block, blockEdge, _⟩ := ((realize_functionOn E ![blocks, indices] 0 1).mp blocksGraph).2 i hi
    obtain ⟨restricted, restrictedGraph, restrictedEdges, restrictedFold⟩ := normalized i block hi blockEdge
    obtain ⟨sourceValue, sourceEdge, sourceUnique⟩ := ((realize_functionOn E ![source, indices] 0 1).mp sourceGraph).2 i hi
    obtain ⟨resultValue, resultEdge, resultUnique⟩ := ((realize_functionOn E ![result, indices] 0 1).mp resultGraph).2 i hi
    have same := weightedExpansion_coordinate E model omegaSpec field weightsMap sourceMap expandedMap expansion output
      blocksGraph hi blockEdge (fun c hc => subset i block c hi blockEdge hc)
      restrictedGraph restrictedEdges restrictedFold sourceEdge resultEdge invariant
    first
    | have eq := (resultUnique a edge).trans (resultUnique resultValue resultEdge).symm
      exact eq.symm ▸ same.symm ▸ sourceEdge
    | have eq := (sourceUnique a edge).trans (sourceUnique sourceValue sourceEdge).symm
      exact eq.symm ▸ same ▸ resultEdge

/-- For supplied internal expansion and weighted maps, their composite fixes
every member of the coefficient space. -/
theorem blockMaps_compose_identity (model : Models E ZF)
    {w domain indices blocks scalars square add mul zero one weights inputs outputs expand retract : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (inputSpace : ∀ f, E f inputs → Realize E ![f, indices, scalars] (mapsTo 0 1 2))
    (outputSpace : ∀ f, E f outputs → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (expansionMap : Realize E ![expand, inputs, outputs] (mapsTo 0 1 2))
    (expansionEdges : ∀ source result, EdgeSpec E expand source result →
      Expansion E indices blocks zero source domain result)
    (retractionEdges : ∀ source result, EdgeSpec E retract source result →
      WeightedOutput E w scalars add zero domain indices blocks weights mul source result)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (subset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (normalized : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ restricted,
      Realize E ![restricted, block] (functionOn 0 1) ∧
      (∀ c x, EdgeSpec E restricted c x ↔ E c block ∧ EdgeSpec E weights c x) ∧
      FiniteIndexedFold E w scalars add zero block restricted one)
    (invariant : ∀ x y u v, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x u → WordFold E w scalars add scalars zero y v → u = v) :
    ∀ source expanded result, E source inputs → EdgeSpec E expand source expanded →
      EdgeSpec E retract expanded result → result = source := by
  intro source expanded result hs he hr
  have expandedIn := ((realize_mapsTo E ![expand, inputs, outputs] 0 1 2).mp expansionMap).2 source expanded hs he
  exact weightedExpansion_retraction E model omegaSpec field weightsMap (inputSpace source hs)
    (outputSpace expanded expandedIn) (expansionEdges source expanded he) (retractionEdges expanded result hr)
    blocksGraph subset normalized invariant

#print axioms blockMaps_compose_identity

#print axioms weightedExpansion_retraction

#print axioms weightedExpansion_coordinate

end OAI.PartitionConsistency.InternalBlockRetraction
