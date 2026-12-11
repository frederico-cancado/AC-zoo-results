import InternalWeightedBlockGraph

/-! A first-order rule for the conditional weighted block map. -/

namespace OAI.PartitionConsistency.InternalWeightedBlockMap

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalFields InternalPointwiseOperations
open InternalEnumerationReordering InternalWeightedBlockOutput InternalWeightedBlockGraph

variable {M : Type*} (E : M → M → Prop)

def WeightedProduct (domain weights source mul weighted : M) : Prop :=
  Realize E ![weighted, domain] (functionOn 0 1) ∧
  ∀ c a, EdgeSpec E weighted c a ↔ E c domain ∧ ∃ weight coefficient,
    EdgeSpec E weights c weight ∧ EdgeSpec E source c coefficient ∧ StepValue E mul weight coefficient a

def weightedProduct {n : ℕ} (domain weights source mul weighted : Fin n) : Formula n :=
  let val : Formula 7 := (mem 5 0).conj (.ex (.ex ((edge 1 5 7).conj
    ((edge 2 5 8).conj (stepValue 3 7 8 6)))))
  rename ![domain, weights, source, mul, weighted]
    ((functionOn 4 0).conj (.all (.all ((edge 4 5 6).iff val))))

theorem realize_weightedProduct {n : ℕ} (v : Fin n → M) (domain weights source mul weighted : Fin n) :
    Realize E v (weightedProduct domain weights source mul weighted) ↔
      WeightedProduct E (v domain) (v weights) (v source) (v mul) (v weighted) := by
  simp [weightedProduct, WeightedProduct, Realize, realize_functionOn, realize_edge, realize_stepValue,
    iff_def, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def WeightedOutput (w scalars add zero domain indices blocks weights mul source result : M) : Prop :=
  ∃ weighted, WeightedProduct E domain weights source mul weighted ∧
    Realize E ![result, indices] (functionOn 0 1) ∧
    ∀ i a, EdgeSpec E result i a ↔ E i indices ∧
      Realize E ![w, scalars, add, zero, blocks, weighted, i, a] (weightedBlockValue 0 1 2 3 4 5 6 7)

def weightedOutput {n : ℕ} (w scalars add zero domain indices blocks weights mul source result : Fin n) : Formula n :=
  let values : Formula 12 := .all (.all ((edge 10 12 13).iff
    ((mem 12 5).conj (weightedBlockValue 0 1 2 3 6 11 12 13))))
  rename ![w, scalars, add, zero, domain, indices, blocks, weights, mul, source, result]
    (.ex ((weightedProduct 4 7 9 8 11).conj ((functionOn 10 5).conj values)))

theorem realize_weightedOutput {n : ℕ} (v : Fin n → M)
    (w scalars add zero domain indices blocks weights mul source result : Fin n) :
    Realize E v (weightedOutput w scalars add zero domain indices blocks weights mul source result) ↔
      WeightedOutput E (v w) (v scalars) (v add) (v zero) (v domain) (v indices) (v blocks)
        (v weights) (v mul) (v source) (v result) := by
  simp [weightedOutput, WeightedOutput, Realize, realize_weightedProduct, realize_functionOn,
    realize_edge, realize_weightedBlockValue, iff_def, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- The output graph is uniquely determined by the source, even before
establishing its existence or the reordering-invariance premise. -/
theorem weightedOutput_unique (model : Models E ZF)
    {w scalars add zero domain indices blocks weights mul source left right : M}
    (leftSpec : WeightedOutput E w scalars add zero domain indices blocks weights mul source left)
    (rightSpec : WeightedOutput E w scalars add zero domain indices blocks weights mul source right) : left = right := by
  obtain ⟨weighted, ⟨wg, we⟩, lg, le⟩ := leftSpec
  obtain ⟨weighted', ⟨wg', we'⟩, rg, re⟩ := rightSpec
  have same := graph_eq_of_edges E model wg wg' (fun c a => (we c a).trans (we' c a).symm)
  subst weighted'
  exact graph_eq_of_edges E model lg rg (fun i a => (le i a).trans (re i a).symm)

/-- Assemble all weighted block outputs into one internal map between the
finitely supported function spaces, conditional on reordering invariance. -/
theorem exists_weightedBlockMap_of_reordering (model : Models E ZF)
    {w scalars square add mul zero one domain indices blocks weights inputs outputs : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (inputSpace : ∀ f, E f inputs ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (outputSpace : ∀ f, E f outputs ↔ Realize E ![f, indices, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E indices zero f support)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (invariant : ∀ x y a b, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x a → WordFold E w scalars add scalars zero y b → a = b) :
    ∃ map, Realize E ![map, inputs, outputs] (mapsTo 0 1 2) ∧
      ∀ source result, EdgeSpec E map source result ↔ E source inputs ∧
        WeightedOutput E w scalars add zero domain indices blocks weights mul source result := by
  let p : Formula 11 := weightedOutput 0 1 2 3 4 5 6 7 8 9 10
  let params : Fin 9 → M := ![w, scalars, add, zero, domain, indices, blocks, weights, mul]
  have env (source result : M) : Fin.snoc (Fin.snoc params source) result =
      ![w, scalars, add, zero, domain, indices, blocks, weights, mul, source, result] := by
    funext j
    fin_cases j <;> rfl
  have meaning (source result : M) : Realize E (Fin.snoc (Fin.snoc params source) result) p ↔
      WeightedOutput E w scalars add zero domain indices blocks weights mul source result := by
    rw [env]
    exact realize_weightedOutput E ![w, scalars, add, zero, domain, indices, blocks, weights, mul, source, result]
      0 1 2 3 4 5 6 7 8 9 10
  have good (source : M) (hs : E source inputs) : ∃ result, E result outputs ∧
      WeightedOutput E w scalars add zero domain indices blocks weights mul source result := by
    obtain ⟨sourceMap, support, supportFinite, supportSpec⟩ := (inputSpace source).mp hs
    obtain ⟨weighted, result, rs, weightedMap, resultMap, rsFinite, rsSpec, weightedEdges, resultEdges⟩ :=
      exists_weightedBlockOutput_of_reordering E model omegaSpec field sourceMap weightMap supportSpec supportFinite
        blocksGraph blocksFinite blocksSubset disjoint invariant
    refine ⟨result, (outputSpace result).mpr ⟨resultMap, rs, rsFinite, rsSpec⟩, ?_⟩
    exact ⟨weighted, ⟨((realize_mapsTo E ![weighted, domain, scalars] 0 1 2).mp weightedMap).1, weightedEdges⟩,
      ((realize_mapsTo E ![result, indices, scalars] 0 1 2).mp resultMap).1, resultEdges⟩
  have total (source : M) (hs : E source inputs) : ∃! result, Realize E (Fin.snoc (Fin.snoc params source) result) p := by
    obtain ⟨result, _, spec⟩ := good source hs
    exact ⟨result, (meaning source result).mpr spec, fun other ho =>
      weightedOutput_unique E model ((meaning source other).mp ho) spec⟩
  obtain ⟨map, graph, edges⟩ := exists_functionGraph E model p params inputs total
  have edge (source result : M) : EdgeSpec E map source result ↔ E source inputs ∧
      WeightedOutput E w scalars add zero domain indices blocks weights mul source result :=
    (realize_edge E ![map, source, result] 0 1 2).symm.trans
      ((edges source result).trans (and_congr_right fun _ => meaning source result))
  refine ⟨map, (realize_mapsTo E ![map, inputs, outputs] 0 1 2).mpr ⟨graph, ?_⟩, edge⟩
  intro source result hs h
  obtain ⟨canonical, inOutputs, canonicalSpec⟩ := good source hs
  have equal := weightedOutput_unique E model ((edge source result).mp h).2 canonicalSpec
  exact equal.symm ▸ inOutputs

#print axioms exists_weightedBlockMap_of_reordering

#print axioms weightedOutput_unique

end OAI.PartitionConsistency.InternalWeightedBlockMap
