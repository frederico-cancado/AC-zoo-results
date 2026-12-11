import InternalAdditiveFunctional
import InternalFunctionVectorSpace

/-! Scalar multiplication commutes with internally finite scalar folds. -/

namespace OAI.PartitionConsistency.InternalFiniteFoldScaling

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalAdditiveFunctional
open InternalFiniteIndexedFold InternalZeroWordFold InternalEnumerationReordering InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- Multiplication by a fixed scalar is an internal additive functional. -/
theorem exists_scalarMultiplier (model : Models E ZF)
    {scalars square add mul zero one scalar : M}
    (laws : ScalarLaws E scalars square add mul zero one) (scalarIn : E scalar scalars) :
    ∃ multiplier, AdditiveFunctional E scalars scalars add add multiplier ∧
      ∀ x y, EdgeSpec E multiplier x y ↔ E x scalars ∧ StepValue E mul scalar x y := by
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp laws.addGroup.2.1)
  let p : Formula 4 := stepValue 0 1 2 3
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc ![mul, scalar] x) y) p ↔ StepValue E mul scalar x y :=
    realize_stepValue E _ 0 1 2 3
  have total (x : M) (hx : E x scalars) : ∃! y, Realize E (Fin.snoc (Fin.snoc ![mul, scalar] x) y) p := by
    obtain ⟨y, ⟨_, step⟩, unique⟩ := existsUnique_stepValue E model cart laws.mulMap scalarIn hx
    refine ⟨y, (meaning x y).mpr step, ?_⟩
    intro z hz
    have zStep := (meaning x z).mp hz
    obtain ⟨pair, pairSpec, edge⟩ := zStep
    have pairIn := ((realize_cartesian E ![square, scalars, scalars] 0 1 2).mp cart pair).mpr
      ⟨scalar, x, scalarIn, hx, pairSpec⟩
    have zIn := ((realize_mapsTo E ![mul, square, scalars] 0 1 2).mp laws.mulMap).2 pair z pairIn edge
    exact unique z ⟨zIn, pair, pairSpec, edge⟩
  obtain ⟨multiplier, graph, edges⟩ := exists_functionGraph E model p ![mul, scalar] scalars total
  have edge (x y : M) : EdgeSpec E multiplier x y ↔ E x scalars ∧ StepValue E mul scalar x y :=
    (realize_edge E ![multiplier, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => meaning x y))
  have outMem (x y : M) (hx : E x scalars) (step : StepValue E mul scalar x y) : E y scalars := by
    obtain ⟨pair, pairSpec, pairEdge⟩ := step
    have pairIn := ((realize_cartesian E ![square, scalars, scalars] 0 1 2).mp cart pair).mpr
      ⟨scalar, x, scalarIn, hx, pairSpec⟩
    exact ((realize_mapsTo E ![mul, square, scalars] 0 1 2).mp laws.mulMap).2 pair y pairIn pairEdge
  have maps : Realize E ![multiplier, scalars, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![multiplier, scalars, scalars] 0 1 2).mpr
      ⟨graph, fun x y hx h => outMem x y hx ((edge x y).mp h).2⟩
  refine ⟨multiplier, ⟨maps, ?_⟩, edge⟩
  intro x y xy ax ay axy sum hx hy xyStep hax hay haxy sumStep
  have axStep := ((edge x ax).mp hax).2
  have ayStep := ((edge y ay).mp hay).2
  have axyStep := ((edge xy axy).mp haxy).2
  exact laws.vectorDistrib scalar x y xy ax ay axy sum scalarIn hx hy xyStep axStep ayStep axyStep sumStep

/-- A scalar multiple of every term has a fold equal to the same scalar
multiple of the original fold, with no reordering assumption. -/
theorem finiteIndexedFold_scale (model : Models E ZF)
    {w scalars square add mul zero one indexSet values sum scalar scaledSum : M}
    (omegaSpec : Realize E ![w] (omega 0)) (laws : ScalarLaws E scalars square add mul zero one)
    (scalarIn : E scalar scalars) (valuesMap : Realize E ![values, indexSet, scalars] (mapsTo 0 1 2))
    (fold : FiniteIndexedFold E w scalars add zero indexSet values sum)
    (scaleSum : StepValue E mul scalar sum scaledSum) :
    ∃ scaled, Realize E ![scaled, indexSet, scalars] (mapsTo 0 1 2) ∧
      (∀ c a, EdgeSpec E scaled c a ↔ E c indexSet ∧ ∃ v,
        EdgeSpec E values c v ∧ StepValue E mul scalar v a) ∧
      FiniteIndexedFold E w scalars add zero indexSet scaled scaledSum := by
  obtain ⟨multiplier, functional, multiplierEdges⟩ := exists_scalarMultiplier E model laws scalarIn
  have sumIn : E sum scalars := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, sumFold⟩ := fold
    exact wordFold_result_mem E sumFold
  have image : EdgeSpec E multiplier sum scaledSum := (multiplierEdges sum scaledSum).mpr ⟨sumIn, scaleSum⟩
  obtain ⟨scaled, scaledMap, scaledEdges, scaledFold⟩ := additiveFunctional_normalizes_fold E model omegaSpec
    laws.addGroup laws.addGroup functional valuesMap fold image
  refine ⟨scaled, scaledMap, ?_, scaledFold⟩
  intro c a
  rw [scaledEdges c a]
  constructor
  · rintro ⟨hc, v, ev, image⟩
    exact ⟨hc, v, ev, ((multiplierEdges v a).mp image).2⟩
  · rintro ⟨hc, v, ev, step⟩
    have vIn := ((realize_mapsTo E ![values, indexSet, scalars] 0 1 2).mp valuesMap).2 c v hc ev
    exact ⟨hc, v, ev, (multiplierEdges v a).mpr ⟨vIn, step⟩⟩

/-- If two finite-indexed value functions differ by pointwise scaling,
their fold results differ by the same scaling, assuming folds are invariant
under reordering. -/
theorem finiteIndexedFold_scale_of_pointwise (model : Models E ZF)
    {w scalars square add mul zero one indexSet values scaledValues sum scaledSum scalar : M}
    (omegaSpec : Realize E ![w] (omega 0)) (laws : ScalarLaws E scalars square add mul zero one)
    (scalarIn : E scalar scalars)
    (valuesMap : Realize E ![values, indexSet, scalars] (mapsTo 0 1 2))
    (scaledMap : Realize E ![scaledValues, indexSet, scalars] (mapsTo 0 1 2))
    (pointwise : ∀ c x y, E c indexSet → EdgeSpec E values c x → EdgeSpec E scaledValues c y →
      StepValue E mul scalar x y)
    (fold : FiniteIndexedFold E w scalars add zero indexSet values sum)
    (scaledFold : FiniteIndexedFold E w scalars add zero indexSet scaledValues scaledSum)
    (invariant : ∀ x y a b, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x a → WordFold E w scalars add scalars zero y b → a = b) :
    StepValue E mul scalar sum scaledSum := by
  have sumIn : E sum scalars := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, sumFold⟩ := fold
    exact wordFold_result_mem E sumFold
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp laws.addGroup.2.1)
  obtain ⟨canonicalSum, ⟨_, canonicalStep⟩, _⟩ := existsUnique_stepValue E model cart laws.mulMap scalarIn sumIn
  obtain ⟨canonical, canonicalMap, canonicalEdges, canonicalFold⟩ :=
    finiteIndexedFold_scale E model omegaSpec laws scalarIn valuesMap fold canonicalStep
  have vm := (realize_mapsTo E ![values, indexSet, scalars] 0 1 2).mp valuesMap
  have sm := (realize_mapsTo E ![scaledValues, indexSet, scalars] 0 1 2).mp scaledMap
  have cm := (realize_mapsTo E ![canonical, indexSet, scalars] 0 1 2).mp canonicalMap
  have same : canonical = scaledValues := graph_eq_of_edges E model cm.1 sm.1 (by
    intro c y
    constructor
    · intro edge
      obtain ⟨hc, x, ex, scale⟩ := (canonicalEdges c y).mp edge
      obtain ⟨actual, actualEdge, _⟩ := ((realize_functionOn E ![scaledValues, indexSet] 0 1).mp sm.1).2 c hc
      have actualIn := sm.2 c actual hc actualEdge
      have yIn := cm.2 c y hc edge
      have xIn := vm.2 c x hc ex
      obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart laws.mulMap scalarIn xIn
      have eq := (unique y ⟨yIn, scale⟩).trans (unique actual ⟨actualIn, pointwise c x actual hc ex actualEdge⟩).symm
      exact eq.symm ▸ actualEdge
    · intro edge
      have hc := InternalWordInduction.edge_mem_domain E sm.1 edge
      obtain ⟨x, ex, _⟩ := ((realize_functionOn E ![values, indexSet] 0 1).mp vm.1).2 c hc
      exact (canonicalEdges c y).mpr ⟨hc, x, ex, pointwise c x y hc ex edge⟩)
  subst canonical
  have eq := finiteIndexedFold_unique_of_reordering E model invariant canonicalFold scaledFold
  exact eq ▸ canonicalStep

#print axioms finiteIndexedFold_scale_of_pointwise

#print axioms exists_scalarMultiplier
#print axioms finiteIndexedFold_scale

end OAI.PartitionConsistency.InternalFiniteFoldScaling
