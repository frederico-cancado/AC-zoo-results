import InternalAdditiveFunctional
import InternalFunctionVectorSpace

/-! Scalar multiplication commutes with internally finite scalar folds. -/

namespace OAI.PartitionConsistency.InternalFiniteFoldScaling

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalAdditiveFunctional
open InternalFiniteIndexedFold InternalZeroWordFold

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

#print axioms exists_scalarMultiplier
#print axioms finiteIndexedFold_scale

end OAI.PartitionConsistency.InternalFiniteFoldScaling
