import InternalCoordinateTranspose
import InternalScalarVectorCancellation
import InternalHeterogeneousActionLaws

/-! One-coordinate embeddings preserve addition and scalar multiplication. -/

namespace OAI.PartitionConsistency.InternalCoordinateLinearity

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFields
open InternalHeterogeneousActions InternalHeterogeneousActionLaws InternalPointwiseLaws
open InternalScalarVectorCancellation

variable {M : Type*} (E : M → M → Prop)

def CoordinateSpec (domain zero index value vector : M) : Prop :=
  Realize E ![vector, domain] (functionOn 0 1) ∧
  ∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
    ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero))

/-- Pointwise addition of vectors at the same coordinate agrees with addition
of their entries. -/
theorem coordinate_add (model : Models E ZF)
    {domain base baseSquare baseAdd baseZero vectors addOp index u v w f g h : M}
    (baseGroup : InternalGroupTable.GroupTable E base baseSquare baseAdd baseZero)
    (spec : PointwiseSpec E domain base vectors baseAdd addOp)
    (hi : E index domain) (hu : E u base) (hv : E v base) (hw : E w base)
    (hf : E f vectors) (hg : E g vectors)
    (fSpec : CoordinateSpec E domain baseZero index u f)
    (gSpec : CoordinateSpec E domain baseZero index v g)
    (hSpec : CoordinateSpec E domain baseZero index w h)
    (baseStep : StepValue E baseAdd u v w) : StepValue E addOp f g h := by
  classical
  have cart : Realize E ![baseSquare, base, base] (cartesian 0 1 2) :=
    (realize_cartesian E ![baseSquare, base, base] 0 1 2).mpr
      ((realize_cartesian E ![baseSquare, base] 0 1 1).mp baseGroup.2.1)
  have resultMem (a b c : M) (ha : E a base) (hb : E b base)
      (step : StepValue E baseAdd a b c) : E c base := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![baseSquare, base, base] 0 1 2).mp cart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![baseAdd, baseSquare, base] 0 1 2).mp baseGroup.2.2.1).2 pair c hp edge
  apply (spec.2 f g h hf hg).mpr
  refine ⟨hSpec.1, ?_⟩
  intro x y
  by_cases eq : x = index
  · subst x
    have fu := (fSpec.2 index u).mpr ⟨hi, .inl ⟨rfl, rfl⟩⟩
    have gv := (gSpec.2 index v).mpr ⟨hi, .inl ⟨rfl, rfl⟩⟩
    constructor
    · intro hy
      have ey := ((hSpec.2 index y).mp hy).2.elim And.right (fun t => (t.1 rfl).elim)
      exact ⟨hi, u, v, fu, gv, ey.symm ▸ baseStep⟩
    · rintro ⟨_, a, b, fa, gb, step⟩
      have ea := ((fSpec.2 index a).mp fa).2.elim And.right (fun t => (t.1 rfl).elim)
      have eb := ((gSpec.2 index b).mp gb).2.elim And.right (fun t => (t.1 rfl).elim)
      subst a
      subst b
      obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart baseGroup.2.2.1 hu hv
      have ey := (unique y ⟨resultMem u v y hu hv step, step⟩).trans (unique w ⟨hw, baseStep⟩).symm
      exact (hSpec.2 index y).mpr ⟨hi, .inl ⟨rfl, ey⟩⟩
  · constructor
    · intro hy
      have hx := ((hSpec.2 x y).mp hy).1
      have ey := ((hSpec.2 x y).mp hy).2.elim (fun t => (eq t.1).elim) And.right
      have fz := (fSpec.2 x baseZero).mpr ⟨hx, .inr ⟨eq, rfl⟩⟩
      have gz := (gSpec.2 x baseZero).mpr ⟨hx, .inr ⟨eq, rfl⟩⟩
      exact ⟨hx, baseZero, baseZero, fz, gz, ey.symm ▸ (baseGroup.2.2.2.2.1 baseZero baseGroup.1).1⟩
    · rintro ⟨hx, a, b, fa, gb, step⟩
      have ea := ((fSpec.2 x a).mp fa).2.elim (fun t => (eq t.1).elim) And.right
      have eb := ((gSpec.2 x b).mp gb).2.elim (fun t => (eq t.1).elim) And.right
      subst a
      subst b
      obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart baseGroup.2.2.1 baseGroup.1 baseGroup.1
      have ey := (unique y ⟨resultMem baseZero baseZero y baseGroup.1 baseGroup.1 step, step⟩).trans
        (unique baseZero ⟨baseGroup.1, (baseGroup.2.2.2.2.1 baseZero baseGroup.1).1⟩).symm
      exact (hSpec.2 x y).mpr ⟨hx, .inr ⟨eq, ey⟩⟩

/-- Pointwise scalar action on a one-coordinate vector agrees with scalar
action on its entry. -/
theorem coordinate_scale (model : Models E ZF)
    {domain scalars scalarSquare scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction vectors action index scalar u v f g : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (baseSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction)
    (spec : HeterogeneousActionSpec E domain scalars base vectors baseAction action)
    (hi : E index domain) (hs : E scalar scalars) (hu : E u base) (hv : E v base) (hf : E f vectors)
    (fSpec : CoordinateSpec E domain baseZero index u f)
    (gSpec : CoordinateSpec E domain baseZero index v g)
    (baseStep : StepValue E baseAction scalar u v) : StepValue E action scalar f g := by
  classical
  have outMem (a b : M) (ha : E a base) (step : StepValue E baseAction scalar a b) : E b base := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![baseProduct, scalars, base] 0 1 2).mp baseSpace.productCart pair).mpr
      ⟨scalar, a, hs, ha, ordered⟩
    exact ((realize_mapsTo E ![baseAction, baseProduct, base] 0 1 2).mp baseSpace.actionMap).2 pair b hp edge
  obtain ⟨zeroResult, ⟨_, zeroStep⟩, _⟩ := existsUnique_heterogeneousStepValue E model
    baseSpace.productCart baseSpace.actionMap hs baseSpace.additiveGroup.1
  have zeroEq := scalar_action_zero E model field baseSpace hs zeroStep
  subst zeroResult
  apply (spec.2 scalar f g hs hf).mpr
  refine ⟨gSpec.1, ?_⟩
  intro x y
  by_cases eq : x = index
  · subst x
    have fu := (fSpec.2 index u).mpr ⟨hi, .inl ⟨rfl, rfl⟩⟩
    constructor
    · intro gy
      have ey := ((gSpec.2 index y).mp gy).2.elim And.right (fun t => (t.1 rfl).elim)
      exact ⟨hi, u, fu, ey.symm ▸ baseStep⟩
    · rintro ⟨_, a, fa, step⟩
      have ea := ((fSpec.2 index a).mp fa).2.elim And.right (fun t => (t.1 rfl).elim)
      subst a
      obtain ⟨_, _, unique⟩ := existsUnique_heterogeneousStepValue E model baseSpace.productCart baseSpace.actionMap hs hu
      have ey := (unique y ⟨outMem u y hu step, step⟩).trans (unique v ⟨hv, baseStep⟩).symm
      exact (gSpec.2 index y).mpr ⟨hi, .inl ⟨rfl, ey⟩⟩
  · constructor
    · intro gy
      have hx := ((gSpec.2 x y).mp gy).1
      have ey := ((gSpec.2 x y).mp gy).2.elim (fun t => (eq t.1).elim) And.right
      have fz := (fSpec.2 x baseZero).mpr ⟨hx, .inr ⟨eq, rfl⟩⟩
      exact ⟨hx, baseZero, fz, ey.symm ▸ zeroStep⟩
    · rintro ⟨hx, a, fa, step⟩
      have ea := ((fSpec.2 x a).mp fa).2.elim (fun t => (eq t.1).elim) And.right
      subst a
      obtain ⟨_, _, unique⟩ := existsUnique_heterogeneousStepValue E model
        baseSpace.productCart baseSpace.actionMap hs baseSpace.additiveGroup.1
      have ey := (unique y ⟨outMem baseZero y baseSpace.additiveGroup.1 step, step⟩).trans
        (unique baseZero ⟨baseSpace.additiveGroup.1, zeroStep⟩).symm
      exact (gSpec.2 x y).mpr ⟨hx, .inr ⟨eq, ey⟩⟩

end OAI.PartitionConsistency.InternalCoordinateLinearity
