import InternalCoordinateEvaluation
import InternalEvaluationHomomorphism

/-! Evaluation at an internal coordinate preserves pointwise group operations. -/

namespace OAI.PartitionConsistency.InternalPointwiseGroupEvaluation

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
  InternalWordFold InternalGroupTable InternalPointwiseLaws InternalCoordinateEvaluation
  InternalEvaluationHomomorphism

variable {M : Type*} (E : M → M → Prop)

/-- Evaluation at a coordinate is an internal group homomorphism whenever
multiplication and the identity are defined pointwise. -/
theorem exists_coordinateGroupHom (model : Models E ZF)
    {domain values vectors scalarOp vectorOp zeroVector zero coordinate : M}
    (coordinateIn : E coordinate domain)
    (pointwise : PointwiseSpec E domain values vectors scalarOp vectorOp)
    (zeroVectorIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero) :
    ∃ evaluation, GroupHomomorphism E vectors values vectorOp scalarOp zeroVector zero evaluation ∧
      ∀ f value, EdgeSpec E evaluation f value ↔ E f vectors ∧ EdgeSpec E f coordinate value := by
  obtain ⟨evaluation, evaluationMap, evaluationSpec⟩ :=
    exists_coordinateEvaluation E model coordinateIn pointwise.1
  refine ⟨evaluation, ⟨evaluationMap, ?_, ?_⟩, evaluationSpec⟩
  · exact (evaluationSpec zeroVector zero).mpr ⟨zeroVectorIn, (zeroValues coordinate zero).mpr ⟨coordinateIn, rfl⟩⟩
  · intro f g h a b c step fa gb hc
    obtain ⟨fIn, fa⟩ := (evaluationSpec f a).mp fa
    obtain ⟨gIn, gb⟩ := (evaluationSpec g b).mp gb
    obtain ⟨_, hc⟩ := (evaluationSpec h c).mp hc
    exact pointwise_value E pointwise fIn gIn step coordinateIn fa gb hc

end OAI.PartitionConsistency.InternalPointwiseGroupEvaluation
