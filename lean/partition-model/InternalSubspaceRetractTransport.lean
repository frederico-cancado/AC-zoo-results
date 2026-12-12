import InternalSubspaceRetraction

/-! Transport an extension property across a linear retract. -/

namespace OAI.PartitionConsistency.InternalSubspaceRetractTransport

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalSubspaceCosets InternalProjectionLinearity
open InternalWeightedBlockAdditivity InternalBasisCoordinateIsomorphism InternalSubspaceRetraction

variable {M : Type*} (E : M → M → Prop)

/-- If the inherited subspace is a linear retract of a space with the
relevant extension property, it is a linear retract of the ambient space. -/
theorem subspace_retraction_of_split_extension (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction subspace
      subSquare subAdd subProduct subAction
      larger largerSquare largerAdd largerZero largerProduct largerAction embed retract : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (sub : SubspaceClosure E scalars source sourceAdd sourceZero sourceAction subspace)
    (subSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      subspace subSquare subAdd sourceZero subProduct subAction)
    (addForward : ∀ x y z, StepValue E subAdd x y z → StepValue E sourceAdd x y z)
    (addBack : ∀ x y z, E x subspace → E y subspace → StepValue E sourceAdd x y z → StepValue E subAdd x y z)
    (actionForward : ∀ scalar x y, StepValue E subAction scalar x y → StepValue E sourceAction scalar x y)
    (actionBack : ∀ scalar x y, E scalar scalars → E x subspace → StepValue E sourceAction scalar x y → StepValue E subAction scalar x y)
    (largerSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      larger largerSquare largerAdd largerZero largerProduct largerAction)
    (embedLinear : LinearBetween E scalars subspace larger subAdd largerAdd subAction largerAction embed)
    (retractLinear : LinearBetween E scalars larger subspace largerAdd subAdd largerAction subAction retract)
    (retraction : ∀ x y z, E x subspace → EdgeSpec E embed x y → EdgeSpec E retract y z → z = x)
    (largerExtends : ∀ hom, LinearBetween E scalars subspace larger sourceAdd largerAdd sourceAction largerAction hom →
      ∃ extension, LinearBetween E scalars source larger sourceAdd largerAdd sourceAction largerAction extension ∧
        ∀ x y, E x subspace → EdgeSpec E hom x y → EdgeSpec E extension x y) :
    ∃ operator, LinearMapSpec E scalars source sourceAdd sourceAction operator ∧
      (∀ x y, E x source → EdgeSpec E operator x y → E y subspace) ∧
      ∀ x, E x subspace → EdgeSpec E operator x x := by
  apply subspace_retraction_of_extension E model space sub subSpace addForward addBack actionForward actionBack
  intro hom homLinear
  obtain ⟨intoLarger, intoLinear, intoSpec⟩ := linearBetween_compose E model subSpace homLinear embedLinear
  obtain ⟨extended, extendedLinear, agrees⟩ := largerExtends intoLarger intoLinear
  obtain ⟨result, resultLinear, resultSpec⟩ := linearBetween_compose E model largerSpace extendedLinear retractLinear
  refine ⟨result, resultLinear, ?_⟩
  intro x y hx edge
  have homInfo := (realize_mapsTo E ![hom, subspace, subspace] 0 1 2).mp homLinear.1
  have hy := homInfo.2 x y hx edge
  have embedInfo := (realize_mapsTo E ![embed, subspace, larger] 0 1 2).mp embedLinear.1
  obtain ⟨z, ez, _⟩ := ((realize_functionOn E ![embed, subspace] 0 1).mp embedInfo.1).2 y hy
  have hz := embedInfo.2 y z hy ez
  have original := (intoSpec x z).mpr ⟨hx, y, edge, ez⟩
  have extendedEdge := agrees x z hx original
  have retractInfo := (realize_mapsTo E ![retract, larger, subspace] 0 1 2).mp retractLinear.1
  obtain ⟨other, eo, _⟩ := ((realize_functionOn E ![retract, larger] 0 1).mp retractInfo.1).2 z hz
  have eq := retraction y z other hy ez eo
  subst other
  exact (resultSpec x y).mpr ⟨sub.subset x hx, z, extendedEdge, eo⟩

end OAI.PartitionConsistency.InternalSubspaceRetractTransport
