import InternalSubspaceVectorSpace
import InternalIdentityLinear
import InternalBasisCoordinateIsomorphism

/-! An extension of the subspace identity yields a linear retraction. -/

namespace OAI.PartitionConsistency.InternalSubspaceRetraction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalSubspaceCosets
open InternalProjectionLinearity InternalWeightedBlockAdditivity InternalIdentityLinear InternalBasisCoordinateIsomorphism

variable {M : Type*} (E : M → M → Prop)

private theorem step_deterministic (model : Models E ZF) {op domain a b x y : M}
    (on : Realize E ![op, domain] (functionOn 0 1))
    (left : StepValue E op a b x) (right : StepValue E op a b y) : x = y := by
  obtain ⟨p, pair, ex⟩ := left
  obtain ⟨q, pair', ey⟩ := right
  have pq := orderedPair_unique E model pair' pair
  subst q
  have hp := edge_mem_domain E on ex
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![op, domain] 0 1).mp on).2 p hp
  exact (unique x ex).trans (unique y ey).symm

/-- If every linear map from the chosen subspace to its inherited vector
space extends to the ambient space, the subspace is a linear retract. -/
theorem subspace_retraction_of_extension (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction subspace
      subSquare subAdd subProduct subAction : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (sub : SubspaceClosure E scalars source sourceAdd sourceZero sourceAction subspace)
    (subSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      subspace subSquare subAdd sourceZero subProduct subAction)
    (addForward : ∀ x y z, StepValue E subAdd x y z → StepValue E sourceAdd x y z)
    (addBack : ∀ x y z, E x subspace → E y subspace → StepValue E sourceAdd x y z → StepValue E subAdd x y z)
    (actionForward : ∀ scalar x y, StepValue E subAction scalar x y → StepValue E sourceAction scalar x y)
    (actionBack : ∀ scalar x y, E scalar scalars → E x subspace → StepValue E sourceAction scalar x y → StepValue E subAction scalar x y)
    (extend : ∀ hom, LinearBetween E scalars subspace subspace sourceAdd subAdd sourceAction subAction hom →
      ∃ extension, LinearBetween E scalars source subspace sourceAdd subAdd sourceAction subAction extension ∧
        ∀ x y, E x subspace → EdgeSpec E hom x y → EdgeSpec E extension x y) :
    ∃ operator, LinearMapSpec E scalars source sourceAdd sourceAction operator ∧
      (∀ x y, E x source → EdgeSpec E operator x y → E y subspace) ∧
      ∀ x, E x subspace → EdgeSpec E operator x x := by
  obtain ⟨identity, identityLinear, identitySpec⟩ := exists_identityLinearMap E model subSpace
  have identityBetween : LinearBetween E scalars subspace subspace sourceAdd subAdd sourceAction subAction identity := by
    refine ⟨identityLinear.1, ?_, ?_⟩
    · intro x y z px py pz sum hx hy step ex ey ez targetStep
      exact identityLinear.2.1 x y z px py pz sum hx hy (addBack x y z hx hy step) ex ey ez targetStep
    · intro a x z px pz scaled ha hx step ex ez targetStep
      exact identityLinear.2.2 a x z px pz scaled ha hx (actionBack a x z ha hx step) ex ez targetStep
  obtain ⟨retraction, retractionLinear, retractionSpec⟩ := extend identity identityBetween
  have idInfo := (realize_mapsTo E ![identity, subspace, subspace] 0 1 2).mp identityLinear.1
  have inclusionMap : Realize E ![identity, subspace, source] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![identity, subspace, source] 0 1 2).mpr
      ⟨idInfo.1, fun x y hx edge => sub.subset y (idInfo.2 x y hx edge)⟩
  have inclusionLinear : LinearBetween E scalars subspace source subAdd sourceAdd subAction sourceAction identity := by
    refine ⟨inclusionMap, ?_, ?_⟩
    · intro x y z px py pz sum hx hy step ex ey ez targetStep
      have ex' := ((identitySpec x px).mp ex).2
      have ey' := ((identitySpec y py).mp ey).2
      have ez' := ((identitySpec z pz).mp ez).2
      subst px; subst py; subst pz
      exact step_deterministic E model
        ((realize_mapsTo E ![sourceAdd, sourceSquare, source] 0 1 2).mp space.additiveGroup.2.2.1).1
        (addForward x y z step) targetStep
    · intro a x z px pz scaled ha hx step ex ez targetStep
      have ex' := ((identitySpec x px).mp ex).2
      have ez' := ((identitySpec z pz).mp ez).2
      subst px; subst pz
      exact step_deterministic E model
        ((realize_mapsTo E ![sourceAction, sourceProduct, source] 0 1 2).mp space.actionMap).1
        (actionForward a x z step) targetStep
  obtain ⟨operator, operatorBetween, operatorSpec⟩ :=
    linearBetween_compose E model subSpace retractionLinear inclusionLinear
  have operatorLinear : LinearMapSpec E scalars source sourceAdd sourceAction operator := operatorBetween
  refine ⟨operator, operatorLinear, ?_, ?_⟩
  · intro x y _ edge
    obtain ⟨_, k, rEdge, idEdge⟩ := (operatorSpec x y).mp edge
    have rInfo := (realize_mapsTo E ![retraction, source, subspace] 0 1 2).mp retractionLinear.1
    have kIn := rInfo.2 x k ((operatorSpec x y).mp edge).1 rEdge
    exact ((identitySpec k y).mp idEdge).2 ▸ kIn
  · intro x hx
    have idEdge := (identitySpec x x).mpr ⟨hx, rfl⟩
    have rEdge := retractionSpec x x hx idEdge
    exact (operatorSpec x x).mpr ⟨sub.subset x hx, x, rEdge, idEdge⟩

end OAI.PartitionConsistency.InternalSubspaceRetraction
