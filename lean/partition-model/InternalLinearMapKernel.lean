import InternalDiagonalFunctionalComplete
import InternalSubspaceCosets

/-! Internal kernels of linear maps between vector spaces. -/

namespace OAI.PartitionConsistency.InternalLinearMapKernel

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalFields InternalSubspaceCosets
open InternalWeightedBlockAdditivity InternalHeterogeneousActions InternalScalarVectorCancellation
open InternalDiagonalFunctionalComplete

variable {M : Type*} (E : M → M → Prop)

private def kernelMember : Formula 3 := edge 0 2 1

private theorem realize_kernelMember (hom targetZero x : M) :
    Realize E (Fin.snoc ![hom, targetZero] x) kernelMember ↔ EdgeSpec E hom x targetZero := by
  simp only [kernelMember, realize_edge]
  rfl

/-- The kernel of a linear map on an internal subspace is an internal
subspace of the ambient vector space. -/
theorem exists_linearMapKernel (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction subspace
      target targetSquare targetAdd targetZero targetProduct targetAction hom : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (sub : SubspaceClosure E scalars source sourceAdd sourceZero sourceAction subspace)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (linear : LinearBetween E scalars subspace target sourceAdd targetAdd sourceAction targetAction hom) :
    ∃ kernel, (∀ x, E x kernel ↔ E x subspace ∧ EdgeSpec E hom x targetZero) ∧
      SubspaceClosure E scalars source sourceAdd sourceZero sourceAction kernel := by
  obtain ⟨kernel, kernelSpec⟩ := (realize_separation E kernelMember).mp
    (model _ (IsZFAxiom.separation kernelMember)) ![hom, targetZero] subspace
  have spec (x : M) : E x kernel ↔ E x subspace ∧ EdgeSpec E hom x targetZero :=
    (kernelSpec x).trans (and_congr_right fun _ => realize_kernelMember E hom targetZero x)
  have hm := (realize_mapsTo E ![hom, subspace, target] 0 1 2).mp linear.1
  have homValue (x : M) (hx : E x subspace) : ∃ y, E y target ∧ EdgeSpec E hom x y := by
    obtain ⟨y, edge, _⟩ := ((realize_functionOn E ![hom, subspace] 0 1).mp hm.1).2 x hx
    exact ⟨y, hm.2 x y hx edge, edge⟩
  have zeroEdge := linearBetween_subspace_zero E model field sourceSpace sub targetSpace linear
  refine ⟨kernel, spec, ?_⟩
  refine ⟨fun x hx => sub.subset x ((spec x).mp hx).1, (spec sourceZero).mpr ⟨sub.zeroIn, zeroEdge⟩, ?_, ?_, ?_⟩
  · intro x y z hx hy step
    obtain ⟨hxW, hxZero⟩ := (spec x).mp hx
    obtain ⟨hyW, hyZero⟩ := (spec y).mp hy
    have hzW := sub.addClosed x y z hxW hyW step
    obtain ⟨value, _, hzValue⟩ := homValue z hzW
    have targetStep := (targetSpace.additiveGroup.2.2.2.2.1 targetZero targetSpace.additiveGroup.1).1
    have same := linear.2.1 x y z targetZero targetZero value targetZero hxW hyW step hxZero hyZero hzValue targetStep
    exact (spec z).mpr ⟨hzW, same ▸ hzValue⟩
  · intro x hx
    obtain ⟨hxW, hxZero⟩ := (spec x).mp hx
    obtain ⟨inverse, inverseW, inverseStep, reverseStep⟩ := sub.inverseClosed x hxW
    obtain ⟨value, valueIn, inverseEdge⟩ := homValue inverse inverseW
    have targetStep := (targetSpace.additiveGroup.2.2.2.2.1 value valueIn).1
    have same := linear.2.1 x inverse sourceZero targetZero value targetZero value hxW inverseW
      inverseStep hxZero inverseEdge zeroEdge targetStep
    exact ⟨inverse, (spec inverse).mpr ⟨inverseW, same.symm ▸ inverseEdge⟩, inverseStep, reverseStep⟩
  · intro scalar x z hs hx step
    obtain ⟨hxW, hxZero⟩ := (spec x).mp hx
    have hzW := sub.scaleClosed scalar x z hs hxW step
    obtain ⟨value, _, hzValue⟩ := homValue z hzW
    obtain ⟨out, ⟨_, zeroAction⟩, _⟩ := existsUnique_heterogeneousStepValue E model
      targetSpace.productCart targetSpace.actionMap hs targetSpace.additiveGroup.1
    have zeroEq := scalar_action_zero E model field targetSpace hs zeroAction
    subst out
    have same := linear.2.2 scalar x z targetZero value targetZero hs hxW step hxZero hzValue zeroAction
    exact (spec z).mpr ⟨hzW, same ▸ hzValue⟩

end OAI.PartitionConsistency.InternalLinearMapKernel
