import InternalLinearKernelCosets
import InternalLinearComplement

/-! A complement of a kernel-fixing map is constant on the map's fibers. -/

namespace OAI.PartitionConsistency.InternalKernelComplementFibers

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFields InternalSubspaceCosets
open InternalWeightedBlockAdditivity InternalProjectionLinearity InternalLinearComplement InternalLinearKernelCosets

variable {M : Type*} (E : M → M → Prop)

/-- If an internal linear endomorphism fixes the kernel of a linear map,
its complementary endomorphism is constant on each fiber of that map. -/
theorem exists_complement_constant_on_fibers (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction hom kernel operator : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (linear : LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction hom)
    (kernelSpec : ∀ v, E v kernel ↔ E v source ∧ EdgeSpec E hom v targetZero)
    (operatorLinear : LinearMapSpec E scalars source sourceAdd sourceAction operator)
    (fixes : ∀ k, E k kernel → EdgeSpec E operator k k) :
    ∃ complement, LinearMapSpec E scalars source sourceAdd sourceAction complement ∧
      (∀ x tx cx, E x source → EdgeSpec E operator x tx → EdgeSpec E complement x cx →
        StepValue E sourceAdd tx cx x) ∧
      ∀ x y image cx cy, E x source → E y source → EdgeSpec E hom x image → EdgeSpec E hom y image →
        EdgeSpec E complement x cx → EdgeSpec E complement y cy → cx = cy := by
  obtain ⟨complement, complementLinear, equation⟩ := exists_linearComplement E model sourceSpace operatorLinear
  have compInfo := (realize_mapsTo E ![complement, source, source] 0 1 2).mp complementLinear.1
  have kills (k : M) (hk : E k kernel) : EdgeSpec E complement k sourceZero := by
    have kIn := ((kernelSpec k).mp hk).1
    obtain ⟨ck, ckEdge, _⟩ := ((realize_functionOn E ![complement, source] 0 1).mp compInfo.1).2 k kIn
    have eq := (complement_swaps_zero_and_fixed E model sourceSpace complementLinear.1 equation kIn ckEdge).1 (fixes k hk)
    exact eq ▸ ckEdge
  refine ⟨complement, complementLinear, equation, ?_⟩
  intro x y image cx cy hx hy hxImage hyImage xEdge yEdge
  obtain ⟨k, hk, xk⟩ := equal_images_kernel_coset E model field sourceSpace targetSpace linear kernelSpec hx hy hxImage hyImage
  have kIn := ((kernelSpec k).mp hk).1
  have cxIn := compInfo.2 x cx hx xEdge
  have zeroStep := (sourceSpace.additiveGroup.2.2.2.2.1 cx cxIn).2
  have eq := complementLinear.2.1 x k y cx sourceZero cy cx hx kIn xk xEdge (kills k hk) yEdge zeroStep
  exact eq.symm

end OAI.PartitionConsistency.InternalKernelComplementFibers
