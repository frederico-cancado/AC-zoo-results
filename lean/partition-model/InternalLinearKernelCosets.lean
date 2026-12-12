import InternalLinearMapKernel

/-! Equal images differ by an internal kernel vector. -/

namespace OAI.PartitionConsistency.InternalLinearKernelCosets

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalFields InternalSubspaceCosets
open InternalWeightedBlockAdditivity InternalLinearMapKernel InternalDiagonalFunctionalComplete

variable {M : Type*} (E : M → M → Prop)

/-- An internal vector space is a subspace of itself. -/
theorem whole_is_subspace {scalars scalarAdd scalarMul scalarZero one
    source square add zero product action : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one source square add zero product action) :
    SubspaceClosure E scalars source add zero action source := by
  have cart : Realize E ![square, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, source, source] 0 1 2).mpr
      ((realize_cartesian E ![square, source] 0 1 1).mp space.additiveGroup.2.1)
  refine ⟨fun _ hx => hx, space.additiveGroup.1, ?_, space.additiveGroup.2.2.2.2.2, ?_⟩
  · intro x y z hx hy step
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![square, source, source] 0 1 2).mp cart pair).mpr ⟨x, y, hx, hy, ordered⟩
    exact ((realize_mapsTo E ![add, square, source] 0 1 2).mp space.additiveGroup.2.2.1).2 pair z hp edge
  · intro scalar x y hs hx step
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![product, scalars, source] 0 1 2).mp space.productCart pair).mpr
      ⟨scalar, x, hs, hx, ordered⟩
    exact ((realize_mapsTo E ![action, product, source] 0 1 2).mp space.actionMap).2 pair y hp edge

/-- Two vectors with the same image under an internal linear map are related
by addition of a vector in its internal kernel. -/
theorem equal_images_kernel_coset (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction hom kernel x y image : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (linear : LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction hom)
    (kernelSpec : ∀ v, E v kernel ↔ E v source ∧ EdgeSpec E hom v targetZero)
    (hx : E x source) (hy : E y source)
    (imageX : EdgeSpec E hom x image) (imageY : EdgeSpec E hom y image) :
    CosetRelated E sourceAdd kernel x y := by
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceSpace.additiveGroup.2.1)
  have targetCart : Realize E ![targetSquare, target, target] (cartesian 0 1 2) :=
    (realize_cartesian E ![targetSquare, target, target] 0 1 2).mpr
      ((realize_cartesian E ![targetSquare, target] 0 1 1).mp targetSpace.additiveGroup.2.1)
  have homInfo := (realize_mapsTo E ![hom, source, target] 0 1 2).mp linear.1
  have imageIn := homInfo.2 x image hx imageX
  have zeroEdge := linearBetween_subspace_zero E model field sourceSpace (whole_is_subspace E sourceSpace) targetSpace linear
  obtain ⟨neg, negIn, xNeg, _⟩ := sourceSpace.additiveGroup.2.2.2.2.2 x hx
  obtain ⟨k, ⟨kIn, negY⟩, _⟩ := existsUnique_stepValue E model sourceCart sourceSpace.additiveGroup.2.2.1 negIn hy
  obtain ⟨out, ⟨_, xk⟩, _⟩ := existsUnique_stepValue E model sourceCart sourceSpace.additiveGroup.2.2.1 hx kIn
  have outEq := sourceSpace.additiveGroup.2.2.2.1 x neg y sourceZero k y out hx negIn hy
    xNeg negY (sourceSpace.additiveGroup.2.2.2.2.1 y hy).1 xk
  obtain ⟨negImage, negEdge, _⟩ := ((realize_functionOn E ![hom, source] 0 1).mp homInfo.1).2 neg negIn
  have negImageIn := homInfo.2 neg negImage negIn negEdge
  obtain ⟨kImage, kEdge, _⟩ := ((realize_functionOn E ![hom, source] 0 1).mp homInfo.1).2 k kIn
  have kImageIn := homInfo.2 k kImage kIn kEdge
  obtain ⟨first, ⟨_, firstStep⟩, _⟩ := existsUnique_stepValue E model targetCart
    targetSpace.additiveGroup.2.2.1 imageIn negImageIn
  have firstEq := linear.2.1 x neg sourceZero image negImage targetZero first hx negIn xNeg
    imageX negEdge zeroEdge firstStep
  subst first
  obtain ⟨second, ⟨_, secondStep⟩, _⟩ := existsUnique_stepValue E model targetCart
    targetSpace.additiveGroup.2.2.1 negImageIn imageIn
  have secondEq := targetSpace.addComm image negImage targetZero second imageIn negImageIn firstStep secondStep
  have kEq := linear.2.1 neg y k negImage image kImage second negIn hy negY negEdge imageY kEdge secondStep
  have kZero : kImage = targetZero := kEq.trans secondEq.symm
  have kernelIn := (kernelSpec k).mpr ⟨kIn, kZero ▸ kEdge⟩
  exact ⟨k, kernelIn, outEq ▸ xk⟩

end OAI.PartitionConsistency.InternalLinearKernelCosets
