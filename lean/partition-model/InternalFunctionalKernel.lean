import InternalSubspaceCosets
import InternalAdditiveFunctional
import InternalFields

/-! The kernel of a scalar linear functional on an internal subspace. -/

namespace OAI.PartitionConsistency.InternalFunctionalKernel

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionVectorSpace InternalFields
open InternalSubspaceCosets InternalAdditiveFunctional

variable {M : Type*} (E : M → M → Prop)

private def isKernelMember : Formula 3 := edge 0 2 1

private theorem realize_isKernelMember (hom scalarZero x : M) :
    Realize E (Fin.snoc ![hom, scalarZero] x) isKernelMember ↔ EdgeSpec E hom x scalarZero := by
  simp only [isKernelMember, realize_edge]
  rfl

/-- The zero fiber of a scalar linear functional on an internal subspace is
itself a closed subspace of the ambient internal vector space. -/
theorem exists_functionalKernel (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result →
      StepValue E scalarMul scalar value result) :
    ∃ kernel, (∀ x, E x kernel ↔ E x subspace ∧ EdgeSpec E hom x scalarZero) ∧
      SubspaceClosure E scalars vectors add zero action kernel := by
  obtain ⟨kernel, kernelSpec⟩ := (realize_separation E isKernelMember).mp
    (model _ (IsZFAxiom.separation isKernelMember)) ![hom, scalarZero] subspace
  have spec (x : M) : E x kernel ↔ E x subspace ∧ EdgeSpec E hom x scalarZero :=
    (kernelSpec x).trans (and_congr_right fun _ => realize_isKernelMember E hom scalarZero x)
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have hm := (realize_mapsTo E ![hom, subspace, scalars] 0 1 2).mp functional.1
  have homValue (x : M) (hx : E x subspace) : ∃ value, E value scalars ∧ EdgeSpec E hom x value := by
    obtain ⟨value, edge, _⟩ := ((realize_functionOn E ![hom, subspace] 0 1).mp hm.1).2 x hx
    exact ⟨value, hm.2 x value hx edge, edge⟩
  obtain ⟨zeroImage, zeroImageIn, zeroImageEdge⟩ := homValue zero sub.zeroIn
  obtain ⟨sum, ⟨_, sumStep⟩, _⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 zeroImageIn zeroImageIn
  have same := functional.2 zero zero zero zeroImage zeroImage zeroImage sum sub.zeroIn sub.zeroIn
    (space.additiveGroup.2.2.2.2.1 zero space.additiveGroup.1).1 zeroImageEdge zeroImageEdge zeroImageEdge sumStep
  subst sum
  obtain ⟨inverse, inverseIn, inverseStep, _⟩ := scalarGroup.2.2.2.2.2 zeroImage zeroImageIn
  have zeroEq := scalarGroup.2.2.2.1 zeroImage zeroImage inverse zeroImage scalarZero scalarZero zeroImage
    zeroImageIn zeroImageIn inverseIn sumStep inverseStep inverseStep (scalarGroup.2.2.2.2.1 zeroImage zeroImageIn).2
  have zeroEdge : EdgeSpec E hom zero scalarZero := zeroEq ▸ zeroImageEdge
  refine ⟨kernel, spec, ?_⟩
  refine ⟨fun x hx => sub.subset x ((spec x).mp hx).1, (spec zero).mpr ⟨sub.zeroIn, zeroEdge⟩, ?_, ?_, ?_⟩
  · intro x y z hx hy step
    obtain ⟨hxW, hxZero⟩ := (spec x).mp hx
    obtain ⟨hyW, hyZero⟩ := (spec y).mp hy
    have hzW := sub.addClosed x y z hxW hyW step
    obtain ⟨value, _, hzValue⟩ := homValue z hzW
    have scalarStep := (scalarGroup.2.2.2.2.1 scalarZero scalarGroup.1).1
    have same := functional.2 x y z scalarZero scalarZero value scalarZero hxW hyW step hxZero hyZero hzValue scalarStep
    exact (spec z).mpr ⟨hzW, same ▸ hzValue⟩
  · intro x hx
    obtain ⟨hxW, hxZero⟩ := (spec x).mp hx
    obtain ⟨inverse, inverseW, inverseStep, reverseStep⟩ := sub.inverseClosed x hxW
    obtain ⟨value, valueIn, inverseEdge⟩ := homValue inverse inverseW
    have scalarStep := (scalarGroup.2.2.2.2.1 value valueIn).1
    have same := functional.2 x inverse zero scalarZero value scalarZero value hxW inverseW
      inverseStep hxZero inverseEdge zeroEdge scalarStep
    exact ⟨inverse, (spec inverse).mpr ⟨inverseW, same.symm ▸ inverseEdge⟩, inverseStep, reverseStep⟩
  · intro scalar x z hs hx step
    obtain ⟨hxW, hxZero⟩ := (spec x).mp hx
    have hzW := sub.scaleClosed scalar x z hs hxW step
    obtain ⟨value, valueIn, hzValue⟩ := homValue z hzW
    have scalarStep := scalePreserves scalar x z scalarZero value hs hxW step hxZero hzValue
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap hs scalarGroup.1
    have same := (unique value ⟨valueIn, scalarStep⟩).trans
      (unique scalarZero ⟨scalarGroup.1, field.scalarLaws.zeroAbsorbs scalar hs⟩).symm
    exact (spec z).mpr ⟨hzW, same ▸ hzValue⟩

/-- The ambient space modulo the kernel of a functional on a subspace is an
internal vector space; a vector maps to zero exactly when it is in that kernel. -/
theorem exists_functionalKernelQuotient (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result →
      StepValue E scalarMul scalar value result) :
    ∃ kernel quotient projection quotientSquare quotientAdd quotientZero quotientProduct quotientAction,
      (∀ x, E x kernel ↔ E x subspace ∧ EdgeSpec E hom x scalarZero) ∧
      Realize E ![projection, vectors, quotient] (surjection 0 1 2) ∧
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one quotient quotientSquare quotientAdd quotientZero quotientProduct quotientAction ∧
      EdgeSpec E projection zero quotientZero ∧
      (∀ x cx, E x vectors → EdgeSpec E projection x cx →
        (cx = quotientZero ↔ E x subspace ∧ EdgeSpec E hom x scalarZero)) ∧
      (∀ x y z cx cy cz, E x vectors → E y vectors → EdgeSpec E projection x cx → EdgeSpec E projection y cy →
        EdgeSpec E projection z cz → StepValue E add x y z → StepValue E quotientAdd cx cy cz) ∧
      ∀ scalar x z cx cz, E scalar scalars → E x vectors → EdgeSpec E projection x cx → EdgeSpec E projection z cz →
        StepValue E action scalar x z → StepValue E quotientAction scalar cx cz := by
  obtain ⟨kernel, kernelSpec, kernelClosed⟩ := exists_functionalKernel E model field space sub functional scalePreserves
  obtain ⟨quotient, projection, qSquare, qAdd, qZero, qProduct, qAction, surj, qSpace, zeroEdge,
    zeroClass, _, addPreserves, actionPreserves⟩ :=
      exists_subspaceQuotientVectorSpace E model space field.scalarLaws.oneIn kernelClosed
  refine ⟨kernel, quotient, projection, qSquare, qAdd, qZero, qProduct, qAction,
    kernelSpec, surj, qSpace, zeroEdge, ?_, addPreserves, actionPreserves⟩
  intro x cx hx edge
  exact (zeroClass x cx hx edge).trans (kernelSpec x)

#print axioms exists_functionalKernelQuotient

#print axioms exists_functionalKernel

end OAI.PartitionConsistency.InternalFunctionalKernel
