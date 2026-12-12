import InternalSpanSumLinearity
import InternalNormalizeFunctional

/-! Extending the normalized functional of an independent set. -/

namespace OAI.PartitionConsistency.InternalIndependentFunctionalExtension

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalLinearBasis
open InternalIndependentSubsets InternalLinearSpan InternalSpanSumLinearity
open InternalAdditiveFunctional InternalFixedFieldBasis InternalNormalizeFunctional

variable {M : Type*} (E : M → M → Prop)

/-- Under the basis hypothesis for a fixed field, an independent set has
an ambient scalar linear functional taking the value one on every member. -/
theorem independent_has_normalized_functional_of_bases (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval) :
    ∃ hom, AdditiveFunctional E vectors scalars add scalarAdd hom ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result) ∧
      ∀ generator, E generator generating → EdgeSpec E hom generator one := by
  obtain ⟨span, sub, spanSpec⟩ := exists_linearSpanSubspace E model omegaSpec field space setup independent.1
  obtain ⟨spanHom, functional, scale, values⟩ :=
    exists_spanSumFunctional E model omegaSpec field space setup independent spanSpec
  obtain ⟨hom, homFunctional, homScale, extensionEdges⟩ :=
    scalarFunctional_extension_of_bases E model field bases space sub functional scale
  refine ⟨hom, homFunctional, homScale, ?_⟩
  intro generator h
  have edge := values generator h
  have inSpan := edge_mem_domain E ((realize_mapsTo E ![spanHom, span, scalars] 0 1 2).mp functional.1).1 edge
  exact extensionEdges generator one inSpan edge

#print axioms independent_has_normalized_functional_of_bases

end OAI.PartitionConsistency.InternalIndependentFunctionalExtension
