import InternalCoordinateSpanShrink
import InternalInjectiveLinearImage

/-! One finite-dimensional elimination step for an independent family. -/

namespace OAI.PartitionConsistency.InternalIndependentSpanReduction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalIndependentSubsets InternalLinearSpan InternalProjectionLinearity
open InternalGeneratorCombination InternalCoordinateSpanShrink InternalIndependentPivotDisjoint
open InternalPivotEliminationInjective InternalInjectiveLinearImage

variable {M : Type*} (E : M → M → Prop)

/-- Removing a pivot from an independent family inside a selected basis
span yields, after linear elimination, an equinumerous independent family
inside the span of a selected subset with one coordinate removed. -/
theorem independent_span_reduce_one (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap d generating pivot : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (selectedSub : ∀ b, E b d → E b basis)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (familySpan : ∀ v, E v generating → Spanned E w scalars vectors d zero alphabet eval v)
    (pivotIn : E pivot generating) :
    ∃ b reduced other elimination image restricted,
      E b d ∧ (∀ u, E u reduced ↔ E u d ∧ u ≠ b) ∧
      (∀ v, E v other ↔ E v generating ∧ v ≠ pivot) ∧
      LinearMapSpec E scalars vectors add action elimination ∧ EdgeSpec E elimination pivot zero ∧
      (∀ v, E v image ↔ ∃ u, E u other ∧ EdgeSpec E elimination u v) ∧
      Realize E ![restricted, other, image] (injection 0 1 2) ∧
      Realize E ![restricted, other, image] (surjection 0 1 2) ∧
      Independent E w scalars vectors image scalarZero zero alphabet eval ∧
      ∀ v, E v image → Spanned E w scalars vectors reduced zero alphabet eval v := by
  have pivotVector := independent.1 pivot pivotIn
  have pivotNe := independent_generator_ne_zero E model omegaSpec field space setup independent pivotIn
  obtain ⟨b, reduced, elimination, bSelected, reducedMem, elimLinear, kills, shrink, kernelLine⟩ :=
    exists_spanCoordinateShrink E model omegaSpec field space setup basisSpec selectedSub finiteSpec coeffMap coeffSpec
      pivotVector pivotNe (familySpan pivot pivotIn)
  let p : Formula 2 := (Formula.equal 1 0).neg
  obtain ⟨other, otherSpec⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![pivot] generating
  have otherMem (v : M) : E v other ↔ E v generating ∧ v ≠ pivot := otherSpec v
  have otherSub (v : M) (hv : E v other) : E v generating := ((otherMem v).mp hv).1
  have pivotOutside : ¬ E pivot other := fun hp => ((otherMem pivot).mp hp).2 rfl
  obtain ⟨image, imageSpec, imageIndependent⟩ := independent_image_after_pivotElimination E model omegaSpec field space setup
    independent otherSub pivotIn pivotOutside elimLinear kernelLine
  have opInfo := (realize_mapsTo E ![elimination, vectors, vectors] 0 1 2).mp elimLinear.1
  have otherVector (v : M) (hv : E v other) : E v vectors := independent.1 v (otherSub v hv)
  obtain ⟨restricted, restrictedOn, restrictedEdges⟩ := exists_graphRestriction E model opInfo.1 otherVector
  have restrictedMap : Realize E ![restricted, other, image] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![restricted, other, image] 0 1 2).mpr ⟨restrictedOn, ?_⟩
    intro u v hu edge
    exact (imageSpec v).mpr ⟨u, hu, ((restrictedEdges u v).mp edge).2⟩
  have generatorSpan (v : M) (hv : E v other) : Spanned E w scalars vectors other zero alphabet eval v := by
    obtain ⟨_, ⟨code, graph, fold⟩, _, _, _⟩ := generator_has_oneHotCoefficients E model omegaSpec field space setup otherVector hv
    obtain ⟨coefficients, n, tags, word, hn, cMap, tInj, wMap, pair, terms, _⟩ := graph
    exact ⟨code, coefficients, ⟨n, tags, word, hn, cMap, tInj, wMap, pair, terms⟩, fold⟩
  have restrictedInj : Realize E ![restricted, other, image] (injection 0 1 2) := by
    refine (realize_injection E ![restricted, other, image] 0 1 2).mpr ⟨restrictedMap, ?_⟩
    intro u v result hu hv eu ev
    exact pivotKernel_injective_on_otherSpan E model omegaSpec field space setup independent otherSub pivotIn pivotOutside
      elimLinear kernelLine (generatorSpan u hu) (generatorSpan v hv)
      ((restrictedEdges u result).mp eu).2 ((restrictedEdges v result).mp ev).2
  have restrictedSurj : Realize E ![restricted, other, image] (surjection 0 1 2) := by
    refine (realize_surjection E ![restricted, other, image] 0 1 2).mpr ⟨restrictedMap, ?_⟩
    intro v hv
    obtain ⟨u, hu, edge⟩ := (imageSpec v).mp hv
    exact ⟨u, hu, (restrictedEdges u v).mpr ⟨hu, edge⟩⟩
  refine ⟨b, reduced, other, elimination, image, restricted, bSelected, reducedMem, otherMem,
    elimLinear, kills, imageSpec, restrictedInj, restrictedSurj, imageIndependent, ?_⟩
  intro v hv
  obtain ⟨u, hu, edge⟩ := (imageSpec v).mp hv
  exact shrink u v (familySpan u (otherSub u hu)) edge

#print axioms independent_span_reduce_one

end OAI.PartitionConsistency.InternalIndependentSpanReduction
