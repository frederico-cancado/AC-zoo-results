import InternalBasisSpanSupport
import InternalCoordinatePivotElimination

/-! A coordinate elimination reduces the selected basis span. -/

namespace OAI.PartitionConsistency.InternalCoordinateSpanShrink

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalZeroWordFold InternalFunctionVectorSpace InternalFunctionSpaces
open InternalLinearBasis InternalBasisCoordinates InternalLinearSpan InternalSubspaceCosets
open InternalBasisSpanSupport InternalCompressedWitnessSpan InternalCompressedWitnessUnique InternalCoordinatePivotElimination
open InternalProjectionLinearity

variable {M : Type*} (E : M → M → Prop)

/-- Given a compressed witness in a selected basis subset, construct a
linear elimination that kills it and maps the selected span into the span
of that subset with one selected coordinate removed. -/
theorem exists_compressedCoordinateSpanShrink (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap d character vector graph : M}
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
    (witness : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph) :
    ∃ b reduced elimination, E b d ∧ (∀ u, E u reduced ↔ E u d ∧ u ≠ b) ∧
      LinearMapSpec E scalars vectors add action elimination ∧ EdgeSpec E elimination vector zero ∧
      (∀ x y, Spanned E w scalars vectors d zero alphabet eval x → EdgeSpec E elimination x y →
        Spanned E w scalars vectors reduced zero alphabet eval y) ∧
      ∀ x, E x vectors → EdgeSpec E elimination x zero → ∃ coefficient, E coefficient scalars ∧
        StepValue E action coefficient vector x := by
  have selectedVector (u : M) (hu : E u d) : E u vectors := basisSpec.1 u (selectedSub u hu)
  obtain ⟨b, elimination, bIn, bSelected, elimLinear, kills, coordinateZero, preserves, kernelLine⟩ :=
    exists_compressedCoordinateElimination E model omegaSpec field space setup basisSpec coeffSpec witness
  let p : Formula 2 := (Formula.equal 1 0).neg
  obtain ⟨reduced, reducedSpec⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![b] d
  have reducedMem (u : M) : E u reduced ↔ E u d ∧ u ≠ b := reducedSpec u
  obtain ⟨span, spanSubspace, spanSpec⟩ :=
    exists_linearSpanSubspace E model omegaSpec field space setup selectedVector
  have pivotSpan := compressedWitness_spanned E model omegaSpec field space setup basisSpec.1 finiteSpec coeffMap coeffSpec witness
  have pivotIn := (spanSpec vector).mpr ⟨witness.1, pivotSpan⟩
  refine ⟨b, reduced, elimination, bSelected, reducedMem, elimLinear, kills, ?_, kernelLine⟩
  intro x y xSpan edge
  have xSpanCopy := xSpan
  obtain ⟨_, _, _, foldX⟩ := xSpanCopy
  have xIn := wordFold_result_mem E foldX
  have xSub := (spanSpec x).mpr ⟨xIn, xSpan⟩
  have ySub := preserves span spanSubspace pivotIn x y xSub edge
  obtain ⟨yIn, ySpan⟩ := (spanSpec y).mp ySub
  obtain ⟨outputGraph, outputEdge, zeroEdge⟩ := coordinateZero x y xIn edge
  have outputSpec := ((coeffSpec y outputGraph).mp outputEdge).2
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  obtain ⟨graphMap, support, supportFinite, supportSpec⟩ :=
    (finiteSpec outputGraph).mp (coeffInfo.2 y outputGraph yIn outputEdge)
  have outputSupported := spanned_basis_supported E model omegaSpec field space setup basisSpec selectedSub outputSpec ySpan
  have graphInfo := (realize_mapsTo E ![outputGraph, basis, scalars] 0 1 2).mp graphMap
  have supportReduced (u : M) (hu : E u support) : E u reduced := by
    obtain ⟨uIn, a, valueEdge, nonzero⟩ := (supportSpec u).mp hu
    have selected := outputSupported u a uIn valueEdge nonzero
    have different : u ≠ b := by
      intro eq
      subst u
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![outputGraph, basis] 0 1).mp graphInfo.1).2 b bIn
      exact nonzero ((unique a valueEdge).trans (unique scalarZero zeroEdge).symm)
    exact (reducedMem u).mpr ⟨selected, different⟩
  exact basisSupported_spanned E model omegaSpec field space setup basisSpec.1 outputSpec graphMap
    supportFinite supportSpec supportReduced

/-- The same span reduction applies to every nonzero vector in the span,
including vectors produced by earlier eliminations. -/
theorem exists_spanCoordinateShrink (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap d vector : M}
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
    (vectorIn : E vector vectors) (vectorNe : vector ≠ zero)
    (vectorSpan : Spanned E w scalars vectors d zero alphabet eval vector) :
    ∃ b reduced elimination, E b d ∧ (∀ u, E u reduced ↔ E u d ∧ u ≠ b) ∧
      LinearMapSpec E scalars vectors add action elimination ∧ EdgeSpec E elimination vector zero ∧
      (∀ x y, Spanned E w scalars vectors d zero alphabet eval x → EdgeSpec E elimination x y →
        Spanned E w scalars vectors reduced zero alphabet eval y) ∧
      ∀ x, E x vectors → EdgeSpec E elimination x zero → ∃ coefficient, E coefficient scalars ∧
        StepValue E action coefficient vector x := by
  have selectedVector (u : M) (hu : E u d) : E u vectors := basisSpec.1 u (selectedSub u hu)
  obtain ⟨b, elimination, bIn, bSelected, elimLinear, kills, coordinateZero, preserves, kernelLine⟩ :=
    exists_spanCoordinateElimination E model omegaSpec field space setup basisSpec coeffSpec selectedSub vectorIn vectorNe vectorSpan
  let p : Formula 2 := (Formula.equal 1 0).neg
  obtain ⟨reduced, reducedSpec⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![b] d
  have reducedMem (u : M) : E u reduced ↔ E u d ∧ u ≠ b := reducedSpec u
  obtain ⟨span, spanSubspace, spanSpec⟩ :=
    exists_linearSpanSubspace E model omegaSpec field space setup selectedVector
  have pivotIn := (spanSpec vector).mpr ⟨vectorIn, vectorSpan⟩
  refine ⟨b, reduced, elimination, bSelected, reducedMem, elimLinear, kills, ?_, kernelLine⟩
  intro x y xSpan edge
  have xSpanCopy := xSpan
  obtain ⟨_, _, _, foldX⟩ := xSpanCopy
  have xIn := wordFold_result_mem E foldX
  have xSub := (spanSpec x).mpr ⟨xIn, xSpan⟩
  have ySub := preserves span spanSubspace pivotIn x y xSub edge
  obtain ⟨yIn, ySpan⟩ := (spanSpec y).mp ySub
  obtain ⟨outputGraph, outputEdge, zeroEdge⟩ := coordinateZero x y xIn edge
  have outputSpec := ((coeffSpec y outputGraph).mp outputEdge).2
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  obtain ⟨graphMap, support, supportFinite, supportSpec⟩ :=
    (finiteSpec outputGraph).mp (coeffInfo.2 y outputGraph yIn outputEdge)
  have outputSupported := spanned_basis_supported E model omegaSpec field space setup basisSpec selectedSub outputSpec ySpan
  have graphInfo := (realize_mapsTo E ![outputGraph, basis, scalars] 0 1 2).mp graphMap
  have supportReduced (u : M) (hu : E u support) : E u reduced := by
    obtain ⟨uIn, a, valueEdge, nonzero⟩ := (supportSpec u).mp hu
    have selected := outputSupported u a uIn valueEdge nonzero
    have different : u ≠ b := by
      intro eq
      subst u
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![outputGraph, basis] 0 1).mp graphInfo.1).2 b bIn
      exact nonzero ((unique a valueEdge).trans (unique scalarZero zeroEdge).symm)
    exact (reducedMem u).mpr ⟨selected, different⟩
  exact basisSupported_spanned E model omegaSpec field space setup basisSpec.1 outputSpec graphMap
    supportFinite supportSpec supportReduced


#print axioms exists_compressedCoordinateSpanShrink
#print axioms exists_spanCoordinateShrink

end OAI.PartitionConsistency.InternalCoordinateSpanShrink
