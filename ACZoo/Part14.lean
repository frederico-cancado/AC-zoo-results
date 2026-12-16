module

public import ACZoo.Part02
public import ACZoo.Part03
public import ACZoo.Part05
public import ACZoo.Part06
public import ACZoo.Part07
public import ACZoo.Part08
public import ACZoo.Part09
public import ACZoo.Part10
public import ACZoo.Part11
public import ACZoo.Part12
public import ACZoo.Part13

@[expose] public section

/- InternalFieldCancellation · Frederico Cançado, CC BY 4.0. -/
section

/-! Cancellation consequences of the internal field table. -/

namespace OAI.PartitionConsistency.InternalFieldCancellation

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFields

variable {M : Type*} (E : M → M → Prop)

/-- A nonzero scalar cannot annihilate another nonzero scalar. -/
theorem nonzero_mul_eq_zero (model : Models E ZF)
    {scalars square add mul zero one a b : M}
    (field : FieldTable E scalars square add mul zero one)
    (aIn : E a scalars) (bIn : E b scalars) (aNe : a ≠ zero)
    (product : StepValue E mul a b zero) : b = zero := by
  obtain ⟨inv, invIn, inverse⟩ := field.inverse a aIn aNe
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨reverse, ⟨_, reverseStep⟩, _⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap invIn aIn
  have same := field.mulComm a inv one reverse aIn invIn inverse reverseStep
  have reverseInverse : StepValue E mul inv a one := same.symm ▸ reverseStep
  exact field.scalarLaws.mulAssoc inv a b one zero b zero invIn aIn bIn reverseInverse product
    (field.scalarLaws.mulUnit b bIn) (field.scalarLaws.zeroAbsorbs inv invIn)



end OAI.PartitionConsistency.InternalFieldCancellation

end

/- InternalCoordinatePivotElimination · Frederico Cançado, CC BY 4.0. -/
section

/-! Elimination of a nonzero selected basis coordinate. -/

namespace OAI.PartitionConsistency.InternalCoordinatePivotElimination

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalGroupTable InternalFunctionVectorSpace InternalFunctionSpaces
open InternalLinearBasis InternalBasisCoordinates InternalBasisCoordinateScaling InternalNormalizeFunctional
open InternalRankOneLinearMap InternalFieldCancellation InternalAdditiveFunctional InternalProjectionLinearity
open InternalCompressedWitnessUnique InternalSubspaceCosets InternalBasisSpanSupport InternalLinearSpan

variable {M : Type*} (E : M → M → Prop)

/-- A compressed witness has a selected basis coordinate that can be
eliminated by a linear map killing the witness. -/
theorem exists_compressedCoordinateElimination (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d character vector graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (witness : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph) :
    ∃ b elimination, E b basis ∧ E b d ∧ LinearMapSpec E scalars vectors add action elimination ∧
      EdgeSpec E elimination vector zero ∧
      (∀ x y, E x vectors → EdgeSpec E elimination x y →
        ∃ outputGraph, EdgeSpec E coefficientMap y outputGraph ∧ EdgeSpec E outputGraph b scalarZero) ∧
      (∀ subspace, SubspaceClosure E scalars vectors add zero action subspace → E vector subspace →
        ∀ x y, E x subspace → EdgeSpec E elimination x y → E y subspace) ∧
      ∀ x, E x vectors → EdgeSpec E elimination x zero → ∃ coefficient, E coefficient scalars ∧
        StepValue E action coefficient vector x := by
  obtain ⟨b, value, bIn, bSelected, valueEdge, valueNe⟩ :=
    compressedWitness_has_nonzero_coordinate E model omegaSpec field space setup basisSpec coeffSpec witness
  obtain ⟨coordinate, coordinateAdd, coordinateScale, coordMap, coordCoeffSpec, coordSpec⟩ :=
    exists_linearBasisCoordinate E model omegaSpec field space setup basisSpec bIn
  have graphAsCoord := (coordCoeffSpec vector graph).mpr ((coeffSpec vector graph).mp witness.2.2.1)
  have coordinateValue := (coordSpec vector value).mpr ⟨witness.1, graph, graphAsCoord, valueEdge⟩
  have coordInfo := (realize_mapsTo E ![coordinate, vectors, scalars] 0 1 2).mp coordinateAdd.1
  have valueIn := coordInfo.2 vector value witness.1 coordinateValue
  obtain ⟨inverse, inverseIn, inverseRight⟩ := field.inverse value valueIn valueNe
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have inverseNe : inverse ≠ scalarZero := by
    intro eq
    subst inverse
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap valueIn field.scalarLaws.addGroup.1
    have same := (unique scalarZero ⟨field.scalarLaws.addGroup.1, field.scalarLaws.zeroAbsorbs value valueIn⟩).trans
      (unique one ⟨field.scalarLaws.oneIn, inverseRight⟩).symm
    exact field.distinct same
  obtain ⟨reverse, ⟨_, reverseStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap inverseIn valueIn
  have same := field.mulComm value inverse one reverse valueIn inverseIn inverseRight reverseStep
  have inverseOne : StepValue E scalarMul inverse value one := same.symm ▸ reverseStep
  obtain ⟨normalized, normalizedAdd, normalizedScale, normalizedEdges⟩ :=
    exists_scaledScalarFunctional E model field space coordinateAdd coordinateScale inverseIn
  have normalizedPivot := (normalizedEdges vector one).mpr ⟨witness.1, value, coordinateValue, inverseOne⟩
  obtain ⟨elimination, elimLinear, killsPivot, _, elimKernel, preserves, kernelLine⟩ :=
    exists_pivotElimination E model field space normalizedAdd normalizedScale witness.1 normalizedPivot
  refine ⟨b, elimination, bIn, bSelected, elimLinear, killsPivot, ?_, preserves, kernelLine⟩
  intro x y xIn edge
  have normZero := elimKernel x y xIn edge
  obtain ⟨yIn, a, coordA, mulZero⟩ := (normalizedEdges y scalarZero).mp normZero
  have aIn := coordInfo.2 y a yIn coordA
  have aZero := nonzero_mul_eq_zero E model field inverseIn aIn inverseNe mulZero
  subst a
  obtain ⟨_, outputGraph, graphEdge, coordinateZero⟩ := (coordSpec y scalarZero).mp coordA
  exact ⟨outputGraph, (coeffSpec y outputGraph).mpr ((coordCoeffSpec y outputGraph).mp graphEdge), coordinateZero⟩

/-- A nonzero vector in a selected basis span admits the same coordinate
elimination, so the construction can be applied after earlier reductions. -/
theorem exists_spanCoordinateElimination (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval coefficientMap d vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (selectedSub : ∀ b, E b d → E b basis)
    (vectorIn : E vector vectors) (vectorNe : vector ≠ zero)
    (vectorSpan : Spanned E w scalars vectors d zero alphabet eval vector) :
    ∃ b elimination, E b basis ∧ E b d ∧ LinearMapSpec E scalars vectors add action elimination ∧
      EdgeSpec E elimination vector zero ∧
      (∀ x y, E x vectors → EdgeSpec E elimination x y →
        ∃ outputGraph, EdgeSpec E coefficientMap y outputGraph ∧ EdgeSpec E outputGraph b scalarZero) ∧
      (∀ subspace, SubspaceClosure E scalars vectors add zero action subspace → E vector subspace →
        ∀ x y, E x subspace → EdgeSpec E elimination x y → E y subspace) ∧
      ∀ x, E x vectors → EdgeSpec E elimination x zero → ∃ coefficient, E coefficient scalars ∧
        StepValue E action coefficient vector x := by
  obtain ⟨b, coord, value, otherMap, bIn, _, coordEdge, valueNe, otherSpec, coordSpec0⟩ :=
    nonzero_has_nonzero_basisCoordinate E model omegaSpec field space setup basisSpec vectorIn vectorNe
  obtain ⟨_, graph, graphEdge, valueEdge⟩ := (coordSpec0 vector value).mp coordEdge
  have graphSpec := ((otherSpec vector graph).mp graphEdge).2
  have bSelected := spanned_basis_supported E model omegaSpec field space setup basisSpec selectedSub graphSpec vectorSpan
    b value bIn valueEdge valueNe
  obtain ⟨coordinate, coordinateAdd, coordinateScale, coordMap, coordCoeffSpec, coordSpec⟩ :=
    exists_linearBasisCoordinate E model omegaSpec field space setup basisSpec bIn
  have graphAsCoord := (coordCoeffSpec vector graph).mpr ⟨vectorIn, graphSpec⟩
  have coordinateValue := (coordSpec vector value).mpr ⟨vectorIn, graph, graphAsCoord, valueEdge⟩
  have coordInfo := (realize_mapsTo E ![coordinate, vectors, scalars] 0 1 2).mp coordinateAdd.1
  have valueIn := coordInfo.2 vector value vectorIn coordinateValue
  obtain ⟨inverse, inverseIn, inverseRight⟩ := field.inverse value valueIn valueNe
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have inverseNe : inverse ≠ scalarZero := by
    intro eq
    subst inverse
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap valueIn field.scalarLaws.addGroup.1
    have same := (unique scalarZero ⟨field.scalarLaws.addGroup.1, field.scalarLaws.zeroAbsorbs value valueIn⟩).trans
      (unique one ⟨field.scalarLaws.oneIn, inverseRight⟩).symm
    exact field.distinct same
  obtain ⟨reverse, ⟨_, reverseStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap inverseIn valueIn
  have same := field.mulComm value inverse one reverse valueIn inverseIn inverseRight reverseStep
  have inverseOne : StepValue E scalarMul inverse value one := same.symm ▸ reverseStep
  obtain ⟨normalized, normalizedAdd, normalizedScale, normalizedEdges⟩ :=
    exists_scaledScalarFunctional E model field space coordinateAdd coordinateScale inverseIn
  have normalizedPivot := (normalizedEdges vector one).mpr ⟨vectorIn, value, coordinateValue, inverseOne⟩
  obtain ⟨elimination, elimLinear, killsPivot, _, elimKernel, preserves, kernelLine⟩ :=
    exists_pivotElimination E model field space normalizedAdd normalizedScale vectorIn normalizedPivot
  refine ⟨b, elimination, bIn, bSelected, elimLinear, killsPivot, ?_, preserves, kernelLine⟩
  intro x y xIn edge
  have normZero := elimKernel x y xIn edge
  obtain ⟨yIn, a, coordA, mulZero⟩ := (normalizedEdges y scalarZero).mp normZero
  have aIn := coordInfo.2 y a yIn coordA
  have aZero := nonzero_mul_eq_zero E model field inverseIn aIn inverseNe mulZero
  subst a
  obtain ⟨_, outputGraph, graphEdge, coordinateZero⟩ := (coordSpec y scalarZero).mp coordA
  exact ⟨outputGraph, (coeffSpec y outputGraph).mpr ((coordCoeffSpec y outputGraph).mp graphEdge), coordinateZero⟩





end OAI.PartitionConsistency.InternalCoordinatePivotElimination

end

/- InternalCoordinateSpanShrink · Frederico Cançado, CC BY 4.0. -/
section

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





end OAI.PartitionConsistency.InternalCoordinateSpanShrink

end

/- InternalLinearMapFold · Frederico Cançado, CC BY 4.0. -/
section

/-! Internal linear maps preserve finite linear-combination folds. -/

namespace OAI.PartitionConsistency.InternalLinearMapFold

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFields InternalLinearBasis InternalProjectionLinearity
open InternalLinearMapZero InternalAlignedWordFolds

variable {M : Type*} (E : M → M → Prop)

/-- Aligned finite linear combinations with the same coefficients and
corresponding mapped vectors have corresponding values. -/
theorem linearMap_preserves_alignedFold (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval operator n wordA wordB codeA codeB resultA resultB : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (pairA : OrderedPairSpec E codeA n wordA) (pairB : OrderedPairSpec E codeB n wordB)
    (foldA : WordFold E w alphabet eval vectors zero codeA resultA)
    (foldB : WordFold E w alphabet eval vectors zero codeB resultB)
    (aligned : ∀ i la lb, E i n → EdgeSpec E wordA i la → EdgeSpec E wordB i lb →
      ∃ scalar v u, OrderedPairSpec E la scalar v ∧ OrderedPairSpec E lb scalar u ∧ EdgeSpec E operator v u) :
    EdgeSpec E operator resultA resultB := by
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  have evalInfo := (realize_mapsTo E ![eval, evalProduct, vectors] 0 1 2).mp setup.2.2.1
  have actionOut (scalar v r : M) (hs : E scalar scalars) (hv : E v vectors)
      (step : StepValue E action scalar v r) : E r vectors := by
    obtain ⟨pair, ordered, edge⟩ := step
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨scalar, v, hs, hv, ordered⟩
    exact actionInfo.2 pair r pairIn edge
  have evalOut (state letter r : M) (hs : E state vectors) (hl : E letter alphabet)
      (step : StepValue E eval state letter r) : E r vectors := by
    obtain ⟨pair, ordered, edge⟩ := step
    have pairIn := ((realize_cartesian E ![evalProduct, vectors, alphabet] 0 1 2).mp setup.2.1 pair).mpr
      ⟨state, letter, hs, hl, ordered⟩
    exact evalInfo.2 pair r pairIn edge
  apply wordFold_simulate_aligned E model omegaSpec pairA pairB foldA foldB
    (fun la lb => ∃ scalar v u, OrderedPairSpec E la scalar v ∧ OrderedPairSpec E lb scalar u ∧ EdgeSpec E operator v u)
    aligned (linearMap_zero E model field space linear)
  intro a b la lb a' b' aIn bIn laIn lbIn relation ab stepA stepB
  obtain ⟨scalar, v, u, pairLa, pairLb, vu⟩ := relation
  obtain ⟨_, _, scalarA, vA, scaledA, pairLa', scaleA, addA⟩ := (setup.2.2.2 a la a').mp stepA
  obtain ⟨_, _, scalarB, vB, scaledB, pairLb', scaleB, addB⟩ := (setup.2.2.2 b lb b').mp stepB
  obtain ⟨ea, ev⟩ := orderedPair_injective E pairLa' pairLa
  obtain ⟨eb, eu⟩ := orderedPair_injective E pairLb' pairLb
  subst scalarA
  subst vA
  subst scalarB
  subst vB
  obtain ⟨s, t, sIn, tIn, letterPair⟩ := ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp setup.1 la).mp laIn
  obtain ⟨es, et⟩ := orderedPair_injective E letterPair pairLa
  subst s
  subst t
  have scaledAIn := actionOut scalar v scaledA sIn tIn scaleA
  obtain ⟨mappedScaled, mappedEdge, _⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 scaledA scaledAIn
  have eqScale := linear.2.2 scalar v scaledA u mappedScaled scaledB sIn tIn scaleA vu mappedEdge scaleB
  subst mappedScaled
  have a'In := evalOut a la a' aIn laIn stepA
  obtain ⟨mappedResult, resultEdge, _⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 a' a'In
  have eqResult := linear.2.1 a scaledA a' b scaledB mappedResult b' aIn scaledAIn addA ab mappedEdge resultEdge addB
  exact eqResult ▸ resultEdge



end OAI.PartitionConsistency.InternalLinearMapFold

end

/- InternalLinearMapLetters · Frederico Cançado, CC BY 4.0. -/
section

/-! Mapping the vector component of scalar-vector letters. -/

namespace OAI.PartitionConsistency.InternalLinearMapLetters

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalLinearBasis InternalProjectionLinearity
open InternalFields InternalLinearMapFold

variable {M : Type*} (E : M → M → Prop)

def mappedLetter : Formula 3 :=
  .ex (.ex (.ex ((orderedPair 1 3 4).conj ((edge 0 4 5).conj (orderedPair 2 3 5)))))

private theorem realize_mappedLetter (operator letter result : M) :
    Realize E (Fin.snoc (Fin.snoc ![operator] letter) result) mappedLetter ↔
      ∃ scalar vector image, OrderedPairSpec E letter scalar vector ∧
        EdgeSpec E operator vector image ∧ OrderedPairSpec E result scalar image := by
  simp [mappedLetter, Realize, realize_orderedPair, realize_edge]

/-- A linear self-map induces a map on scalar-vector letters, preserving
the scalar and mapping the vector component. -/
theorem exists_mappedLetterMap (model : Models E ZF)
    {scalars vectors alphabet operator : M}
    (alphabetCart : Realize E ![alphabet, scalars, vectors] (cartesian 0 1 2))
    (operatorMap : Realize E ![operator, vectors, vectors] (mapsTo 0 1 2)) :
    ∃ letterMap, Realize E ![letterMap, alphabet, alphabet] (mapsTo 0 1 2) ∧
      ∀ letter result, EdgeSpec E letterMap letter result ↔ E letter alphabet ∧
        ∃ scalar vector image, OrderedPairSpec E letter scalar vector ∧
          EdgeSpec E operator vector image ∧ OrderedPairSpec E result scalar image := by
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp operatorMap
  have total (letter : M) (hl : E letter alphabet) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![operator] letter) result) mappedLetter := by
    obtain ⟨scalar, vector, _, vectorIn, pair⟩ :=
      ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    obtain ⟨image, imageEdge, unique⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 vector vectorIn
    obtain ⟨result, resultPair⟩ := orderedPair_exists E model scalar image
    refine ⟨result, (realize_mappedLetter E operator letter result).mpr ⟨scalar, vector, image, pair, imageEdge, resultPair⟩, ?_⟩
    intro other h
    obtain ⟨s, v, u, pair', edge', resultPair'⟩ := (realize_mappedLetter E operator letter other).mp h
    obtain ⟨es, ev⟩ := orderedPair_injective E pair' pair
    subst s
    subst v
    have eu := unique u edge'
    subst u
    exact orderedPair_unique E model resultPair' resultPair
  obtain ⟨letterMap, on, edges⟩ := exists_functionGraph E model mappedLetter ![operator] alphabet total
  have spec (letter result : M) : EdgeSpec E letterMap letter result ↔ E letter alphabet ∧
      ∃ scalar vector image, OrderedPairSpec E letter scalar vector ∧
        EdgeSpec E operator vector image ∧ OrderedPairSpec E result scalar image :=
    (realize_edge E ![letterMap, letter, result] 0 1 2).symm.trans
      ((edges letter result).trans (and_congr_right fun _ => realize_mappedLetter E operator letter result))
  have maps : Realize E ![letterMap, alphabet, alphabet] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![letterMap, alphabet, alphabet] 0 1 2).mpr ⟨on, ?_⟩
    intro letter result hl edge
    obtain ⟨_, scalar, vector, image, pair, imageEdge, resultPair⟩ := (spec letter result).mp edge
    obtain ⟨s, v, sIn, vIn, pair'⟩ :=
      ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    obtain ⟨es, ev⟩ := orderedPair_injective E pair pair'
    subst scalar
    subst vector
    exact ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart result).mpr
      ⟨s, image, sIn, opInfo.2 v image vIn imageEdge, resultPair⟩
  exact ⟨letterMap, maps, spec⟩

/-- Every internal linear-combination fold admits the word obtained by
mapping its vector letters. Its fold is the image of the original value. -/
theorem exists_mappedCombinationFold (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval operator n word code value image : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (fold : WordFold E w alphabet eval vectors zero code value)
    (imageEdge : EdgeSpec E operator value image) :
    ∃ mapped mappedCode, Realize E ![mapped, n, alphabet] (mapsTo 0 1 2) ∧
      OrderedPairSpec E mappedCode n mapped ∧
      (∀ i la lb, E i n → EdgeSpec E word i la → EdgeSpec E mapped i lb →
        ∃ scalar v u, OrderedPairSpec E la scalar v ∧ OrderedPairSpec E lb scalar u ∧ EdgeSpec E operator v u) ∧
      WordFold E w alphabet eval vectors zero mappedCode image := by
  obtain ⟨letterMap, letterMapSpec, letters⟩ := exists_mappedLetterMap E model setup.1 linear.1
  obtain ⟨mapped, mappedMap, mappedEdges⟩ := exists_composition E model wordMap letterMapSpec
  obtain ⟨mappedCode, mappedPair⟩ := orderedPair_exists E model n mapped
  have codeSpec : Realize E ![w, alphabet, mappedCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, mappedCode] 0 1 2).mpr ⟨n, hn, mapped, mappedMap, mappedPair⟩
  obtain ⟨result, ⟨_, resultFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 codeSpec
  have resultFold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, mappedCode, result] 0 1 2 3 4 5 6).mp resultFold
  have originalInfo := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
  have aligned (i la lb : M) (hi : E i n) (laEdge : EdgeSpec E word i la) (lbEdge : EdgeSpec E mapped i lb) :
      ∃ scalar v u, OrderedPairSpec E la scalar v ∧ OrderedPairSpec E lb scalar u ∧ EdgeSpec E operator v u := by
    obtain ⟨_, other, otherEdge, letterEdge⟩ := (mappedEdges i lb).mp lbEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![word, n] 0 1).mp originalInfo.1).2 i hi
    have eq := (unique other otherEdge).trans (unique la laEdge).symm
    subst other
    obtain ⟨_, scalar, v, u, first, opEdge, second⟩ := (letters la lb).mp letterEdge
    exact ⟨scalar, v, u, first, second, opEdge⟩
  have resultEdge := linearMap_preserves_alignedFold E model omegaSpec field space setup linear pair mappedPair fold resultFold' aligned
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  have valueIn := edge_mem_domain E opInfo.1 imageEdge
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 value valueIn
  have same := (unique result resultEdge).trans (unique image imageEdge).symm
  exact ⟨mapped, mappedCode, mappedMap, mappedPair, aligned, same ▸ resultFold'⟩




end OAI.PartitionConsistency.InternalLinearMapLetters

end

/- InternalPivotEliminationInjective · Frederico Cançado, CC BY 4.0. -/
section

/-! A pivot-line kernel is injective on the complementary independent span. -/

namespace OAI.PartitionConsistency.InternalPivotEliminationInjective

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalZeroWordFold InternalGroupTable InternalFunctionVectorSpace
open InternalLinearBasis InternalIndependentSubsets InternalLinearSpan InternalSubspaceCosets InternalProjectionLinearity
open InternalLinearMapZero InternalIndependentPivotDisjoint

variable {M : Type*} (E : M → M → Prop)

/-- A linear endomorphism whose kernel lies in a pivot line is injective
on the span of the other members of an independent family. -/
theorem pivotKernel_injective_on_otherSpan (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval other pivot elimination x y image : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (otherSub : ∀ v, E v other → E v generating)
    (pivotIn : E pivot generating) (pivotOutside : ¬ E pivot other)
    (linear : LinearMapSpec E scalars vectors add action elimination)
    (kernelLine : ∀ x, E x vectors → EdgeSpec E elimination x zero → ∃ coefficient, E coefficient scalars ∧
      StepValue E action coefficient pivot x)
    (xSpan : Spanned E w scalars vectors other zero alphabet eval x)
    (ySpan : Spanned E w scalars vectors other zero alphabet eval y)
    (xEdge : EdgeSpec E elimination x image) (yEdge : EdgeSpec E elimination y image) : x = y := by
  have otherVector (v : M) (hv : E v other) : E v vectors := independent.1 v (otherSub v hv)
  obtain ⟨span, subspace, spanSpec⟩ := exists_linearSpanSubspace E model omegaSpec field space setup otherVector
  have xSpanCopy := xSpan
  have ySpanCopy := ySpan
  obtain ⟨_, _, _, xFold⟩ := xSpanCopy
  obtain ⟨_, _, _, yFold⟩ := ySpanCopy
  have xIn := wordFold_result_mem E xFold
  have yIn := wordFold_result_mem E yFold
  have xSub := (spanSpec x).mpr ⟨xIn, xSpan⟩
  have ySub := (spanSpec y).mpr ⟨yIn, ySpan⟩
  obtain ⟨negative, negativeSub, yNegative, negativeY⟩ := subspace.inverseClosed y ySub
  have negativeIn := subspace.subset negative negativeSub
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨difference, ⟨differenceIn, differenceStep⟩, _⟩ :=
    existsUnique_stepValue E model cart space.additiveGroup.2.2.1 xIn negativeIn
  have differenceSub := subspace.addClosed x negative difference xSub negativeSub differenceStep
  have elimInfo := (realize_mapsTo E ![elimination, vectors, vectors] 0 1 2).mp linear.1
  have imageIn := elimInfo.2 x image xIn xEdge
  obtain ⟨negativeImage, negativeEdge, _⟩ :=
    ((realize_functionOn E ![elimination, vectors] 0 1).mp elimInfo.1).2 negative negativeIn
  have negativeImageIn := elimInfo.2 negative negativeImage negativeIn negativeEdge
  obtain ⟨differenceImage, differenceEdge, _⟩ :=
    ((realize_functionOn E ![elimination, vectors] 0 1).mp elimInfo.1).2 difference differenceIn
  obtain ⟨sum, ⟨_, sumStep⟩, _⟩ :=
    existsUnique_stepValue E model cart space.additiveGroup.2.2.1 imageIn negativeImageIn
  have zeroImage := linearMap_zero E model field space linear
  have sumZero := linear.2.1 y negative zero image negativeImage zero sum yIn negativeIn yNegative
    yEdge negativeEdge zeroImage sumStep
  subst sum
  have differenceZero := linear.2.1 x negative difference image negativeImage differenceImage zero xIn negativeIn
    differenceStep xEdge negativeEdge differenceEdge sumStep
  subst differenceImage
  obtain ⟨coefficient, coefficientIn, scale⟩ := kernelLine difference differenceIn differenceEdge
  have differenceZero' := (independent_pivot_multiple_in_other_span E model omegaSpec field space setup independent
    otherSub pivotIn pivotOutside coefficientIn scale ((spanSpec difference).mp differenceSub).2).2
  subst difference
  have result := space.additiveGroup.2.2.2.1 x negative y zero zero y x xIn negativeIn yIn
    differenceStep negativeY (space.additiveGroup.2.2.2.2.1 y yIn).1 (space.additiveGroup.2.2.2.2.1 x xIn).2
  exact result.symm



end OAI.PartitionConsistency.InternalPivotEliminationInjective

end

/- InternalInjectiveLinearImage · Frederico Cançado, CC BY 4.0. -/
section

/-! Linear maps injective on an independent span preserve independence. -/

namespace OAI.PartitionConsistency.InternalInjectiveLinearImage

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordInduction InternalWordFold InternalZeroWordFold InternalFunctionVectorSpace
open InternalLinearBasis InternalIndependentSubsets InternalLinearSpan InternalGeneratorCombination
open InternalProjectionLinearity InternalLinearMapZero InternalLinearMapFold InternalIndexedCombination
open InternalBasisCoordinateScaling InternalCoordinateTags InternalPivotEliminationInjective

variable {M : Type*} (E : M → M → Prop)

/-- The image of an independent family under a linear endomorphism that
is injective on its span is independent. -/
theorem independent_image_of_injective_on_span (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (injectiveOnSpan : ∀ x y image, Spanned E w scalars vectors generating zero alphabet eval x →
      Spanned E w scalars vectors generating zero alphabet eval y → EdgeSpec E operator x image →
      EdgeSpec E operator y image → x = y) :
    ∃ image, (∀ v, E v image ↔ ∃ x, E x generating ∧ EdgeSpec E operator x v) ∧
      Independent E w scalars vectors image scalarZero zero alphabet eval := by
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  have generatorSpan (v : M) (hv : E v generating) : Spanned E w scalars vectors generating zero alphabet eval v := by
    obtain ⟨_, ⟨code, graph, fold⟩, _, _, _⟩ :=
      generator_has_oneHotCoefficients E model omegaSpec field space setup independent.1 hv
    obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, _⟩ := graph
    exact ⟨code, coefficients, ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩, fold⟩
  obtain ⟨restricted, restrictedOn, restrictedEdges⟩ :=
    exists_graphRestriction E model opInfo.1 independent.1
  have restrictedMap : Realize E ![restricted, generating, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![restricted, generating, vectors] 0 1 2).mpr ⟨restrictedOn, ?_⟩
    intro x y hx edge
    exact opInfo.2 x y (independent.1 x hx) ((restrictedEdges x y).mp edge).2
  have restrictedInj : Realize E ![restricted, generating, vectors] (injection 0 1 2) := by
    refine (realize_injection E ![restricted, generating, vectors] 0 1 2).mpr ⟨restrictedMap, ?_⟩
    intro x y image hx hy ex ey
    exact injectiveOnSpan x y image (generatorSpan x hx) (generatorSpan y hy)
      ((restrictedEdges x image).mp ex).2 ((restrictedEdges y image).mp ey).2
  obtain ⟨image, inverse, imageRaw, inverseInj, inverseEdges⟩ := exists_injectionImageInverse E model restrictedInj
  have imageSpec (v : M) : E v image ↔ ∃ x, E x generating ∧ EdgeSpec E operator x v := by
    constructor
    · intro hv
      obtain ⟨x, hx, edge⟩ := (imageRaw v).mp hv
      exact ⟨x, hx, ((restrictedEdges x v).mp edge).2⟩
    · rintro ⟨x, hx, edge⟩
      exact (imageRaw v).mpr ⟨x, hx, (restrictedEdges x v).mpr ⟨hx, edge⟩⟩
  have imageSub (v : M) (hv : E v image) : E v vectors := by
    obtain ⟨x, hx, edge⟩ := (imageSpec v).mp hv
    exact opInfo.2 x v (independent.1 x hx) edge
  have invInfo := (realize_injection E ![inverse, image, generating] 0 1 2).mp inverseInj
  have invMap := (realize_mapsTo E ![inverse, image, generating] 0 1 2).mp invInfo.1
  refine ⟨image, imageSpec, imageSub, ?_⟩
  intro code coefficients combination zeroFold targetIndex targetCoefficient coefficientEdge
  obtain ⟨n, imageTags, word, hn, coeffMap, imageTagsInj, wordMap, pair, _, wordEdges⟩ :=
    combination_wordEdges E model combination
  have imageTagInfo := (realize_injection E ![imageTags, n, image] 0 1 2).mp imageTagsInj
  obtain ⟨originalTags, originalMap, originalEdges⟩ := exists_composition E model imageTagInfo.1 invInfo.1
  have originalInj : Realize E ![originalTags, n, generating] (injection 0 1 2) := by
    refine (realize_injection E ![originalTags, n, generating] 0 1 2).mpr ⟨originalMap, ?_⟩
    intro i j v hi hj ei ej
    obtain ⟨_, ui, imageI, invI⟩ := (originalEdges i v).mp ei
    obtain ⟨_, uj, imageJ, invJ⟩ := (originalEdges j v).mp ej
    have uiIn := ((realize_mapsTo E ![imageTags, n, image] 0 1 2).mp imageTagInfo.1).2 i ui hi imageI
    have ujIn := ((realize_mapsTo E ![imageTags, n, image] 0 1 2).mp imageTagInfo.1).2 j uj hj imageJ
    have same := invInfo.2 ui uj v uiIn ujIn invI invJ
    subst uj
    exact imageTagInfo.2 i j ui hi hj imageI imageJ
  obtain ⟨originalCode, originalWord, originalCombination, originalPair, originalWordMap, originalWordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 independent.1 originalInj coeffMap
  have codeSpec := (realize_wordCode E ![w, alphabet, originalCode] 0 1 2).mpr
    ⟨n, hn, originalWord, originalWordMap, originalPair⟩
  obtain ⟨value, ⟨_, valueFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 codeSpec
  have originalFold := (realize_wordFold E ![w, alphabet, eval, vectors, zero, originalCode, value] 0 1 2 3 4 5 6).mp valueFold
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have imageTagsInfo := (realize_mapsTo E ![imageTags, n, image] 0 1 2).mp imageTagInfo.1
  have aligned (i a b : M) (hi : E i n) (ea : EdgeSpec E originalWord i a) (eb : EdgeSpec E word i b) :
      ∃ scalar v u, OrderedPairSpec E a scalar v ∧ OrderedPairSpec E b scalar u ∧ EdgeSpec E operator v u := by
    obtain ⟨_, scalar, v, sc, vt, ap⟩ := (originalWordEdges i a).mp ea
    obtain ⟨_, scalar', u, sc', ut, bp⟩ := (wordEdges i b).mp eb
    obtain ⟨_, _, coeffUnique⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp coeffInfo.1).2 i hi
    have sameScalar := (coeffUnique scalar' sc').trans (coeffUnique scalar sc).symm
    subst scalar'
    obtain ⟨_, u', ut', inv⟩ := (originalEdges i v).mp vt
    obtain ⟨_, _, tagUnique⟩ := ((realize_functionOn E ![imageTags, n] 0 1).mp imageTagsInfo.1).2 i hi
    have sameImage := (tagUnique u' ut').trans (tagUnique u ut).symm
    subst u'
    obtain ⟨_, _, restrictedEdge⟩ := (inverseEdges u v).mp inv
    exact ⟨scalar, v, u, ap, bp, ((restrictedEdges v u).mp restrictedEdge).2⟩
  have imageZero := linearMap_preserves_alignedFold E model omegaSpec field space setup linear originalPair pair originalFold zeroFold aligned
  have valueSpan : Spanned E w scalars vectors generating zero alphabet eval value :=
    ⟨originalCode, coefficients, originalCombination, originalFold⟩
  have zeroSpan := spanned_zero E model (generating := generating) omegaSpec setup space.additiveGroup.1
  have sameZero := injectiveOnSpan value zero zero valueSpan zeroSpan imageZero (linearMap_zero E model field space linear)
  have originalZero : WordFold E w alphabet eval vectors zero originalCode zero := sameZero ▸ originalFold
  exact independent.2 originalCode coefficients originalCombination originalZero targetIndex targetCoefficient coefficientEdge

/-- Removing a pivot from an independent family and applying a linear map
whose kernel is contained in its line leaves an independent image. -/
theorem independent_image_after_pivotElimination (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval other pivot elimination : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (otherSub : ∀ v, E v other → E v generating)
    (pivotIn : E pivot generating) (pivotOutside : ¬ E pivot other)
    (linear : LinearMapSpec E scalars vectors add action elimination)
    (kernelLine : ∀ x, E x vectors → EdgeSpec E elimination x zero → ∃ coefficient, E coefficient scalars ∧
      StepValue E action coefficient pivot x) :
    ∃ image, (∀ v, E v image ↔ ∃ x, E x other ∧ EdgeSpec E elimination x v) ∧
      Independent E w scalars vectors image scalarZero zero alphabet eval := by
  apply independent_image_of_injective_on_span E model omegaSpec field space setup (independent_subset E independent otherSub) linear
  intro x y result xSpan ySpan xEdge yEdge
  exact pivotKernel_injective_on_otherSpan E model omegaSpec field space setup independent otherSub pivotIn pivotOutside
    linear kernelLine xSpan ySpan xEdge yEdge




end OAI.PartitionConsistency.InternalInjectiveLinearImage

end

/- InternalIndependentSpanReduction · Frederico Cançado, CC BY 4.0. -/
section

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



end OAI.PartitionConsistency.InternalIndependentSpanReduction

end

/- InternalFiniteBijectionRemoval · Frederico Cançado, CC BY 4.0. -/
section

/-! Removing an arbitrary point from a finite successor enumeration. -/

namespace OAI.PartitionConsistency.InternalFiniteBijectionRemoval

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteTranspositions

variable {M : Type*} (E : M → M → Prop)

/-- If a set is bijective with a successor ordinal, removing any one of
its elements leaves a set bijective with the predecessor. -/
theorem successor_bijection_remove (model : Models E ZF)
    {n successor set selected reduced enumeration : M}
    (succ : SuccessorSpec E successor n)
    (enumerationInj : Realize E ![enumeration, successor, set] (injection 0 1 2))
    (enumerationSurj : Realize E ![enumeration, successor, set] (surjection 0 1 2))
    (selectedIn : E selected set)
    (reducedSpec : ∀ x, E x reduced ↔ E x set ∧ x ≠ selected) :
    ∃ smaller, Realize E ![smaller, n, reduced] (injection 0 1 2) ∧
      Realize E ![smaller, n, reduced] (surjection 0 1 2) := by
  have enumInj := (realize_injection E ![enumeration, successor, set] 0 1 2).mp enumerationInj
  have enumSurj := (realize_surjection E ![enumeration, successor, set] 0 1 2).mp enumerationSurj
  have enumInfo := (realize_mapsTo E ![enumeration, successor, set] 0 1 2).mp enumInj.1
  obtain ⟨index, indexIn, indexEdge⟩ := enumSurj.2 selected selectedIn
  have lastIn : E n successor := (succ n).mpr (.inr rfl)
  obtain ⟨swap, swapInj, swapSurj, swapEdges⟩ := exists_transposition E model indexIn lastIn
  have swapInfo := (realize_injection E ![swap, successor, successor] 0 1 2).mp swapInj
  have swapOnto := (realize_surjection E ![swap, successor, successor] 0 1 2).mp swapSurj
  obtain ⟨moved, movedMap, movedEdges⟩ := exists_composition E model swapInfo.1 enumInj.1
  have movedInfo := (realize_mapsTo E ![moved, successor, set] 0 1 2).mp movedMap
  have lastSwap : EdgeSpec E swap n index := (swapEdges n index).mpr
    ⟨lastIn, swapValue_symm (.inl ⟨rfl, rfl⟩)⟩
  have lastEdge : EdgeSpec E moved n selected := (movedEdges n selected).mpr ⟨lastIn, index, lastSwap, indexEdge⟩
  have movedInjective : ∀ a b y, E a successor → E b successor → EdgeSpec E moved a y → EdgeSpec E moved b y → a = b := by
    intro a b y ha hb ea eb
    obtain ⟨_, sa, swapA, enumA⟩ := (movedEdges a y).mp ea
    obtain ⟨_, sb, swapB, enumB⟩ := (movedEdges b y).mp eb
    have saIn := ((realize_mapsTo E ![swap, successor, successor] 0 1 2).mp swapInfo.1).2 a sa ha swapA
    have sbIn := ((realize_mapsTo E ![swap, successor, successor] 0 1 2).mp swapInfo.1).2 b sb hb swapB
    have same := enumInj.2 sa sb y saIn sbIn enumA enumB
    subst sb
    exact swapInfo.2 a b sa ha hb swapA swapB
  have movedSurjective (y : M) (hy : E y set) : ∃ x, E x successor ∧ EdgeSpec E moved x y := by
    obtain ⟨z, hz, ez⟩ := enumSurj.2 y hy
    obtain ⟨x, hx, sx⟩ := swapOnto.2 z hz
    exact ⟨x, hx, (movedEdges x y).mpr ⟨hx, z, sx, ez⟩⟩
  have sub (x : M) (hx : E x n) : E x successor := (succ x).mpr (.inl hx)
  obtain ⟨smaller, smallerOn, smallerEdges⟩ := exists_graphRestriction E model movedInfo.1 sub
  have maps : Realize E ![smaller, n, reduced] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![smaller, n, reduced] 0 1 2).mpr ⟨smallerOn, ?_⟩
    intro x y hx edge
    have movedEdge := ((smallerEdges x y).mp edge).2
    have yIn := movedInfo.2 x y (sub x hx) movedEdge
    have yNe : y ≠ selected := by
      intro eq
      subst y
      have same := movedInjective x n selected (sub x hx) lastIn movedEdge lastEdge
      exact (mem_irrefl E model n) (same ▸ hx)
    exact (reducedSpec y).mpr ⟨yIn, yNe⟩
  have inj : Realize E ![smaller, n, reduced] (injection 0 1 2) := by
    refine (realize_injection E ![smaller, n, reduced] 0 1 2).mpr ⟨maps, ?_⟩
    intro a b y ha hb ea eb
    exact movedInjective a b y (sub a ha) (sub b hb) ((smallerEdges a y).mp ea).2 ((smallerEdges b y).mp eb).2
  have onto : Realize E ![smaller, n, reduced] (surjection 0 1 2) := by
    refine (realize_surjection E ![smaller, n, reduced] 0 1 2).mpr ⟨maps, ?_⟩
    intro y hy
    obtain ⟨yIn, yNe⟩ := (reducedSpec y).mp hy
    obtain ⟨x, hx, edge⟩ := movedSurjective y yIn
    have xIn : E x n := by
      rcases (succ x).mp hx with old | eq
      · exact old
      · subst x
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![moved, successor] 0 1).mp movedInfo.1).2 n lastIn
        exact (yNe ((unique y edge).trans (unique selected lastEdge).symm)).elim
    exact ⟨x, xIn, (smallerEdges x y).mpr ⟨xIn, edge⟩⟩
  exact ⟨smaller, inj, onto⟩



end OAI.PartitionConsistency.InternalFiniteBijectionRemoval

end

/- InternalEmptySpan · Frederico Cançado, CC BY 4.0. -/
section

/-! The base case for internal finite-dimensional rank induction. -/

namespace OAI.PartitionConsistency.InternalEmptySpan

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalWordFoldLaws InternalFunctionVectorSpace InternalLinearBasis
open InternalIndependentSubsets InternalLinearSpan InternalIndependentPivotDisjoint

variable {M : Type*} (E : M → M → Prop)

/-- Every vector in the span of an empty internal set is zero. -/
theorem spanned_empty_eq_zero {w scalars vectors generating zero alphabet eval vector : M}
    (empty : EmptySpec E generating)
    (span : Spanned E w scalars vectors generating zero alphabet eval vector) : vector = zero := by
  obtain ⟨code, coefficients, combination, fold⟩ := span
  obtain ⟨n, tags, word, _, _, tagsInj, _, pair, _⟩ := combination
  have tagsInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  have nEmpty : EmptySpec E n := by
    intro i hi
    obtain ⟨v, edge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagsInfo.1).2 i hi
    exact empty v (tagsInfo.2 i v hi edge)
  exact wordFold_empty_value E nEmpty pair fold

/-- An independent family inside the span of an empty set is empty. -/
theorem independent_in_empty_span_empty (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval d : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (empty : EmptySpec E d)
    (spanned : ∀ v, E v generating → Spanned E w scalars vectors d zero alphabet eval v) :
    EmptySpec E generating := by
  intro v hv
  exact (independent_generator_ne_zero E model omegaSpec field space setup independent hv)
    (spanned_empty_eq_zero E empty (spanned v hv))




end OAI.PartitionConsistency.InternalEmptySpan

end

/- InternalFiniteRank · Frederico Cançado, CC BY 4.0. -/
section

/-! Internal finite-dimensional rank bound by pivot elimination. -/

namespace OAI.PartitionConsistency.InternalFiniteRank

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalIndependentSubsets InternalLinearSpan InternalOmegaInduction
open InternalFiniteRankFormula InternalIndependentSpanReduction InternalFiniteBijectionRemoval InternalEmptySpan
open InternalCardinalOperations

variable {M : Type*} (E : M → M → Prop)

set_option maxHeartbeats 800000

/-- In any model of ZF, an independent family in the span of an internally
m-element subset of a basis cannot have successor(m) elements. -/
theorem finite_rank_no_successor_family (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g) :
    ∀ m, E m w → ∀ d generating coordEnum familyEnum successorSize,
      SuccessorSpec E successorSize m →
      Realize E ![coordEnum, m, d] (injection 0 1 2) →
      Realize E ![coordEnum, m, d] (surjection 0 1 2) →
      Realize E ![familyEnum, successorSize, generating] (injection 0 1 2) →
      Realize E ![familyEnum, successorSize, generating] (surjection 0 1 2) →
      (∀ b, E b d → E b basis) → Independent E w scalars vectors generating scalarZero zero alphabet eval →
      (∀ v, E v generating → Spanned E w scalars vectors d zero alphabet eval v) → False := by
  let params := ![w, scalars, vectors, scalarZero, zero, alphabet, eval, basis]
  have atClaim (m : M) : Realize E (Fin.snoc params m) rankClaim ↔
      ¬ ∃ d generating coordEnum familyEnum successorSize,
        SuccessorSpec E successorSize m ∧
        Realize E ![coordEnum, m, d] (injection 0 1 2) ∧
        Realize E ![coordEnum, m, d] (surjection 0 1 2) ∧
        Realize E ![familyEnum, successorSize, generating] (injection 0 1 2) ∧
        Realize E ![familyEnum, successorSize, generating] (surjection 0 1 2) ∧
        (∀ b, E b d → E b basis) ∧ Independent E w scalars vectors generating scalarZero zero alphabet eval ∧
        ∀ v, E v generating → Spanned E w scalars vectors d zero alphabet eval v := by
    have env : Fin.snoc params m = ![w, scalars, vectors, scalarZero, zero, alphabet, eval, basis, m] := by
      funext i; fin_cases i <;> rfl
    rw [env]
    change (¬ Realize E ![w, scalars, vectors, scalarZero, zero, alphabet, eval, basis, m] rankCounterexample) ↔ _
    exact not_congr (realize_rankCounterexample E w scalars vectors scalarZero zero alphabet eval basis m)
  have all := omega_induction E model omegaSpec rankClaim params (by
    intro empty _ emptySpec
    apply (atClaim empty).mpr
    rintro ⟨d, generating, coordEnum, familyEnum, successorSize, succ, coordInj, coordSurj,
      familyInj, familySurj, selectedSub, independent, familySpan⟩
    have coordOnto := (realize_surjection E ![coordEnum, empty, d] 0 1 2).mp coordSurj
    have dEmpty : EmptySpec E d := by
      intro b hb
      obtain ⟨i, hi, _⟩ := coordOnto.2 b hb
      exact emptySpec i hi
    have familyEmpty := independent_in_empty_span_empty E model omegaSpec field space setup independent dEmpty familySpan
    have firstIn : E empty successorSize := (succ empty).mpr (.inr rfl)
    have familyMap := (realize_mapsTo E ![familyEnum, successorSize, generating] 0 1 2).mp
      ((realize_injection E ![familyEnum, successorSize, generating] 0 1 2).mp familyInj).1
    obtain ⟨v, edge, _⟩ := ((realize_functionOn E ![familyEnum, successorSize] 0 1).mp familyMap.1).2 empty firstIn
    exact familyEmpty v (familyMap.2 empty v firstIn edge)) (by
    intro i j _ _ succ ih
    apply (atClaim j).mpr
    rintro ⟨d, generating, coordEnum, familyEnum, successorSize, familySucc, coordInj, coordSurj,
      familyInj, familySurj, selectedSub, independent, familySpan⟩
    have lastIn : E j successorSize := (familySucc j).mpr (.inr rfl)
    have familyMap := (realize_mapsTo E ![familyEnum, successorSize, generating] 0 1 2).mp
      ((realize_injection E ![familyEnum, successorSize, generating] 0 1 2).mp familyInj).1
    obtain ⟨pivot, pivotEdge, _⟩ := ((realize_functionOn E ![familyEnum, successorSize] 0 1).mp familyMap.1).2 j lastIn
    have pivotIn := familyMap.2 j pivot lastIn pivotEdge
    obtain ⟨b, reduced, other, elimination, image, restricted, bIn, reducedSpec, otherSpec,
      elimLinear, kills, imageSpec, restrictedInj, restrictedSurj, imageIndependent, imageSpan⟩ :=
      independent_span_reduce_one E model omegaSpec field space setup basisSpec selectedSub finiteSpec coeffMap coeffSpec
        independent familySpan pivotIn
    obtain ⟨reducedEnum, reducedInj, reducedSurj⟩ :=
      successor_bijection_remove E model succ coordInj coordSurj bIn reducedSpec
    obtain ⟨otherEnum, otherInj, otherSurj⟩ :=
      successor_bijection_remove E model familySucc familyInj familySurj pivotIn otherSpec
    obtain ⟨imageEnum, imageInj, imageSurj⟩ :=
      exists_composition_bijection E model otherInj otherSurj restrictedInj restrictedSurj
    have reducedSub (u : M) (hu : E u reduced) : E u basis := selectedSub u ((reducedSpec u).mp hu).1
    exact (atClaim i).mp ih ⟨reduced, image, reducedEnum, imageEnum, j, succ, reducedInj, reducedSurj,
      imageInj, imageSurj, reducedSub, imageIndependent, imageSpan⟩)
  intro m hm d generating coordEnum familyEnum successorSize succ coordInj coordSurj familyInj familySurj selectedSub independent familySpan
  exact (atClaim m).mp (all m hm) ⟨d, generating, coordEnum, familyEnum, successorSize, succ,
    coordInj, coordSurj, familyInj, familySurj, selectedSub, independent, familySpan⟩



end OAI.PartitionConsistency.InternalFiniteRank

end

/- InternalFiniteBoundImpliesFinite · Frederico Cançado, CC BY 4.0. -/
section

/-! Bounded finite injections force internal finiteness in ZF. -/

namespace OAI.PartitionConsistency.InternalFiniteBoundImpliesFinite

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteRanges InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

def injectionClaim : Formula 2 := .ex (injection 2 1 0)

private theorem realize_injectionClaim (set length : M) :
    Realize E (Fin.snoc ![set] length) injectionClaim ↔
      ∃ f, Realize E ![f, length, set] (injection 0 1 2) := by
  simp [injectionClaim, Realize, realize_injection, realize_mapsTo]

/-- Every internally infinite set admits an injection from each internal
finite ordinal. No infinite choice function is constructed or assumed. -/
theorem infinite_has_each_finite_injection (model : Models E ZF) {w set : M}
    (omegaSpec : Realize E ![w] (omega 0)) (infinite : ¬ Realize E ![set] finiteFormula) :
    ∀ n, E n w → ∃ f, Realize E ![f, n, set] (injection 0 1 2) := by
  have all := omega_induction E model omegaSpec injectionClaim ![set] (by
    intro empty _ emptySpec
    apply (realize_injectionClaim E set empty).mpr
    have on : Realize E ![empty, empty] (functionOn 0 1) :=
      (realize_functionOn E ![empty, empty] 0 1).mpr
        ⟨fun i hi => (emptySpec i hi).elim, fun i hi => (emptySpec i hi).elim⟩
    have maps : Realize E ![empty, empty, set] (mapsTo 0 1 2) :=
      (realize_mapsTo E ![empty, empty, set] 0 1 2).mpr
        ⟨on, fun i _ hi _ => (emptySpec i hi).elim⟩
    exact ⟨empty, (realize_injection E ![empty, empty, set] 0 1 2).mpr
      ⟨maps, fun i _ _ hi _ _ _ => (emptySpec i hi).elim⟩⟩) (by
    intro i j hi _ succ ih
    apply (realize_injectionClaim E set j).mpr
    obtain ⟨f, finj⟩ := (realize_injectionClaim E set i).mp ih
    have fInfo := (realize_injection E ![f, i, set] 0 1 2).mp finj
    have fMap := (realize_mapsTo E ![f, i, set] 0 1 2).mp fInfo.1
    obtain ⟨range, rangeSpec⟩ := exists_image E model fMap.1 (fun _ h => h)
    have finiteRange := finite_subrange E model omegaSpec hi fMap.1 (fun x hx => (rangeSpec x).mp hx)
    have fresh : ∃ x, E x set ∧ ¬ E x range := by
      classical
      by_contra absent
      apply infinite
      apply finite_of_subset E model finiteRange
      intro x hx
      by_contra notRange
      exact absent ⟨x, hx, notRange⟩
    obtain ⟨x, xIn, xFresh⟩ := fresh
    obtain ⟨g, gOn, gEdges⟩ := exists_extendedGraph E model fMap.1 (mem_irrefl E model i) succ
    have gMap : Realize E ![g, j, set] (mapsTo 0 1 2) := by
      refine (realize_mapsTo E ![g, j, set] 0 1 2).mpr ⟨gOn, ?_⟩
      intro k y hk edge
      rcases (gEdges k y).mp edge with ⟨_, rfl⟩ | ⟨old, oldEdge⟩
      · exact xIn
      · exact fMap.2 k y old oldEdge
    refine ⟨g, (realize_injection E ![g, j, set] 0 1 2).mpr ⟨gMap, ?_⟩⟩
    intro a b y ha hb ea eb
    rcases (gEdges a y).mp ea with ⟨ea, ey⟩ | ⟨aOld, aEdge⟩ <;>
      rcases (gEdges b y).mp eb with ⟨eb, ey'⟩ | ⟨bOld, bEdge⟩
    · exact ea.trans eb.symm
    · subst y
      exact (xFresh ((rangeSpec x).mpr ⟨b, bOld, bEdge⟩)).elim
    · subst y
      exact (xFresh ((rangeSpec x).mpr ⟨a, aOld, aEdge⟩)).elim
    · exact fInfo.2 a b y aOld bOld aEdge bEdge)
  intro n hn
  exact (realize_injectionClaim E set n).mp (all n hn)

/-- If one internal finite ordinal does not inject into a set, the set is
internally finite. -/
theorem finite_of_no_finite_injection (model : Models E ZF) {w n set : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (bound : ¬ ∃ f, Realize E ![f, n, set] (injection 0 1 2)) :
    Realize E ![set] finiteFormula := by
  classical
  by_contra infinite
  exact bound (infinite_has_each_finite_injection E model omegaSpec infinite n hn)




end OAI.PartitionConsistency.InternalFiniteBoundImpliesFinite

end

/- InternalFiniteIndependentSpan · Frederico Cançado, CC BY 4.0. -/
section

/-! Independent subsets of finite-dimensional basis spans are finite. -/

namespace OAI.PartitionConsistency.InternalFiniteIndependentSpan

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalIndependentSubsets InternalLinearSpan InternalFiniteRank InternalFiniteOrdinalTypes
open InternalFiniteBoundImpliesFinite InternalSetOperations InternalFiniteSets InternalCoordinateTags InternalFiniteRanges

variable {M : Type*} (E : M → M → Prop)

/-- In an arbitrary ZF model, an independent set in the span of a finite
subset of a basis is finite. -/
theorem independent_in_finite_basisSpan_finite (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap d generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (dFinite : Realize E ![d] finiteFormula) (dSub : ∀ b, E b d → E b basis)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (span : ∀ v, E v generating → Spanned E w scalars vectors d zero alphabet eval v) :
    Realize E ![generating] finiteFormula := by
  obtain ⟨w', hw', m, hm, coordEnum, coordInj, coordSurj⟩ := (realize_finiteFormula E d).mp dFinite
  have omegaEq := omega_unique E model hw' omegaSpec
  subst w'
  obtain ⟨n, hn, succ⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 m hm
  apply finite_of_no_finite_injection E model omegaSpec hn
  rintro ⟨enumeration, enumerationInj⟩
  have injInfo := (realize_injection E ![enumeration, n, generating] 0 1 2).mp enumerationInj
  have enumMap := (realize_mapsTo E ![enumeration, n, generating] 0 1 2).mp injInfo.1
  obtain ⟨image, imageSpec⟩ := exists_image E model enumMap.1 (fun _ h => h)
  have imageSub (v : M) (hv : E v image) : E v generating := by
    obtain ⟨i, hi, edge⟩ := (imageSpec v).mp hv
    exact enumMap.2 i v hi edge
  have imageMap : Realize E ![enumeration, n, image] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![enumeration, n, image] 0 1 2).mpr
      ⟨enumMap.1, fun i v hi edge => (imageSpec v).mpr ⟨i, hi, edge⟩⟩
  have imageInj : Realize E ![enumeration, n, image] (injection 0 1 2) :=
    (realize_injection E ![enumeration, n, image] 0 1 2).mpr ⟨imageMap, injInfo.2⟩
  have imageSurj : Realize E ![enumeration, n, image] (surjection 0 1 2) :=
    (realize_surjection E ![enumeration, n, image] 0 1 2).mpr ⟨imageMap, fun v hv => (imageSpec v).mp hv⟩
  exact finite_rank_no_successor_family E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    m hm d image coordEnum enumeration n succ coordInj coordSurj imageInj imageSurj dSub
    (independent_subset E independent imageSub) (fun v hv => span v (imageSub v hv))

/-- An internal injection into an internally finite set has finite domain. -/
theorem finite_domain_of_injection (model : Models E ZF) {domain target f : M}
    (inj : Realize E ![f, domain, target] (injection 0 1 2))
    (targetFinite : Realize E ![target] finiteFormula) : Realize E ![domain] finiteFormula := by
  obtain ⟨image, inverse, imageSpec, inverseInj, inverseSpec⟩ := exists_injectionImageInverse E model inj
  have finj := (realize_injection E ![f, domain, target] 0 1 2).mp inj
  have fmap := (realize_mapsTo E ![f, domain, target] 0 1 2).mp finj.1
  have imageFinite : Realize E ![image] finiteFormula := finite_of_subset E model targetFinite (by
    intro v hv
    obtain ⟨i, hi, edge⟩ := (imageSpec v).mp hv
    exact fmap.2 i v hi edge)
  have inverseMap := ((realize_injection E ![inverse, image, domain] 0 1 2).mp inverseInj).1
  have inverseOn := ((realize_mapsTo E ![inverse, image, domain] 0 1 2).mp inverseMap).1
  apply finite_image_of_finite_domain E model inverseOn imageFinite
  intro i
  constructor
  · intro hi
    obtain ⟨v, edge, _⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fmap.1).2 i hi
    have vi := (imageSpec v).mpr ⟨i, hi, edge⟩
    exact ⟨v, vi, (inverseSpec v i).mpr ⟨vi, hi, edge⟩⟩
  · rintro ⟨v, hv, edge⟩
    exact ((inverseSpec v i).mp edge).2.1

theorem indexed_independent_in_finite_basisSpan_finite (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap d generating indices indexed : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (dFinite : Realize E ![d] finiteFormula) (dSub : ∀ b, E b d → E b basis)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (span : ∀ v, E v generating → Spanned E w scalars vectors d zero alphabet eval v)
    (indexedInj : Realize E ![indexed, indices, generating] (injection 0 1 2)) :
    Realize E ![indices] finiteFormula := by
  apply finite_domain_of_injection E model indexedInj
  exact independent_in_finite_basisSpan_finite E model omegaSpec field space setup basisSpec finiteSpec
    coeffMap coeffSpec dFinite dSub independent span





end OAI.PartitionConsistency.InternalFiniteIndependentSpan

end

/- InternalFiniteSupportGroups · Frederico Cançado, CC BY 4.0. -/
section

/-! Independent vectors with a fixed finite basis-coordinate support form a finite set. -/

namespace OAI.PartitionConsistency.InternalFiniteSupportGroups

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalIndependentSubsets InternalLinearSpan InternalFiniteIndependentSpan InternalBasisSpanSupport
open InternalVectorSupports InternalFiniteSets InternalFiniteCoefficientRealization

variable {M : Type*} (E : M → M → Prop)

def fiberMember : Formula 3 := edge 0 2 1

private theorem realize_fiberMember (f d x : M) :
    Realize E (Fin.snoc ![f, d] x) fiberMember ↔ EdgeSpec E f x d := by
  simp only [fiberMember, realize_edge]
  rfl

def fiberAt : Formula 4 :=
  .all ((Formula.mem 4 3).iff ((Formula.mem 4 1).conj (edge 0 4 2)))

private theorem realize_fiberAt (f x d group : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, x] d) group) fiberAt ↔
      ∀ v, E v group ↔ E v x ∧ EdgeSpec E f v d := by
  simp only [fiberAt, Realize, realize_edge]
  exact forall_congr' fun _ => iff_def.symm

/-- For each finite subset of a basis, the vectors of an independent family
with precisely that coefficient support form an internally finite set. -/
theorem exists_finite_exactSupport_group (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap d generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (dFinite : Realize E ![d] finiteFormula) (dSub : ∀ b, E b d → E b basis)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval) :
    ∃ group, Realize E ![group] finiteFormula ∧ ∀ v, E v group ↔ E v generating ∧
      ∃ g, EdgeSpec E coefficientMap v g ∧ SupportSpec E basis scalarZero g d := by
  have coeffOn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap).1
  obtain ⟨supports, _, supportEdges⟩ := exists_vectorSupportGraph E model coeffOn
  obtain ⟨group, groupSpec⟩ := (realize_separation E fiberMember).mp
    (model _ (IsZFAxiom.separation fiberMember)) ![supports, d] generating
  have groupMeaning (v : M) : E v group ↔ E v generating ∧
      ∃ g, EdgeSpec E coefficientMap v g ∧ SupportSpec E basis scalarZero g d := by
    rw [groupSpec v]
    rw [realize_fiberMember E supports d v, supportEdges v d]
    constructor
    · rintro ⟨hv, _, g, edge, support⟩
      exact ⟨hv, g, edge, support⟩
    · rintro ⟨hv, g, edge, support⟩
      exact ⟨hv, independent.1 v hv, g, edge, support⟩
  refine ⟨group, ?_, groupMeaning⟩
  apply independent_in_finite_basisSpan_finite E model omegaSpec field space setup basisSpec finiteSpec
    coeffMap coeffSpec dFinite dSub (independent_subset E independent (fun v hv => (groupMeaning v).mp hv |>.1))
  intro v hv
  obtain ⟨_, g, edge, support⟩ := (groupMeaning v).mp hv
  have gIn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap).2
    v g (independent.1 v ((groupMeaning v).mp hv).1) edge
  have graphMap := ((finiteSpec g).mp gIn).1
  exact basisSupported_spanned E model omegaSpec field space setup basisSpec.1
    ((coeffSpec v g).mp edge).2 graphMap dFinite support (fun _ hb => hb)

/-- The exact-support assignment on an independent family is an internal
function with internally finite fibers. No choices of enumerations or bases
of the individual fibers are made. -/
theorem exists_finiteFiber_supportMap (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval) :
    ∃ supports, Realize E ![supports, generating] (functionOn 0 1) ∧
      (∀ v d, EdgeSpec E supports v d ↔ E v generating ∧
        ∃ g, EdgeSpec E coefficientMap v g ∧ SupportSpec E basis scalarZero g d) ∧
      (∀ v d, EdgeSpec E supports v d → Realize E ![d] finiteFormula ∧
        ∀ b, E b d → E b basis) ∧
      ∀ d, ∃ group, Realize E ![group] finiteFormula ∧
        ∀ v, E v group ↔ E v generating ∧ EdgeSpec E supports v d := by
  classical
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  obtain ⟨allSupports, allOn, allEdges⟩ := exists_vectorSupportGraph E model coeffInfo.1
  obtain ⟨supports, supportsOn, restricted⟩ := exists_graphRestriction E model allOn independent.1
  have supportEdges (v d : M) : EdgeSpec E supports v d ↔ E v generating ∧
      ∃ g, EdgeSpec E coefficientMap v g ∧ SupportSpec E basis scalarZero g d := by
    rw [restricted v d, allEdges v d]
    constructor
    · rintro ⟨hv, _, g, edge, support⟩
      exact ⟨hv, g, edge, support⟩
    · rintro ⟨hv, g, edge, support⟩
      exact ⟨hv, independent.1 v hv, g, edge, support⟩
  have supportFinite (v d : M) (edge : EdgeSpec E supports v d) :
      Realize E ![d] finiteFormula ∧ ∀ b, E b d → E b basis := by
    obtain ⟨vIn, g, coeffEdge, support⟩ := (supportEdges v d).mp edge
    have gIn := coeffInfo.2 v g (independent.1 v vIn) coeffEdge
    obtain ⟨_, finiteSupport, finite, finiteSupportSpec⟩ := (finiteSpec g).mp gIn
    have same : d = finiteSupport := model_extensionality E model fun x =>
      (support x).trans (finiteSupportSpec x).symm
    exact ⟨same.symm ▸ finite, fun b hb => ((support b).mp hb).1⟩
  refine ⟨supports, supportsOn, supportEdges, supportFinite, ?_⟩
  intro d
  obtain ⟨group, spec⟩ := (realize_separation E fiberMember).mp
    (model _ (IsZFAxiom.separation fiberMember)) ![supports, d] generating
  have meaning (v : M) : E v group ↔ E v generating ∧ EdgeSpec E supports v d :=
    (spec v).trans (and_congr_right fun _ => realize_fiberMember E supports d v)
  refine ⟨group, ?_, meaning⟩
  by_cases nonempty : ∃ v, E v group
  · obtain ⟨v, hv⟩ := nonempty
    obtain ⟨dFinite, dSub⟩ := supportFinite v d ((meaning v).mp hv).2
    obtain ⟨other, otherFinite, otherSpec⟩ := exists_finite_exactSupport_group E model
      omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec dFinite dSub independent
    have groupEq : group = other := model_extensionality E model fun x => by
      rw [meaning x, supportEdges x d, otherSpec x]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1, h.2⟩⟩
    exact groupEq.symm ▸ otherFinite
  · apply empty_is_finite E model
    intro v hv
    exact nonempty ⟨v, hv⟩

/-- A basis itself supplies the coefficient and finite-fiber support maps
for any independent family in the same vector space. -/
theorem exists_basisSupportMap_with_finiteFibers (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval) :
    ∃ coefficientMap supports,
      Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
      (∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g) ∧
      Realize E ![supports, generating] (functionOn 0 1) ∧
      (∀ v d, EdgeSpec E supports v d ↔ E v generating ∧
        ∃ g, EdgeSpec E coefficientMap v g ∧ SupportSpec E basis scalarZero g d) ∧
      (∀ v d, EdgeSpec E supports v d → Realize E ![d] finiteFormula ∧
        ∀ b, E b d → E b basis) ∧
      ∀ d, ∃ group, Realize E ![group] finiteFormula ∧
        ∀ v, E v group ↔ E v generating ∧ EdgeSpec E supports v d := by
  obtain ⟨finiteSpace, coefficientMap, finiteSpec, inj, _, coeffSpec⟩ :=
    exists_basisCoefficientBijection E model omegaSpec field space setup basisSpec
  have coeffMap := (realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp inj |>.1
  obtain ⟨supports, supportsOn, supportEdges, finiteValues, finiteFibers⟩ :=
    exists_finiteFiber_supportMap E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec independent
  exact ⟨coefficientMap, supports, ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap).1,
    coeffSpec, supportsOn, supportEdges, finiteValues, finiteFibers⟩

/-- Replacement collects the finite support fibers into a single internal
family indexed by exactly the supports that occur. -/
theorem exists_uniform_basisSupportGroups (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval) :
    ∃ coefficientMap supports supportRange groups,
      Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
      (∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g) ∧
      Realize E ![supports, generating] (functionOn 0 1) ∧
      (∀ v d, EdgeSpec E supports v d ↔ E v generating ∧
        ∃ g, EdgeSpec E coefficientMap v g ∧ SupportSpec E basis scalarZero g d) ∧
      (∀ d, E d supportRange ↔ ∃ v, E v generating ∧ EdgeSpec E supports v d) ∧
      (∀ d, E d supportRange → Realize E ![d] finiteFormula ∧ ∀ b, E b d → E b basis) ∧
      Realize E ![groups, supportRange] (functionOn 0 1) ∧
      (∀ d group, EdgeSpec E groups d group ↔ E d supportRange ∧
        ∀ v, E v group ↔ E v generating ∧ EdgeSpec E supports v d) ∧
      ∀ d group, EdgeSpec E groups d group → Realize E ![group] finiteFormula := by
  obtain ⟨coefficientMap, supports, coeffOn, coeffSpec, supportsOn, supportEdges, finiteValues, finiteFibers⟩ :=
    exists_basisSupportMap_with_finiteFibers E model omegaSpec field space setup basisSpec independent
  obtain ⟨supportRange, rangeSpec⟩ := exists_image E model supportsOn (fun _ h => h)
  have total (d : M) (_ : E d supportRange) :
      ∃! group, Realize E (Fin.snoc (Fin.snoc ![supports, generating] d) group) fiberAt := by
    obtain ⟨group, _, groupSpec⟩ := finiteFibers d
    refine ⟨group, (realize_fiberAt E supports generating d group).mpr groupSpec, ?_⟩
    intro other otherSpec
    exact model_extensionality E model fun v =>
      ((realize_fiberAt E supports generating d other).mp otherSpec v).trans (groupSpec v).symm
  obtain ⟨groups, groupsOn, edges⟩ :=
    exists_functionGraph E model fiberAt ![supports, generating] supportRange total
  have groupEdges (d group : M) : EdgeSpec E groups d group ↔ E d supportRange ∧
      ∀ v, E v group ↔ E v generating ∧ EdgeSpec E supports v d :=
    (realize_edge E ![groups, d, group] 0 1 2).symm.trans
      ((edges d group).trans (and_congr_right fun _ => realize_fiberAt E supports generating d group))
  refine ⟨coefficientMap, supports, supportRange, groups, coeffOn, coeffSpec, supportsOn,
    supportEdges, rangeSpec, ?_, groupsOn, groupEdges, ?_⟩
  · intro d hd
    obtain ⟨v, _, edge⟩ := (rangeSpec d).mp hd
    exact finiteValues v d edge
  · intro d group edge
    obtain ⟨other, finite, spec⟩ := finiteFibers d
    have same : group = other := model_extensionality E model fun v =>
      (((groupEdges d group).mp edge).2 v).trans (spec v).symm
    exact same.symm ▸ finite






end OAI.PartitionConsistency.InternalFiniteSupportGroups

end

/- InternalCoordinateCoefficientValues · Frederico Cançado, CC BY 4.0. -/
section

/-! Basis coefficients for coordinate units are the actual function values. -/

namespace OAI.PartitionConsistency.InternalCoordinateCoefficientValues

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalWordInduction InternalLinearBasis InternalFunctionSpaces InternalFields
open InternalPointwiseLaws InternalScalarActionLaws InternalCoordinateTags InternalCoordinateEvaluation
open InternalCoordinateTrackerFold InternalPrefixTracker InternalBasisCoordinates InternalBasisCoefficientGraph
open InternalCombinationCodeUnique InternalZeroWordFold
open InternalFunctionVectorSpace InternalIndependentSubsets InternalFiniteSupportGroups
open InternalFiniteCoefficientRealization InternalFiniteRanges InternalVectorSupports

variable {M : Type*} (E : M → M → Prop)

/-- An abstract coefficient graph on the coordinate-unit basis evaluates at
each unit to the original function's value at the corresponding coordinate. -/
theorem coordinateCoefficientGraph_values (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector units unitImage vector graph coordinate unit value : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit → ∀ x y,
      EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (imageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit)
    (graphSpec : VectorCoefficientGraph E w scalars vectors unitImage zero zeroVector alphabet vectorEval vector graph)
    (unitEdge : EdgeSpec E units coordinate unit) :
    EdgeSpec E graph unit value ↔ EdgeSpec E vector coordinate value := by
  obtain ⟨code, graphCombination, fold⟩ := graphSpec
  obtain ⟨coefficients, n, vectorList, word, hn, coeffMap, vectorInj, wordMap, codePair, terms, assignment⟩ := graphCombination
  have unitsInfo := (realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj
  have unitsMap := (realize_mapsTo E ![units, domain, vectors] 0 1 2).mp unitsInfo.1
  have coordinateIn := edge_mem_domain E unitsMap.1 unitEdge
  have unitIn := (imageSpec unit).mpr ⟨coordinate, coordinateIn, unitEdge⟩
  obtain ⟨image, canonicalImage, getTags⟩ := exists_coordinateTags E model (n := n) (vectorList := vectorList) unitInj
  have imageEq : image = unitImage := model_extensionality E model fun x => (canonicalImage x).trans (imageSpec x).symm
  obtain ⟨tags, tagInj, tagValues⟩ := getTags (imageEq.symm ▸ vectorInj)
  have tagMap := (realize_mapsTo E ![tags, n, domain] 0 1 2).mp
    ((realize_injection E ![tags, n, domain] 0 1 2).mp tagInj).1
  have listMap := (realize_mapsTo E ![vectorList, n, unitImage] 0 1 2).mp
    ((realize_injection E ![vectorList, n, unitImage] 0 1 2).mp vectorInj).1
  have wordTerms (i : M) (hi : E i n) : ∃ coefficient target tagUnit letter,
      EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i target ∧
      EdgeSpec E units target tagUnit ∧ EdgeSpec E word i letter ∧
      OrderedPairSpec E letter coefficient tagUnit := by
    obtain ⟨coefficient, listed, letter, ce, le, we, pair⟩ := terms i hi
    obtain ⟨target, te, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagMap.1).2 i hi
    obtain ⟨_, tagUnit, le', ue⟩ := (tagValues i target).mp te
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vectorList, n] 0 1).mp listMap.1).2 i hi
    have eq := (unique listed le).trans (unique tagUnit le').symm
    subst listed
    exact ⟨coefficient, target, tagUnit, letter, ce, te, ue, we, pair⟩
  have forward (v : M) (edge : EdgeSpec E graph unit v) : EdgeSpec E vector coordinate v := by
    have targetCase : (∃ i, E i n ∧ EdgeSpec E tags i coordinate ∧ EdgeSpec E coefficients i v) ∨
        (¬ HasTag E tags coordinate n ∧ v = zero) := by
      rcases ((assignment.2 unit v).mp edge).2 with ⟨i, listed, ce⟩ | ⟨absent, eq⟩
      · have hi := edge_mem_domain E listMap.1 listed
        obtain ⟨target, tag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagMap.1).2 i hi
        obtain ⟨_, other, otherListed, otherUnit⟩ := (tagValues i target).mp tag
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vectorList, n] 0 1).mp listMap.1).2 i hi
        have eqUnit := (unique other otherListed).trans (unique unit listed).symm
        subst other
        have eqCoord := unitsInfo.2 target coordinate unit (tagMap.2 i target hi tag) coordinateIn otherUnit unitEdge
        exact .inl ⟨i, hi, eqCoord ▸ tag, ce⟩
      · have noTag : ¬ HasTag E tags coordinate n := by
          rintro ⟨i, _, tag⟩
          obtain ⟨_, other, listed, otherUnit⟩ := (tagValues i coordinate).mp tag
          obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![units, domain] 0 1).mp unitsMap.1).2 coordinate coordinateIn
          have eqUnit := (unique other otherUnit).trans (unique unit unitEdge).symm
          exact absent ⟨i, eqUnit ▸ listed⟩
        exact .inr ⟨noTag, eq⟩
    have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
    obtain ⟨evaluation, _, evalValues⟩ := exists_coordinateEvaluation E model coordinateIn functions
    obtain ⟨scalarProduct, scalarEval, scalarProductCart, scalarEvalMap, scalarValues⟩ :=
      exists_scalarCombinationStep E model coordinateIn functions scalarCart field.scalarLaws.addGroup.2.2.1
        field.scalarLaws.mulMap setup.1
    obtain ⟨k, _, succK⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 n hn
    have scalarFold := tracker_computes_coordinateFold E model hOmega hn succK field scalarCart scalarValues
      wordMap codePair tagInj coeffMap coordinateIn (fun c u e => unitValues c u e coordinate) wordTerms targetCase
    exact coordinate_wordFold_simulation E model hOmega coordinateIn functions scalarCart
      field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap actionCart actionMap addSpec actionSpec setup
      scalarProductCart scalarEvalMap scalarValues evalValues zeroIn zeroValues fold scalarFold
  constructor
  · exact forward value
  · intro vectorEdge
    obtain ⟨other, otherEdge, _⟩ := ((realize_functionOn E ![graph, unitImage] 0 1).mp assignment.1).2 unit unitIn
    have otherVector := forward other otherEdge
    have vectorIn := wordFold_result_mem E fold
    have vectorMap := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (functions vector vectorIn)
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vectorMap.1).2 coordinate coordinateIn
    have eq := (unique other otherVector).trans (unique value vectorEdge).symm
    exact eq ▸ otherEdge

/-- Under the coordinate-unit injection, abstract coefficient support is
exactly the vector's original nonzero coordinate support. -/
theorem coordinateCoefficientSupport_matches (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector units unitImage vector graph coordinate unit
      coordinateSupport basisSupport : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit → ∀ x y,
      EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (imageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit)
    (graphSpec : VectorCoefficientGraph E w scalars vectors unitImage zero zeroVector alphabet vectorEval vector graph)
    (unitEdge : EdgeSpec E units coordinate unit)
    (coordinateSpec : SupportSpec E domain zero vector coordinateSupport)
    (basisSupportSpec : SupportSpec E unitImage zero graph basisSupport) :
    E coordinate coordinateSupport ↔ E unit basisSupport := by
  have unitsMap := (realize_mapsTo E ![units, domain, vectors] 0 1 2).mp
    ((realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj).1
  have coordinateIn := edge_mem_domain E unitsMap.1 unitEdge
  have unitIn := (imageSpec unit).mpr ⟨coordinate, coordinateIn, unitEdge⟩
  have valueSpec (v : M) := coordinateCoefficientGraph_values E model hOmega field functions actionCart actionMap
    addSpec actionSpec setup zeroIn zeroValues unitInj unitValues imageSpec graphSpec (value := v) unitEdge
  constructor
  · intro h
    obtain ⟨_, v, edge, nonzero⟩ := (coordinateSpec coordinate).mp h
    exact (basisSupportSpec unit).mpr ⟨unitIn, v, (valueSpec v).mpr edge, nonzero⟩
  · intro h
    obtain ⟨_, v, edge, nonzero⟩ := (basisSupportSpec unit).mp h
    exact (coordinateSpec coordinate).mpr ⟨coordinateIn, v, (valueSpec v).mp edge, nonzero⟩

/-- For an independent family of finitely supported functions, the vectors
with any specified finite coordinate support form an internally finite set. -/
theorem exists_finite_exactCoordinateSupport_group (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector units unitImage generating d : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit → ∀ x y,
      EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (imageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit)
    (basisSpec : BasisSpec E w scalars vectors unitImage zero zeroVector alphabet vectorEval)
    (independent : Independent E w scalars vectors generating zero zeroVector alphabet vectorEval)
    (dFinite : Realize E ![d] finiteFormula) (dSub : ∀ x, E x d → E x domain) :
    ∃ group, Realize E ![group] finiteFormula ∧ ∀ v, E v group ↔
      E v generating ∧ SupportSpec E domain zero v d := by
  have ui := (realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj
  have um := (realize_mapsTo E ![units, domain, vectors] 0 1 2).mp ui.1
  obtain ⟨dUnits, dUnitsSpec⟩ := exists_image E model um.1 dSub
  obtain ⟨restricted, restrictedOn, restrictedEdges⟩ := exists_graphRestriction E model um.1 dSub
  have dUnitsFinite : Realize E ![dUnits] finiteFormula :=
    finite_image_of_finite_domain E model restrictedOn dFinite (fun b => by
      rw [dUnitsSpec b]
      constructor
      · rintro ⟨x, hx, edge⟩
        exact ⟨x, hx, (restrictedEdges x b).mpr ⟨hx, edge⟩⟩
      · rintro ⟨x, hx, edge⟩
        exact ⟨x, hx, ((restrictedEdges x b).mp edge).2⟩)
  have dUnitsSub (b : M) (hb : E b dUnits) : E b unitImage := by
    obtain ⟨x, hx, edge⟩ := (dUnitsSpec b).mp hb
    exact (imageSpec b).mpr ⟨x, dSub x hx, edge⟩
  have imageAt (x b : M) (hx : E x domain) (edge : EdgeSpec E units x b) :
      E b dUnits ↔ E x d := by
    constructor
    · intro hb
      obtain ⟨y, hy, ye⟩ := (dUnitsSpec b).mp hb
      have same := ui.2 y x b (dSub y hy) hx ye edge
      exact same ▸ hy
    · intro hd
      exact (dUnitsSpec b).mpr ⟨x, hd, edge⟩
  obtain ⟨finiteSpace, coefficientMap, finiteSpec, coeffInj, _, coeffSpec⟩ :=
    exists_basisCoefficientBijection E model hOmega field space setup basisSpec
  have coeffMap := (realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffInj |>.1
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  obtain ⟨group, groupFinite, groupSpec⟩ := exists_finite_exactSupport_group E model hOmega field space setup
    basisSpec finiteSpec coeffMap coeffSpec dUnitsFinite dUnitsSub independent
  have supportEquiv (v graph : M) (vIn : E v vectors) (edge : EdgeSpec E coefficientMap v graph) :
      SupportSpec E unitImage zero graph dUnits ↔ SupportSpec E domain zero v d := by
    obtain ⟨actual, actualSpec⟩ := exists_vectorSupport E model v zero domain
    have actualSupport : SupportSpec E domain zero v actual := actualSpec
    have graphIn := coeffInfo.2 v graph vIn edge
    obtain ⟨_, graphSupport, _, graphSupportSpec⟩ := (finiteSpec graph).mp graphIn
    have graphVector := ((coeffSpec v graph).mp edge).2
    have supportMatch (x b : M) (ue : EdgeSpec E units x b) : E x actual ↔ E b graphSupport :=
      coordinateCoefficientSupport_matches E model hOmega field functions space.productCart space.actionMap
        addSpec actionSpec setup space.additiveGroup.1 zeroValues unitInj unitValues imageSpec graphVector ue
        actualSupport graphSupportSpec
    have actualEq : actual = d ↔ graphSupport = dUnits := by
      constructor
      · intro equal
        apply model_extensionality E model
        intro b
        constructor
        · intro hb
          have bIn := ((graphSupportSpec b).mp hb).1
          obtain ⟨x, hx, ue⟩ := (imageSpec b).mp bIn
          exact (imageAt x b hx ue).mpr (equal ▸ ((supportMatch x b ue).mpr hb))
        · intro hb
          obtain ⟨x, hx, ue⟩ := (dUnitsSpec b).mp hb
          exact (supportMatch x b ue).mp (equal.symm ▸ hx)
      · intro equal
        apply model_extensionality E model
        intro x
        constructor
        · intro hx
          have xIn := ((actualSupport x).mp hx).1
          obtain ⟨b, ue, _⟩ := ((realize_functionOn E ![units, domain] 0 1).mp um.1).2 x xIn
          exact (imageAt x b xIn ue).mp (equal ▸ ((supportMatch x b ue).mp hx))
        · intro hx
          have xIn := dSub x hx
          obtain ⟨b, ue, _⟩ := ((realize_functionOn E ![units, domain] 0 1).mp um.1).2 x xIn
          exact (supportMatch x b ue).mpr (equal.symm ▸ (imageAt x b xIn ue).mpr hx)
    have coordEq : SupportSpec E domain zero v d ↔ actual = d := by
      constructor
      · intro spec
        exact model_extensionality E model fun x => (actualSupport x).trans (spec x).symm
      · intro equal
        exact equal ▸ actualSupport
    have basisEq : SupportSpec E unitImage zero graph dUnits ↔ graphSupport = dUnits := by
      constructor
      · intro spec
        exact model_extensionality E model fun x => (graphSupportSpec x).trans (spec x).symm
      · intro equal
        exact equal ▸ graphSupportSpec
    exact basisEq.trans (actualEq.symm.trans coordEq.symm)
  refine ⟨group, groupFinite, fun v => ?_⟩
  rw [groupSpec v]
  constructor
  · rintro ⟨vIn, graph, edge, support⟩
    exact ⟨vIn, (supportEquiv v graph (independent.1 v vIn) edge).mp support⟩
  · rintro ⟨vIn, support⟩
    obtain ⟨graph, edge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2
      v (independent.1 v vIn)
    exact ⟨vIn, graph, edge, (supportEquiv v graph (independent.1 v vIn) edge).mpr support⟩





end OAI.PartitionConsistency.InternalCoordinateCoefficientValues

end

/- InternalUniformCoordinateSupportGroups · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniform internal families of finite exact-coordinate-support groups. -/

namespace OAI.PartitionConsistency.InternalUniformCoordinateSupportGroups

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalFunctionSpaces InternalFunctionVectorSpace InternalFields
open InternalPointwiseLaws InternalScalarActionLaws InternalIndependentSubsets InternalVectorSupports
open InternalCoordinateCoefficientValues

variable {M : Type*} (E : M → M → Prop)

def fiberAt : Formula 4 :=
  .all ((Formula.mem 4 3).iff ((Formula.mem 4 1).conj (edge 0 4 2)))

private theorem realize_fiberAt (f x d group : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, x] d) group) fiberAt ↔
      ∀ v, E v group ↔ E v x ∧ EdgeSpec E f v d := by
  simp only [fiberAt, Realize, realize_edge]
  exact forall_congr' fun _ => iff_def.symm

/-- An independent family of finitely supported functions has one internal
support map and one internal family of its finite exact-support groups. -/
theorem exists_uniform_coordinateSupportGroups (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector units unitImage generating : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit → ∀ x y,
      EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (imageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit)
    (basisSpec : BasisSpec E w scalars vectors unitImage zero zeroVector alphabet vectorEval)
    (independent : Independent E w scalars vectors generating zero zeroVector alphabet vectorEval) :
    ∃ supports supportRange groups,
      Realize E ![supports, generating] (functionOn 0 1) ∧
      (∀ v d, EdgeSpec E supports v d ↔ E v generating ∧ SupportSpec E domain zero v d) ∧
      (∀ d, E d supportRange ↔ ∃ v, E v generating ∧ EdgeSpec E supports v d) ∧
      (∀ d, E d supportRange → Realize E ![d] finiteFormula ∧ ∀ x, E x d → E x domain) ∧
      Realize E ![groups, supportRange] (functionOn 0 1) ∧
      (∀ d group, EdgeSpec E groups d group ↔ E d supportRange ∧
        ∀ v, E v group ↔ E v generating ∧ SupportSpec E domain zero v d) ∧
      ∀ d group, EdgeSpec E groups d group → Realize E ![group] finiteFormula := by
  let identityFormula : Formula 2 := Formula.equal 0 1
  obtain ⟨identity, identityOn, identityEdges⟩ := exists_functionGraph E model identityFormula Fin.elim0 generating (by
    intro v _; exact ⟨v, rfl, fun other h => h.symm⟩)
  have identitySpec (v u : M) : EdgeSpec E identity v u ↔ E v generating ∧ v = u := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 v) u) identityFormula ↔ v = u := by rfl
    exact (realize_edge E ![identity, v, u] 0 1 2).symm.trans
      ((identityEdges v u).trans (and_congr_right fun _ => meaning))
  obtain ⟨supports, supportsOn, rawSupportEdges⟩ := exists_vectorSupportGraph E model identityOn
  have supportEdges (v d : M) : EdgeSpec E supports v d ↔ E v generating ∧ SupportSpec E domain zero v d := by
    rw [rawSupportEdges]
    constructor
    · rintro ⟨hv, u, ue, support⟩
      have same := ((identitySpec v u).mp ue).2
      subst u
      exact ⟨hv, support⟩
    · rintro ⟨hv, support⟩
      exact ⟨hv, v, (identitySpec v v).mpr ⟨hv, rfl⟩, support⟩
  have supportFinite (v d : M) (edge : EdgeSpec E supports v d) :
      Realize E ![d] finiteFormula ∧ ∀ x, E x d → E x domain := by
    obtain ⟨vIn, support⟩ := (supportEdges v d).mp edge
    obtain ⟨_, other, otherFinite, otherSpec⟩ := (finite v).mp (independent.1 v vIn)
    have equal : d = other := model_extensionality E model fun x => (support x).trans (otherSpec x).symm
    exact ⟨equal.symm ▸ otherFinite, fun x hx => ((support x).mp hx).1⟩
  obtain ⟨supportRange, rangeSpec⟩ := exists_image E model supportsOn (fun _ h => h)
  have finiteFiber (d : M) (hd : E d supportRange) : ∃ group, Realize E ![group] finiteFormula ∧
      ∀ v, E v group ↔ E v generating ∧ EdgeSpec E supports v d := by
    obtain ⟨v, _, edge⟩ := (rangeSpec d).mp hd
    obtain ⟨dFinite, dSub⟩ := supportFinite v d edge
    obtain ⟨group, groupFinite, groupSpec⟩ := exists_finite_exactCoordinateSupport_group E model
      hOmega field space (fun f hf => ((finite f).mp hf).1) addSpec actionSpec setup zeroValues
      unitInj unitValues imageSpec basisSpec independent dFinite dSub
    refine ⟨group, groupFinite, fun u => ?_⟩
    rw [groupSpec u, supportEdges u d]
    exact ⟨fun h => ⟨h.1, h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have total (d : M) (hd : E d supportRange) :
      ∃! group, Realize E (Fin.snoc (Fin.snoc ![supports, generating] d) group) fiberAt := by
    obtain ⟨group, _, spec⟩ := finiteFiber d hd
    refine ⟨group, (realize_fiberAt E supports generating d group).mpr spec, ?_⟩
    intro other otherSpec
    exact model_extensionality E model fun v =>
      ((realize_fiberAt E supports generating d other).mp otherSpec v).trans (spec v).symm
  obtain ⟨groups, groupsOn, rawEdges⟩ := exists_functionGraph E model fiberAt ![supports, generating] supportRange total
  have groupEdges (d group : M) : EdgeSpec E groups d group ↔ E d supportRange ∧
      ∀ v, E v group ↔ E v generating ∧ SupportSpec E domain zero v d := by
    have raw : EdgeSpec E groups d group ↔ E d supportRange ∧
        ∀ v, E v group ↔ E v generating ∧ EdgeSpec E supports v d :=
      (realize_edge E ![groups, d, group] 0 1 2).symm.trans
        ((rawEdges d group).trans (and_congr_right fun _ => realize_fiberAt E supports generating d group))
    rw [raw]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro v
    rw [supportEdges v d]
    exact iff_congr Iff.rfl ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1, h.2⟩⟩
  refine ⟨supports, supportRange, groups, supportsOn, supportEdges, rangeSpec, ?_, groupsOn, groupEdges, ?_⟩
  · intro d hd
    obtain ⟨v, _, edge⟩ := (rangeSpec d).mp hd
    exact supportFinite v d edge
  · intro d group edge
    have hd := ((groupEdges d group).mp edge).1
    obtain ⟨other, finite, spec⟩ := finiteFiber d hd
    have same : group = other := model_extensionality E model fun v => by
      rw [((groupEdges d group).mp edge).2 v, spec v, supportEdges v d]
      exact ⟨fun h => ⟨h.1, h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    exact same.symm ▸ finite



end OAI.PartitionConsistency.InternalUniformCoordinateSupportGroups

end

/- InternalCodedReplacementFamily · Frederico Cançado, CC BY 4.0. -/
section

/-! Coded independent replacements for finite-support vector families. -/

namespace OAI.PartitionConsistency.InternalCodedReplacementFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalLinearSpan
open InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalIndependentSubsets InternalCodedSections
open InternalSubsetLexOrder InternalUniformCoordinateSupportGroups InternalCanonicalSpanRows
open InternalIndexedSpanReplacement InternalIndependentSupportedCombination InternalCanonicalRowSupportMap
open InternalLeadingCoordinateMap InternalProductOfInjections InternalIndependentPivotDisjoint
open InternalFiniteCoordinateIndependence InternalFiniteCoordinateSpanning InternalSubspaceCosets InternalNormalizedPivotRows

variable {M : Type*} (E : M → M → Prop)

/-- Every independent family of finitely supported vectors admits an
ordinal-powerset-coded independent replacement with the same ambient span,
under the stated finite-support space and coordinate-basis specifications. -/
theorem exists_coded_independent_sameSpan (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval units unitImage generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit → ∀ x y,
      EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (imageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit)
    (unitBasis : BasisSpec E w scalars vectors unitImage zero zeroVector alphabet eval)
    (codedDomain : CodedByOrdinalPowerset E domain)
    (independent : Independent E w scalars vectors generating zero zeroVector alphabet eval) :
    ∃ rows, Independent E w scalars vectors rows zero zeroVector alphabet eval ∧ CodedByOrdinalPowerset E rows ∧
      ∀ v, Spanned E w scalars vectors generating zeroVector alphabet eval v ↔
        Spanned E w scalars vectors rows zeroVector alphabet eval v := by
  obtain ⟨kappa, target, embedding, ord, power, emb⟩ := codedDomain
  obtain ⟨relation, linear⟩ := exists_order_of_subsetEmbedding E model ord power emb
  obtain ⟨supportMap, supports, groups, supportOn, supportEdges, supportRange, supportFinite,
    groupsOn, groupEdges, _⟩ := exists_uniform_coordinateSupportGroups E model omegaSpec field space finite pointwise
      actionSpec setup zeroValues unitInj unitValues imageSpec unitBasis independent
  have groupMeaning (d group : M) (ge : EdgeSpec E groups d group) : ∀ v,
      E v group ↔ E v generating ∧ SupportSpec E domain zero v d := ((groupEdges d group).mp ge).2
  have groupSub (d group : M) (_ : E d supports) (ge : EdgeSpec E groups d group) (v : M) (hv : E v group) :
      E v generating := ((groupMeaning d group ge v).mp hv).1
  have groupVectors (d group : M) (hd : E d supports) (ge : EdgeSpec E groups d group) (v : M) (hv : E v group) :
      E v vectors := independent.1 v (groupSub d group hd ge v hv)
  have bound (d group : M) (_ : E d supports) (ge : EdgeSpec E groups d group) (v x a : M)
      (hv : E v group) (edge : EdgeSpec E v x a) (ne : a ≠ zero) : E x d := by
    have vsupport := ((groupMeaning d group ge v).mp hv).2
    have maps := ((finite v).mp (independent.1 v ((groupMeaning d group ge v).mp hv).1)).1
    have on := ((realize_mapsTo E ![v, domain, scalars] 0 1 2).mp maps).1
    have xIn := InternalWordInduction.edge_mem_domain E on edge
    exact (vsupport x).mpr ⟨xIn, a, edge, ne⟩
  have cover (v : M) (hv : E v generating) : ∃ d group, E d supports ∧ EdgeSpec E groups d group ∧ E v group := by
    obtain ⟨d, se, _⟩ := ((realize_functionOn E ![supportMap, generating] 0 1).mp supportOn).2 v hv
    have hd := (supportRange d).mpr ⟨v, hv, se⟩
    obtain ⟨group, ge, _⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 d hd
    exact ⟨d, group, hd, ge, (groupMeaning d group ge v).mpr ⟨hv, ((supportEdges v d).mp se).2⟩⟩
  obtain ⟨replacements, replacementsOn, replacementsEdges⟩ := exists_uniform_canonicalSpanRows E model omegaSpec field
    space finite actionSpec pointwise setup zeroValues linear groupsOn (fun d hd => (supportFinite d hd).1) groupVectors bound
  have canonical (d group localRows : M) (hd : E d supports) (ge : EdgeSpec E groups d group)
      (re : EdgeSpec E replacements d localRows) :
      CanonicalSpanRows E w scalars vectors group zero zeroVector alphabet eval domain relation one localRows := by
    obtain ⟨_, found, foundEdge, spec⟩ := (replacementsEdges d localRows).mp re
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 d hd
    have same := (unique found foundEdge).trans (unique group ge).symm
    exact same ▸ spec
  obtain ⟨rows, rowsSpec, _, spans⟩ := canonical_group_rows_same_span E model omegaSpec field space finite actionSpec
    pointwise setup zeroValues linear independent.1 groupsOn replacementsOn groupSub cover
    (fun d hd => (supportFinite d hd).1) bound canonical
  have rowIndependent := canonicalRows_independent E model omegaSpec field space finite actionSpec pointwise setup zeroValues
    linear independent groupsOn replacementsOn (fun d hd => (supportFinite d hd).1) groupMeaning bound canonical rowsSpec
  obtain ⟨rowSupport, rowSupportMap, rowSupportEdges⟩ := exists_canonicalRowSupportMap E model omegaSpec field space setup
    independent zeroValues groupsOn replacementsOn groupMeaning canonical rowsSpec
  have nonzero (row : M) (hr : E row rows) : row ≠ zeroVector :=
    independent_generator_ne_zero E model omegaSpec field space setup rowIndependent hr
  obtain ⟨leading, leadingMap, leadingEdges⟩ := exists_leadingCoordinateMap E model finite space.additiveGroup.1
    zeroValues linear rowIndependent.1 nonzero
  have rowsCoded := canonicalRows_coded E model omegaSpec field space finite actionSpec pointwise setup zeroValues linear
    ⟨kappa, target, embedding, ord, power, emb⟩ groupsOn replacementsOn groupVectors supportFinite bound canonical
    rowSupportMap rowSupportEdges leadingMap leadingEdges
  exact ⟨rows, rowIndependent, rowsCoded, spans⟩

/-- The coordinate basis used by the construction exists under the finite
support and pointwise-operation hypotheses, so it need not be supplied. -/
theorem finiteSpace_has_coded_independent_replacement (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (codedDomain : CodedByOrdinalPowerset E domain)
    (independent : Independent E w scalars vectors generating zero zeroVector alphabet eval) :
    ∃ rows, Independent E w scalars vectors rows zero zeroVector alphabet eval ∧ CodedByOrdinalPowerset E rows ∧
      ∀ v, Spanned E w scalars vectors generating zeroVector alphabet eval v ↔
        Spanned E w scalars vectors rows zeroVector alphabet eval v := by
  obtain ⟨units, unitImage, unitInj, unitValues, imageSpec, unitIndependent⟩ :=
    exists_independent_finiteCoordinateUnits E model omegaSpec field finite space.productCart space.actionMap
      pointwise actionSpec setup space.additiveGroup.1 zeroValues
  have unitsSpan := finiteCoordinateUnits_span E model omegaSpec field finite space.productCart space.actionMap
    pointwise actionSpec setup space.additiveGroup.1 zeroValues unitInj unitValues imageSpec
  have unitBasis : BasisSpec E w scalars vectors unitImage zero zeroVector alphabet eval :=
    ⟨unitIndependent.1, unitsSpan, unitIndependent.2⟩
  exact exists_coded_independent_sameSpan E model omegaSpec field space finite actionSpec pointwise setup zeroValues
    unitInj unitValues imageSpec unitBasis codedDomain independent

/-- If the original independent family spans a closed subspace, its coded
replacement is contained in the subspace and spans it with ambient operations. -/
theorem finiteSubspace_has_coded_ambientBasis (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval subspace generating : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (codedDomain : CodedByOrdinalPowerset E domain)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (independent : Independent E w scalars vectors generating zero zeroVector alphabet eval)
    (generatingSub : ∀ v, E v generating → E v subspace)
    (generatingSpans : ∀ v, E v subspace → Spanned E w scalars vectors generating zeroVector alphabet eval v) :
    ∃ rows, CodedByOrdinalPowerset E rows ∧ Independent E w scalars vectors rows zero zeroVector alphabet eval ∧
      (∀ v, E v rows → E v subspace) ∧
      ∀ v, E v subspace → Spanned E w scalars vectors rows zeroVector alphabet eval v := by
  obtain ⟨rows, rowsInd, rowsCoded, spans⟩ := finiteSpace_has_coded_independent_replacement E model omegaSpec field space
    finite actionSpec pointwise setup zeroValues codedDomain independent
  have rowsSub (v : M) (hv : E v rows) : E v subspace := by
    obtain ⟨_, ⟨code, graph, fold⟩, _, _, _⟩ := InternalGeneratorCombination.generator_has_oneHotCoefficients E model
      omegaSpec field space setup rowsInd.1 hv
    obtain ⟨coefficients, n, tags, word, hn, cm, ti, wm, pair, terms, _⟩ := graph
    have rowSpan : Spanned E w scalars vectors rows zeroVector alphabet eval v :=
      ⟨code, coefficients, ⟨n, tags, word, hn, cm, ti, wm, pair, terms⟩, fold⟩
    obtain ⟨originalCode, originalCoefficients, comb, originalFold⟩ := (spans v).mpr rowSpan
    exact combinationFold_in_subspace E model omegaSpec setup sub generatingSub comb originalFold
  exact ⟨rows, rowsCoded, rowsInd, rowsSub, fun v hv => (spans v).mp (generatingSpans v hv)⟩






end OAI.PartitionConsistency.InternalCodedReplacementFamily

end

/- InternalCodedInheritedBasis · Frederico Cançado, CC BY 4.0. -/
section

/-! Coded bases for inherited subspaces of pointwise finite-support spaces. -/

namespace OAI.PartitionConsistency.InternalCodedInheritedBasis

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalLinearSpan
open InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalIndependentSubsets InternalCodedSections
open InternalSubspaceCosets InternalSubspaceWordFold InternalCodedReplacementFamily InternalFixedFieldBasis

variable {M : Type*} (E : M → M → Prop)

/-- Under the fixed-field basis hypothesis, every inherited subspace of a
pointwise finite-support space on an ordinal-powerset-coded domain has a
basis that is itself ordinal-powerset coded. -/
theorem pointwiseFiniteSubspace_has_codedBasis (model : Models E ZF)
    {w domain scalars scalarSquare scalarAdd scalarMul scalarZero one vectors vectorSquare vectorAdd zeroVector
      actionProduct action small smallSquare smallAdd smallProduct smallAction smallAlphabet smallEvalProduct smallEval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (codedDomain : CodedByOrdinalPowerset E domain)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (pointwise : PointwiseSpec E domain scalars vectors scalarAdd vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors scalarMul action)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = scalarZero)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action small)
    (smallSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one small smallSquare smallAdd zeroVector smallProduct smallAction)
    (addForward : ∀ x y z, StepValue E smallAdd x y z → StepValue E vectorAdd x y z)
    (addBack : ∀ x y z, E x small → E y small → StepValue E vectorAdd x y z → StepValue E smallAdd x y z)
    (actionForward : ∀ a x y, StepValue E smallAction a x y → StepValue E action a x y)
    (actionBack : ∀ a x y, E a scalars → E x small → StepValue E action a x y → StepValue E smallAction a x y)
    (smallSetup : CombinationSetup E scalars small smallAdd smallAction smallAlphabet smallEvalProduct smallEval) :
    ∃ basis, BasisSpec E w scalars small basis scalarZero zeroVector smallAlphabet smallEval ∧
      CodedByOrdinalPowerset E basis := by
  have vectorCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨alphabet, evalProduct, eval, setup⟩ := exists_combinationSetup E model space.productCart space.actionMap
    vectorCart space.additiveGroup.2.2.1
  obtain ⟨original, originalBasis⟩ := bases small smallSquare smallAdd zeroVector smallProduct smallAction
    smallAlphabet smallEvalProduct smallEval w omegaSpec smallSpace smallSetup
  have originalIndependent : Independent E w scalars vectors original scalarZero zeroVector alphabet eval := by
    refine ⟨fun v hv => sub.subset v (originalBasis.1 v hv), ?_⟩
    intro code coefficients comb fold i a edge
    have transfer := combinationFold_ambient_iff_inherited E model (code := code) (coefficients := coefficients) (result := zeroVector) omegaSpec sub setup smallSetup
      addForward addBack actionForward actionBack originalBasis.1
    have smallData := transfer.mp ⟨comb, fold⟩
    exact originalBasis.2.2 code coefficients smallData.1 smallData.2 i a edge
  have originalSpans (v : M) (hv : E v small) : Spanned E w scalars vectors original zeroVector alphabet eval v := by
    obtain ⟨code, coefficients, comb, fold⟩ := originalBasis.2.1 v hv
    have transfer := combinationFold_ambient_iff_inherited E model (code := code) (coefficients := coefficients) (result := v) omegaSpec sub setup smallSetup
      addForward addBack actionForward actionBack originalBasis.1
    obtain ⟨ambientComb, ambientFold⟩ := transfer.mpr ⟨comb, fold⟩
    exact ⟨code, coefficients, ambientComb, ambientFold⟩
  obtain ⟨basis, basisCoded, basisIndependent, basisSub, basisSpans⟩ :=
    finiteSubspace_has_coded_ambientBasis E model omegaSpec field space finite actionSpec pointwise setup zeroValues
      codedDomain sub originalIndependent originalBasis.1 originalSpans
  refine ⟨basis, ⟨basisSub, ?_, ?_⟩, basisCoded⟩
  · intro v hv
    obtain ⟨code, coefficients, comb, fold⟩ := basisSpans v hv
    have transfer := combinationFold_ambient_iff_inherited E model (code := code) (coefficients := coefficients) (result := v) omegaSpec sub setup smallSetup
      addForward addBack actionForward actionBack basisSub
    obtain ⟨smallComb, smallFold⟩ := transfer.mp ⟨comb, fold⟩
    exact ⟨code, coefficients, smallComb, smallFold⟩
  · intro code coefficients comb fold i a edge
    have transfer := combinationFold_ambient_iff_inherited E model (code := code) (coefficients := coefficients) (result := zeroVector) omegaSpec sub setup smallSetup
      addForward addBack actionForward actionBack basisSub
    obtain ⟨ambientComb, ambientFold⟩ := transfer.mpr ⟨comb, fold⟩
    exact basisIndependent.2 code coefficients ambientComb ambientFold i a edge



end OAI.PartitionConsistency.InternalCodedInheritedBasis

end

/- InternalIdentityLinear · Frederico Cançado, CC BY 4.0. -/
section

/-! The identity endomorphism of an internal vector space. -/

namespace OAI.PartitionConsistency.InternalIdentityLinear

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalProjectionLinearity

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

/-- Every internal vector space has a linear identity endomorphism. -/
theorem exists_identityLinearMap (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action) :
    ∃ identity, LinearMapSpec E scalars vectors add action identity ∧
      ∀ x y, EdgeSpec E identity x y ↔ E x vectors ∧ x = y := by
  let identityFormula : Formula 2 := Formula.equal 0 1
  obtain ⟨identity, on, edges⟩ := exists_functionGraph E model identityFormula Fin.elim0 vectors (by
    intro x _; exact ⟨x, rfl, fun y h => h.symm⟩)
  have spec (x y : M) : EdgeSpec E identity x y ↔ E x vectors ∧ x = y := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) identityFormula ↔ x = y := by rfl
    exact (realize_edge E ![identity, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => meaning))
  have maps : Realize E ![identity, vectors, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![identity, vectors, vectors] 0 1 2).mpr
      ⟨on, fun x y _ edge => by obtain ⟨hx, eq⟩ := (spec x y).mp edge; exact eq ▸ hx⟩
  refine ⟨identity, ⟨maps, ?_, ?_⟩, spec⟩
  · intro x y z px py pz sum hx hy xy ex ey ez psum
    have ex' := ((spec x px).mp ex).2
    have ey' := ((spec y py).mp ey).2
    have ez' := ((spec z pz).mp ez).2
    subst px; subst py; subst pz
    exact step_deterministic E model ((realize_mapsTo E ![add, square, vectors] 0 1 2).mp space.additiveGroup.2.2.1).1 xy psum
  · intro a x z px pz scaled ha hx scale ex ez pscale
    have ex' := ((spec x px).mp ex).2
    have ez' := ((spec z pz).mp ez).2
    subst px; subst pz
    exact step_deterministic E model ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap).1 scale pscale



end OAI.PartitionConsistency.InternalIdentityLinear

end

/- InternalWeightedBlockOutput · Frederico Cançado, CC BY 4.0. -/
section

/-! Conditional construction of the weighted block output graph. The only
order-independence hypothesis is the explicit word-reordering invariant. -/

namespace OAI.PartitionConsistency.InternalWeightedBlockOutput

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalWordInduction InternalGroupTable
open InternalFiniteSets InternalFunctionSpaces InternalFields InternalPointwiseOperations
open InternalEnumerationReordering InternalFiniteIndexedFold InternalZeroWordFold

variable {M : Type*} (E : M → M → Prop)

def weightedBlockValue {n : ℕ} (w scalars add zero blocks weighted i value : Fin n) : Formula n :=
  let restriction : Formula 10 := (functionOn 9 8).conj (.all (.all
    ((edge 9 10 11).iff ((mem 10 8).conj (edge 5 10 11)))))
  rename ![w, scalars, add, zero, blocks, weighted, i, value]
    (.ex (.ex ((edge 4 6 8).conj (restriction.conj (finiteIndexedFold 0 1 2 3 8 9 7)))))

theorem realize_weightedBlockValue {n : ℕ} (v : Fin n → M)
    (w scalars add zero blocks weighted i value : Fin n) :
    Realize E v (weightedBlockValue w scalars add zero blocks weighted i value) ↔
      ∃ block restricted, EdgeSpec E (v blocks) (v i) block ∧
        Realize E ![restricted, block] (functionOn 0 1) ∧
        (∀ c a, EdgeSpec E restricted c a ↔ E c block ∧ EdgeSpec E (v weighted) c a) ∧
        FiniteIndexedFold E (v w) (v scalars) (v add) (v zero) block restricted (v value) := by
  simp [weightedBlockValue, Realize, realize_edge, realize_functionOn, realize_finiteIndexedFold,
    iff_def, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]
  constructor
  · intro block edge restricted graph total properties fold
    exact ⟨block, edge, restricted, ⟨graph, total⟩, properties, fold⟩
  · intro block edge restricted graph total properties fold
    exact ⟨block, edge, restricted, ⟨⟨graph, total⟩, properties⟩, fold⟩

set_option maxHeartbeats 1200000 in
theorem weightedBlockValue_total (model : Models E ZF)
    {w scalars square add zero domain indices blocks weighted i : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E scalars square add zero)
    (weightedMap : Realize E ![weighted, domain, scalars] (mapsTo 0 1 2))
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (invariant : ∀ x y a b, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x a → WordFold E w scalars add scalars zero y b → a = b)
    (hi : E i indices) : ∃! a, Realize E ![w, scalars, add, zero, blocks, weighted, i, a]
      (weightedBlockValue 0 1 2 3 4 5 6 7) := by
  have wm := (realize_mapsTo E ![weighted, domain, scalars] 0 1 2).mp weightedMap
  have blocksTotal := ((realize_functionOn E ![blocks, indices] 0 1).mp blocksGraph).2
  have meaning (i a : M) := realize_weightedBlockValue E ![w, scalars, add, zero, blocks, weighted, i, a] 0 1 2 3 4 5 6 7
  obtain ⟨block, blockEdge, blockUnique⟩ := blocksTotal i hi
  obtain ⟨restricted, graph, edges⟩ := exists_graphRestriction E model wm.1 (blocksSubset i block · hi blockEdge)
  have restrictedMap : Realize E ![restricted, block, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, block, scalars] 0 1 2).mpr
      ⟨graph, fun c a hc edge => wm.2 c a (blocksSubset i block c hi blockEdge hc) ((edges c a).mp edge).2⟩
  obtain ⟨a, _, fold⟩ := exists_finiteIndexedFold E model omegaSpec group
    (blocksFinite i block hi blockEdge) restrictedMap
  refine ⟨a, (meaning i a).mpr ⟨block, restricted, blockEdge, graph, edges, fold⟩, ?_⟩
  intro b hb
  obtain ⟨block', restricted', blockEdge', graph', edges', fold'⟩ := (meaning i b).mp hb
  have eqBlock := (blockUnique block' blockEdge').trans (blockUnique block blockEdge).symm
  subst block'
  have eqGraph := graph_eq_of_edges E model graph' graph (fun c x => (edges' c x).trans (edges c x).symm)
  subst restricted'
  exact finiteIndexedFold_unique_of_reordering E model invariant fold' fold




end OAI.PartitionConsistency.InternalWeightedBlockOutput

end

/- InternalWeightedBlockGraph · Frederico Cançado, CC BY 4.0. -/
section

/-! Assemble conditional weighted block values into an internal graph, using
an abstract first-order presentation to avoid unfolding the formula in the
Replacement argument. -/

namespace OAI.PartitionConsistency.InternalWeightedBlockGraph

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFields
open InternalEnumerationReordering InternalFiniteIndexedFold InternalWeightedBlockOutput InternalZeroWordFold
open InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- The block-value rule assembles into a finite-support graph. Its sole
order-related premise is the explicitly stated reordering invariant. -/
theorem exists_weightedBlockGraph_of_reordering {n : ℕ} (model : Models E ZF)
    (p : Formula (n + 2)) (params : Fin n → M)
    {w scalars square add mul zero one domain indices blocks weighted source support weights : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightedMap : Realize E ![weighted, domain, scalars] (mapsTo 0 1 2))
    (weightMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (weightedTerms : ∀ c a, E c domain → EdgeSpec E weighted c a → ∃ weight coefficient,
      EdgeSpec E weights c weight ∧ EdgeSpec E source c coefficient ∧ StepValue E mul weight coefficient a)
    (sourceSupport : SupportSpec E domain zero source support) (finiteSupport : Realize E ![support] finiteFormula)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (invariant : ∀ x y a b, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x a → WordFold E w scalars add scalars zero y b → a = b)
    (meaning : ∀ i a, Realize E (Fin.snoc (Fin.snoc params i) a) p ↔
      ∃ block restricted, EdgeSpec E blocks i block ∧
        Realize E ![restricted, block] (functionOn 0 1) ∧
        (∀ c x, EdgeSpec E restricted c x ↔ E c block ∧ EdgeSpec E weighted c x) ∧
        FiniteIndexedFold E w scalars add zero block restricted a) :
    ∃ result resultSupport, Realize E ![result, indices, scalars] (mapsTo 0 1 2) ∧
      Realize E ![resultSupport] finiteFormula ∧ SupportSpec E indices zero result resultSupport ∧
      ∀ i a, EdgeSpec E result i a ↔ E i indices ∧ Realize E (Fin.snoc (Fin.snoc params i) a) p := by
  have spec (i a : M) : Realize E (Fin.snoc (Fin.snoc params i) a) p ↔
      Realize E ![w, scalars, add, zero, blocks, weighted, i, a] (weightedBlockValue 0 1 2 3 4 5 6 7) :=
    (meaning i a).trans (realize_weightedBlockValue E ![w, scalars, add, zero, blocks, weighted, i, a] 0 1 2 3 4 5 6 7).symm
  have total (i : M) (hi : E i indices) : ∃! a, Realize E (Fin.snoc (Fin.snoc params i) a) p := by
    obtain ⟨a, ha, unique⟩ := weightedBlockValue_total E model omegaSpec field.scalarLaws.addGroup
      weightedMap blocksGraph blocksFinite blocksSubset invariant hi
    exact ⟨a, (spec i a).mpr ha, fun b hb => unique b ((spec i b).mp hb)⟩
  obtain ⟨result, graph, edges⟩ := exists_functionGraph E model p params indices total
  have edge (i a : M) : EdgeSpec E result i a ↔ E i indices ∧ Realize E (Fin.snoc (Fin.snoc params i) a) p :=
    (realize_edge E ![result, i, a] 0 1 2).symm.trans (edges i a)
  have resultMap : Realize E ![result, indices, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![result, indices, scalars] 0 1 2).mpr ⟨graph, by
      intro i a _ h
      obtain ⟨_, _, _, _, _, indexedFold⟩ := (meaning i a).mp ((edge i a).mp h).2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, fold⟩ := indexedFold
      exact wordFold_result_mem E fold⟩
  obtain ⟨resultSupport, rsFinite, rsSpec⟩ := weightedBlockFold_has_finiteSupport E model omegaSpec field weightMap
    sourceSupport finiteSupport disjoint (by
      intro i a hi h
      obtain ⟨block, restricted, blockEdge, _, restrictedEdges, fold⟩ := (meaning i a).mp ((edge i a).mp h).2
      refine ⟨block, restricted, blockEdge, fold, ?_⟩
      intro c v hc ev
      have domainC := blocksSubset i block c hi blockEdge hc
      obtain ⟨weight, coefficient, ew, es, step⟩ := weightedTerms c v domainC ((restrictedEdges c v).mp ev).2
      exact ⟨coefficient, weight, domainC, es, ew, step⟩)
  exact ⟨result, resultSupport, resultMap, rsFinite, rsSpec, edge⟩

/-- Apply the construction to the pointwise product of the supplied weight
and source functions. The output is finite-support conditional on fold
invariance under reordering. -/
theorem exists_weightedBlockOutput_of_reordering (model : Models E ZF)
    {w scalars square add mul zero one domain indices blocks source support weights : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (sourceMap : Realize E ![source, domain, scalars] (mapsTo 0 1 2))
    (weightMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (sourceSupport : SupportSpec E domain zero source support) (finiteSupport : Realize E ![support] finiteFormula)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (invariant : ∀ x y a b, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x a → WordFold E w scalars add scalars zero y b → a = b) :
    ∃ weighted result resultSupport,
      Realize E ![weighted, domain, scalars] (mapsTo 0 1 2) ∧
      Realize E ![result, indices, scalars] (mapsTo 0 1 2) ∧
      Realize E ![resultSupport] finiteFormula ∧ SupportSpec E indices zero result resultSupport ∧
      (∀ c a, EdgeSpec E weighted c a ↔ E c domain ∧ ∃ weight coefficient,
        EdgeSpec E weights c weight ∧ EdgeSpec E source c coefficient ∧ StepValue E mul weight coefficient a) ∧
      ∀ i a, EdgeSpec E result i a ↔ E i indices ∧
        Realize E ![w, scalars, add, zero, blocks, weighted, i, a] (weightedBlockValue 0 1 2 3 4 5 6 7) := by
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨weighted, weightedMap, weightedEdges⟩ := exists_pointwiseFunction E model cart field.scalarLaws.mulMap weightMap sourceMap
  let p : Formula 8 := weightedBlockValue 0 1 2 3 4 5 6 7
  let params : Fin 6 → M := ![w, scalars, add, zero, blocks, weighted]
  have env (i a : M) : Fin.snoc (Fin.snoc params i) a = ![w, scalars, add, zero, blocks, weighted, i, a] := by
    funext j
    fin_cases j <;> rfl
  have meaning (i a : M) : Realize E (Fin.snoc (Fin.snoc params i) a) p ↔
      ∃ block restricted, EdgeSpec E blocks i block ∧
        Realize E ![restricted, block] (functionOn 0 1) ∧
        (∀ c x, EdgeSpec E restricted c x ↔ E c block ∧ EdgeSpec E weighted c x) ∧
        FiniteIndexedFold E w scalars add zero block restricted a := by
    rw [env]
    exact realize_weightedBlockValue E ![w, scalars, add, zero, blocks, weighted, i, a] 0 1 2 3 4 5 6 7
  have terms (c a : M) (hc : E c domain) (edge : EdgeSpec E weighted c a) :
      ∃ weight coefficient, EdgeSpec E weights c weight ∧ EdgeSpec E source c coefficient ∧ StepValue E mul weight coefficient a :=
    ((weightedEdges c a).mp edge).2
  obtain ⟨result, resultSupport, resultMap, rsFinite, rsSpec, edge⟩ :=
    exists_weightedBlockGraph_of_reordering E model p params omegaSpec field weightedMap weightMap terms
      sourceSupport finiteSupport blocksGraph blocksFinite blocksSubset disjoint invariant meaning
  refine ⟨weighted, result, resultSupport, weightedMap, resultMap, rsFinite, rsSpec, weightedEdges, ?_⟩
  intro i a
  rw [edge i a, env]





end OAI.PartitionConsistency.InternalWeightedBlockGraph

end

/- InternalWeightedBlockMap · Frederico Cançado, CC BY 4.0. -/
section

/-! A first-order rule for the conditional weighted block map. -/

namespace OAI.PartitionConsistency.InternalWeightedBlockMap

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalFields InternalPointwiseOperations
open InternalEnumerationReordering InternalWeightedBlockOutput InternalWeightedBlockGraph

variable {M : Type*} (E : M → M → Prop)

def WeightedProduct (domain weights source mul weighted : M) : Prop :=
  Realize E ![weighted, domain] (functionOn 0 1) ∧
  ∀ c a, EdgeSpec E weighted c a ↔ E c domain ∧ ∃ weight coefficient,
    EdgeSpec E weights c weight ∧ EdgeSpec E source c coefficient ∧ StepValue E mul weight coefficient a

def weightedProduct {n : ℕ} (domain weights source mul weighted : Fin n) : Formula n :=
  let val : Formula 7 := (mem 5 0).conj (.ex (.ex ((edge 1 5 7).conj
    ((edge 2 5 8).conj (stepValue 3 7 8 6)))))
  rename ![domain, weights, source, mul, weighted]
    ((functionOn 4 0).conj (.all (.all ((edge 4 5 6).iff val))))

theorem realize_weightedProduct {n : ℕ} (v : Fin n → M) (domain weights source mul weighted : Fin n) :
    Realize E v (weightedProduct domain weights source mul weighted) ↔
      WeightedProduct E (v domain) (v weights) (v source) (v mul) (v weighted) := by
  simp [weightedProduct, WeightedProduct, Realize, realize_functionOn, realize_edge, realize_stepValue,
    iff_def, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def WeightedOutput (w scalars add zero domain indices blocks weights mul source result : M) : Prop :=
  ∃ weighted, WeightedProduct E domain weights source mul weighted ∧
    Realize E ![result, indices] (functionOn 0 1) ∧
    ∀ i a, EdgeSpec E result i a ↔ E i indices ∧
      Realize E ![w, scalars, add, zero, blocks, weighted, i, a] (weightedBlockValue 0 1 2 3 4 5 6 7)

def weightedOutput {n : ℕ} (w scalars add zero domain indices blocks weights mul source result : Fin n) : Formula n :=
  let values : Formula 12 := .all (.all ((edge 10 12 13).iff
    ((mem 12 5).conj (weightedBlockValue 0 1 2 3 6 11 12 13))))
  rename ![w, scalars, add, zero, domain, indices, blocks, weights, mul, source, result]
    (.ex ((weightedProduct 4 7 9 8 11).conj ((functionOn 10 5).conj values)))

theorem realize_weightedOutput {n : ℕ} (v : Fin n → M)
    (w scalars add zero domain indices blocks weights mul source result : Fin n) :
    Realize E v (weightedOutput w scalars add zero domain indices blocks weights mul source result) ↔
      WeightedOutput E (v w) (v scalars) (v add) (v zero) (v domain) (v indices) (v blocks)
        (v weights) (v mul) (v source) (v result) := by
  simp [weightedOutput, WeightedOutput, Realize, realize_weightedProduct, realize_functionOn,
    realize_edge, realize_weightedBlockValue, iff_def, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- The output graph is uniquely determined by the source, even before
establishing its existence or the reordering-invariance premise. -/
theorem weightedOutput_unique (model : Models E ZF)
    {w scalars add zero domain indices blocks weights mul source left right : M}
    (leftSpec : WeightedOutput E w scalars add zero domain indices blocks weights mul source left)
    (rightSpec : WeightedOutput E w scalars add zero domain indices blocks weights mul source right) : left = right := by
  obtain ⟨weighted, ⟨wg, we⟩, lg, le⟩ := leftSpec
  obtain ⟨weighted', ⟨wg', we'⟩, rg, re⟩ := rightSpec
  have same := graph_eq_of_edges E model wg wg' (fun c a => (we c a).trans (we' c a).symm)
  subst weighted'
  exact graph_eq_of_edges E model lg rg (fun i a => (le i a).trans (re i a).symm)

/-- Assemble all weighted block outputs into one internal map between the
finitely supported function spaces, conditional on reordering invariance. -/
theorem exists_weightedBlockMap_of_reordering (model : Models E ZF)
    {w scalars square add mul zero one domain indices blocks weights inputs outputs : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (inputSpace : ∀ f, E f inputs ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (outputSpace : ∀ f, E f outputs ↔ Realize E ![f, indices, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E indices zero f support)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blocksSubset : ∀ i block c, E i indices → EdgeSpec E blocks i block → E c block → E c domain)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (invariant : ∀ x y a b, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x a → WordFold E w scalars add scalars zero y b → a = b) :
    ∃ map, Realize E ![map, inputs, outputs] (mapsTo 0 1 2) ∧
      ∀ source result, EdgeSpec E map source result ↔ E source inputs ∧
        WeightedOutput E w scalars add zero domain indices blocks weights mul source result := by
  let p : Formula 11 := weightedOutput 0 1 2 3 4 5 6 7 8 9 10
  let params : Fin 9 → M := ![w, scalars, add, zero, domain, indices, blocks, weights, mul]
  have env (source result : M) : Fin.snoc (Fin.snoc params source) result =
      ![w, scalars, add, zero, domain, indices, blocks, weights, mul, source, result] := by
    funext j
    fin_cases j <;> rfl
  have meaning (source result : M) : Realize E (Fin.snoc (Fin.snoc params source) result) p ↔
      WeightedOutput E w scalars add zero domain indices blocks weights mul source result := by
    rw [env]
    exact realize_weightedOutput E ![w, scalars, add, zero, domain, indices, blocks, weights, mul, source, result]
      0 1 2 3 4 5 6 7 8 9 10
  have good (source : M) (hs : E source inputs) : ∃ result, E result outputs ∧
      WeightedOutput E w scalars add zero domain indices blocks weights mul source result := by
    obtain ⟨sourceMap, support, supportFinite, supportSpec⟩ := (inputSpace source).mp hs
    obtain ⟨weighted, result, rs, weightedMap, resultMap, rsFinite, rsSpec, weightedEdges, resultEdges⟩ :=
      exists_weightedBlockOutput_of_reordering E model omegaSpec field sourceMap weightMap supportSpec supportFinite
        blocksGraph blocksFinite blocksSubset disjoint invariant
    refine ⟨result, (outputSpace result).mpr ⟨resultMap, rs, rsFinite, rsSpec⟩, ?_⟩
    exact ⟨weighted, ⟨((realize_mapsTo E ![weighted, domain, scalars] 0 1 2).mp weightedMap).1, weightedEdges⟩,
      ((realize_mapsTo E ![result, indices, scalars] 0 1 2).mp resultMap).1, resultEdges⟩
  have total (source : M) (hs : E source inputs) : ∃! result, Realize E (Fin.snoc (Fin.snoc params source) result) p := by
    obtain ⟨result, _, spec⟩ := good source hs
    exact ⟨result, (meaning source result).mpr spec, fun other ho =>
      weightedOutput_unique E model ((meaning source other).mp ho) spec⟩
  obtain ⟨map, graph, edges⟩ := exists_functionGraph E model p params inputs total
  have edge (source result : M) : EdgeSpec E map source result ↔ E source inputs ∧
      WeightedOutput E w scalars add zero domain indices blocks weights mul source result :=
    (realize_edge E ![map, source, result] 0 1 2).symm.trans
      ((edges source result).trans (and_congr_right fun _ => meaning source result))
  refine ⟨map, (realize_mapsTo E ![map, inputs, outputs] 0 1 2).mpr ⟨graph, ?_⟩, edge⟩
  intro source result hs h
  obtain ⟨canonical, inOutputs, canonicalSpec⟩ := good source hs
  have equal := weightedOutput_unique E model ((edge source result).mp h).2 canonicalSpec
  exact equal.symm ▸ inOutputs





end OAI.PartitionConsistency.InternalWeightedBlockMap

end

/- InternalWeightedBlockHomogeneity · Frederico Cançado, CC BY 4.0. -/
section

/-! Homogeneity of weighted block coefficients, conditional on reordering
invariance. -/

namespace OAI.PartitionConsistency.InternalWeightedBlockHomogeneity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFields InternalFunctionVectorSpace
open InternalEnumerationReordering InternalFiniteIndexedFold InternalFiniteFoldScaling
open InternalWeightedBlockMap InternalWeightedBlockOutput InternalScalarActionLaws InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- In a commutative scalar multiplication table, scaling the source before
or after multiplying by its weight gives the same result. -/
theorem weightedScale_commutes (model : Models E ZF)
    {scalars square add mul zero one scalar weight coefficient scaledCoefficient weighted weightedScaled : M}
    (field : FieldTable E scalars square add mul zero one)
    (scalarIn : E scalar scalars) (weightIn : E weight scalars) (coefficientIn : E coefficient scalars)
    (weightedIn : E weighted scalars)
    (sourceScale : StepValue E mul scalar coefficient scaledCoefficient)
    (weightedStep : StepValue E mul weight coefficient weighted)
    (scaledWeightedStep : StepValue E mul weight scaledCoefficient weightedScaled) :
    StepValue E mul scalar weighted weightedScaled := by
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨sw, ⟨swIn, stepSW⟩, _⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap scalarIn weightIn
  obtain ⟨ws, ⟨_, stepWS⟩, _⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap weightIn scalarIn
  have eq := field.mulComm scalar weight sw ws scalarIn weightIn stepSW stepWS
  subst ws
  obtain ⟨middle, ⟨_, middleStep⟩, _⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap swIn coefficientIn
  obtain ⟨out, ⟨_, outStep⟩, _⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap scalarIn weightedIn
  have left := field.scalarLaws.mulAssoc scalar weight coefficient sw weighted middle out
    scalarIn weightIn coefficientIn stepSW weightedStep middleStep outStep
  have right := field.scalarLaws.mulAssoc weight scalar coefficient sw scaledCoefficient middle weightedScaled
    weightIn scalarIn coefficientIn stepWS sourceScale middleStep scaledWeightedStep
  have same := right.symm.trans left
  exact same.symm ▸ outStep

/-- Values of a weighted product graph lie in the scalar carrier. -/
theorem weightedProduct_value_mem
    {domain scalars square add mul zero one weights source weighted c a : M}
    (field : FieldTable E scalars square add mul zero one)
    (weightMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (sourceMap : Realize E ![source, domain, scalars] (mapsTo 0 1 2))
    (product : WeightedProduct E domain weights source mul weighted)
    (edge : EdgeSpec E weighted c a) : E a scalars := by
  obtain ⟨hc, weight, coefficient, ew, es, step⟩ := (product.2 c a).mp edge
  have weightIn := ((realize_mapsTo E ![weights, domain, scalars] 0 1 2).mp weightMap).2 c weight hc ew
  have coefficientIn := ((realize_mapsTo E ![source, domain, scalars] 0 1 2).mp sourceMap).2 c coefficient hc es
  obtain ⟨pair, pairSpec, pairEdge⟩ := step
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have pairIn := ((realize_cartesian E ![square, scalars, scalars] 0 1 2).mp cart pair).mpr
    ⟨weight, coefficient, weightIn, coefficientIn, pairSpec⟩
  exact ((realize_mapsTo E ![mul, square, scalars] 0 1 2).mp field.scalarLaws.mulMap).2 pair a pairIn pairEdge

/-- For corresponding output coordinates, scaling the source scales the
weighted block result, conditional on finite-fold reordering invariance. -/
theorem weightedOutput_scale_coordinate (model : Models E ZF)
    {w domain indices blocks scalars square add mul zero one weights source scaledSource result scaledResult scalar i a b : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (scalarIn : E scalar scalars) (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (sourceMap : Realize E ![source, domain, scalars] (mapsTo 0 1 2))
    (scaledSourceMap : Realize E ![scaledSource, domain, scalars] (mapsTo 0 1 2))
    (sourceScale : ∀ c x y, E c domain → EdgeSpec E source c x → EdgeSpec E scaledSource c y →
      StepValue E mul scalar x y)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (output : WeightedOutput E w scalars add zero domain indices blocks weights mul source result)
    (scaledOutput : WeightedOutput E w scalars add zero domain indices blocks weights mul scaledSource scaledResult)
    (iIn : E i indices) (edgeA : EdgeSpec E result i a) (edgeB : EdgeSpec E scaledResult i b)
    (invariant : ∀ x y u v, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x u → WordFold E w scalars add scalars zero y v → u = v) :
    StepValue E mul scalar a b := by
  obtain ⟨weighted, weightedSpec, _, resultEdges⟩ := output
  obtain ⟨weighted', weightedSpec', _, scaledResultEdges⟩ := scaledOutput
  obtain ⟨block, values, blockEdge, valuesGraph, valuesEdges, fold⟩ :=
    (realize_weightedBlockValue E ![w, scalars, add, zero, blocks, weighted, i, a] 0 1 2 3 4 5 6 7).mp
      ((resultEdges i a).mp edgeA).2
  obtain ⟨block', values', blockEdge', valuesGraph', valuesEdges', scaledFold⟩ :=
    (realize_weightedBlockValue E ![w, scalars, add, zero, blocks, weighted', i, b] 0 1 2 3 4 5 6 7).mp
      ((scaledResultEdges i b).mp edgeB).2
  obtain ⟨_, _, uniqueBlock⟩ := ((realize_functionOn E ![blocks, indices] 0 1).mp blocksGraph).2 i iIn
  have eqBlock := (uniqueBlock block' blockEdge').trans (uniqueBlock block blockEdge).symm
  subst block'
  have vm : Realize E ![values, block, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![values, block, scalars] 0 1 2).mpr ⟨valuesGraph, by
      intro c x _ edge
      exact weightedProduct_value_mem E field weightsMap sourceMap weightedSpec ((valuesEdges c x).mp edge).2⟩
  have vm' : Realize E ![values', block, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![values', block, scalars] 0 1 2).mpr ⟨valuesGraph', by
      intro c x _ edge
      exact weightedProduct_value_mem E field weightsMap scaledSourceMap weightedSpec' ((valuesEdges' c x).mp edge).2⟩
  apply finiteIndexedFold_scale_of_pointwise E model omegaSpec field.scalarLaws scalarIn vm vm' ?_ fold scaledFold invariant
  intro c x y hc ex ey
  obtain ⟨domainC, weight, coefficient, ew, es, original⟩ := (weightedSpec.2 c x).mp ((valuesEdges c x).mp ex).2
  obtain ⟨_, weight', coefficient', ew', es', scaled⟩ := (weightedSpec'.2 c y).mp ((valuesEdges' c y).mp ey).2
  have weightInfo := (realize_mapsTo E ![weights, domain, scalars] 0 1 2).mp weightsMap
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![weights, domain] 0 1).mp weightInfo.1).2 c domainC
  have sameWeight := (unique weight' ew').trans (unique weight ew).symm
  subst weight'
  have weightIn := weightInfo.2 c weight domainC ew
  have coefficientIn := ((realize_mapsTo E ![source, domain, scalars] 0 1 2).mp sourceMap).2 c coefficient domainC es
  have xIn := ((realize_mapsTo E ![values, block, scalars] 0 1 2).mp vm).2 c x hc ex
  exact weightedScale_commutes E model field scalarIn weightIn coefficientIn xIn
    (sourceScale c coefficient coefficient' domainC es es') original scaled

/-- The weighted block output commutes with scalar action, conditional on
fold invariance under word reordering. -/
theorem weightedOutput_preserves_smul (model : Models E ZF)
    {w domain indices blocks scalars square add mul zero one weights inputs outputs inputAction outputAction
      source scaledSource result scaledResult expected scalar : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (scalarIn : E scalar scalars) (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (inputSpec : ActionSpec E domain scalars inputs mul inputAction)
    (outputSpec : ActionSpec E indices scalars outputs mul outputAction)
    (sourceIn : E source inputs) (scaledSourceIn : E scaledSource inputs)
    (resultIn : E result outputs) (scaledResultIn : E scaledResult outputs) (expectedIn : E expected outputs)
    (sourceScale : StepValue E inputAction scalar source scaledSource)
    (outputScale : StepValue E outputAction scalar result expected)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (output : WeightedOutput E w scalars add zero domain indices blocks weights mul source result)
    (scaledOutput : WeightedOutput E w scalars add zero domain indices blocks weights mul scaledSource scaledResult)
    (invariant : ∀ x y u v, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x u → WordFold E w scalars add scalars zero y v → u = v) :
    scaledResult = expected := by
  have sourceMap := inputSpec.1 source sourceIn
  have scaledSourceMap := inputSpec.1 scaledSource scaledSourceIn
  have lm := (realize_mapsTo E ![scaledResult, indices, scalars] 0 1 2).mp (outputSpec.1 scaledResult scaledResultIn)
  have rm := (realize_mapsTo E ![expected, indices, scalars] 0 1 2).mp (outputSpec.1 expected expectedIn)
  have original := (realize_mapsTo E ![result, indices, scalars] 0 1 2).mp (outputSpec.1 result resultIn)
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have sourcePointwise (c x y : M) (hc : E c domain) (ex : EdgeSpec E source c x)
      (ey : EdgeSpec E scaledSource c y) : StepValue E mul scalar x y :=
    action_value E inputSpec scalarIn sourceIn sourceScale hc ex ey
  apply graph_eq_of_edges E model lm.1 rm.1
  intro i value
  constructor <;> intro edge
  all_goals
    have hi : E i indices := by
      first
      | exact edge_mem_domain E lm.1 edge
      | exact edge_mem_domain E rm.1 edge
    obtain ⟨a, ea, _⟩ := ((realize_functionOn E ![result, indices] 0 1).mp original.1).2 i hi
    obtain ⟨b, eb, _⟩ := ((realize_functionOn E ![scaledResult, indices] 0 1).mp lm.1).2 i hi
    obtain ⟨c, ec, _⟩ := ((realize_functionOn E ![expected, indices] 0 1).mp rm.1).2 i hi
    have weighted := weightedOutput_scale_coordinate E model omegaSpec field scalarIn weightsMap sourceMap scaledSourceMap
      sourcePointwise blocksGraph output scaledOutput hi ea eb invariant
    have scaled := action_value E outputSpec scalarIn resultIn outputScale hi ea ec
    have aIn := original.2 i a hi ea
    have bIn := lm.2 i b hi eb
    have cIn := rm.2 i c hi ec
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap scalarIn aIn
    have same := (unique b ⟨bIn, weighted⟩).trans (unique c ⟨cIn, scaled⟩).symm
    first
    | obtain ⟨_, _, single⟩ := ((realize_functionOn E ![scaledResult, indices] 0 1).mp lm.1).2 i hi
      have valueEq := (single value edge).trans (single b eb).symm
      exact valueEq.symm ▸ same.symm ▸ ec
    | obtain ⟨_, _, single⟩ := ((realize_functionOn E ![expected, indices] 0 1).mp rm.1).2 i hi
      have valueEq := (single value edge).trans (single c ec).symm
      exact valueEq.symm ▸ same ▸ eb







end OAI.PartitionConsistency.InternalWeightedBlockHomogeneity

end
