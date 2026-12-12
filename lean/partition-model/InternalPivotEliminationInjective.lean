import InternalIndependentPivotDisjoint
import InternalLinearMapZero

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

#print axioms pivotKernel_injective_on_otherSpan

end OAI.PartitionConsistency.InternalPivotEliminationInjective
