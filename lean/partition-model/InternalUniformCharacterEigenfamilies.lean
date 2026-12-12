import InternalUniformCharacterSlices
import InternalBasisNonzero

/-! Uniform coordinate-unit eigenfamilies on an internal product. -/

namespace OAI.PartitionConsistency.InternalUniformCharacterEigenfamilies

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalCharacterSlice InternalUniformCharacterSlices InternalWordOperations InternalWordFold
open InternalSetOperations InternalIndependentSubsets InternalLinearBasis InternalFields InternalPointwiseLaws
open InternalScalarActionLaws InternalCoordinateIndependence InternalCoordinateFamily InternalProjectionLinearity
open InternalFunctionVectorSpace InternalBasisNonzero InternalPointwiseOperations
open InternalCoordinateTags

variable {M : Type*} (E : M → M → Prop)

/-- The canonical slice graph has an independent image whose elements have
exactly the character's bit eigenvalues. -/
theorem exists_uniformCharacterEigenfamilies (model : Models E ZF)
    {w domain characters slots indices scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square vectorAdd
      vectorZero action product alphabet evalProduct eval units subsets family : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square vectorAdd vectorZero product action)
    (coordinateProduct : Realize E ![domain, characters, slots] (cartesian 0 1 2))
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors scalarAdd vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors scalarMul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroGraph : Realize E ![vectorZero, domain] (functionOn 0 1))
    (zeroValues : ∀ x y, EdgeSpec E vectorZero x y ↔ E x domain ∧ y = scalarZero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
      Realize E ![unit, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = scalarZero)))
    (subsetValues : ∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
      ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
        ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character)
    (familyValues : ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
      ∃ selected, EdgeSpec E subsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain scalarZero selected vectors projection) :
    ∃ slices, Realize E ![slices, characters] (functionOn 0 1) ∧
      (∀ character slice, EdgeSpec E slices character slice ↔ E character characters ∧
        Realize E ![units, slots, character, slice] characterSliceValue) ∧
      ∀ character slice, E character characters → EdgeSpec E slices character slice →
        ∃ image, Realize E ![slice, slots, vectors] (injection 0 1 2) ∧
          (∀ unit, E unit image ↔ ∃ slot, E slot slots ∧ EdgeSpec E slice slot unit) ∧
          Independent E w scalars vectors image scalarZero vectorZero alphabet eval ∧
          ∀ i op b, E i indices → EdgeSpec E family i op → E b image →
            (E i character → EdgeSpec E op b b) ∧ (¬ E i character → EdgeSpec E op b vectorZero) := by
  obtain ⟨unitImage, _, imageSpec, _, _⟩ := exists_injectionImageInverse E model unitInj
  have unitIndependent : Independent E w scalars vectors unitImage scalarZero vectorZero alphabet eval := by
    refine ⟨?_, ?_⟩
    · intro unit h
      obtain ⟨coordinate, hc, edge⟩ := (imageSpec unit).mp h
      have maps := ((realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj).1
      exact ((realize_mapsTo E ![units, domain, vectors] 0 1 2).mp maps).2 coordinate unit hc edge
    · intro code coefficients combination fold
      exact coordinate_units_independent E model omegaSpec field (fun f hf => (full f).mp hf) space.productCart space.actionMap addSpec actionSpec
        setup space.additiveGroup.1 zeroValues unitInj (fun coordinate unit edge => ((unitValues coordinate unit).mp edge).2.2)
        imageSpec combination fold
  obtain ⟨slices, slicesOn, slicesSpec⟩ := exists_uniformCharacterSlices E model coordinateProduct unitInj
  refine ⟨slices, slicesOn, slicesSpec, ?_⟩
  intro character slice characterIn sliceEdge
  obtain ⟨sliceOn, sliceSpec⟩ := (realize_characterSliceValue E units slots character slice).mp ((slicesSpec character slice).mp sliceEdge).2
  obtain ⟨otherSlice, image, otherInj, otherSpec, imageSpec'⟩ := exists_characterSlice E model coordinateProduct unitInj characterIn
  have otherOn := ((realize_mapsTo E ![otherSlice, slots, vectors] 0 1 2).mp
    ((realize_injection E ![otherSlice, slots, vectors] 0 1 2).mp otherInj).1).1
  have same : otherSlice = slice := functionGraph_ext E model otherOn sliceOn fun slot unit =>
    (otherSpec slot unit).trans (sliceSpec slot unit).symm
  subst otherSlice
  have independent := characterSlice_independent E unitIndependent imageSpec sliceSpec imageSpec' coordinateProduct characterIn
  refine ⟨image, otherInj, imageSpec', independent, ?_⟩
  intro i op b _ opEdge bImage
  obtain ⟨slot, _, unitEdge⟩ := (imageSpec' b).mp bImage
  obtain ⟨_, coordinate, pair, coordinateEdge⟩ := (sliceSpec slot b).mp unitEdge
  obtain ⟨result, oneResult, zeroResult, resultEdge, oneStep, zeroStep, _, oneEq, zeroEq⟩ :=
    coordinateFamily_eigenvector E model field space.productCart space.actionMap actionSpec space.additiveGroup.1
      zeroGraph zeroValues unitInj unitValues subsetValues familyValues opEdge pair coordinateEdge
  have bIn := independent.1 b bImage
  have oneResultEq := space.actionUnit b oneResult bIn oneStep
  have zeroResultEq := zeroScalar_action E model field space bIn zeroStep
  constructor
  · intro inCharacter
    have equal := (oneEq inCharacter).trans oneResultEq
    exact equal ▸ resultEdge
  · intro notInCharacter
    have equal := (zeroEq notInCharacter).trans zeroResultEq
    exact equal ▸ resultEdge

#print axioms exists_uniformCharacterEigenfamilies

end OAI.PartitionConsistency.InternalUniformCharacterEigenfamilies
