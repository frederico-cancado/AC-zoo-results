import InternalIndependentSubsets

/-!
# Independent character slices of the product coordinates

For a fixed character `a` and an internal slot set `Θ`, Replacement builds
the injection `ν ↦ e_(a,ν)`. Its image is a subset of the coordinate-unit
family and therefore inherits finite-list linear independence.
-/

namespace OAI.PartitionConsistency.InternalCharacterSlice

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalIndependentSubsets InternalWordFold InternalLinearBasis
open InternalFields InternalPointwiseLaws InternalScalarActionLaws InternalCoordinateIndependence
open InternalCoordinateFamily InternalCoordinateTags InternalProjectionLinearity

variable {M : Type*} (E : M → M → Prop)

private def sliceValue : Formula 4 := .ex ((orderedPair 4 0 2).conj (edge 1 4 3))

private theorem realize_sliceValue (character units slot unit : M) :
    Realize E (Fin.snoc (Fin.snoc ![character, units] slot) unit) sliceValue ↔
      ∃ coordinate, OrderedPairSpec E coordinate character slot ∧ EdgeSpec E units coordinate unit := by
  simp only [sliceValue, Realize, realize_orderedPair, realize_edge]
  rfl

/-- For a fixed character, collect its coordinate-unit functions into an
internal injection indexed by the slot set. -/
theorem exists_characterSlice (model : Models E ZF)
    {characters slots domain vectors units character : M}
    (product : Realize E ![domain, characters, slots] (cartesian 0 1 2))
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (characterIn : E character characters) :
    ∃ slice image,
      Realize E ![slice, slots, vectors] (injection 0 1 2) ∧
      (∀ slot unit, EdgeSpec E slice slot unit ↔ E slot slots ∧
        ∃ coordinate, OrderedPairSpec E coordinate character slot ∧ EdgeSpec E units coordinate unit) ∧
      (∀ unit, E unit image ↔ ∃ slot, E slot slots ∧ EdgeSpec E slice slot unit) := by
  have unitSpec := (realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj
  have unitMap := (realize_mapsTo E ![units, domain, vectors] 0 1 2).mp unitSpec.1
  have unitValues := ((realize_functionOn E ![units, domain] 0 1).mp unitMap.1).2
  have pairIn (slot coordinate : M) (hs : E slot slots) (pair : OrderedPairSpec E coordinate character slot) :
      E coordinate domain := ((realize_cartesian E ![domain, characters, slots] 0 1 2).mp product coordinate).mpr
    ⟨character, slot, characterIn, hs, pair⟩
  have total (slot : M) (hs : E slot slots) :
      ∃! unit, Realize E (Fin.snoc (Fin.snoc ![character, units] slot) unit) sliceValue := by
    obtain ⟨coordinate, pair⟩ := orderedPair_exists E model character slot
    obtain ⟨unit, edge, unique⟩ := unitValues coordinate (pairIn slot coordinate hs pair)
    refine ⟨unit, (realize_sliceValue E character units slot unit).mpr ⟨coordinate, pair, edge⟩, ?_⟩
    intro other h
    obtain ⟨coordinate', pair', edge'⟩ := (realize_sliceValue E character units slot other).mp h
    have eq := orderedPair_unique E model pair' pair
    exact unique other (eq ▸ edge')
  obtain ⟨slice, graph, edges⟩ := exists_functionGraph E model sliceValue ![character, units] slots total
  have spec (slot unit : M) : EdgeSpec E slice slot unit ↔ E slot slots ∧
      ∃ coordinate, OrderedPairSpec E coordinate character slot ∧ EdgeSpec E units coordinate unit :=
    (realize_edge E ![slice, slot, unit] 0 1 2).symm.trans
      ((edges slot unit).trans (and_congr_right fun _ => realize_sliceValue E character units slot unit))
  have maps : Realize E ![slice, slots, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![slice, slots, vectors] 0 1 2).mpr ⟨graph, ?_⟩
    intro slot unit hs edge
    obtain ⟨_, coordinate, pair, unitEdge⟩ := (spec slot unit).mp edge
    exact unitMap.2 coordinate unit (pairIn slot coordinate hs pair) unitEdge
  have inj : Realize E ![slice, slots, vectors] (injection 0 1 2) := by
    refine (realize_injection E ![slice, slots, vectors] 0 1 2).mpr ⟨maps, ?_⟩
    intro a b unit ha hb haUnit hbUnit
    obtain ⟨_, ca, pa, ua⟩ := (spec a unit).mp haUnit
    obtain ⟨_, cb, pb, ub⟩ := (spec b unit).mp hbUnit
    have coordEq := unitSpec.2 ca cb unit (pairIn a ca ha pa) (pairIn b cb hb pb) ua ub
    subst cb
    exact (orderedPair_injective E pa pb).2
  obtain ⟨image, imageSpec⟩ := exists_image E model graph (fun _ h => h)
  exact ⟨slice, image, inj, spec, imageSpec⟩

/-- Every character slice is independent whenever the complete unit image is
independent. -/
theorem characterSlice_independent
    {w scalars vectors scalarZero vectorZero alphabet eval domain characters slots units character slice image unitImage : M}
    (independent : Independent E w scalars vectors unitImage scalarZero vectorZero alphabet eval)
    (unitImageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit)
    (sliceSpec : ∀ slot unit, EdgeSpec E slice slot unit ↔ E slot slots ∧
      ∃ coordinate, OrderedPairSpec E coordinate character slot ∧ EdgeSpec E units coordinate unit)
    (imageSpec : ∀ unit, E unit image ↔ ∃ slot, E slot slots ∧ EdgeSpec E slice slot unit)
    (product : Realize E ![domain, characters, slots] (cartesian 0 1 2))
    (characterIn : E character characters) : Independent E w scalars vectors image scalarZero vectorZero alphabet eval := by
  apply independent_subset E independent
  intro unit hu
  obtain ⟨slot, hs, edge⟩ := (imageSpec unit).mp hu
  obtain ⟨_, coordinate, pair, unitEdge⟩ := (sliceSpec slot unit).mp edge
  have coordIn := ((realize_cartesian E ![domain, characters, slots] 0 1 2).mp product coordinate).mpr
    ⟨character, slot, characterIn, hs, pair⟩
  exact (unitImageSpec unit).mpr ⟨coordinate, coordIn, unitEdge⟩

/-- Each character has an internally indexed independent family of nonzero
common eigenvectors of the bit projections. -/
theorem exists_characterEigenfamily (model : Models E ZF)
    {w domain characters slots indices scalars scalarSquare add mul zero one vectors vectorAdd
      action actionProduct alphabet vectorProduct vectorEval zeroVector units subsets family character : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (product : Realize E ![domain, characters, slots] (cartesian 0 1 2))
    (characterIn : E character characters)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroIn : E zeroVector vectors) (zeroGraph : Realize E ![zeroVector, domain] (functionOn 0 1))
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
      Realize E ![unit, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (subsetValues : ∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
      ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
        ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character)
    (familyValues : ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
      ∃ selected, EdgeSpec E subsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain zero selected vectors projection) :
    ∃ slice image,
      Realize E ![slice, slots, vectors] (injection 0 1 2) ∧
      Independent E w scalars vectors image zero zeroVector alphabet vectorEval ∧
      (∀ unit, E unit image ↔ ∃ slot, E slot slots ∧ EdgeSpec E slice slot unit) ∧
      ∀ slot unit index projection, EdgeSpec E slice slot unit → EdgeSpec E family index projection →
        ∃ result oneResult zeroResult, EdgeSpec E projection unit result ∧
          StepValue E action one unit oneResult ∧ StepValue E action zero unit zeroResult ∧
          unit ≠ zeroVector ∧ (E index character → result = oneResult) ∧
          (¬ E index character → result = zeroResult) := by
  obtain ⟨unitImage, _, imageSpec, _, _⟩ := exists_injectionImageInverse E model unitInj
  have independent : Independent E w scalars vectors unitImage zero zeroVector alphabet vectorEval := by
    refine ⟨?_, ?_⟩
    · intro unit h
      obtain ⟨coordinate, hc, edge⟩ := (imageSpec unit).mp h
      have maps := ((realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj).1
      exact ((realize_mapsTo E ![units, domain, vectors] 0 1 2).mp maps).2 coordinate unit hc edge
    · intro code coefficients comb fold
      exact coordinate_units_independent E model hOmega field (fun f hf => (full f).mp hf) actionCart actionMap addSpec actionSpec setup
        zeroIn zeroValues unitInj (fun coordinate unit edge => ((unitValues coordinate unit).mp edge).2.2)
        imageSpec comb fold
  obtain ⟨slice, image, sliceInj, sliceSpec, sliceImage⟩ :=
    exists_characterSlice E model product unitInj characterIn
  have sliceIndependent := characterSlice_independent E independent imageSpec sliceSpec sliceImage product characterIn
  refine ⟨slice, image, sliceInj, sliceIndependent, sliceImage, ?_⟩
  intro slot unit index projection unitEdge projectionEdge
  obtain ⟨_, coordinate, coordinatePair, coordinateUnit⟩ := (sliceSpec slot unit).mp unitEdge
  exact coordinateFamily_eigenvector E model field actionCart actionMap actionSpec zeroIn zeroGraph zeroValues
    unitInj unitValues subsetValues familyValues projectionEdge coordinatePair coordinateUnit

/-- Under the encoded fixed-field basis hypothesis, every character has an
independent slot-indexed family of nonzero common eigenvectors on the same
internally constructed product with a basis. -/
theorem exists_productCharacterEigenfamilies (model : Models E ZF)
    {characters slots domain indices scalars scalarSquare add mul zero one : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : InternalFixedFieldBasis.BasesForField E scalars scalarSquare add mul zero one)
    (coordinateProduct : Realize E ![domain, characters, slots] (cartesian 0 1 2)) :
    ∃ vectors square addOp z product action alphabet foldOp w basis family zeroVector,
      InternalFunctionVectorSpace.VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      InternalLinearBasis.BasisSpec E w scalars vectors basis zero z alphabet foldOp ∧ zeroVector = z ∧
      Realize E ![family, indices] (functionOn 0 1) ∧
      (∀ index projection, EdgeSpec E family index projection →
        LinearMapSpec E scalars vectors addOp action projection) ∧
      ∀ character, E character characters → ∃ slice image,
        Realize E ![slice, slots, vectors] (injection 0 1 2) ∧
        Independent E w scalars vectors image zero zeroVector alphabet foldOp ∧
        (∀ unit, E unit image ↔ ∃ slot, E slot slots ∧ EdgeSpec E slice slot unit) ∧
        ∀ slot unit index projection, EdgeSpec E slice slot unit → EdgeSpec E family index projection →
          ∃ result oneResult zeroResult, EdgeSpec E projection unit result ∧
            StepValue E action one unit oneResult ∧ StepValue E action zero unit zeroResult ∧
            unit ≠ zeroVector ∧ (E index character → result = oneResult) ∧
            (¬ E index character → result = zeroResult) := by
  obtain ⟨vectors, square, addOp, z, product, action, alphabet, foldProduct, foldOp, w, basis, subsets, family,
    zeroVector, units, space, full, addSpec, actionSpec, omegaW, setup, hb, familyGraph, subsetValues,
    familyValues, linear, zeroIn, sameZero, zeroValues, unitInj, unitValues⟩ :=
      exists_characterProductWithUnits E model (domain := domain) (indices := indices) field bases
  have zeroGraph := ((realize_mapsTo E ![zeroVector, domain, scalars] 0 1 2).mp ((full zeroVector).mp zeroIn)).1
  refine ⟨vectors, square, addOp, z, product, action, alphabet, foldOp, w, basis, family, zeroVector,
    space, full, hb, sameZero, familyGraph, linear, ?_⟩
  intro character characterIn
  exact exists_characterEigenfamily E model omegaW field coordinateProduct characterIn full space.productCart
    space.actionMap addSpec actionSpec setup zeroIn zeroGraph zeroValues unitInj unitValues subsetValues familyValues

end OAI.PartitionConsistency.InternalCharacterSlice
