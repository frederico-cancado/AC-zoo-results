import InternalCharacterSlice
import InternalBasisReachability

/-! Character eigenfamilies and their basis-transition reachability system. -/

namespace OAI.PartitionConsistency.InternalCharacterReachability

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalFields InternalFunctionVectorSpace InternalFunctionSpaces
open InternalIndependentSubsets InternalCoordinateFamily InternalProjectionLinearity InternalCharacterSlice
open InternalBasisCoordinates InternalBasisReachability InternalPointReachabilitySystem

variable {M : Type*} (E : M → M → Prop)

/-- The fixed-field basis hypothesis gives one product carrying the character
projections, their independent eigenfamilies, and the corresponding finite
basis-transition reachability system. -/
theorem exists_characterProductReachability (model : Models E ZF)
    {characters slots domain indices scalars scalarSquare add mul zero one : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : InternalFixedFieldBasis.BasesForField E scalars scalarSquare add mul zero one)
    (coordinateProduct : Realize E ![domain, characters, slots] (cartesian 0 1 2)) :
    ∃ vectors square addOp z product action alphabet foldProduct foldOp w basis family coefficientMap supports pairSpace transitions,
      VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      Realize E ![w] (omega 0) ∧ CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp ∧
      BasisSpec E w scalars vectors basis zero z alphabet foldOp ∧
      Realize E ![family, indices] (functionOn 0 1) ∧
      (∀ index projection, EdgeSpec E family index projection → LinearMapSpec E scalars vectors addOp action projection) ∧
      Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
      Realize E ![supports, vectors] (functionOn 0 1) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis zero z alphabet foldOp vector graph) ∧
      (∀ vector support, EdgeSpec E supports vector support ↔ E vector vectors ∧ ∃ graph,
        EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis zero graph support) ∧
      Realize E ![pairSpace, indices, basis] (cartesian 0 1 2) ∧
      Realize E ![transitions, pairSpace] (functionOn 0 1) ∧
      (∀ pair support, EdgeSpec E transitions pair support ↔ E pair pairSpace ∧ ∃ i b op vector,
        OrderedPairSpec E pair i b ∧ EdgeSpec E family i op ∧ EdgeSpec E op b vector ∧ EdgeSpec E supports vector support) ∧
      Nonempty (PointReachabilitySystem E w indices basis transitions) ∧
      ∀ character, E character characters → ∃ slice image,
        Realize E ![slice, slots, vectors] (injection 0 1 2) ∧
        Independent E w scalars vectors image zero z alphabet foldOp ∧
        (∀ unit, E unit image ↔ ∃ slot, E slot slots ∧ EdgeSpec E slice slot unit) ∧
        ∀ slot unit index projection, EdgeSpec E slice slot unit → EdgeSpec E family index projection →
          ∃ result oneResult zeroResult, EdgeSpec E projection unit result ∧
            StepValue E action one unit oneResult ∧ StepValue E action zero unit zeroResult ∧
            unit ≠ z ∧ (E index character → result = oneResult) ∧
            (¬ E index character → result = zeroResult) := by
  obtain ⟨vectors, square, addOp, z, product, action, alphabet, foldProduct, foldOp, w, basis, subsets, family,
    zeroVector, units, space, full, addSpec, actionSpec, omegaW, setup, hb, familyGraph, subsetValues,
    familyValues, linear, zeroIn, sameZero, zeroValues, unitInj, unitValues⟩ :=
      exists_characterProductWithUnits E model (domain := domain) (indices := indices) field bases
  have opMap (i op : M) (edge : EdgeSpec E family i op) : Realize E ![op, vectors, vectors] (mapsTo 0 1 2) := by
    obtain ⟨_, selected, _, maps, _⟩ := (familyValues i op).mp edge
    exact maps
  obtain ⟨coefficientMap, supports, pairSpace, transitions, coeffOn, supportOn, coeffEdges, supportEdges,
    pairCart, transitionsOn, transitionsEdges, _, reach⟩ :=
      exists_basisReachability E model omegaW field space setup hb familyGraph opMap
  have zeroGraph := ((realize_mapsTo E ![zeroVector, domain, scalars] 0 1 2).mp ((full zeroVector).mp zeroIn)).1
  refine ⟨vectors, square, addOp, z, product, action, alphabet, foldProduct, foldOp, w, basis, family,
    coefficientMap, supports, pairSpace, transitions, space, full, omegaW, setup, hb, familyGraph, linear,
    coeffOn, supportOn, coeffEdges, supportEdges, pairCart, transitionsOn, transitionsEdges, reach, ?_⟩
  intro character characterIn
  have result := exists_characterEigenfamily E model omegaW field coordinateProduct characterIn full space.productCart
    space.actionMap addSpec actionSpec setup zeroIn zeroGraph zeroValues unitInj unitValues subsetValues familyValues
  exact sameZero ▸ result

#print axioms exists_characterProductReachability

end OAI.PartitionConsistency.InternalCharacterReachability
