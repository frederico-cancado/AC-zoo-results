import InternalBasisSpanSupport
import InternalBasisCoordinateAddition
import InternalBasisMaskLinearHelpers
import InternalProjectedEigenCompression

/-! Splitting a supported vector by complementary basis-coordinate masks. -/

namespace OAI.PartitionConsistency.InternalBasisMaskSplit

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalLinearSpan InternalBasisSpanSupport InternalBasisCoordinateAddition InternalBasisMaskLinearHelpers

variable {M : Type*} (E : M → M → Prop)

/-- The masks of a supported vector on a selected set and on the complement
within its support sum to the vector, and the omitted mask is spanned by the
complement. -/
theorem basisMasks_split_supported_vector (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap original originalGraph support
      selected outside projection remainderProjection : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ s, Realize E ![s] finiteFormula ∧ SupportSpec E basis scalarZero g s)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (projectionLinear : LinearMapSpec E scalars vectors add action projection)
    (projectionLaw : ∀ v result originalCoeffs masked, EdgeSpec E projection v result →
      EdgeSpec E coefficientMap v originalCoeffs → EdgeSpec E coefficientMap result masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b selected ∧ EdgeSpec E originalCoeffs b a) ∨ (¬ E b selected ∧ a = scalarZero)))
    (remainderLinear : LinearMapSpec E scalars vectors add action remainderProjection)
    (remainderLaw : ∀ v result originalCoeffs masked, EdgeSpec E remainderProjection v result →
      EdgeSpec E coefficientMap v originalCoeffs → EdgeSpec E coefficientMap result masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b outside ∧ EdgeSpec E originalCoeffs b a) ∨ (¬ E b outside ∧ a = scalarZero)))
    (originalIn : E original vectors) (originalEdge : EdgeSpec E coefficientMap original originalGraph)
    (supportSpec : SupportSpec E basis scalarZero originalGraph support)
    (outsideSpec : ∀ b, E b outside ↔ E b support ∧ ¬ E b selected) :
    ∃ projected projectedGraph remainder remainderGraph,
      E projected vectors ∧ E remainder vectors ∧ EdgeSpec E projection original projected ∧
      EdgeSpec E coefficientMap projected projectedGraph ∧ EdgeSpec E remainderProjection original remainder ∧
      EdgeSpec E coefficientMap remainder remainderGraph ∧ StepValue E add projected remainder original ∧
      Spanned E w scalars vectors outside zero alphabet eval remainder := by
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have coeffValues := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2
  have pInfo := (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionLinear.1
  have qInfo := (realize_mapsTo E ![remainderProjection, vectors, vectors] 0 1 2).mp remainderLinear.1
  obtain ⟨projected, pEdge, _⟩ := ((realize_functionOn E ![projection, vectors] 0 1).mp pInfo.1).2 original originalIn
  obtain ⟨remainder, qEdge, _⟩ := ((realize_functionOn E ![remainderProjection, vectors] 0 1).mp qInfo.1).2 original originalIn
  have projectedIn := pInfo.2 original projected originalIn pEdge
  have remainderIn := qInfo.2 original remainder originalIn qEdge
  obtain ⟨projectedGraph, pgEdge, _⟩ := coeffValues projected projectedIn
  obtain ⟨remainderGraph, rgEdge, _⟩ := coeffValues remainder remainderIn
  have pLaw := projectionLaw original projected originalGraph projectedGraph pEdge originalEdge pgEdge
  have qLaw := remainderLaw original remainder originalGraph remainderGraph qEdge originalEdge rgEdge
  have graphMap (v g : M) (vIn : E v vectors) (edge : EdgeSpec E coefficientMap v g) :
      Realize E ![g, basis, scalars] (mapsTo 0 1 2) := ((finiteSpec g).mp (coeffInfo.2 v g vIn edge)).1
  have originalMap := graphMap original originalGraph originalIn originalEdge
  have projectedMap := graphMap projected projectedGraph projectedIn pgEdge
  have remainderMap := graphMap remainder remainderGraph remainderIn rgEdge
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨sum, ⟨sumIn, sumStep⟩, _⟩ := existsUnique_stepValue E model addCart space.additiveGroup.2.2.1 projectedIn remainderIn
  obtain ⟨sumGraph, sumEdge, _⟩ := coeffValues sum sumIn
  have sumMap := graphMap sum sumGraph sumIn sumEdge
  have originalGraphSpec := ((coeffSpec original originalGraph).mp originalEdge).2
  have projectedGraphSpec := ((coeffSpec projected projectedGraph).mp pgEdge).2
  have remainderGraphSpec := ((coeffSpec remainder remainderGraph).mp rgEdge).2
  have sumGraphSpec := ((coeffSpec sum sumGraph).mp sumEdge).2
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have sumEquals : sum = original := by
    apply vectors_eq_of_coordinate_values E model omegaSpec field space setup basisSpec.1 sumGraphSpec originalGraphSpec sumMap originalMap
    intro b c a bIn cEdge aEdge
    obtain ⟨p, pCoeff, _⟩ := ((realize_functionOn E ![projectedGraph, basis] 0 1).mp
      ((realize_mapsTo E ![projectedGraph, basis, scalars] 0 1 2).mp projectedMap).1).2 b bIn
    obtain ⟨q, qCoeff, _⟩ := ((realize_functionOn E ![remainderGraph, basis] 0 1).mp
      ((realize_mapsTo E ![remainderGraph, basis, scalars] 0 1 2).mp remainderMap).1).2 b bIn
    have aIn := ((realize_mapsTo E ![originalGraph, basis, scalars] 0 1 2).mp originalMap).2 b a bIn aEdge
    have pIn := ((realize_mapsTo E ![projectedGraph, basis, scalars] 0 1 2).mp projectedMap).2 b p bIn pCoeff
    have qIn := ((realize_mapsTo E ![remainderGraph, basis, scalars] 0 1 2).mp remainderMap).2 b q bIn qCoeff
    have cIn := ((realize_mapsTo E ![sumGraph, basis, scalars] 0 1 2).mp sumMap).2 b c bIn cEdge
    have scalarStep := basisCoefficientGraph_add E model omegaSpec field space setup basisSpec projectedGraphSpec
      remainderGraphSpec sumGraphSpec sumStep bIn pCoeff qCoeff cEdge
    have pValue := mask_coordinate_value E originalMap pLaw bIn aEdge pCoeff
    have qValue := mask_coordinate_value E originalMap qLaw bIn aEdge qCoeff
    have expected : StepValue E scalarAdd p q a := by
      by_cases selectedB : E b selected
      · have outsideB : ¬ E b outside := fun h => ((outsideSpec b).mp h).2 selectedB
        have eqP := pValue.1 selectedB
        have eqQ := qValue.2 outsideB
        subst p
        subst q
        exact (scalarGroup.2.2.2.2.1 a aIn).2
      · have eqP := pValue.2 selectedB
        subst p
        by_cases supportB : E b support
        · have outsideB := (outsideSpec b).mpr ⟨supportB, selectedB⟩
          have eqQ := qValue.1 outsideB
          subst q
          exact (scalarGroup.2.2.2.2.1 a aIn).1
        · have outsideB : ¬ E b outside := fun h => supportB ((outsideSpec b).mp h).1
          have eqQ := qValue.2 outsideB
          have eqA : a = scalarZero := by
            by_contra ne
            exact supportB ((supportSpec b).mpr ⟨bIn, a, aEdge, ne⟩)
          subst q
          subst a
          exact (scalarGroup.2.2.2.2.1 scalarZero scalarGroup.1).1
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 pIn qIn
    exact (unique c ⟨cIn, scalarStep⟩).trans (unique a ⟨aIn, expected⟩).symm
  have remainderGraphIn := coeffInfo.2 remainder remainderGraph remainderIn rgEdge
  obtain ⟨_, remainderSupport, remainderFinite, remainderSupportSpec⟩ := (finiteSpec remainderGraph).mp remainderGraphIn
  have remainderSupportSub (b : M) (bSupport : E b remainderSupport) : E b outside := by
    obtain ⟨bIn, a, edge, ne⟩ := (remainderSupportSpec b).mp bSupport
    rcases ((qLaw b a).mp edge).2 with ⟨inOutside, _⟩ | ⟨_, eq⟩
    · exact inOutside
    · exact (ne eq).elim
  have remainderSpan := basisSupported_spanned E model omegaSpec field space setup basisSpec.1 remainderGraphSpec
    remainderMap remainderFinite remainderSupportSpec remainderSupportSub
  exact ⟨projected, projectedGraph, remainder, remainderGraph, projectedIn, remainderIn, pEdge, pgEdge, qEdge, rgEdge,
    sumEquals ▸ sumStep, remainderSpan⟩

#print axioms basisMasks_split_supported_vector

end OAI.PartitionConsistency.InternalBasisMaskSplit
