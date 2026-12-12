import InternalCompressedCharacters
import InternalBasisMaskLinearHelpers
import InternalBasisCoefficientGraph
import InternalLinearSpanAnnihilation

/-! Transferring joint eigenvalues through a coordinate projection. -/

namespace OAI.PartitionConsistency.InternalProjectedEigenCompression

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalBasisCoefficientGraph InternalCombinationCodeUnique InternalBasisMaskLinearHelpers
open InternalProjectionLinearity InternalCompressedCharacters

variable {M : Type*} (E : M → M → Prop)

/-- Every coefficient of a represented zero vector is zero. -/
theorem zeroVector_coefficient_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval graph b a : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (graphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval zero graph)
    (edge : EdgeSpec E graph b a) : a = scalarZero := by
  obtain ⟨code, graphCombination, fold⟩ := graphSpec
  obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩ := graphCombination
  have combination : Combination E w scalars basis alphabet code coefficients :=
    ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩
  have tagsMap := ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  exact (basis_fold_zero_iff_coefficientAssignment_zero E model omegaSpec field space setup basisSpec
    combination fold coeffMap tagsMap assignment).mp rfl b a edge

/-- A coordinate mask remains nonzero when it retains a nonzero coefficient. -/
theorem maskedVector_nonzero_of_coefficient (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval coefficientMap d projected projectedGraph originalGraph b a : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (projectedEdge : EdgeSpec E coefficientMap projected projectedGraph)
    (maskLaw : ∀ b a, EdgeSpec E projectedGraph b a ↔ E b basis ∧
      ((E b d ∧ EdgeSpec E originalGraph b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (bIn : E b basis) (bSelected : E b d) (originalCoeff : EdgeSpec E originalGraph b a)
    (nonzeroCoeff : a ≠ scalarZero) : projected ≠ zero := by
  intro zeroEq
  have projectedCoeff := (maskLaw b a).mpr ⟨bIn, .inl ⟨bSelected, originalCoeff⟩⟩
  subst projected
  exact nonzeroCoeff (zeroVector_coefficient_zero E model omegaSpec field space setup basisSpec
    ((coeffSpec zero projectedGraph).mp projectedEdge).2 projectedCoeff)

#print axioms maskedVector_nonzero_of_coefficient

/-- A basis-coordinate mask kills any vector whose finite support is
disjoint from the selected coordinates. -/
theorem mask_kills_of_disjoint_support (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap projection d vector vectorGraph support output : M}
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
    (projectionLinear : LinearMapSpec E scalars vectors add action projection)
    (projectionLaw : ∀ v result original masked, EdgeSpec E projection v result →
      EdgeSpec E coefficientMap v original → EdgeSpec E coefficientMap result masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b d ∧ EdgeSpec E original b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (vectorIn : E vector vectors) (vectorEdge : EdgeSpec E coefficientMap vector vectorGraph)
    (supportSpec : SupportSpec E basis scalarZero vectorGraph support)
    (disjoint : ∀ b, E b support → ¬ E b d)
    (projectionEdge : EdgeSpec E projection vector output) : output = zero := by
  have pInfo := (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionLinear.1
  have outputIn := pInfo.2 vector output vectorIn projectionEdge
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have coeffValues := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2
  obtain ⟨outputGraph, outputEdge, _⟩ := coeffValues output outputIn
  obtain ⟨zeroGraph, zeroEdge, _⟩ := coeffValues zero space.additiveGroup.1
  have outputMap := ((finiteSpec outputGraph).mp (coeffInfo.2 output outputGraph outputIn outputEdge)).1
  have zeroMap := ((finiteSpec zeroGraph).mp (coeffInfo.2 zero zeroGraph space.additiveGroup.1 zeroEdge)).1
  have law := projectionLaw vector output vectorGraph outputGraph projectionEdge vectorEdge outputEdge
  apply vectors_eq_of_coordinate_values E model omegaSpec field space setup basisSpec.1
    ((coeffSpec output outputGraph).mp outputEdge).2 ((coeffSpec zero zeroGraph).mp zeroEdge).2 outputMap zeroMap
  intro b a c bIn outCoeff zeroCoeff
  have zeroC := zeroVector_coefficient_zero E model omegaSpec field space setup basisSpec
    ((coeffSpec zero zeroGraph).mp zeroEdge).2 zeroCoeff
  have zeroA : a = scalarZero := by
    rcases ((law b a).mp outCoeff).2 with ⟨selected, originalCoeff⟩ | ⟨_, equal⟩
    · by_contra ne
      have inSupport := (supportSpec b).mpr ⟨bIn, a, originalCoeff, ne⟩
      exact disjoint b inSupport selected
    · exact equal
  exact zeroA.trans zeroC.symm

#print axioms mask_kills_of_disjoint_support

/-- Equal masked outputs have equal coordinates on the selected basis set. -/
theorem selectedCoefficients_eq_of_projection_equality
    {scalars scalarZero vectors add action basis finiteSpace coefficientMap
      projection d x y result graphX graphY b a c : M}
    (linear : LinearMapSpec E scalars vectors add action projection)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (maskLaw : ∀ vector output original masked, EdgeSpec E projection vector output →
      EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap output masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b d ∧ EdgeSpec E original b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (xIn : E x vectors) (xGraph : EdgeSpec E coefficientMap x graphX)
    (yGraph : EdgeSpec E coefficientMap y graphY)
    (projectX : EdgeSpec E projection x result) (projectY : EdgeSpec E projection y result)
    (bIn : E b basis) (bSelected : E b d) (xValue : EdgeSpec E graphX b a) (yValue : EdgeSpec E graphY b c) : a = c := by
  have pInfo := (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp linear.1
  have resultIn := pInfo.2 x result xIn projectX
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  obtain ⟨masked, maskedEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 result resultIn
  have maskedIn := coeffInfo.2 result masked resultIn maskedEdge
  have maskedMap := ((finiteSpec masked).mp maskedIn).1
  have edgeA := (maskLaw x result graphX masked projectX xGraph maskedEdge b a).mpr
    ⟨bIn, .inl ⟨bSelected, xValue⟩⟩
  have edgeC := (maskLaw y result graphY masked projectY yGraph maskedEdge b c).mpr
    ⟨bIn, .inl ⟨bSelected, yValue⟩⟩
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![masked, basis] 0 1).mp
    ((realize_mapsTo E ![masked, basis, scalars] 0 1 2).mp maskedMap).1).2 b bIn
  exact (unique a edgeA).trans (unique c edgeC).symm

#print axioms selectedCoefficients_eq_of_projection_equality

/-- A nonzero coordinate mask of a joint eigenvector witnesses the compressed
character whenever the projected and original operator outputs agree on the
selected coordinates. -/
theorem compressedCharacter_of_projectedEigenvector (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap d character
      original originalGraph projected projectedGraph : M}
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
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (originalIn : E original vectors) (originalEdge : EdgeSpec E coefficientMap original originalGraph)
    (projectedIn : E projected vectors) (projectedNonzero : projected ≠ zero)
    (projectedEdge : EdgeSpec E coefficientMap projected projectedGraph)
    (maskLaw : ∀ b a, EdgeSpec E projectedGraph b a ↔ E b basis ∧
      ((E b d ∧ EdgeSpec E originalGraph b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (eigen : ∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op original output →
      (E i character → output = original) ∧ (¬ E i character → output = zero))
    (transfer : ∀ i op maskedOut refOut maskedOutGraph refOutGraph b a c,
      E i indices → EdgeSpec E family i op → EdgeSpec E op projected maskedOut → EdgeSpec E op original refOut →
      EdgeSpec E coefficientMap maskedOut maskedOutGraph → EdgeSpec E coefficientMap refOut refOutGraph →
      E b d → EdgeSpec E maskedOutGraph b a → EdgeSpec E refOutGraph b c → a = c) :
    CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have coeffValues := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2
  have originalGraphIn := coeffInfo.2 original originalGraph originalIn originalEdge
  have originalMap := ((finiteSpec originalGraph).mp originalGraphIn).1
  have projectedGraphIn := coeffInfo.2 projected projectedGraph projectedIn projectedEdge
  have projectedMap := ((finiteSpec projectedGraph).mp projectedGraphIn).1
  refine ⟨projected, projectedGraph, projectedIn, projectedNonzero, projectedEdge, ?_, ?_⟩
  · intro b a bIn edge ne
    rcases ((maskLaw b a).mp edge).2 with ⟨inD, _⟩ | ⟨_, eq⟩
    · exact inD
    · exact (ne eq).elim
  · intro i op maskedOut maskedOutGraph b a t hi opEdge maskedOutEdge maskedGraphEdge bInD projectedCoeff maskedCoeff
    have bIn : E b basis := edge_mem_domain E ((realize_mapsTo E ![projectedGraph, basis, scalars] 0 1 2).mp projectedMap).1 projectedCoeff
    obtain ⟨originalCoeff, originalCoeffEdge, _⟩ :=
      ((realize_functionOn E ![originalGraph, basis] 0 1).mp
        ((realize_mapsTo E ![originalGraph, basis, scalars] 0 1 2).mp originalMap).1).2 b bIn
    have maskedEq := (mask_coordinate_value E originalMap maskLaw bIn originalCoeffEdge projectedCoeff).1 bInD
    have opMap := (realize_mapsTo E ![op, vectors, vectors] 0 1 2).mp (familyLinear i op hi opEdge).1
    obtain ⟨refOut, refOutEdge, _⟩ := ((realize_functionOn E ![op, vectors] 0 1).mp opMap.1).2 original originalIn
    have refOutIn := opMap.2 original refOut originalIn refOutEdge
    obtain ⟨refGraph, refGraphEdge, _⟩ := coeffValues refOut refOutIn
    have refGraphIn := coeffInfo.2 refOut refGraph refOutIn refGraphEdge
    have refMap := ((finiteSpec refGraph).mp refGraphIn).1
    obtain ⟨refCoeff, refCoeffEdge, _⟩ := ((realize_functionOn E ![refGraph, basis] 0 1).mp
      ((realize_mapsTo E ![refGraph, basis, scalars] 0 1 2).mp refMap).1).2 b bIn
    have transferred := transfer i op maskedOut refOut maskedOutGraph refGraph b t refCoeff hi opEdge maskedOutEdge
      refOutEdge maskedGraphEdge refGraphEdge bInD maskedCoeff refCoeffEdge
    constructor
    · intro bit
      have refEq := (eigen i op refOut hi opEdge refOutEdge).1 bit
      subst refOut
      obtain ⟨_, _, unique⟩ := coeffValues original originalIn
      have graphEq := (unique refGraph refGraphEdge).trans (unique originalGraph originalEdge).symm
      subst refGraph
      obtain ⟨_, _, uniqueCoeff⟩ := ((realize_functionOn E ![originalGraph, basis] 0 1).mp
        ((realize_mapsTo E ![originalGraph, basis, scalars] 0 1 2).mp originalMap).1).2 b bIn
      have refEqCoeff := (uniqueCoeff refCoeff refCoeffEdge).trans (uniqueCoeff originalCoeff originalCoeffEdge).symm
      exact transferred.trans (refEqCoeff.trans maskedEq.symm)
    · intro bit
      have refEq := (eigen i op refOut hi opEdge refOutEdge).2 bit
      subst refOut
      exact transferred.trans (zeroVector_coefficient_zero E model omegaSpec field space setup basisSpec
        ((coeffSpec zero refGraph).mp refGraphEdge).2 refCoeffEdge)

#print axioms zeroVector_coefficient_zero
#print axioms compressedCharacter_of_projectedEigenvector

end OAI.PartitionConsistency.InternalProjectedEigenCompression
