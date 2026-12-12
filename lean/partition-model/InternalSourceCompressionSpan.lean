import InternalProjectedEigenCompression
import InternalLinearMapComposition

/-! Source-style compression using a spanned omitted part. -/

namespace OAI.PartitionConsistency.InternalSourceCompressionSpan

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalProjectionLinearity InternalCompressedCharacters InternalLinearSpan
open InternalLinearSpanAnnihilation InternalLinearMapComposition InternalProjectedEigenCompression

variable {M : Type*} (E : M → M → Prop)

/-- A coordinate mask of a joint eigenvector is a compressed-character
witness when the omitted part lies in a span killed by every projected
operator. The no-incoming-edge-to-kernel step is expressed by `kills`. -/
theorem compressedCharacter_of_spanned_omission (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap projection d character
      original originalGraph projected projectedGraph remainder generating : M}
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
    (projectionLaw : ∀ vector output originalCoeffs masked, EdgeSpec E projection vector output →
      EdgeSpec E coefficientMap vector originalCoeffs → EdgeSpec E coefficientMap output masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b d ∧ EdgeSpec E originalCoeffs b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (originalIn : E original vectors) (originalEdge : EdgeSpec E coefficientMap original originalGraph)
    (projectedIn : E projected vectors) (projectedEdge : EdgeSpec E coefficientMap projected projectedGraph)
    (projectionEdge : EdgeSpec E projection original projected)
    (remainderIn : E remainder vectors) (sum : StepValue E add projected remainder original)
    (remainderSpan : Spanned E w scalars vectors generating zero alphabet eval remainder)
    (generatingSub : ∀ b, E b generating → E b vectors)
    (selectedNonzero : ∃ b a, E b basis ∧ E b d ∧ EdgeSpec E originalGraph b a ∧ a ≠ scalarZero)
    (eigen : ∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op original output →
      (E i character → output = original) ∧ (¬ E i character → output = zero))
    (kills : ∀ i op b, E i indices → EdgeSpec E family i op → E b generating →
      ∀ out, EdgeSpec E op b out → EdgeSpec E projection out zero) :
    CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  have maskLaw := projectionLaw original projected originalGraph projectedGraph projectionEdge originalEdge projectedEdge
  obtain ⟨b, a, bIn, bSelected, coeff, nonzero⟩ := selectedNonzero
  have projectedNonzero := maskedVector_nonzero_of_coefficient E model omegaSpec field space setup basisSpec coeffSpec
    projectedEdge maskLaw bIn bSelected coeff nonzero
  apply compressedCharacter_of_projectedEigenvector E model omegaSpec field space setup basisSpec finiteSpec coeffMap
    coeffSpec familyLinear originalIn originalEdge projectedIn projectedNonzero projectedEdge maskLaw eigen
  intro i op maskedOut refOut maskedOutGraph refOutGraph b a c hi opEdge maskedOutEdge refOutEdge
    maskedGraphEdge refGraphEdge bSelected maskedCoeff refCoeff
  have opLinear := familyLinear i op hi opEdge
  obtain ⟨composed, composedLinear, composedSpec⟩ := exists_composedLinearMap E model space opLinear projectionLinear
  have composedKills (generator : M) (inGenerating : E generator generating) : EdgeSpec E composed generator zero := by
    have generatorIn := generatingSub generator inGenerating
    have opInfo := (realize_mapsTo E ![op, vectors, vectors] 0 1 2).mp opLinear.1
    obtain ⟨out, outEdge, _⟩ := ((realize_functionOn E ![op, vectors] 0 1).mp opInfo.1).2 generator generatorIn
    exact (composedSpec generator zero).mpr ⟨generatorIn, out, outEdge, kills i op generator hi opEdge inGenerating out outEdge⟩
  have maskedOutIn := ((coeffSpec maskedOut maskedOutGraph).mp maskedGraphEdge).1
  have refOutIn := ((coeffSpec refOut refOutGraph).mp refGraphEdge).1
  have projectionInfo := (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionLinear.1
  obtain ⟨maskedProjection, maskedProjectionEdge, _⟩ :=
    ((realize_functionOn E ![projection, vectors] 0 1).mp projectionInfo.1).2 maskedOut maskedOutIn
  obtain ⟨refProjection, refProjectionEdge, _⟩ :=
    ((realize_functionOn E ![projection, vectors] 0 1).mp projectionInfo.1).2 refOut refOutIn
  have maskedComposed := (composedSpec projected maskedProjection).mpr ⟨projectedIn, maskedOut, maskedOutEdge, maskedProjectionEdge⟩
  have refComposed := (composedSpec original refProjection).mpr ⟨originalIn, refOut, refOutEdge, refProjectionEdge⟩
  have same := linearMap_agrees_on_spanned_difference E model omegaSpec field space setup composedLinear composedKills
    projectedIn remainderIn sum remainderSpan refComposed maskedComposed
  subst refProjection
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have graphIn := coeffInfo.2 maskedOut maskedOutGraph maskedOutIn maskedGraphEdge
  have graphMap := ((finiteSpec maskedOutGraph).mp graphIn).1
  have bInBasis := edge_mem_domain E ((realize_mapsTo E ![maskedOutGraph, basis, scalars] 0 1 2).mp graphMap).1 maskedCoeff
  exact selectedCoefficients_eq_of_projection_equality E projectionLinear finiteSpec coeffMap projectionLaw
    maskedOutIn maskedGraphEdge refGraphEdge maskedProjectionEdge refProjectionEdge bInBasis bSelected maskedCoeff refCoeff

#print axioms compressedCharacter_of_spanned_omission

end OAI.PartitionConsistency.InternalSourceCompressionSpan
