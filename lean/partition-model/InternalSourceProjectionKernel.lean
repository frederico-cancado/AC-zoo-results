import InternalSourceCompressionSpan

/-! No incoming support edges force projected operators to kill omitted generators. -/

namespace OAI.PartitionConsistency.InternalSourceProjectionKernel

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalProjectedEigenCompression InternalLinearSpan InternalSourceCompressionSpan InternalCompressedCharacters

variable {M : Type*} (E : M → M → Prop)

/-- If nonzero coordinates of an operator image give graph edges, and no
edge enters the selected set from the omitted generators, the selected
coordinate projection kills every omitted generator image. -/
theorem projected_operator_kills_omitted (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap projection d generating supports edges : M}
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
    (projectionLaw : ∀ vector output original masked, EdgeSpec E projection vector output →
      EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap output masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b d ∧ EdgeSpec E original b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (generatingSub : ∀ b, E b generating → E b vectors)
    (supportsOn : Realize E ![supports, vectors] (functionOn 0 1))
    (supportsSpec : ∀ vector support, EdgeSpec E supports vector support ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph support)
    (edgeOfSupport : ∀ i op b out support c, E i indices → EdgeSpec E family i op → E b generating →
      EdgeSpec E op b out → EdgeSpec E supports out support → E c support → E c d → EdgeSpec E edges b c)
    (noIncoming : ∀ b c, E b generating → E c d → ¬ EdgeSpec E edges b c) :
    ∀ i op b, E i indices → EdgeSpec E family i op → E b generating →
      ∀ out, EdgeSpec E op b out → EdgeSpec E projection out zero := by
  intro i op b hi opEdge bIn out opOutput
  have bVector := generatingSub b bIn
  have opInfo := (realize_mapsTo E ![op, vectors, vectors] 0 1 2).mp (familyLinear i op hi opEdge).1
  have outIn := opInfo.2 b out bVector opOutput
  obtain ⟨support, supportEdge, _⟩ := ((realize_functionOn E ![supports, vectors] 0 1).mp supportsOn).2 out outIn
  obtain ⟨_, graph, graphEdge, supportSpec⟩ := (supportsSpec out support).mp supportEdge
  have disjoint (c : M) (cIn : E c support) : ¬ E c d := by
    intro cSelected
    exact noIncoming b c bIn cSelected (edgeOfSupport i op b out support c hi opEdge bIn opOutput supportEdge cIn cSelected)
  have projectionInfo := (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionLinear.1
  obtain ⟨result, resultEdge, _⟩ := ((realize_functionOn E ![projection, vectors] 0 1).mp projectionInfo.1).2 out outIn
  have resultZero := mask_kills_of_disjoint_support E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    projectionLinear projectionLaw outIn graphEdge supportSpec disjoint resultEdge
  exact resultZero ▸ resultEdge

theorem compressedCharacter_of_noIncoming_with_spanned_omission (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap projection d character
      original originalGraph projected projectedGraph remainder generating supports edges : M}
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
    (supportsOn : Realize E ![supports, vectors] (functionOn 0 1))
    (supportsSpec : ∀ vector support, EdgeSpec E supports vector support ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph support)
    (edgeOfSupport : ∀ i op b out support c, E i indices → EdgeSpec E family i op → E b generating →
      EdgeSpec E op b out → EdgeSpec E supports out support → E c support → E c d → EdgeSpec E edges b c)
    (noIncoming : ∀ b c, E b generating → E c d → ¬ EdgeSpec E edges b c) :
    CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  have kills := projected_operator_kills_omitted E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    projectionLinear projectionLaw familyLinear generatingSub supportsOn supportsSpec edgeOfSupport noIncoming
  exact compressedCharacter_of_spanned_omission E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    projectionLinear projectionLaw familyLinear originalIn originalEdge projectedIn projectedEdge projectionEdge
    remainderIn sum remainderSpan generatingSub selectedNonzero eigen kills

#print axioms compressedCharacter_of_noIncoming_with_spanned_omission

#print axioms projected_operator_kills_omitted

end OAI.PartitionConsistency.InternalSourceProjectionKernel
