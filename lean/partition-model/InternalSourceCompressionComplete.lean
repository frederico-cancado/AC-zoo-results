import InternalBasisMaskSplit
import InternalBasisLinearProjection
import InternalSourceProjectionKernel

/-! Source-component compression with the omitted part constructed internally. -/

namespace OAI.PartitionConsistency.InternalSourceCompressionComplete

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalBasisLinearProjection InternalPointwiseOperations InternalBasisMaskSplit
open InternalSourceProjectionKernel InternalCompressedCharacters InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

/-- A nonempty selected part of an eigenvector's basis support yields its
compressed character when no support edge enters that part from the omitted
support. Both coordinate masks and the omitted finite-span remainder are
constructed inside the model. -/
theorem compressedCharacter_of_noIncoming (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap supports edges
      original originalGraph support selected character : M}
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
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (originalIn : E original vectors) (originalEdge : EdgeSpec E coefficientMap original originalGraph)
    (supportSpec : SupportSpec E basis scalarZero originalGraph support)
    (selectedSub : ∀ b, E b selected → E b support) (selectedHas : ∃ b, E b selected)
    (eigen : ∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op original output →
      (E i character → output = original) ∧ (¬ E i character → output = zero))
    (supportsOn : Realize E ![supports, vectors] (functionOn 0 1))
    (supportsSpec : ∀ vector s, EdgeSpec E supports vector s ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph s)
    (edgeOfSupport : ∀ i op b out s c, E i indices → EdgeSpec E family i op →
      E b support → ¬ E b selected → EdgeSpec E op b out → EdgeSpec E supports out s →
      E c s → E c selected → EdgeSpec E edges b c)
    (noIncoming : ∀ b c, E b support → ¬ E b selected → E c selected → ¬ EdgeSpec E edges b c) :
    CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap selected character := by
  let outsideFormula : Formula 2 := (Formula.mem 1 0).neg
  obtain ⟨outside, outsideRaw⟩ := (realize_separation E outsideFormula).mp
    (model _ (IsZFAxiom.separation outsideFormula)) ![selected] support
  have outsideSpec (b : M) : E b outside ↔ E b support ∧ ¬ E b selected := by
    simpa [outsideFormula, Realize] using outsideRaw b
  have coeffOn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap).1
  obtain ⟨_, pCoeff, projection, _, pInj, pCoeffSpec, projectionLinear, projectionLaw, _⟩ :=
    exists_basisLinearProjection E model omegaSpec field space setup basisSpec (selected := selected)
  have pOn := ((realize_mapsTo E ![pCoeff, vectors, _] 0 1 2).mp
    ((realize_injection E ![pCoeff, vectors, _] 0 1 2).mp pInj).1).1
  have pSame : pCoeff = coefficientMap := graph_eq_of_edges E model pOn coeffOn
    (fun v g => (pCoeffSpec v g).trans (coeffSpec v g).symm)
  subst pCoeff
  obtain ⟨_, qCoeff, remainderProjection, _, qInj, qCoeffSpec, remainderLinear, remainderLaw, _⟩ :=
    exists_basisLinearProjection E model omegaSpec field space setup basisSpec (selected := outside)
  have qOn := ((realize_mapsTo E ![qCoeff, vectors, _] 0 1 2).mp
    ((realize_injection E ![qCoeff, vectors, _] 0 1 2).mp qInj).1).1
  have qSame : qCoeff = coefficientMap := graph_eq_of_edges E model qOn coeffOn
    (fun v g => (qCoeffSpec v g).trans (coeffSpec v g).symm)
  subst qCoeff
  obtain ⟨projected, projectedGraph, remainder, remainderGraph, projectedIn, remainderIn, projectionEdge,
    projectedEdge, _, _, sum, remainderSpan⟩ :=
      basisMasks_split_supported_vector E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
        projectionLinear projectionLaw remainderLinear remainderLaw originalIn originalEdge supportSpec outsideSpec
  have outsideSub (b : M) (bIn : E b outside) : E b vectors :=
    basisSpec.1 b ((supportSpec b).mp ((outsideSpec b).mp bIn).1).1
  obtain ⟨center, centerIn⟩ := selectedHas
  obtain ⟨centerBasis, a, coefficient, nonzero⟩ := (supportSpec center).mp (selectedSub center centerIn)
  have selectedNonzero : ∃ b a, E b basis ∧ E b selected ∧ EdgeSpec E originalGraph b a ∧ a ≠ scalarZero :=
    ⟨center, a, centerBasis, centerIn, coefficient, nonzero⟩
  have supportEdge (i op b out s c : M) (hi : E i indices) (opEdge : EdgeSpec E family i op)
      (bIn : E b outside) (outEdge : EdgeSpec E op b out) (supportEdge : EdgeSpec E supports out s)
      (cIn : E c s) (cSelected : E c selected) : EdgeSpec E edges b c :=
    edgeOfSupport i op b out s c hi opEdge ((outsideSpec b).mp bIn).1 ((outsideSpec b).mp bIn).2
      outEdge supportEdge cIn cSelected
  have noIncomingOutside (b c : M) (bIn : E b outside) (cIn : E c selected) : ¬ EdgeSpec E edges b c :=
    noIncoming b c ((outsideSpec b).mp bIn).1 ((outsideSpec b).mp bIn).2 cIn
  exact compressedCharacter_of_noIncoming_with_spanned_omission E model omegaSpec field space setup basisSpec finiteSpec
    coeffMap coeffSpec projectionLinear projectionLaw familyLinear originalIn originalEdge projectedIn projectedEdge
    projectionEdge remainderIn sum remainderSpan outsideSub selectedNonzero eigen supportsOn supportsSpec supportEdge noIncomingOutside

#print axioms compressedCharacter_of_noIncoming

end OAI.PartitionConsistency.InternalSourceCompressionComplete
