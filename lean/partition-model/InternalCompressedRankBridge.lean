import InternalFiniteCompressedIndependence
import InternalCompressedWitnessSpan
import InternalFiniteBoundImpliesFinite

/-! From an internal rank bound to finiteness of compressed characters. -/

namespace OAI.PartitionConsistency.InternalCompressedRankBridge

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalProjectionLinearity InternalIndependentSubsets InternalLinearSpan
open InternalFiniteCompressedIndependence InternalCompressedWitnessSpan InternalFiniteBoundImpliesFinite
open InternalCompressedCharacters

variable {M : Type*} (E : M → M → Prop)

/-- A supplied bound excluding independent lists of length `n` in the
selected coordinate span implies finiteness of the compressed-character set. -/
theorem compressedCharacters_finite_of_rankBound (model : Models E ZF)
    {w n scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap projection d characterSet : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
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
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (characters : ∀ character, E character characterSet →
      CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character)
    (charSub : ∀ character, E character characterSet → ∀ i, E i character → E i indices)
    (rankBound : ∀ witnesses image, Realize E ![witnesses, n, vectors] (injection 0 1 2) →
      (∀ v, E v image ↔ ∃ i, E i n ∧ EdgeSpec E witnesses i v) →
      Independent E w scalars vectors image scalarZero zero alphabet eval →
      (∀ v, E v image → Spanned E w scalars vectors d zero alphabet eval v) → False) :
    Realize E ![characterSet] finiteFormula := by
  apply finite_of_no_finite_injection E model omegaSpec hn
  rintro ⟨enumeration, enumerationInj⟩
  obtain ⟨witnesses, image, witnessInj, imageSpec, selected, independent⟩ :=
    exists_independent_finiteCompressedWitnesses E model omegaSpec hn field space setup basisSpec finiteSpec
      coeffMap coeffSpec projectionLinear projectionLaw familyOn familyLinear enumerationInj characters charSub
  apply rankBound witnesses image witnessInj imageSpec independent
  intro vector inImage
  obtain ⟨i, hi, witnessEdge⟩ := (imageSpec vector).mp inImage
  obtain ⟨character, graph, _, witness⟩ := selected i vector hi witnessEdge
  exact compressedWitness_spanned E model omegaSpec field space setup basisSpec.1 finiteSpec coeffMap coeffSpec witness

#print axioms compressedCharacters_finite_of_rankBound

end OAI.PartitionConsistency.InternalCompressedRankBridge
