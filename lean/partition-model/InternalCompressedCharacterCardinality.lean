import InternalCompressedCharacterFinite
import InternalFiniteCardinalBound

/-! The quantitative cardinal bound for compressed joint-character sets. -/

namespace OAI.PartitionConsistency.InternalCompressedCharacterCardinality

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalProjectionLinearity InternalIndependentSubsets InternalLinearSpan
open InternalFiniteSets InternalFiniteOrdinalTypes InternalFiniteRank InternalCompressedRankBridge InternalCompressedCharacters
open InternalFiniteCardinalBound InternalFiniteCompressedIndependence InternalCompressedWitnessSpan

variable {M : Type*} (E : M → M → Prop)

/-- The compressed-character set injects internally into the finite selected basis set. -/
theorem compressedCharacters_inject_into_coordinates (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap projection d characterSet : M}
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
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (selectedFinite : Realize E ![d] finiteFormula) (selectedSub : ∀ b, E b d → E b basis)
    (characters : ∀ character, E character characterSet →
      CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character)
    (charSub : ∀ character, E character characterSet → ∀ i, E i character → E i indices) :
    ∃ embedding, Realize E ![embedding, characterSet, d] (injection 0 1 2) := by
  obtain ⟨w', hw', m, hm, coordEnum, coordInj, coordSurj⟩ := (realize_finiteFormula E d).mp selectedFinite
  have omegaEq := omega_unique E model hw' omegaSpec
  subst w'
  obtain ⟨n, hn, succ⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 m hm
  apply finite_target_injects_of_no_successor E model omegaSpec hm succ coordInj
  rintro ⟨enumeration, enumerationInj⟩
  obtain ⟨witnesses, image, witnessInj, imageSpec, selected, independent⟩ :=
    exists_independent_finiteCompressedWitnesses E model omegaSpec hn field space setup basisSpec finiteSpec
      coeffMap coeffSpec projectionLinear projectionLaw familyOn familyLinear enumerationInj characters charSub
  have witnessInfo := (realize_injection E ![witnesses, n, vectors] 0 1 2).mp witnessInj
  have witnessMap := (realize_mapsTo E ![witnesses, n, vectors] 0 1 2).mp witnessInfo.1
  have intoImage : Realize E ![witnesses, n, image] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![witnesses, n, image] 0 1 2).mpr
      ⟨witnessMap.1, fun i v hi edge => (imageSpec v).mpr ⟨i, hi, edge⟩⟩
  have imageInj : Realize E ![witnesses, n, image] (injection 0 1 2) :=
    (realize_injection E ![witnesses, n, image] 0 1 2).mpr ⟨intoImage, witnessInfo.2⟩
  have imageSurj : Realize E ![witnesses, n, image] (surjection 0 1 2) :=
    (realize_surjection E ![witnesses, n, image] 0 1 2).mpr ⟨intoImage, fun v hv => (imageSpec v).mp hv⟩
  have imageSpan : ∀ v, E v image → Spanned E w scalars vectors d zero alphabet eval v := by
    intro vector inImage
    obtain ⟨i, hi, witnessEdge⟩ := (imageSpec vector).mp inImage
    obtain ⟨character, graph, _, witness⟩ := selected i vector hi witnessEdge
    exact compressedWitness_spanned E model omegaSpec field space setup basisSpec.1 finiteSpec coeffMap coeffSpec witness
  exact finite_rank_no_successor_family E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    m hm d image coordEnum witnesses n succ coordInj coordSurj imageInj imageSurj selectedSub independent imageSpan

#print axioms compressedCharacters_inject_into_coordinates

end OAI.PartitionConsistency.InternalCompressedCharacterCardinality
