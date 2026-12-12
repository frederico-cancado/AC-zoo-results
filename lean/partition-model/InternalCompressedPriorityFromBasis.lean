import InternalUniformStagePriorityComplete
import InternalFiniteWordFamilyOrder
import InternalFiniteWordsWellorderable

/-! Constructing word-family orders and compressed priorities in ZF. -/

namespace OAI.PartitionConsistency.InternalCompressedPriorityFromBasis

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalFiniteSets InternalOwnerHartogs InternalPowerSets InternalPointReachabilitySystem
open InternalCompressedCharacters InternalWellOrderCodes InternalUniformStagePriorityComplete
open InternalFiniteWordFamilyOrder InternalFiniteWordsWellorderable InternalEmbeddingOrdinals InternalCardinalMinima

variable {M : Type*} (E : M → M → Prop)

/-- The compressed-character priority graphs follow from basis data and a
well-orderable label set, without assuming a word-family order. -/
theorem exists_uniformCompressedCharacterPriority_of_wellorderable_labels (model : Models E ZF)
    {w labels scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap characters transitions : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffOn : Realize E ![coefficientMap, vectors] (functionOn 0 1))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (ordinal : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ character, E character characters → ∀ i, E i character → E i indices)
    (system : PointReachabilitySystem E w labels basis transitions)
    (labelsWO : Realize E ![labels] (wellorderable 0)) :
    ∃ subsets characterGraph powers stages eligibles priorities,
      (∀ d, E d subsets ↔ (∀ b, E b d → E b basis) ∧ Realize E ![d] finiteFormula) ∧
      Realize E ![characterGraph, subsets] (functionOn 0 1) ∧
      (∀ d result, EdgeSpec E characterGraph d result ↔ E d subsets ∧ ∀ character,
        E character result ↔ E character characters ∧
          CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character) ∧
      Realize E ![powers, system.pointInputs] (functionOn 0 1) ∧
      (∀ pair p, EdgeSpec E powers pair p ↔ E pair system.pointInputs ∧ ∃ reached,
        EdgeSpec E system.pointReach pair reached ∧ PowerSetSpec E reached p) ∧
      Realize E ![stages, system.pointInputs] (functionOn 0 1) ∧
      (∀ pair stage, EdgeSpec E stages pair stage ↔ E pair system.pointInputs ∧ ∃ p,
        EdgeSpec E powers pair p ∧ ∀ character, E character stage ↔
          ∃ d values, E d p ∧ EdgeSpec E characterGraph d values ∧ E character values) ∧
      (∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula) ∧
      Realize E ![eligibles, basis] (functionOn 0 1) ∧
      Realize E ![priorities, basis] (functionOn 0 1) ∧
      (∀ point eligible, EdgeSpec E eligibles point eligible ↔ E point basis ∧ ∀ character,
        E character eligible ↔ E character characters ∧ ∃ parameter pair stage,
          E parameter system.wordFamilies ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧
            E character stage) ∧
      ∀ point eligible priority, EdgeSpec E eligibles point eligible → EdgeSpec E priorities point priority →
        WellOrderCode E eligible priority := by
  obtain ⟨wordOrder, wordOrderSpec⟩ := exists_wordFamilyOrder_of_finiteWords E model omegaSpec labelsWO
    (fun alphabet words alphabetWO wordsSpec => finiteWords_wellorderable E model omegaSpec alphabetWO wordsSpec) system
  exact exists_uniformCompressedCharacterPriority E model omegaSpec field space setup basisSpec coeffOn coeffSpec
    familyOn familyLinear ordinal charactersSub system wordOrderSpec

theorem exists_uniformCompressedCharacterPriority_of_ordinal_labels (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap characters transitions : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffOn : Realize E ![coefficientMap, vectors] (functionOn 0 1))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (ordinal : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ character, E character characters → ∀ i, E i character → E i indices)
    (system : PointReachabilitySystem E w indices basis transitions)
    :
    ∃ subsets characterGraph powers stages eligibles priorities,
      (∀ d, E d subsets ↔ (∀ b, E b d → E b basis) ∧ Realize E ![d] finiteFormula) ∧
      Realize E ![characterGraph, subsets] (functionOn 0 1) ∧
      (∀ d result, EdgeSpec E characterGraph d result ↔ E d subsets ∧ ∀ character,
        E character result ↔ E character characters ∧
          CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character) ∧
      Realize E ![powers, system.pointInputs] (functionOn 0 1) ∧
      (∀ pair p, EdgeSpec E powers pair p ↔ E pair system.pointInputs ∧ ∃ reached,
        EdgeSpec E system.pointReach pair reached ∧ PowerSetSpec E reached p) ∧
      Realize E ![stages, system.pointInputs] (functionOn 0 1) ∧
      (∀ pair stage, EdgeSpec E stages pair stage ↔ E pair system.pointInputs ∧ ∃ p,
        EdgeSpec E powers pair p ∧ ∀ character, E character stage ↔
          ∃ d values, E d p ∧ EdgeSpec E characterGraph d values ∧ E character values) ∧
      (∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula) ∧
      Realize E ![eligibles, basis] (functionOn 0 1) ∧
      Realize E ![priorities, basis] (functionOn 0 1) ∧
      (∀ point eligible, EdgeSpec E eligibles point eligible ↔ E point basis ∧ ∀ character,
        E character eligible ↔ E character characters ∧ ∃ parameter pair stage,
          E parameter system.wordFamilies ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧
            E character stage) ∧
      ∀ point eligible priority, EdgeSpec E eligibles point eligible → EdgeSpec E priorities point priority →
        WellOrderCode E eligible priority := by
  obtain ⟨identity, identityInj⟩ := injects_refl E model indices
  have labelsWO : Realize E ![indices] (wellorderable 0) :=
    (realize_wellorderable E ![indices] 0).mpr ⟨indices, ordinal, identity, identityInj⟩
  exact exists_uniformCompressedCharacterPriority_of_wellorderable_labels E model omegaSpec field space setup
    basisSpec coeffOn coeffSpec familyOn familyLinear ordinal charactersSub system labelsWO

#print axioms exists_uniformCompressedCharacterPriority_of_ordinal_labels

#print axioms exists_uniformCompressedCharacterPriority_of_wellorderable_labels

end OAI.PartitionConsistency.InternalCompressedPriorityFromBasis
