import InternalUniformStagePriorityComplete
import InternalCompressedNonempty

/-! Exact finite-coordinate meaning of the stage-defined eligibility sets. -/

namespace OAI.PartitionConsistency.InternalCompressedEligibilityMeaning

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalCompressedNonempty
open InternalFiniteSets InternalFiniteRanges InternalSetOperations InternalPowerSets InternalPointReachabilitySystem InternalCompressedCharacters

variable {M : Type*} (E : M → M → Prop)

/-- The stage-based eligible characters are exactly those witnessed by a
nonempty finite subset of a finite-word reachable set, provided every
compressed character has a coordinate in its selected subset. -/
theorem stageEligibility_iff_nonempty_compression (model : Models E ZF)
    {w labels basis transitions vectors scalarZero zero indices family coefficientMap characters
      subsets characterGraph powers stages eligibles : M}
    (system : PointReachabilitySystem E w labels basis transitions)
    (subsetsSpec : ∀ d, E d subsets ↔ (∀ b, E b d → E b basis) ∧ Realize E ![d] finiteFormula)
    (characterOn : Realize E ![characterGraph, subsets] (functionOn 0 1))
    (characterSpec : ∀ d result, EdgeSpec E characterGraph d result ↔ E d subsets ∧ ∀ character,
      E character result ↔ E character characters ∧
        CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character)
    (powersOn : Realize E ![powers, system.pointInputs] (functionOn 0 1))
    (powersSpec : ∀ pair p, EdgeSpec E powers pair p ↔ E pair system.pointInputs ∧ ∃ reached,
      EdgeSpec E system.pointReach pair reached ∧ PowerSetSpec E reached p)
    (stagesOn : Realize E ![stages, system.pointInputs] (functionOn 0 1))
    (stagesSpec : ∀ pair stage, EdgeSpec E stages pair stage ↔ E pair system.pointInputs ∧ ∃ p,
      EdgeSpec E powers pair p ∧ ∀ character, E character stage ↔
        ∃ d values, E d p ∧ EdgeSpec E characterGraph d values ∧ E character values)
    (eligibleSpec : ∀ point eligible, EdgeSpec E eligibles point eligible ↔ E point basis ∧ ∀ character,
      E character eligible ↔ E character characters ∧ ∃ parameter pair stage,
        E parameter system.wordFamilies ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧
          E character stage)
    (compressedNonempty : ∀ d character, CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character →
      ∃ b, E b d)
    {point eligible character : M} (eligibleEdge : EdgeSpec E eligibles point eligible) :
    E character eligible ↔ E character characters ∧ ∃ parameter pair reached d,
      E parameter system.wordFamilies ∧ OrderedPairSpec E pair point parameter ∧
        EdgeSpec E system.pointReach pair reached ∧ (∀ b, E b d → E b reached) ∧ Realize E ![d] finiteFormula ∧ (∃ b, E b d) ∧
          CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  have pointIn := ((eligibleSpec point eligible).mp eligibleEdge).1
  constructor
  · intro member
    obtain ⟨charIn, parameter, pair, stage, paramIn, pairSpec, stageEdge, inStage⟩ :=
      (((eligibleSpec point eligible).mp eligibleEdge).2 character).mp member
    obtain ⟨_, p, pEdge, stageValues⟩ := (stagesSpec pair stage).mp stageEdge
    obtain ⟨d, values, dIn, charEdge, inValues⟩ := (stageValues character).mp inStage
    obtain ⟨_, reached, reachEdge, pSpec⟩ := (powersSpec pair p).mp pEdge
    have compressed := (((characterSpec d values).mp charEdge).2 character).mp inValues |>.2
    exact ⟨charIn, parameter, pair, reached, d, paramIn, pairSpec, reachEdge,
      (pSpec d).mp dIn, finite_of_subset E model (system.pointFinite pair reached reachEdge).1 ((pSpec d).mp dIn),
      compressedNonempty d character compressed, compressed⟩
  · rintro ⟨charIn, parameter, pair, reached, d, paramIn, pairSpec, reachEdge, dSub, _, _, compressed⟩
    have pairIn := ((realize_cartesian E ![system.pointInputs, basis, system.wordFamilies] 0 1 2).mp system.pointCart pair).mpr
      ⟨point, parameter, pointIn, paramIn, pairSpec⟩
    have reachedFinite := (system.pointFinite pair reached reachEdge).1
    have reachedSub := (system.pointFinite pair reached reachEdge).2
    have dFinite := finite_of_subset E model reachedFinite dSub
    have dIn := (subsetsSpec d).mpr ⟨fun b hb => reachedSub b (dSub b hb), dFinite⟩
    obtain ⟨values, charEdge, _⟩ := ((realize_functionOn E ![characterGraph, subsets] 0 1).mp characterOn).2 d dIn
    have inValues := (((characterSpec d values).mp charEdge).2 character).mpr ⟨charIn, compressed⟩
    obtain ⟨p, pEdge, _⟩ := ((realize_functionOn E ![powers, system.pointInputs] 0 1).mp powersOn).2 pair pairIn
    obtain ⟨_, reached', reachedEdge', pSpec⟩ := (powersSpec pair p).mp pEdge
    have pointValues := ((realize_functionOn E ![system.pointReach, system.pointInputs] 0 1).mp
      ((realize_mapsTo E ![system.pointReach, system.pointInputs, system.finiteSets] 0 1 2).mp system.pointMap).1).2
    obtain ⟨_, _, unique⟩ := pointValues pair pairIn
    have same := (unique reached' reachedEdge').trans (unique reached reachEdge).symm
    subst reached'
    have dInP := (pSpec d).mpr dSub
    obtain ⟨stage, stageEdge, _⟩ := ((realize_functionOn E ![stages, system.pointInputs] 0 1).mp stagesOn).2 pair pairIn
    obtain ⟨_, p', pEdge', stageValues⟩ := (stagesSpec pair stage).mp stageEdge
    obtain ⟨_, _, pUnique⟩ := ((realize_functionOn E ![powers, system.pointInputs] 0 1).mp powersOn).2 pair pairIn
    have eqP := (pUnique p' pEdge').trans (pUnique p pEdge).symm
    subst p'
    have inStage := (stageValues character).mpr ⟨d, values, dInP, charEdge, inValues⟩
    exact (((eligibleSpec point eligible).mp eligibleEdge).2 character).mpr
      ⟨charIn, parameter, pair, stage, paramIn, pairSpec, stageEdge, inStage⟩

theorem stageEligibility_iff_nonempty_compression_of_basis (model : Models E ZF)
    {w labels basis transitions vectors scalarZero zero indices family coefficientMap characters
      scalars scalarSquare scalarAdd scalarMul one square add product action alphabet evalProduct eval
      subsets characterGraph powers stages eligibles : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (system : PointReachabilitySystem E w labels basis transitions)
    (subsetsSpec : ∀ d, E d subsets ↔ (∀ b, E b d → E b basis) ∧ Realize E ![d] finiteFormula)
    (characterOn : Realize E ![characterGraph, subsets] (functionOn 0 1))
    (characterSpec : ∀ d result, EdgeSpec E characterGraph d result ↔ E d subsets ∧ ∀ character,
      E character result ↔ E character characters ∧
        CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character)
    (powersOn : Realize E ![powers, system.pointInputs] (functionOn 0 1))
    (powersSpec : ∀ pair p, EdgeSpec E powers pair p ↔ E pair system.pointInputs ∧ ∃ reached,
      EdgeSpec E system.pointReach pair reached ∧ PowerSetSpec E reached p)
    (stagesOn : Realize E ![stages, system.pointInputs] (functionOn 0 1))
    (stagesSpec : ∀ pair stage, EdgeSpec E stages pair stage ↔ E pair system.pointInputs ∧ ∃ p,
      EdgeSpec E powers pair p ∧ ∀ character, E character stage ↔
        ∃ d values, E d p ∧ EdgeSpec E characterGraph d values ∧ E character values)
    (eligibleSpec : ∀ point eligible, EdgeSpec E eligibles point eligible ↔ E point basis ∧ ∀ character,
      E character eligible ↔ E character characters ∧ ∃ parameter pair stage,
        E parameter system.wordFamilies ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧
          E character stage)
    {point eligible character : M} (eligibleEdge : EdgeSpec E eligibles point eligible) :
    E character eligible ↔ E character characters ∧ ∃ parameter pair reached d,
      E parameter system.wordFamilies ∧ OrderedPairSpec E pair point parameter ∧
        EdgeSpec E system.pointReach pair reached ∧ (∀ b, E b d → E b reached) ∧ Realize E ![d] finiteFormula ∧ (∃ b, E b d) ∧
          CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  apply stageEligibility_iff_nonempty_compression E model system subsetsSpec characterOn characterSpec
    powersOn powersSpec stagesOn stagesSpec eligibleSpec ?_ eligibleEdge
  intro d character compressed
  obtain ⟨b, _, inD⟩ := compressedCharacter_has_coordinate E model omegaSpec field space setup basisSpec coeffSpec compressed
  exact ⟨b, inD⟩

#print axioms stageEligibility_iff_nonempty_compression_of_basis

#print axioms stageEligibility_iff_nonempty_compression

end OAI.PartitionConsistency.InternalCompressedEligibilityMeaning
