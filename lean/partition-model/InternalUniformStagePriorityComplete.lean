import InternalUniformPriority
import InternalUniformStageEligibility
import InternalUniformIndexedStages
import InternalSubsetLexOrder
import InternalFiniteCompressedStagesComplete

/-! Uniform eligibility and priorities from a well-orderable stage parameter set. -/

namespace OAI.PartitionConsistency.InternalUniformStagePriorityComplete

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteLinearOrder InternalUniformPriority InternalUniformStageEligibility
open InternalUniformIndexedStages InternalWellOrderCodes InternalSubsetLexOrder InternalPowerSets InternalSetOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalPointReachabilitySystem InternalCompressedCharacters InternalFiniteCompressedStagesComplete

variable {M : Type*} (E : M → M → Prop)

/-- Finite stage sets over an ordinal-enumerated parameter set give a single
internal eligibility graph and a single family of priority well-orders. -/
theorem exists_uniformStageEligibilityPriority (model : Models E ZF)
    {points parameters inputs stages theta enumeration characters kappa : M}
    (cart : Realize E ![inputs, points, parameters] (cartesian 0 1 2))
    (stagesOn : Realize E ![stages, inputs] (functionOn 0 1))
    (finite : ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (enumSurj : Realize E ![enumeration, theta, parameters] (surjection 0 1 2))
    (ordinalKappa : Realize E ![kappa] (ordinal 0))
    (characterSub : ∀ x, E x characters → ∀ i, E i x → E i kappa) :
    ∃ eligibles priorities, Realize E ![eligibles, points] (functionOn 0 1) ∧
      Realize E ![priorities, points] (functionOn 0 1) ∧
      (∀ point eligible, EdgeSpec E eligibles point eligible ↔ E point points ∧ ∀ character,
        E character eligible ↔ E character characters ∧ ∃ parameter pair stage,
          E parameter parameters ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧
            E character stage) ∧
      ∀ point eligible priority, EdgeSpec E eligibles point eligible → EdgeSpec E priorities point priority →
        WellOrderCode E eligible priority := by
  obtain ⟨eligibles, eligibleOn, eligibleSpec⟩ := exists_stageEligibleGraph E model points stages parameters characters
  have enumInfo := (realize_surjection E ![enumeration, theta, parameters] 0 1 2).mp enumSurj
  obtain ⟨indexedGraphs, indexedOn, indexedSpec⟩ :=
    exists_uniformIndexedStages E model cart stagesOn finite enumInfo.1
  have stageOn (point indexed : M) (edge : EdgeSpec E indexedGraphs point indexed) :
      Realize E ![indexed, theta] (functionOn 0 1) := ((indexedSpec point indexed).mp edge).2.1
  have stageFinite (point indexed i stage : M) (edge : EdgeSpec E indexedGraphs point indexed)
      (_ : E i theta) (stageEdge : EdgeSpec E indexed i stage) : Realize E ![stage] finiteFormula := by
    obtain ⟨_, parameter, pair, _, _, baseEdge⟩ := (((indexedSpec point indexed).mp edge).2.2 i stage).mp stageEdge
    exact finite pair stage baseEdge
  have covered (point eligible indexed x : M) (_ : E point points)
      (eligibleEdge : EdgeSpec E eligibles point eligible) (indexedEdge : EdgeSpec E indexedGraphs point indexed)
      (xIn : E x eligible) : ∃ i stage, E i theta ∧ EdgeSpec E indexed i stage ∧ E x stage := by
    obtain ⟨_, parameter, pair, stage, paramIn, pairSpec, baseEdge, member⟩ :=
      (((eligibleSpec point eligible).mp eligibleEdge).2 x).mp xIn
    obtain ⟨i, hi, enumEdge⟩ := enumInfo.2 parameter paramIn
    exact ⟨i, stage, hi, (((indexedSpec point indexed).mp indexedEdge).2.2 i stage).mpr
      ⟨hi, parameter, pair, enumEdge, pairSpec, baseEdge⟩, member⟩
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model kappa
  obtain ⟨embedding, embeddingInj⟩ := exists_inclusion_injection E model
    (fun x hx => (powerSpec x).mpr (characterSub x hx))
  obtain ⟨tie, tieOrder⟩ := exists_order_of_subsetEmbedding E model ordinalKappa powerSpec embeddingInj
  have tieEligible (point eligible : M) (edge : EdgeSpec E eligibles point eligible) : LinearOn E tie eligible := by
    have sub (x : M) (hx : E x eligible) : E x characters := (((eligibleSpec point eligible).mp edge).2 x).mp hx |>.1
    exact ⟨fun x hx => tieOrder.1 x (sub x hx),
      fun x y z hx hy hz => tieOrder.2.1 x y z (sub x hx) (sub y hy) (sub z hz),
      fun x y hx hy => tieOrder.2.2 x y (sub x hx) (sub y hy)⟩
  obtain ⟨priorities, priorityOn, order⟩ := exists_uniformPriority_of_finiteStages E model
    ordinalTheta eligibleOn indexedOn stageOn stageFinite covered tieEligible
  exact ⟨eligibles, priorities, eligibleOn, priorityOn, eligibleSpec, order⟩

/-- A supplied well-order of the stage parameters is sufficient; its ordinal
presentation supplies the enumeration used in the uniform construction. -/
theorem exists_uniformStageEligibilityPriority_of_wellOrder (model : Models E ZF)
    {points parameters inputs stages characters kappa parameterOrder : M}
    (cart : Realize E ![inputs, points, parameters] (cartesian 0 1 2))
    (stagesOn : Realize E ![stages, inputs] (functionOn 0 1))
    (finite : ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula)
    (paramOrder : WellOrderCode E parameters parameterOrder)
    (ordinalKappa : Realize E ![kappa] (ordinal 0))
    (characterSub : ∀ x, E x characters → ∀ i, E i x → E i kappa) :
    ∃ eligibles priorities, Realize E ![eligibles, points] (functionOn 0 1) ∧
      Realize E ![priorities, points] (functionOn 0 1) ∧
      (∀ point eligible, EdgeSpec E eligibles point eligible ↔ E point points ∧ ∀ character,
        E character eligible ↔ E character characters ∧ ∃ parameter pair stage,
          E parameter parameters ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧
            E character stage) ∧
      ∀ point eligible priority, EdgeSpec E eligibles point eligible → EdgeSpec E priorities point priority →
        WellOrderCode E eligible priority := by
  obtain ⟨theta, forward, presentation⟩ := exists_ordinalPresentation E model paramOrder
  obtain ⟨enumeration, _, enumSurj, _⟩ := exists_inverse_bijection E model presentation.injection presentation.surjection
  exact exists_uniformStageEligibilityPriority E model cart stagesOn finite presentation.ordinal enumSurj ordinalKappa characterSub

/-- A basis and a well-order of finite word families produce, uniformly for
every basis element, its stage-eligible characters and their priority order. -/
theorem exists_uniformCompressedCharacterPriority (model : Models E ZF)
    {w labels scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap characters transitions wordOrder : M}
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
    (wordOrderSpec : WellOrderCode E system.wordFamilies wordOrder) :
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
  obtain ⟨subsets, characterGraph, powers, stages, subsetsSpec, characterOn, characterSpec, powersOn, powersSpec, stagesOn, stagesSpec, finite⟩ :=
    exists_finiteCompressedCharacterStages_of_basis E model omegaSpec field space setup basisSpec coeffOn coeffSpec
      familyOn familyLinear charactersSub system
  obtain ⟨eligibles, priorities, eligibleOn, priorityOn, eligibleSpec, prioritySpec⟩ :=
    exists_uniformStageEligibilityPriority_of_wellOrder E model system.pointCart stagesOn finite wordOrderSpec ordinal charactersSub
  exact ⟨subsets, characterGraph, powers, stages, eligibles, priorities, subsetsSpec, characterOn, characterSpec,
    powersOn, powersSpec, stagesOn, stagesSpec, finite, eligibleOn, priorityOn, eligibleSpec, prioritySpec⟩

#print axioms exists_uniformCompressedCharacterPriority
#print axioms exists_uniformStageEligibilityPriority_of_wellOrder
#print axioms exists_uniformStageEligibilityPriority

end OAI.PartitionConsistency.InternalUniformStagePriorityComplete
