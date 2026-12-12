import InternalProposalRecursion

/-! A verified omega-length proposal run without the nonembedding hypothesis. -/

namespace OAI.PartitionConsistency.InternalOmegaProposalRecursion

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalWellOrderCodes InternalOrdinalRecursion
open InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalProjectionLinearity
open InternalSortedFiniteSubsets InternalPointReachabilitySystem InternalCompressedCharacters InternalPowerSets
open InternalHartogs InternalHartogsInitial InternalOmegaBounds InternalFinitePastDependence InternalProposalRecursion

variable {M : Type*} (E : M → M → Prop)

theorem exists_omega_goodProposalRecursion (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta original fullGenerating indices family character
      finiteSpace coefficientMap supports pairSpace transitions characters subsets characterGraph powers stages eligibles
      carrierOrder finiteSets sorted sizes priority fallback characterFinite hartogsTarget : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (fullSpec : ∀ v, E v fullGenerating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (fullIndependent : Independent E w scalars vectors fullGenerating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (finiteIndexSpec : ∀ s, E s finiteSets ↔ (∀ i, E i s → E i theta) ∧ Realize E ![s] finiteFormula)
    (sortedSpec : ∀ s code, EdgeSpec E sorted s code ↔ E s finiteSets ∧ SortedCode E w carrierOrder s code)
    (sizesMap : Realize E ![sizes, finiteSets, w] (mapsTo 0 1 2))
    (sizeSpec : ∀ s n, EdgeSpec E sizes s n ↔ E s finiteSets ∧ ∃ code graph,
      EdgeSpec E sorted s code ∧ OrderedPairSpec E code n graph)
    (order : WellOrderCode E finiteSets priority)
    (sizeFirst : ∀ s t m n, E s finiteSets → E t finiteSets → EdgeSpec E sizes s m →
      EdgeSpec E sizes t n → E m n → EdgeSpec E priority s t)
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (eigenGenerators : ∀ i op b, E i indices → EdgeSpec E family i op → E b fullGenerating →
      (E i character → EdgeSpec E op b b) ∧ (¬ E i character → EdgeSpec E op b zero))
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ s, Realize E ![s] finiteFormula ∧ SupportSpec E basis scalarZero g s)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (supportsOn : Realize E ![supports, vectors] (functionOn 0 1))
    (supportsSpec : ∀ vector s, EdgeSpec E supports vector s ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph s)
    (pairCart : Realize E ![pairSpace, indices, basis] (cartesian 0 1 2))
    (transitionSpec : ∀ pair s, EdgeSpec E transitions pair s ↔ E pair pairSpace ∧ ∃ i b op vector,
      OrderedPairSpec E pair i b ∧ EdgeSpec E family i op ∧ EdgeSpec E op b vector ∧ EdgeSpec E supports vector s)
    (system : PointReachabilitySystem E w indices basis transitions)
    (subsetsSpec : ∀ d, E d subsets ↔ (∀ b, E b d → E b basis) ∧ Realize E ![d] finiteFormula)
    (characterOn : Realize E ![characterGraph, subsets] (functionOn 0 1))
    (characterSpec : ∀ d result, EdgeSpec E characterGraph d result ↔ E d subsets ∧ ∀ c,
      E c result ↔ E c characters ∧ CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d c)
    (powersOn : Realize E ![powers, system.pointInputs] (functionOn 0 1))
    (powersSpec : ∀ pair p, EdgeSpec E powers pair p ↔ E pair system.pointInputs ∧ ∃ reached,
      EdgeSpec E system.pointReach pair reached ∧ PowerSetSpec E reached p)
    (stagesOn : Realize E ![stages, system.pointInputs] (functionOn 0 1))
    (stagesSpec : ∀ pair stage, EdgeSpec E stages pair stage ↔ E pair system.pointInputs ∧ ∃ p,
      EdgeSpec E powers pair p ∧ ∀ c, E c stage ↔
        ∃ d values, E d p ∧ EdgeSpec E characterGraph d values ∧ E c values)
    (eligibleOn : Realize E ![eligibles, basis] (functionOn 0 1))
    (eligibleSpec : ∀ point eligible, EdgeSpec E eligibles point eligible ↔ E point basis ∧ ∀ c,
      E c eligible ↔ E c characters ∧ ∃ parameter pair stage,
        E parameter system.wordFamilies ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧ E c stage)
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (characterIn : E character characters) (defaultBlock : M)
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hartogsProduct : Realize E ![hartogsTarget, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![hartogsTarget, theta] (hartogsFor 0 1)) :
    ∃ graph, Run E proposalStep
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] graph w ∧
      ∀ i block, E i w → EdgeSpec E graph i block →
        Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
        (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
        ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  have thetaInfinite := (finite_ordinals_below_finiteSubsetHartogs E model characterFiniteSpec omegaSpec hartogsProduct hartogs).1
  have allObstruction (previous : M) (hi : E previous w) :
      (∀ finiteSets target,
        (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
        Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
        ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) ∨
        (Realize E ![previous] finiteFormula ∧ ¬ Realize E ![theta] finiteFormula) :=
    .inr ⟨omega_member_is_finite E model omegaSpec hi, thetaInfinite⟩
  exact exists_goodProposalRecursion E model omegaSpec field space setup basisSpec originalInj fullSpec fullIndependent
    ordinalTheta allObstruction finiteIndexSpec sortedSpec sizesMap sizeSpec order sizeFirst familyLinear eigenGenerators
    finiteSpec coeffMap coeffSpec supportsOn supportsSpec pairCart transitionSpec system subsetsSpec characterOn characterSpec
    powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec coeffInj characterIn defaultBlock
    (omega_is_ordinal E model omegaSpec)

#print axioms exists_omega_goodProposalRecursion

end OAI.PartitionConsistency.InternalOmegaProposalRecursion
