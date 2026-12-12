import InternalUniformOrdinalRecursion
import InternalUniformCharacterSlices
import InternalProposalRecursion
import InternalOmegaProposalRecursion

/-! Uniformly indexed runs of the canonical proposal recursion. -/

namespace OAI.PartitionConsistency.InternalUniformProposalRuns

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalWellOrderCodes InternalOrdinalRecursion
open InternalProposalRecursion InternalUniformOrdinalRecursion InternalUniformCharacterSlices
open InternalOmegaProposalRecursion InternalOmegaBounds InternalHartogs
open InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalProjectionLinearity
open InternalSortedFiniteSubsets InternalPointReachabilitySystem InternalCompressedCharacters InternalPowerSets

variable {M : Type*} (E : M → M → Prop)

/-- Move the varying original eigenfamily to the final parameter position. -/
def varyingProposalStep : Formula 21 :=
  rename ![0,1,2,3,4,5,6,7,8,9,17,10,11,12,13,14,15,16,18,19,20] proposalStep

theorem realize_varyingProposalStep (w scalars vectors basis scalarZero zero one alphabet eval theta
    coefficientMap finiteSets priority fallback indices transitions defaultBlock original index history result : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] original) index) history) result) varyingProposalStep ↔
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] index) history) result) proposalStep := by
  have env : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] original) index) history) result) ∘
      ![0,1,2,3,4,5,6,7,8,9,17,10,11,12,13,14,15,16,18,19,20] =
      Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] index) history) result := by
    funext i; fin_cases i <;> rfl
  simp only [varyingProposalStep, realize_rename, env]

theorem varyingRun_iff (w scalars vectors basis scalarZero zero one alphabet eval theta coefficientMap
    finiteSets priority fallback indices transitions defaultBlock original graph bound : M) :
    Run E varyingProposalStep (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] original) graph bound ↔
    Run E proposalStep
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] graph bound := by
  unfold Run
  refine and_congr Iff.rfl ?_
  apply forall_congr' fun i => forall_congr' fun value => ?_
  apply imp_congr_right fun _ => imp_congr_right fun _ => ?_
  apply exists_congr fun history => and_congr_right fun _ => ?_
  exact realize_varyingProposalStep E w scalars vectors basis scalarZero zero one alphabet eval theta coefficientMap
    finiteSets priority fallback indices transitions defaultBlock original i history value

/-- Assemble the proposal run for each character from an internal map of
character-indexed eigenfamily graphs. Block validity is a separate theorem. -/
theorem exists_uniformProposalRuns (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta coefficientMap
      finiteSets priority fallback indices transitions finiteSpace characters slices bound : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (slicesOn : Realize E ![slices, characters] (functionOn 0 1))
    (sliceOn : ∀ character slice, E character characters → EdgeSpec E slices character slice →
      Realize E ![slice, theta] (functionOn 0 1))
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (finiteMaps : ∀ g, E g finiteSpace → Realize E ![g, basis, scalars] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (order : WellOrderCode E finiteSets priority) (defaultBlock : M)
    (ordinalBound : Realize E ![bound] (ordinal 0)) :
    ∃ family, Realize E ![family, characters] (functionOn 0 1) ∧
      ∀ character graph, EdgeSpec E family character graph ↔ E character characters ∧
        ∃ slice, EdgeSpec E slices character slice ∧ Run E proposalStep
          ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, slice, coefficientMap,
            finiteSets, priority, fallback, indices, transitions, defaultBlock] graph bound := by
  let params : Fin 17 → M := ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta,
    coefficientMap, finiteSets, priority, fallback, indices, transitions, defaultBlock]
  have total (character slice : M) (hc : E character characters) (edge : EdgeSpec E slices character slice)
      (i h : M) : ∃! value, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params slice) i) h) value) varyingProposalStep := by
    obtain ⟨value, valueSpec, unique⟩ := existsUnique_proposalStep E model ordinalTheta (sliceOn character slice hc edge)
      coeffInj finiteMaps coeffSpec order defaultBlock i h
    refine ⟨value, (realize_varyingProposalStep E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr valueSpec, ?_⟩
    intro other otherSpec
    exact unique other ((realize_varyingProposalStep E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp otherSpec)
  obtain ⟨family, on, familySpec⟩ := exists_uniformOrdinalRecursions E model varyingProposalStep params slicesOn ordinalBound total
  refine ⟨family, on, fun character graph => ?_⟩
  rw [familySpec character graph]
  refine and_congr_right fun _ => exists_congr fun slice => and_congr_right fun _ => ?_
  exact varyingRun_iff E w scalars vectors basis scalarZero zero one alphabet eval theta coefficientMap
    finiteSets priority fallback indices transitions defaultBlock slice graph bound

/-- Coordinate-unit slices and their proposal runs are simultaneously
assembled in internal graphs. -/
theorem exists_uniformCharacterProposalRuns (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta coefficientMap
      finiteSets priority fallback indices transitions finiteSpace characters domain units bound : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (product : Realize E ![domain, characters, theta] (cartesian 0 1 2))
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (finiteMaps : ∀ g, E g finiteSpace → Realize E ![g, basis, scalars] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (order : WellOrderCode E finiteSets priority) (defaultBlock : M)
    (ordinalBound : Realize E ![bound] (ordinal 0)) :
    ∃ slices family, Realize E ![slices, characters] (functionOn 0 1) ∧
      Realize E ![family, characters] (functionOn 0 1) ∧
      (∀ character slice, EdgeSpec E slices character slice ↔ E character characters ∧
        Realize E ![units, theta, character, slice] characterSliceValue) ∧
      ∀ character graph, EdgeSpec E family character graph ↔ E character characters ∧
        ∃ slice, EdgeSpec E slices character slice ∧ Run E proposalStep
          ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, slice, coefficientMap,
            finiteSets, priority, fallback, indices, transitions, defaultBlock] graph bound := by
  obtain ⟨slices, slicesOn, sliceSpec⟩ := exists_uniformCharacterSlices E model product unitInj
  have sliceOn (character slice : M) (_ : E character characters) (edge : EdgeSpec E slices character slice) :
      Realize E ![slice, theta] (functionOn 0 1) :=
    ((realize_characterSliceValue E units theta character slice).mp ((sliceSpec character slice).mp edge).2).1
  obtain ⟨family, familyOn, familySpec⟩ := exists_uniformProposalRuns E model ordinalTheta slicesOn sliceOn
    coeffInj finiteMaps coeffSpec order defaultBlock ordinalBound
  exact ⟨slices, family, slicesOn, familyOn, sliceSpec, familySpec⟩

theorem exists_uniformOmegaGoodProposalRuns (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta slices indices family
      finiteSpace coefficientMap supports pairSpace transitions characters subsets characterGraph powers stages eligibles
      carrierOrder finiteSets sorted sizes priority fallback characterFinite hartogsTarget : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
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
    (defaultBlock : M)
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hartogsProduct : Realize E ![hartogsTarget, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![hartogsTarget, theta] (hartogsFor 0 1))
    (slicesOn : Realize E ![slices, characters] (functionOn 0 1))
    (sliceData : ∀ character slice, E character characters → EdgeSpec E slices character slice →
      ∃ fullGenerating, Realize E ![slice, theta, vectors] (injection 0 1 2) ∧
        (∀ v, E v fullGenerating ↔ ∃ i, E i theta ∧ EdgeSpec E slice i v) ∧
        Independent E w scalars vectors fullGenerating scalarZero zero alphabet eval ∧
        ∀ i op b, E i indices → EdgeSpec E family i op → E b fullGenerating →
          (E i character → EdgeSpec E op b b) ∧ (¬ E i character → EdgeSpec E op b zero)) :
    ∃ runs, Realize E ![runs, characters] (functionOn 0 1) ∧
      (∀ character graph, EdgeSpec E runs character graph ↔ E character characters ∧
        ∃ slice, EdgeSpec E slices character slice ∧ Run E proposalStep
          ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, slice, coefficientMap,
            finiteSets, priority, fallback, indices, transitions, defaultBlock] graph w) ∧
      ∀ character graph i block, E character characters → EdgeSpec E runs character graph → E i w → EdgeSpec E graph i block →
        Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
        (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
        ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  have sliceOn (character slice : M) (hc : E character characters) (edge : EdgeSpec E slices character slice) :
      Realize E ![slice, theta] (functionOn 0 1) := by
    obtain ⟨_, inj, _⟩ := sliceData character slice hc edge
    exact ((realize_mapsTo E ![slice, theta, vectors] 0 1 2).mp
      ((realize_injection E ![slice, theta, vectors] 0 1 2).mp inj).1).1
  have finiteMaps (g : M) (hg : E g finiteSpace) : Realize E ![g, basis, scalars] (mapsTo 0 1 2) :=
    ((finiteSpec g).mp hg).1
  have omegaOrdinal := omega_is_ordinal E model omegaSpec
  obtain ⟨runs, runsOn, runsSpec⟩ := exists_uniformProposalRuns E model ordinalTheta slicesOn sliceOn
    coeffInj finiteMaps coeffSpec order defaultBlock omegaOrdinal
  refine ⟨runs, runsOn, runsSpec, ?_⟩
  intro character graph i block hc graphEdge hi blockEdge
  obtain ⟨_, slice, sliceEdge, graphRun⟩ := (runsSpec character graph).mp graphEdge
  obtain ⟨fullGenerating, originalInj, fullSpec, fullIndependent, eigenGenerators⟩ := sliceData character slice hc sliceEdge
  obtain ⟨canonical, canonicalRun, good⟩ := exists_omega_goodProposalRecursion E model omegaSpec field space setup basisSpec
    originalInj fullSpec fullIndependent ordinalTheta finiteIndexSpec sortedSpec sizesMap sizeSpec order sizeFirst familyLinear
    eigenGenerators finiteSpec coeffMap coeffSpec supportsOn supportsSpec pairCart transitionSpec system subsetsSpec characterOn
    characterSpec powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec coeffInj hc defaultBlock characterFiniteSpec
    hartogsProduct hartogs
  have same : graph = canonical := run_unique E model proposalStep
    ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, slice, coefficientMap,
      finiteSets, priority, fallback, indices, transitions, defaultBlock]
    (fun k h => existsUnique_proposalStep E model ordinalTheta (sliceOn character slice hc sliceEdge)
      coeffInj finiteMaps coeffSpec order defaultBlock k h) omegaOrdinal graphRun canonicalRun
  subst graph
  exact good i block hi blockEdge

#print axioms exists_uniformOmegaGoodProposalRuns

#print axioms exists_uniformCharacterProposalRuns
#print axioms exists_uniformProposalRuns

end OAI.PartitionConsistency.InternalUniformProposalRuns
