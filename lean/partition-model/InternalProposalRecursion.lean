import InternalProposalFormula
import InternalOrdinalRecursion

/-! Ordinal recursion for the totalized canonical proposal rule. -/

namespace OAI.PartitionConsistency.InternalProposalRecursion

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalWellOrderCodes InternalOrdinalRecursion
open InternalProposalTailUnique InternalProposalFormula
open InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalProjectionLinearity
open InternalSortedFiniteSubsets InternalPointReachabilitySystem InternalCompressedCharacters InternalPowerSets
open InternalLexicographicOrder InternalOrdinalBounds InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

/-- Reorder the total proposal formula so the recursion index and its history
are its two variable inputs, and the result is its final argument. -/
def proposalStep : Formula 21 :=
  rename ![0,1,2,3,4,5,6,7,8,9,10,11,18,19,12,13,14,15,16,17,20]
    (uniqueOrDefault proposalFormula)

theorem realize_proposalStep (w scalars vectors basis scalarZero zero one alphabet eval theta original coefficientMap
    finiteSets priority fallback indices transitions defaultBlock index history result : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] index) history) result) proposalStep ↔
    Realize E (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        index, history, finiteSets, priority, fallback, indices, transitions] defaultBlock) result)
      (uniqueOrDefault proposalFormula) := by
  have env : (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] index) history) result) ∘
      ![0,1,2,3,4,5,6,7,8,9,10,11,18,19,12,13,14,15,16,17,20] =
      Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        index, history, finiteSets, priority, fallback, indices, transitions] defaultBlock) result := by
    funext i; fin_cases i <;> rfl
  simp only [proposalStep, realize_rename, env]

/-- Every stage is uniquely defined, including stages whose histories do not
satisfy the disjoint-block invariant. -/
theorem existsUnique_proposalStep (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta original coefficientMap
      finiteSets priority fallback indices transitions finiteSpace : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (originalOn : Realize E ![original, theta] (functionOn 0 1))
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (finiteMaps : ∀ g, E g finiteSpace → Realize E ![g, basis, scalars] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (order : WellOrderCode E finiteSets priority) (defaultBlock index history : M) :
    ∃! result, Realize E (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] index) history) result) proposalStep := by
  obtain ⟨result, resultFormula, unique⟩ := existsUnique_totalProposalFormula E model ordinalTheta originalOn
    coeffInj finiteMaps coeffSpec order (previous := index) (blocks := history) defaultBlock
  refine ⟨result, (realize_proposalStep E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr resultFormula, ?_⟩
  intro other otherFormula
  exact unique other ((realize_proposalStep E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp otherFormula)

/-- If a semantic proposal exists, the stage rule returns it rather than the
fallback. This applies to an arbitrary supplied history. -/
theorem proposalStep_selects_witness (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta original coefficientMap
      finiteSets priority fallback indices transitions finiteSpace defaultBlock index history result candidate : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (originalOn : Realize E ![original, theta] (functionOn 0 1))
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (finiteMaps : ∀ g, E g finiteSpace → Realize E ![g, basis, scalars] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (order : WellOrderCode E finiteSets priority)
    (witness : ProposalWitness E w scalars vectors basis scalarZero zero one alphabet eval theta original
      coefficientMap index history finiteSets priority fallback indices transitions candidate)
    (stage : Realize E (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] index) history) result) proposalStep) :
    result = candidate := by
  let params : Fin 19 → M := ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta,
    original, coefficientMap, index, history, finiteSets, priority, fallback, indices, transitions]
  have env (block : M) : Fin.snoc params block =
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        index, history, finiteSets, priority, fallback, indices, transitions, block] := by
    funext i; fin_cases i <;> rfl
  have candidateFormula : Realize E (Fin.snoc params candidate) proposalFormula := by
    rw [env]
    exact (realize_proposalFormula_iff_witness E model coeffSpec).mpr witness
  have resultFormula : Realize E (Fin.snoc params result) proposalFormula :=
    uniqueOrDefault_correct_of_exists E proposalFormula params defaultBlock result ⟨candidate, candidateFormula⟩
      ((realize_proposalStep E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp stage)
  rw [env] at resultFormula
  have resultWitness := (realize_proposalFormula_iff_witness E model coeffSpec).mp resultFormula
  exact proposalWitness_block_unique E model ordinalTheta originalOn coeffInj finiteMaps coeffSpec order witness resultWitness

/-- ZF constructs the ordinal-indexed run of the proposal rule. Its values
are not yet asserted to be nonempty or disjoint. -/
theorem exists_proposalRecursion (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta original coefficientMap
      finiteSets priority fallback indices transitions finiteSpace bound : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (originalOn : Realize E ![original, theta] (functionOn 0 1))
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (finiteMaps : ∀ g, E g finiteSpace → Realize E ![g, basis, scalars] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (order : WellOrderCode E finiteSets priority) (defaultBlock : M)
    (boundOrdinal : Realize E ![bound] (ordinal 0)) :
    ∃ graph, Run E proposalStep
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] graph bound := by
  exact exists_ordinalRecursion E model proposalStep _
    (fun i h => existsUnique_proposalStep E model ordinalTheta originalOn coeffInj finiteMaps coeffSpec order defaultBlock i h)
    boundOrdinal

theorem proposalStep_preserves_validity (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta previous blocks original fullGenerating indices family character
      finiteSpace coefficientMap supports pairSpace transitions characters subsets characterGraph powers stages eligibles
      carrierOrder finiteSets sorted sizes priority fallback : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (disjoint : ∀ i j bi bj c, E i previous → E j previous →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (fullSpec : ∀ v, E v fullGenerating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (fullIndependent : Independent E w scalars vectors fullGenerating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (obstruction : (∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) ∨
      (Realize E ![previous] finiteFormula ∧ ¬ Realize E ![theta] finiteFormula))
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
    (characterIn : E character characters) (defaultBlock result : M)
    (stage : Realize E (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] previous) blocks) result) proposalStep) :
    Realize E ![result] finiteFormula ∧ (∃ b, E b result) ∧
      (∀ j old b, E j previous → EdgeSpec E blocks j old → E b old → ¬ E b result) ∧
      ∀ b, E b result → ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible := by
  obtain ⟨candidate, ⟨witness, finite, nonempty, avoids, eligible⟩, _⟩ :=
    existsUnique_fixedOrder_eligibleProposal E model omegaSpec field space setup basisSpec blocksOn blockFinite blockSub
      disjoint originalInj fullSpec fullIndependent ordinalTheta obstruction finiteIndexSpec sortedSpec sizesMap sizeSpec order sizeFirst
      familyLinear eigenGenerators finiteSpec coeffMap coeffSpec supportsOn supportsSpec pairCart transitionSpec system subsetsSpec
      characterOn characterSpec powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec coeffInj characterIn
  have originalOn := ((realize_mapsTo E ![original, theta, vectors] 0 1 2).mp
    ((realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj).1).1
  have equal := proposalStep_selects_witness E model ordinalTheta originalOn coeffInj
    (fun g hg => ((finiteSpec g).mp hg).1) coeffSpec order witness stage
  subst result
  exact ⟨finite, nonempty, avoids, eligible⟩

/-- A block at an index is finite, nonempty, basis-valued, eligible and
disjoint from all blocks at earlier indices. -/
def goodProposalAt : Formula 5 := .all ((edge 0 4 5).imp
  ((rename ![5] finiteFormula).conj ((Formula.ex (Formula.mem 6 5)).conj
    ((Formula.all ((Formula.mem 6 5).imp ((Formula.mem 6 1).conj
      (Formula.ex ((edge 2 6 7).conj (Formula.mem 3 7)))))).conj
    (Formula.all (Formula.all (Formula.all
      (((Formula.mem 6 4).conj ((edge 0 6 7).conj (Formula.mem 8 7))).imp (Formula.mem 8 5).neg))))))))

theorem realize_goodProposalAt (graph basis eligibles character index : M) :
    Realize E (Fin.snoc ![graph, basis, eligibles, character] index) goodProposalAt ↔
    ∀ block, EdgeSpec E graph index block → Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
      (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
      ∀ j old b, E j index → EdgeSpec E graph j old → E b old → ¬ E b block := by
  have env (block : M) : ![graph, basis, eligibles, character, index, block] ∘ ![5] = ![block] := by
    funext i; fin_cases i; rfl
  simp [goodProposalAt, Realize, realize_edge, realize_rename, env, and_imp]

/-- Internal ordinal induction propagates any verified local instance of the
proposal invariant throughout a run. -/
theorem goodProposalAt_induction (model : Models E ZF) {bound graph basis eligibles character : M}
    (ordinalBound : Realize E ![bound] (ordinal 0))
    (localStep : ∀ i, E i bound →
      (∀ j, E j bound → E j i → Realize E (Fin.snoc ![graph, basis, eligibles, character] j) goodProposalAt) →
      Realize E (Fin.snoc ![graph, basis, eligibles, character] i) goodProposalAt) :
    ∀ i, E i bound → Realize E (Fin.snoc ![graph, basis, eligibles, character] i) goodProposalAt :=
  internal_wellOrder_induction E model ((realize_membershipWellFounded E ![bound] 0).mp ordinalBound.2.2)
    goodProposalAt ![graph, basis, eligibles, character] localStep

theorem proposalRecursion_has_goodBlocks (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta bound graph original fullGenerating indices family character
      finiteSpace coefficientMap supports pairSpace transitions characters subsets characterGraph powers stages eligibles
      carrierOrder finiteSets sorted sizes priority fallback : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (fullSpec : ∀ v, E v fullGenerating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (fullIndependent : Independent E w scalars vectors fullGenerating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (allObstruction : ∀ previous, E previous bound → (∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) ∨
      (Realize E ![previous] finiteFormula ∧ ¬ Realize E ![theta] finiteFormula))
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
    (boundOrdinal : Realize E ![bound] (ordinal 0))
    (run : Run E proposalStep
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] graph bound) :
    ∀ i block, E i bound → EdgeSpec E graph i block →
      Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
      (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
      ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  have allGood := goodProposalAt_induction E model boundOrdinal (graph := graph) (basis := basis)
    (eligibles := eligibles) (character := character) (by
    intro i hi earlier
    apply (realize_goodProposalAt E graph basis eligibles character i).mpr
    intro current currentEdge
    obtain ⟨history, historySpec, stage⟩ := run.2 i current hi currentEdge
    have earlierGood (j block : M) (hj : E j i) (edge : EdgeSpec E history j block) := by
      have jBound := ordinal_transitive E boundOrdinal hi hj
      have graphEdge := ((historySpec.2 j block).mp edge).2
      exact (realize_goodProposalAt E graph basis eligibles character j).mp (earlier j jBound hj) block graphEdge
    have histFinite (j block : M) (hj : E j i) (edge : EdgeSpec E history j block) : Realize E ![block] finiteFormula :=
      (earlierGood j block hj edge).1
    have histSub (j block b : M) (hj : E j i) (edge : EdgeSpec E history j block) (hb : E b block) : E b basis :=
      ((earlierGood j block hj edge).2.2.1 b hb).1
    have histDisjoint (j k bj bk b : M) (hj : E j i) (hk : E k i)
        (ej : EdgeSpec E history j bj) (ek : EdgeSpec E history k bk) (hbj : E b bj) (hbk : E b bk) : j = k := by
      have iOrdinal := ordinal_of_mem E model boundOrdinal hi
      have linear := (realize_membershipLinear E ![i] 0).mp iOrdinal.2.1
      rcases linear.2.2 j k hj hk with same | before | after
      · exact same
      · have gej := ((historySpec.2 j bj).mp ej).2
        exact ((earlierGood k bk hk ek).2.2.2 j bj b before gej hbj hbk).elim
      · have gek := ((historySpec.2 k bk).mp ek).2
        exact ((earlierGood j bj hj ej).2.2.2 k bk b after gek hbk hbj).elim
    obtain ⟨finite, nonempty, avoids, eligible⟩ := proposalStep_preserves_validity E model omegaSpec field space setup basisSpec
      historySpec.1 histFinite histSub histDisjoint originalInj fullSpec fullIndependent ordinalTheta (allObstruction i hi)
      finiteIndexSpec sortedSpec sizesMap sizeSpec order sizeFirst familyLinear eigenGenerators finiteSpec coeffMap coeffSpec
      supportsOn supportsSpec pairCart transitionSpec system subsetsSpec characterOn characterSpec powersOn powersSpec
      stagesOn stagesSpec eligibleOn eligibleSpec coeffInj characterIn defaultBlock current stage
    refine ⟨finite, nonempty, ?_, ?_⟩
    · intro b hb
      obtain ⟨e, eEdge, charIn⟩ := eligible b hb
      exact ⟨((eligibleSpec b e).mp eEdge).1, e, eEdge, charIn⟩
    · intro j old b hj graphEdge bOld
      exact avoids j old b hj ((historySpec.2 j old).mpr ⟨hj, graphEdge⟩) bOld)
  intro i block hi edge
  exact (realize_goodProposalAt E graph basis eligibles character i).mp (allGood i hi) block edge

theorem exists_goodProposalRecursion (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval theta bound original fullGenerating indices family character
      finiteSpace coefficientMap supports pairSpace transitions characters subsets characterGraph powers stages eligibles
      carrierOrder finiteSets sorted sizes priority fallback : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (originalInj : Realize E ![original, theta, vectors] (injection 0 1 2))
    (fullSpec : ∀ v, E v fullGenerating ↔ ∃ i, E i theta ∧ EdgeSpec E original i v)
    (fullIndependent : Independent E w scalars vectors fullGenerating scalarZero zero alphabet eval)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (allObstruction : ∀ previous, E previous bound → (∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) ∨
      (Realize E ![previous] finiteFormula ∧ ¬ Realize E ![theta] finiteFormula))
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
    (boundOrdinal : Realize E ![bound] (ordinal 0))
    : ∃ graph, Run E proposalStep
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        finiteSets, priority, fallback, indices, transitions, defaultBlock] graph bound ∧
      ∀ i block, E i bound → EdgeSpec E graph i block →
        Realize E ![block] finiteFormula ∧ (∃ b, E b block) ∧
        (∀ b, E b block → E b basis ∧ ∃ eligible, EdgeSpec E eligibles b eligible ∧ E character eligible) ∧
        ∀ j old b, E j i → EdgeSpec E graph j old → E b old → ¬ E b block := by
  have originalOn := ((realize_mapsTo E ![original, theta, vectors] 0 1 2).mp
    ((realize_injection E ![original, theta, vectors] 0 1 2).mp originalInj).1).1
  obtain ⟨graph, run⟩ := exists_proposalRecursion E model ordinalTheta originalOn coeffInj
    (fun g hg => ((finiteSpec g).mp hg).1) coeffSpec order defaultBlock boundOrdinal
  refine ⟨graph, run, ?_⟩
  exact proposalRecursion_has_goodBlocks E model omegaSpec field space setup basisSpec originalInj fullSpec fullIndependent
    ordinalTheta allObstruction finiteIndexSpec sortedSpec sizesMap sizeSpec order sizeFirst familyLinear eigenGenerators
    finiteSpec coeffMap coeffSpec supportsOn supportsSpec pairCart transitionSpec system subsetsSpec characterOn characterSpec
    powersOn powersSpec stagesOn stagesSpec eligibleOn eligibleSpec coeffInj characterIn defaultBlock boundOrdinal run

#print axioms exists_goodProposalRecursion

#print axioms proposalRecursion_has_goodBlocks

#print axioms goodProposalAt_induction
#print axioms proposalStep_preserves_validity

#print axioms proposalStep_selects_witness
#print axioms exists_proposalRecursion
#print axioms existsUnique_proposalStep

end OAI.PartitionConsistency.InternalProposalRecursion
