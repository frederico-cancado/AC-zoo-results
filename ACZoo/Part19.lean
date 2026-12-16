module

public import ACZoo.Part01
public import ACZoo.Part02
public import ACZoo.Part03
public import ACZoo.Part05
public import ACZoo.Part06
public import ACZoo.Part07
public import ACZoo.Part08
public import ACZoo.Part09
public import ACZoo.Part10
public import ACZoo.Part11
public import ACZoo.Part13
public import ACZoo.Part14
public import ACZoo.Part15
public import ACZoo.Part16
public import ACZoo.Part17
public import ACZoo.Part18

@[expose] public section

/- InternalIndexedFiniteStages · Frederico Cançado, CC BY 4.0. -/
section

/-! Reindex finite stages by an ordinal when their parameter set is well-ordered. -/

namespace OAI.PartitionConsistency.InternalIndexedFiniteStages

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteStagePriority InternalWellOrderCodes

variable {M : Type*} (E : M → M → Prop)

def indexedValue : Formula 5 :=
  .ex (.ex ((edge 0 3 5).conj ((orderedPair 6 2 5).conj (edge 1 6 4))))

theorem realize_indexedValue (enumeration stages point index result : M) :
    Realize E (Fin.snoc (Fin.snoc ![enumeration, stages, point] index) result) indexedValue ↔
      ∃ parameter pair, EdgeSpec E enumeration index parameter ∧ OrderedPairSpec E pair point parameter ∧
        EdgeSpec E stages pair result := by
  simp [indexedValue, Realize, realize_edge, realize_orderedPair]

/-- An ordinal enumeration of stage parameters induces ordinal-indexed finite
stages for each point; this does not assume or establish character coverage. -/
theorem exists_indexedFiniteStages (model : Models E ZF)
    {points parameters inputs stages theta enumeration point : M}
    (cart : Realize E ![inputs, points, parameters] (cartesian 0 1 2))
    (stagesOn : Realize E ![stages, inputs] (functionOn 0 1))
    (finite : ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula)
    (enumMap : Realize E ![enumeration, theta, parameters] (mapsTo 0 1 2))
    (pointIn : E point points) :
    ∃ indexed, Realize E ![indexed, theta] (functionOn 0 1) ∧
      (∀ i result, EdgeSpec E indexed i result ↔ E i theta ∧ ∃ parameter pair,
        EdgeSpec E enumeration i parameter ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair result) ∧
      ∀ i result, EdgeSpec E indexed i result → Realize E ![result] finiteFormula := by
  have em := (realize_mapsTo E ![enumeration, theta, parameters] 0 1 2).mp enumMap
  have total (i : M) (hi : E i theta) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![enumeration, stages, point] i) result) indexedValue := by
    obtain ⟨parameter, paramEdge, paramUnique⟩ := ((realize_functionOn E ![enumeration, theta] 0 1).mp em.1).2 i hi
    have paramIn := em.2 i parameter hi paramEdge
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model point parameter
    have pairIn := (realize_cartesian E ![inputs, points, parameters] 0 1 2).mp cart pair |>.mpr
      ⟨point, parameter, pointIn, paramIn, pairSpec⟩
    obtain ⟨result, stageEdge, stageUnique⟩ := ((realize_functionOn E ![stages, inputs] 0 1).mp stagesOn).2 pair pairIn
    refine ⟨result, (realize_indexedValue E enumeration stages point i result).mpr ⟨parameter, pair, paramEdge, pairSpec, stageEdge⟩, ?_⟩
    intro other h
    obtain ⟨otherParam, otherPair, otherParamEdge, otherPairSpec, otherStageEdge⟩ :=
      (realize_indexedValue E enumeration stages point i other).mp h
    have eqParam := paramUnique otherParam otherParamEdge
    subst otherParam
    have eqPair := orderedPair_unique E model otherPairSpec pairSpec
    subst otherPair
    exact stageUnique other otherStageEdge
  obtain ⟨indexed, indexedOn, raw⟩ := exists_functionGraph E model indexedValue ![enumeration, stages, point] theta total
  have edges (i result : M) : EdgeSpec E indexed i result ↔ E i theta ∧ ∃ parameter pair,
      EdgeSpec E enumeration i parameter ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair result :=
    (realize_edge E ![indexed, i, result] 0 1 2).symm.trans
      ((raw i result).trans (and_congr_right fun _ => realize_indexedValue E enumeration stages point i result))
  refine ⟨indexed, indexedOn, edges, ?_⟩
  intro i result edge
  obtain ⟨_, parameter, pair, _, _, stageEdge⟩ := (edges i result).mp edge
  exact finite pair result stageEdge

/-- An ordinal enumeration and finite stages yield a priority order whenever
all eligible characters occur in a stage and a linear tie-breaker is supplied. -/
theorem exists_priority_of_indexedStages (model : Models E ZF)
    {points parameters inputs stages theta enumeration point eligible tie : M}
    (cart : Realize E ![inputs, points, parameters] (cartesian 0 1 2))
    (stagesOn : Realize E ![stages, inputs] (functionOn 0 1))
    (finite : ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula)
    (ordinal : Realize E ![theta] (ordinal 0))
    (enumSurj : Realize E ![enumeration, theta, parameters] (surjection 0 1 2))
    (pointIn : E point points)
    (covered : ∀ x, E x eligible → ∃ parameter pair stage, E parameter parameters ∧
      OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧ E x stage)
    (tieOrder : InternalFiniteLinearOrder.LinearOn E tie eligible) :
    ∃ indexed first priority, Realize E ![indexed, theta] (functionOn 0 1) ∧
      Realize E ![first, eligible, theta] (mapsTo 0 1 2) ∧ WellOrderCode E eligible priority := by
  have em := (realize_surjection E ![enumeration, theta, parameters] 0 1 2).mp enumSurj
  obtain ⟨indexed, on, edges, finiteIndexed⟩ := exists_indexedFiniteStages E model cart stagesOn finite em.1 pointIn
  have indexedCovered (x : M) (hx : E x eligible) : ∃ i stage, E i theta ∧ EdgeSpec E indexed i stage ∧ E x stage := by
    obtain ⟨parameter, pair, stage, paramIn, pairSpec, stageEdge, member⟩ := covered x hx
    obtain ⟨i, hi, edge⟩ := em.2 parameter paramIn
    exact ⟨i, stage, hi, (edges i stage).mpr ⟨hi, parameter, pair, edge, pairSpec, stageEdge⟩, member⟩
  obtain ⟨first, priority, maps, priorityOrder, _, _⟩ :=
    exists_priority_of_finiteStages E model ordinal on (fun i stage _ edge => finiteIndexed i stage edge) indexedCovered tieOrder
  exact ⟨indexed, first, priority, on, maps, priorityOrder⟩

/-- A well-order of the stage parameters can be converted into the ordinal
indexing needed by the finite-stage priority construction. -/
theorem exists_priority_of_wellOrderedStages (model : Models E ZF)
    {points parameters inputs stages point eligible tie parameterOrder : M}
    (cart : Realize E ![inputs, points, parameters] (cartesian 0 1 2))
    (stagesOn : Realize E ![stages, inputs] (functionOn 0 1))
    (finite : ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula)
    (paramOrder : WellOrderCode E parameters parameterOrder)
    (pointIn : E point points)
    (covered : ∀ x, E x eligible → ∃ parameter pair stage, E parameter parameters ∧
      OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧ E x stage)
    (tieOrder : InternalFiniteLinearOrder.LinearOn E tie eligible) :
    ∃ priority, WellOrderCode E eligible priority := by
  obtain ⟨theta, forward, presentation⟩ := exists_ordinalPresentation E model paramOrder
  obtain ⟨enumeration, _, enumSurj, _⟩ := exists_inverse_bijection E model presentation.injection presentation.surjection
  obtain ⟨_, _, priority, _, _, priorityOrder⟩ :=
    exists_priority_of_indexedStages E model cart stagesOn finite presentation.ordinal enumSurj pointIn covered tieOrder
  exact ⟨priority, priorityOrder⟩






end OAI.PartitionConsistency.InternalIndexedFiniteStages

end

/- InternalCharacterPriority · Frederico Cançado, CC BY 4.0. -/
section

/-! Priority from finite stages for characters coded by subsets of an ordinal. -/

namespace OAI.PartitionConsistency.InternalCharacterPriority

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalIndexedFiniteStages InternalWellOrderCodes InternalSubsetLexOrder
open InternalPowerSets InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- Eligible subsets of an ordinal admit a priority well-order when they are
covered by finite stages over a well-ordered parameter set. -/
theorem exists_characterPriority (model : Models E ZF)
    {points parameters inputs stages point eligible kappa parameterOrder : M}
    (cart : Realize E ![inputs, points, parameters] (cartesian 0 1 2))
    (stagesOn : Realize E ![stages, inputs] (functionOn 0 1))
    (finite : ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula)
    (paramOrder : WellOrderCode E parameters parameterOrder)
    (pointIn : E point points)
    (covered : ∀ x, E x eligible → ∃ parameter pair stage, E parameter parameters ∧
      OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair stage ∧ E x stage)
    (ordinal : Realize E ![kappa] (ordinal 0))
    (characterSub : ∀ x, E x eligible → ∀ i, E i x → E i kappa) :
    ∃ priority, WellOrderCode E eligible priority := by
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model kappa
  have sub (x : M) (hx : E x eligible) : E x power := (powerSpec x).mpr (characterSub x hx)
  obtain ⟨embedding, embeddingInj⟩ := exists_inclusion_injection E model sub
  obtain ⟨tie, tieOrder⟩ := exists_order_of_subsetEmbedding E model ordinal powerSpec embeddingInj
  exact exists_priority_of_wellOrderedStages E model cart stagesOn finite paramOrder pointIn covered tieOrder

def eligibleAtPoint : Formula 4 :=
  .ex (.ex (.ex ((Formula.mem 4 2).conj ((orderedPair 5 1 4).conj
    ((edge 0 5 6).conj (Formula.mem 3 6))))))

theorem realize_eligibleAtPoint (stages point parameters character : M) :
    Realize E (Fin.snoc ![stages, point, parameters] character) eligibleAtPoint ↔
      ∃ parameter pair stage, E parameter parameters ∧ OrderedPairSpec E pair point parameter ∧
        EdgeSpec E stages pair stage ∧ E character stage := by
  simp [eligibleAtPoint, Realize, realize_edge, realize_orderedPair]

/-- Separation forms exactly the characters in the supplied universe which
occur in some finite stage at the given point. -/
theorem exists_stageEligibleSet (model : Models E ZF)
    (stages point parameters characters : M) :
    ∃ eligible, ∀ character, E character eligible ↔ E character characters ∧
      ∃ parameter pair stage, E parameter parameters ∧ OrderedPairSpec E pair point parameter ∧
        EdgeSpec E stages pair stage ∧ E character stage := by
  obtain ⟨eligible, spec⟩ := (realize_separation E eligibleAtPoint).mp
    (model _ (IsZFAxiom.separation eligibleAtPoint)) ![stages, point, parameters] characters
  exact ⟨eligible, fun character => (spec character).trans
    (and_congr_right fun _ => realize_eligibleAtPoint E stages point parameters character)⟩

/-- The stage-defined eligible set is well-orderable under a supplied
well-order of the stage parameters. -/
theorem exists_priority_for_stageEligibleSet (model : Models E ZF)
    {points parameters inputs stages point characters kappa parameterOrder : M}
    (cart : Realize E ![inputs, points, parameters] (cartesian 0 1 2))
    (stagesOn : Realize E ![stages, inputs] (functionOn 0 1))
    (finite : ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula)
    (paramOrder : WellOrderCode E parameters parameterOrder)
    (pointIn : E point points)
    (ordinal : Realize E ![kappa] (ordinal 0))
    (characterSub : ∀ x, E x characters → ∀ i, E i x → E i kappa) :
    ∃ eligible priority, WellOrderCode E eligible priority ∧
      ∀ character, E character eligible ↔ E character characters ∧
        ∃ parameter pair stage, E parameter parameters ∧ OrderedPairSpec E pair point parameter ∧
          EdgeSpec E stages pair stage ∧ E character stage := by
  obtain ⟨eligible, spec⟩ := exists_stageEligibleSet E model stages point parameters characters
  obtain ⟨priority, priorityOrder⟩ := exists_characterPriority E model cart stagesOn finite paramOrder pointIn
    (fun x hx => ((spec x).mp hx).2) ordinal (fun x hx => characterSub x ((spec x).mp hx).1)
  exact ⟨eligible, priority, priorityOrder, spec⟩





end OAI.PartitionConsistency.InternalCharacterPriority

end

/- InternalUniformStageEligibility · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniform internal graph of the stage-defined eligible character sets. -/

namespace OAI.PartitionConsistency.InternalUniformStageEligibility

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalCharacterPriority

variable {M : Type*} (E : M → M → Prop)

def eligibleSetValue : Formula 5 :=
  .all ((Formula.mem 5 4).iff ((Formula.mem 5 2).conj
    (rename ![0, 3, 1, 5] eligibleAtPoint)))

private theorem realize_eligibleSetValue (stages parameters characters point result : M) :
    Realize E (Fin.snoc (Fin.snoc ![stages, parameters, characters] point) result) eligibleSetValue ↔
      ∀ character, E character result ↔ E character characters ∧
        ∃ parameter pair stage, E parameter parameters ∧ OrderedPairSpec E pair point parameter ∧
          EdgeSpec E stages pair stage ∧ E character stage := by
  have env (character : M) :
      ![stages, parameters, characters, point, result, character] ∘ ![0, 3, 1, 5] =
        Fin.snoc ![stages, point, parameters] character := by
    funext i; fin_cases i <;> rfl
  have atChar (character : M) : Realize E ![stages, point, parameters, character] eligibleAtPoint ↔
      ∃ parameter pair stage, E parameter parameters ∧ OrderedPairSpec E pair point parameter ∧
        EdgeSpec E stages pair stage ∧ E character stage := by
    simpa [Fin.snoc, Fin.castLT, Fin.castPred] using realize_eligibleAtPoint E stages point parameters character
  simp [eligibleSetValue, Realize, realize_rename, env, atChar,
    Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- One internal graph assigns each point its set of characters appearing
in one of its stages, intersected with the given character universe. -/
theorem exists_stageEligibleGraph (model : Models E ZF) (points stages parameters characters : M) :
    ∃ graph, Realize E ![graph, points] (functionOn 0 1) ∧
      ∀ point eligible, EdgeSpec E graph point eligible ↔ E point points ∧ ∀ character,
        E character eligible ↔ E character characters ∧
          ∃ parameter pair stage, E parameter parameters ∧ OrderedPairSpec E pair point parameter ∧
            EdgeSpec E stages pair stage ∧ E character stage := by
  have total (point : M) (_ : E point points) : ∃! eligible,
      Realize E (Fin.snoc (Fin.snoc ![stages, parameters, characters] point) eligible) eligibleSetValue := by
    obtain ⟨eligible, spec⟩ := exists_stageEligibleSet E model stages point parameters characters
    refine ⟨eligible, (realize_eligibleSetValue E stages parameters characters point eligible).mpr spec, ?_⟩
    intro other h
    have otherSpec := (realize_eligibleSetValue E stages parameters characters point other).mp h
    exact model_extensionality E model fun character => (otherSpec character).trans (spec character).symm
  obtain ⟨graph, on, edges⟩ := exists_functionGraph E model eligibleSetValue ![stages, parameters, characters] points total
  exact ⟨graph, on, fun point eligible => (realize_edge E ![graph, point, eligible] 0 1 2).symm.trans
    ((edges point eligible).trans (and_congr_right fun _ => realize_eligibleSetValue E stages parameters characters point eligible))⟩



end OAI.PartitionConsistency.InternalUniformStageEligibility

end

/- InternalUniformIndexedStages · Frederico Cançado, CC BY 4.0. -/
section

/-! A uniform graph of ordinal-indexed stage graphs for all points. -/

namespace OAI.PartitionConsistency.InternalUniformIndexedStages

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalIndexedFiniteStages InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

def stageGraphValue : Formula 5 :=
  (functionOn 4 2).conj (.all (.all ((edge 4 5 6).iff ((Formula.mem 5 2).conj
    (rename ![0, 1, 3, 5, 6] indexedValue)))))

private theorem realize_stageGraphValue (enumeration stages theta point indexed : M) :
    Realize E (Fin.snoc (Fin.snoc ![enumeration, stages, theta] point) indexed) stageGraphValue ↔
      Realize E ![indexed, theta] (functionOn 0 1) ∧ ∀ i result, EdgeSpec E indexed i result ↔ E i theta ∧ ∃ parameter pair,
        EdgeSpec E enumeration i parameter ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair result := by
  have env (i result : M) :
      ![enumeration, stages, theta, point, indexed, i, result] ∘ ![0, 1, 3, 5, 6] =
        Fin.snoc (Fin.snoc ![enumeration, stages, point] i) result := by
    funext k; fin_cases k <;> rfl
  have atIndex (i result : M) : Realize E ![enumeration, stages, point, i, result] indexedValue ↔
      ∃ parameter pair, EdgeSpec E enumeration i parameter ∧ OrderedPairSpec E pair point parameter ∧
        EdgeSpec E stages pair result := by
    simpa [Fin.snoc, Fin.castLT, Fin.castPred] using realize_indexedValue E enumeration stages point i result
  simp [stageGraphValue, Realize, realize_rename, realize_edge, realize_functionOn, env, atIndex,
    Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- Replacement collects the canonical ordinal-indexed stage graph at each
point, for a supplied map from the ordinal to stage parameters. -/
theorem exists_uniformIndexedStages (model : Models E ZF)
    {points parameters inputs stages theta enumeration : M}
    (cart : Realize E ![inputs, points, parameters] (cartesian 0 1 2))
    (stagesOn : Realize E ![stages, inputs] (functionOn 0 1))
    (finite : ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula)
    (enumMap : Realize E ![enumeration, theta, parameters] (mapsTo 0 1 2)) :
    ∃ graphs, Realize E ![graphs, points] (functionOn 0 1) ∧
      ∀ point indexed, EdgeSpec E graphs point indexed ↔ E point points ∧
        Realize E ![indexed, theta] (functionOn 0 1) ∧ ∀ i result,
        EdgeSpec E indexed i result ↔ E i theta ∧ ∃ parameter pair,
          EdgeSpec E enumeration i parameter ∧ OrderedPairSpec E pair point parameter ∧ EdgeSpec E stages pair result := by
  have total (point : M) (pointIn : E point points) : ∃! indexed,
      Realize E (Fin.snoc (Fin.snoc ![enumeration, stages, theta] point) indexed) stageGraphValue := by
    obtain ⟨indexed, on, spec, _⟩ := exists_indexedFiniteStages E model cart stagesOn finite enumMap pointIn
    refine ⟨indexed, (realize_stageGraphValue E enumeration stages theta point indexed).mpr ⟨on, spec⟩, ?_⟩
    intro other h
    obtain ⟨otherOn, otherSpec⟩ := (realize_stageGraphValue E enumeration stages theta point other).mp h
    apply graph_eq_of_edges E model otherOn on
    intro i value
    exact (otherSpec i value).trans (spec i value).symm
  obtain ⟨graphs, on, edges⟩ := exists_functionGraph E model stageGraphValue ![enumeration, stages, theta] points total
  exact ⟨graphs, on, fun point indexed => (realize_edge E ![graphs, point, indexed] 0 1 2).symm.trans
    ((edges point indexed).trans (and_congr_right fun _ => realize_stageGraphValue E enumeration stages theta point indexed))⟩



end OAI.PartitionConsistency.InternalUniformIndexedStages

end

/- InternalUniformFirstStage · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniform graphs of first successful ordinal stages. -/

namespace OAI.PartitionConsistency.InternalUniformFirstStage

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteStagePriority InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

def firstGraphValue : Formula 5 :=
  .ex (.ex ((edge 0 3 5).conj ((edge 1 3 6).conj ((functionOn 4 5).conj
    (.all (.all ((edge 4 7 8).iff ((Formula.mem 7 5).conj
      (rename ![6, 2, 7, 8] firstStage)))))))))

private theorem realize_firstGraphValue (eligibles indexedGraphs theta point first : M) :
    Realize E (Fin.snoc (Fin.snoc ![eligibles, indexedGraphs, theta] point) first) firstGraphValue ↔
      ∃ eligible indexed, EdgeSpec E eligibles point eligible ∧ EdgeSpec E indexedGraphs point indexed ∧
        Realize E ![first, eligible] (functionOn 0 1) ∧ ∀ x i, EdgeSpec E first x i ↔ E x eligible ∧
          Realize E (Fin.snoc (Fin.snoc ![indexed, theta] x) i) firstStage := by
  have env (eligible indexed x i : M) :
      ![eligibles, indexedGraphs, theta, point, first, eligible, indexed, x, i] ∘ ![6, 2, 7, 8] =
        Fin.snoc (Fin.snoc ![indexed, theta] x) i := by
    funext k; fin_cases k <;> rfl
  simp [firstGraphValue, Realize, realize_rename, realize_edge, realize_functionOn, env,
    Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- A definable family of finite stages and their covered eligible sets has a
single internal graph assigning each point its first-stage graph. -/
theorem exists_uniformFirstStageGraphs (model : Models E ZF)
    {points eligibles indexedGraphs theta : M}
    (ordinal : Realize E ![theta] (ordinal 0))
    (eligibleOn : Realize E ![eligibles, points] (functionOn 0 1))
    (indexedOn : Realize E ![indexedGraphs, points] (functionOn 0 1))
    (stageOn : ∀ point indexed, EdgeSpec E indexedGraphs point indexed →
      Realize E ![indexed, theta] (functionOn 0 1))
    (stageFinite : ∀ point indexed i stage, EdgeSpec E indexedGraphs point indexed → E i theta →
      EdgeSpec E indexed i stage → Realize E ![stage] finiteFormula)
    (covered : ∀ point eligible indexed x, E point points → EdgeSpec E eligibles point eligible →
      EdgeSpec E indexedGraphs point indexed → E x eligible →
      ∃ i stage, E i theta ∧ EdgeSpec E indexed i stage ∧ E x stage) :
    ∃ firstGraphs, Realize E ![firstGraphs, points] (functionOn 0 1) ∧
      ∀ point first, EdgeSpec E firstGraphs point first ↔ E point points ∧ ∃ eligible indexed,
        EdgeSpec E eligibles point eligible ∧ EdgeSpec E indexedGraphs point indexed ∧
        Realize E ![first, eligible] (functionOn 0 1) ∧ ∀ x i, EdgeSpec E first x i ↔ E x eligible ∧
          Realize E (Fin.snoc (Fin.snoc ![indexed, theta] x) i) firstStage := by
  have eligibleValues := ((realize_functionOn E ![eligibles, points] 0 1).mp eligibleOn).2
  have indexedValues := ((realize_functionOn E ![indexedGraphs, points] 0 1).mp indexedOn).2
  have total (point : M) (pointIn : E point points) : ∃! first,
      Realize E (Fin.snoc (Fin.snoc ![eligibles, indexedGraphs, theta] point) first) firstGraphValue := by
    obtain ⟨eligible, eligibleEdge, eligibleUnique⟩ := eligibleValues point pointIn
    obtain ⟨indexed, indexedEdge, indexedUnique⟩ := indexedValues point pointIn
    obtain ⟨first, maps, spec, _⟩ := exists_firstStageGraph E model ordinal (stageOn point indexed indexedEdge)
      (fun i stage hi edge => stageFinite point indexed i stage indexedEdge hi edge)
      (fun x hx => covered point eligible indexed x pointIn eligibleEdge indexedEdge hx)
    have on := ((realize_mapsTo E ![first, eligible, theta] 0 1 2).mp maps).1
    refine ⟨first, (realize_firstGraphValue E eligibles indexedGraphs theta point first).mpr
      ⟨eligible, indexed, eligibleEdge, indexedEdge, on, spec⟩, ?_⟩
    intro other h
    obtain ⟨eligible', indexed', eligEdge', indexEdge', otherOn, otherSpec⟩ :=
      (realize_firstGraphValue E eligibles indexedGraphs theta point other).mp h
    have eqEligible := eligibleUnique eligible' eligEdge'
    have eqIndexed := indexedUnique indexed' indexEdge'
    subst eligible'
    subst indexed'
    apply graph_eq_of_edges E model otherOn on
    intro x i
    exact (otherSpec x i).trans (spec x i).symm
  obtain ⟨firstGraphs, on, edges⟩ := exists_functionGraph E model firstGraphValue
    ![eligibles, indexedGraphs, theta] points total
  exact ⟨firstGraphs, on, fun point first => (realize_edge E ![firstGraphs, point, first] 0 1 2).symm.trans
    ((edges point first).trans (and_congr_right fun _ => realize_firstGraphValue E eligibles indexedGraphs theta point first))⟩

/-- Any graph with the first-stage specification has finite fibers and maps
into the stage ordinal. -/
theorem firstStageGraph_maps_and_finiteFibers (model : Models E ZF)
    {eligible theta indexed first : M}
    (ordinal : Realize E ![theta] (ordinal 0))
    (stages : Realize E ![indexed, theta] (functionOn 0 1))
    (stageFinite : ∀ i stage, E i theta → EdgeSpec E indexed i stage → Realize E ![stage] finiteFormula)
    (covered : ∀ x, E x eligible → ∃ i stage, E i theta ∧ EdgeSpec E indexed i stage ∧ E x stage)
    (firstOn : Realize E ![first, eligible] (functionOn 0 1))
    (firstSpec : ∀ x i, EdgeSpec E first x i ↔ E x eligible ∧
      Realize E (Fin.snoc (Fin.snoc ![indexed, theta] x) i) firstStage) :
    Realize E ![first, eligible, theta] (mapsTo 0 1 2) ∧
      ∀ i, E i theta → ∃ fiber, Realize E ![fiber] finiteFormula ∧
        ∀ x, E x fiber ↔ E x eligible ∧ EdgeSpec E first x i := by
  obtain ⟨canonical, maps, spec, fibers⟩ := exists_firstStageGraph E model ordinal stages stageFinite covered
  have canonicalOn := ((realize_mapsTo E ![canonical, eligible, theta] 0 1 2).mp maps).1
  have same := graph_eq_of_edges E model firstOn canonicalOn fun x i => (firstSpec x i).trans (spec x i).symm
  exact same.symm ▸ ⟨maps, fibers⟩




end OAI.PartitionConsistency.InternalUniformFirstStage

end

/- InternalUniformPriority · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniformly collect priority relations from ordinal stages and a tie-breaker. -/

namespace OAI.PartitionConsistency.InternalUniformPriority

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteStagePriority InternalWellOrderCodes InternalSetOperations
open InternalUniformFirstStage

set_option maxHeartbeats 400000

variable {M : Type*} (E : M → M → Prop)

def priorityMember : Formula 4 :=
  .ex (.ex (.ex (.ex ((Formula.mem 4 0).conj ((Formula.mem 5 0).conj
    ((orderedPair 3 4 5).conj ((edge 1 4 6).conj ((edge 1 5 7).conj
      ((Formula.mem 6 7).disj ((Formula.equal 6 7).conj (edge 2 4 5)))))))))))

private theorem realize_priorityMember (eligible first tie pair : M) :
    Realize E (Fin.snoc ![eligible, first, tie] pair) priorityMember ↔
      ∃ x y a b, E x eligible ∧ E y eligible ∧ OrderedPairSpec E pair x y ∧
        EdgeSpec E first x a ∧ EdgeSpec E first y b ∧
          (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
  simp [priorityMember, Realize, realize_edge, realize_orderedPair]

def priorityValue : Formula 4 :=
  .all ((Formula.mem 4 3).iff (rename ![0, 1, 2, 4] priorityMember))

private theorem realize_priorityValue (eligible first tie priority : M) :
    Realize E (Fin.snoc ![eligible, first, tie] priority) priorityValue ↔
      ∀ pair, E pair priority ↔ ∃ x y a b, E x eligible ∧ E y eligible ∧
        OrderedPairSpec E pair x y ∧ EdgeSpec E first x a ∧ EdgeSpec E first y b ∧
          (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
  have env (pair : M) : ![eligible, first, tie, priority, pair] ∘ ![0, 1, 2, 4] =
      Fin.snoc ![eligible, first, tie] pair := by
    funext k; fin_cases k <;> rfl
  have atPair (pair : M) : Realize E ![eligible, first, tie, pair] priorityMember ↔
      ∃ x y a b, E x eligible ∧ E y eligible ∧ OrderedPairSpec E pair x y ∧
        EdgeSpec E first x a ∧ EdgeSpec E first y b ∧
          (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
    simpa [Fin.snoc, Fin.castLT, Fin.castPred] using realize_priorityMember E eligible first tie pair
  simp [priorityValue, Realize, realize_rename, env, atPair, Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- Form the canonical priority relation by separation, without choosing an
order independently for each point. -/
theorem exists_canonicalPriorityRelation (model : Models E ZF) (eligible first tie : M) :
    ∃ priority, ∀ pair, E pair priority ↔ ∃ x y a b, E x eligible ∧ E y eligible ∧
      OrderedPairSpec E pair x y ∧ EdgeSpec E first x a ∧ EdgeSpec E first y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
  obtain ⟨square, squareSpec⟩ := exists_cartesian E model eligible eligible
  obtain ⟨priority, spec⟩ := (realize_separation E priorityMember).mp
    (model _ (IsZFAxiom.separation priorityMember)) ![eligible, first, tie] square
  refine ⟨priority, fun pair => (spec pair).trans ?_⟩
  rw [realize_priorityMember E eligible first tie pair]
  constructor
  · exact And.right
  · intro h
    obtain ⟨x, y, a, b, hx, hy, hp, ha, hb, order⟩ := h
    exact ⟨((realize_cartesian E ![square, eligible, eligible] 0 1 2).mp squareSpec pair).mpr
      ⟨x, y, hx, hy, hp⟩, x, y, a, b, hx, hy, hp, ha, hb, order⟩

def graphValue : Formula 5 :=
  .ex (.ex ((edge 0 3 5).conj ((edge 1 3 6).conj
    (rename ![5, 6, 2, 4] priorityValue))))

private theorem realize_graphValue (eligibles firstGraphs tie point priority : M) :
    Realize E (Fin.snoc (Fin.snoc ![eligibles, firstGraphs, tie] point) priority) graphValue ↔
      ∃ eligible first, EdgeSpec E eligibles point eligible ∧ EdgeSpec E firstGraphs point first ∧
        Realize E (Fin.snoc ![eligible, first, tie] priority) priorityValue := by
  have env (eligible first : M) :
      ![eligibles, firstGraphs, tie, point, priority, eligible, first] ∘ ![5, 6, 2, 4] =
        Fin.snoc ![eligible, first, tie] priority := by
    funext k; fin_cases k <;> rfl
  simp [graphValue, Realize, realize_edge, realize_rename, env]

/-- Assemble the canonical priority relations into one internal graph. -/
theorem exists_uniformPriorityRelations (model : Models E ZF)
    {points eligibles firstGraphs tie : M}
    (eligibleOn : Realize E ![eligibles, points] (functionOn 0 1))
    (firstOn : Realize E ![firstGraphs, points] (functionOn 0 1)) :
    ∃ priorities, Realize E ![priorities, points] (functionOn 0 1) ∧
      ∀ point priority, EdgeSpec E priorities point priority ↔ E point points ∧ ∃ eligible first,
        EdgeSpec E eligibles point eligible ∧ EdgeSpec E firstGraphs point first ∧ ∀ pair,
          E pair priority ↔ ∃ x y a b, E x eligible ∧ E y eligible ∧ OrderedPairSpec E pair x y ∧
            EdgeSpec E first x a ∧ EdgeSpec E first y b ∧ (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
  have eligibleValues := ((realize_functionOn E ![eligibles, points] 0 1).mp eligibleOn).2
  have firstValues := ((realize_functionOn E ![firstGraphs, points] 0 1).mp firstOn).2
  have total (point : M) (pointIn : E point points) : ∃! priority,
      Realize E (Fin.snoc (Fin.snoc ![eligibles, firstGraphs, tie] point) priority) graphValue := by
    obtain ⟨eligible, eligibleEdge, eligibleUnique⟩ := eligibleValues point pointIn
    obtain ⟨first, firstEdge, firstUnique⟩ := firstValues point pointIn
    obtain ⟨priority, spec⟩ := exists_canonicalPriorityRelation E model eligible first tie
    refine ⟨priority, (realize_graphValue E eligibles firstGraphs tie point priority).mpr
      ⟨eligible, first, eligibleEdge, firstEdge, (realize_priorityValue E eligible first tie priority).mpr spec⟩, ?_⟩
    intro other h
    obtain ⟨eligible', first', eligibleEdge', firstEdge', otherSpec⟩ :=
      (realize_graphValue E eligibles firstGraphs tie point other).mp h
    have eqEligible := eligibleUnique eligible' eligibleEdge'
    have eqFirst := firstUnique first' firstEdge'
    subst eligible'
    subst first'
    have otherMeaning := (realize_priorityValue E eligible first tie other).mp otherSpec
    exact model_extensionality E model fun pair => (otherMeaning pair).trans (spec pair).symm
  obtain ⟨priorities, on, edges⟩ := exists_functionGraph E model graphValue ![eligibles, firstGraphs, tie] points total
  refine ⟨priorities, on, fun point priority => ?_⟩
  apply (realize_edge E ![priorities, point, priority] 0 1 2).symm.trans
  apply (edges point priority).trans
  apply and_congr_right
  intro _
  exact (realize_graphValue E eligibles firstGraphs tie point priority).trans
    (exists_congr fun eligible => exists_congr fun first =>
      and_congr_right fun _ => and_congr_right fun _ => realize_priorityValue E eligible first tie priority)

/-- The canonical relation is a well-order when the first-stage fibers are
finite and the tie-breaker is linear on the eligible characters. -/
theorem canonicalPriority_is_wellOrder (model : Models E ZF)
    {eligible theta first tie priority : M}
    (ordinal : Realize E ![theta] (ordinal 0))
    (stageMap : Realize E ![first, eligible, theta] (mapsTo 0 1 2))
    (tieOrder : InternalFiniteLinearOrder.LinearOn E tie eligible)
    (finiteFibers : ∀ a, E a theta → ∃ fiber, Realize E ![fiber] finiteFormula ∧
      ∀ x, E x fiber ↔ E x eligible ∧ EdgeSpec E first x a)
    (spec : ∀ pair, E pair priority ↔ ∃ x y a b, E x eligible ∧ E y eligible ∧
      OrderedPairSpec E pair x y ∧ EdgeSpec E first x a ∧ EdgeSpec E first y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y))) :
    WellOrderCode E eligible priority := by
  obtain ⟨expected, expectedOrder, expectedSpec⟩ :=
    exists_wellOrder_of_finiteStageFibers E model ordinal stageMap tieOrder finiteFibers
  have same (x y : M) (hx : E x eligible) (hy : E y eligible) :
      EdgeSpec E priority x y ↔ EdgeSpec E expected x y := by
    rw [expectedSpec x y hx hy]
    constructor
    · rintro ⟨pair, pairIn, hp⟩
      obtain ⟨u, v, a, b, _, _, hp', ua, vb, order⟩ := (spec pair).mp pairIn
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E hp' hp
      exact ⟨a, b, ua, vb, order⟩
    · rintro ⟨a, b, xa, yb, order⟩
      obtain ⟨pair, hp⟩ := orderedPair_exists E model x y
      exact ⟨pair, (spec pair).mpr ⟨x, y, a, b, hx, hy, hp, xa, yb, order⟩, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx h
    exact expectedOrder.irrefl x hx ((same x x hx hx).mp h)
  · intro x y z hx hy hz xy yz
    exact (same x z hx hz).mpr (expectedOrder.trans x y z hx hy hz
      ((same x y hx hy).mp xy) ((same y z hy hz).mp yz))
  · intro x y hx hy
    rcases expectedOrder.total x y hx hy with eq | before | after
    · exact .inl eq
    · exact .inr (.inl ((same x y hx hy).mpr before))
    · exact .inr (.inr ((same y x hy hx).mpr after))
  · intro subset sub inhabited
    obtain ⟨least, leastIn, minimal⟩ := expectedOrder.minimum subset sub inhabited
    refine ⟨least, leastIn, ?_⟩
    intro other otherIn before
    exact minimal other otherIn ((same other least (sub other otherIn) (sub least leastIn)).mp before)

/-- The canonical pointwise priority relations form a single internal family
of well-orders under the supplied first-stage maps and finite-fiber bounds. -/
theorem exists_uniformPriorityWellOrders (model : Models E ZF)
    {points eligibles firstGraphs tie theta : M}
    (ordinal : Realize E ![theta] (ordinal 0))
    (eligibleOn : Realize E ![eligibles, points] (functionOn 0 1))
    (firstOn : Realize E ![firstGraphs, points] (functionOn 0 1))
    (maps : ∀ point eligible first, EdgeSpec E eligibles point eligible → EdgeSpec E firstGraphs point first →
      Realize E ![first, eligible, theta] (mapsTo 0 1 2))
    (finiteFibers : ∀ point eligible first, EdgeSpec E eligibles point eligible → EdgeSpec E firstGraphs point first →
      ∀ a, E a theta → ∃ fiber, Realize E ![fiber] finiteFormula ∧
        ∀ x, E x fiber ↔ E x eligible ∧ EdgeSpec E first x a)
    (tieOrder : ∀ point eligible, EdgeSpec E eligibles point eligible →
      InternalFiniteLinearOrder.LinearOn E tie eligible) :
    ∃ priorities, Realize E ![priorities, points] (functionOn 0 1) ∧
      ∀ point eligible priority, EdgeSpec E eligibles point eligible → EdgeSpec E priorities point priority →
        WellOrderCode E eligible priority := by
  obtain ⟨priorities, on, spec⟩ := exists_uniformPriorityRelations E model eligibleOn firstOn
  refine ⟨priorities, on, ?_⟩
  intro point eligible priority eligibleEdge priorityEdge
  obtain ⟨pointMember, eligible', first, eligibleEdge', firstEdge, prioritySpec⟩ := (spec point priority).mp priorityEdge
  have unique := ((realize_functionOn E ![eligibles, points] 0 1).mp eligibleOn).2
  obtain ⟨_, _, only⟩ := unique point pointMember
  have eq := (only eligible' eligibleEdge').trans (only eligible eligibleEdge).symm
  subst eligible'
  exact canonicalPriority_is_wellOrder E model ordinal (maps point eligible first eligibleEdge firstEdge)
    (tieOrder point eligible eligibleEdge) (finiteFibers point eligible first eligibleEdge firstEdge) prioritySpec

/-- Finite ordinal stages covering each point's eligible set yield a single
internal family of priority well-orders, with one supplied linear tie-breaker. -/
theorem exists_uniformPriority_of_finiteStages (model : Models E ZF)
    {points eligibles indexedGraphs theta tie : M}
    (ordinal : Realize E ![theta] (ordinal 0))
    (eligibleOn : Realize E ![eligibles, points] (functionOn 0 1))
    (indexedOn : Realize E ![indexedGraphs, points] (functionOn 0 1))
    (stageOn : ∀ point indexed, EdgeSpec E indexedGraphs point indexed →
      Realize E ![indexed, theta] (functionOn 0 1))
    (stageFinite : ∀ point indexed i stage, EdgeSpec E indexedGraphs point indexed → E i theta →
      EdgeSpec E indexed i stage → Realize E ![stage] finiteFormula)
    (covered : ∀ point eligible indexed x, E point points → EdgeSpec E eligibles point eligible →
      EdgeSpec E indexedGraphs point indexed → E x eligible →
      ∃ i stage, E i theta ∧ EdgeSpec E indexed i stage ∧ E x stage)
    (tieOrder : ∀ point eligible, EdgeSpec E eligibles point eligible →
      InternalFiniteLinearOrder.LinearOn E tie eligible) :
    ∃ priorities, Realize E ![priorities, points] (functionOn 0 1) ∧
      ∀ point eligible priority, EdgeSpec E eligibles point eligible → EdgeSpec E priorities point priority →
        WellOrderCode E eligible priority := by
  obtain ⟨firstGraphs, firstOn, firstSpec⟩ :=
    exists_uniformFirstStageGraphs E model ordinal eligibleOn indexedOn stageOn stageFinite covered
  have firstInfo (point eligible first : M) (eligibleEdge : EdgeSpec E eligibles point eligible)
      (firstEdge : EdgeSpec E firstGraphs point first) :
      Realize E ![first, eligible, theta] (mapsTo 0 1 2) ∧
        ∀ a, E a theta → ∃ fiber, Realize E ![fiber] finiteFormula ∧
          ∀ x, E x fiber ↔ E x eligible ∧ EdgeSpec E first x a := by
    obtain ⟨pointIn, eligible', indexed, eligibleEdge', indexedEdge, on, spec⟩ := (firstSpec point first).mp firstEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![eligibles, points] 0 1).mp eligibleOn).2 point pointIn
    have eq := (unique eligible' eligibleEdge').trans (unique eligible eligibleEdge).symm
    subst eligible'
    exact firstStageGraph_maps_and_finiteFibers E model ordinal (stageOn point indexed indexedEdge)
      (fun i stage hi edge => stageFinite point indexed i stage indexedEdge hi edge)
      (fun x hx => covered point eligible indexed x pointIn eligibleEdge indexedEdge hx) on spec
  exact exists_uniformPriorityWellOrders E model ordinal eligibleOn firstOn
    (fun point eligible first he hf => (firstInfo point eligible first he hf).1)
    (fun point eligible first he hf => (firstInfo point eligible first he hf).2) tieOrder







end OAI.PartitionConsistency.InternalUniformPriority

end

/- InternalFinitePowerSet · Frederico Cançado, CC BY 4.0. -/
section

/-! The power set of an internally finite set is internally finite. -/

namespace OAI.PartitionConsistency.InternalFinitePowerSet

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalOmegaInduction InternalFiniteRanges InternalFiniteUnions

variable {M : Type*} (E : M → M → Prop)

def powerOfRange {n : ℕ} (f d p : Fin n) : Formula n :=
  rename ![f, d, p] (.all ((Formula.mem 3 2).iff (subsetOfRange 0 1 3)) : Formula 3)

theorem realize_powerOfRange {n : ℕ} (v : Fin n → M) (f d p : Fin n) :
    Realize E v (powerOfRange f d p) ↔ ∀ s, E s (v p) ↔ ∀ x, E x s → RangeAt E (v f) (v d) x := by
  simp [powerOfRange, Realize, realize_subsetOfRange, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, iff_def]

def finitePowerRange : Formula 1 :=
  .all ((functionOn 1 0).imp (.all ((powerOfRange 1 0 2).imp (finiteSet 2))))

theorem realize_finitePowerRange (d : M) : Realize E (Fin.snoc Fin.elim0 d) finitePowerRange ↔
    ∀ f, Realize E ![f, d] (functionOn 0 1) → ∀ p,
      (∀ s, E s p ↔ ∀ x, E x s → RangeAt E f d x) → Realize E ![p] finiteFormula := by
  simp only [finitePowerRange, Realize, realize_functionOn, realize_powerOfRange, realize_finiteSet]
  rfl

def adjoinValue : Formula 3 :=
  .all ((Formula.mem 3 2).iff ((Formula.mem 3 1).disj (Formula.equal 3 0)))

private theorem realize_adjoinValue (a s t : M) :
    Realize E (Fin.snoc (Fin.snoc ![a] s) t) adjoinValue ↔ ∀ x, E x t ↔ E x s ∨ x = a := by
  simp [adjoinValue, Realize, Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- If the power set of a finite range is finite, adjoining one point to
the range preserves finiteness of its power set. -/
private theorem finitePower_adjoin (model : Models E ZF) {old new a oldPower newPower : M}
    (oldPowerSpec : ∀ s, E s oldPower ↔ ∀ x, E x s → E x old)
    (newPowerSpec : ∀ s, E s newPower ↔ ∀ x, E x s → E x new)
    (newSpec : ∀ x, E x new ↔ E x old ∨ x = a)
    (oldFinite : Realize E ![oldPower] finiteFormula) : Realize E ![newPower] finiteFormula := by
  classical
  have total (s : M) (_ : E s oldPower) : ∃! t,
      Realize E (Fin.snoc (Fin.snoc ![a] s) t) adjoinValue := by
    obtain ⟨t, spec⟩ := exists_adjoin E model s a
    refine ⟨t, (realize_adjoinValue E a s t).mpr spec, ?_⟩
    intro other h
    exact model_extensionality E model fun x => ((realize_adjoinValue E a s other).mp h x).trans (spec x).symm
  obtain ⟨adjoinMap, on, edgesRaw⟩ := exists_functionGraph E model adjoinValue ![a] oldPower total
  have edges (s t : M) : EdgeSpec E adjoinMap s t ↔ E s oldPower ∧ ∀ x, E x t ↔ E x s ∨ x = a :=
    (realize_edge E ![adjoinMap, s, t] 0 1 2).symm.trans
      ((edgesRaw s t).trans (and_congr_right fun _ => realize_adjoinValue E a s t))
  obtain ⟨added, addedSpec⟩ := exists_image E model on (fun _ h => h)
  have addedFinite := finite_image_of_finite_domain E model on oldFinite addedSpec
  obtain ⟨combined, combinedSpec⟩ := exists_binaryUnion E model oldPower added
  have combinedFinite := finite_union E model oldFinite addedFinite combinedSpec
  apply finite_of_subset E model combinedFinite
  intro s hs
  have subNew := (newPowerSpec s).mp hs
  let p : Formula 2 := (Formula.equal 1 0).neg
  obtain ⟨without, withoutRaw⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![a] s
  have withoutSpec (x : M) : E x without ↔ E x s ∧ x ≠ a := withoutRaw x
  have withoutOld : E without oldPower := (oldPowerSpec without).mpr (by
    intro x hx
    obtain ⟨xs, ne⟩ := (withoutSpec x).mp hx
    exact ((newSpec x).mp (subNew x xs)).resolve_right ne)
  by_cases hasA : E a s
  · have adjoinSpec (x : M) : E x s ↔ E x without ∨ x = a := by
      constructor
      · intro hx
        by_cases eq : x = a
        · exact .inr eq
        · exact .inl ((withoutSpec x).mpr ⟨hx, eq⟩)
      · rintro (hx | rfl)
        · exact ((withoutSpec x).mp hx).1
        · exact hasA
    have imageIn : E s added := (addedSpec s).mpr ⟨without, withoutOld, (edges without s).mpr ⟨withoutOld, adjoinSpec⟩⟩
    exact (combinedSpec s).mpr (.inr imageIn)
  · have same : s = without := model_extensionality E model fun x =>
      ⟨fun hx => (withoutSpec x).mpr ⟨hx, fun eq => hasA (eq ▸ hx)⟩, fun hx => ((withoutSpec x).mp hx).1⟩
    exact (combinedSpec s).mpr (.inl (same.symm ▸ withoutOld))

/-- Power sets of internally finite ranges are internally finite, including
ranges indexed by nonstandard natural numbers in a model of ZF. -/
theorem finite_powerOfRange (model : Models E ZF) {w d f p : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hd : E d w)
    (graph : Realize E ![f, d] (functionOn 0 1))
    (powerSpec : ∀ s, E s p ↔ ∀ x, E x s → RangeAt E f d x) : Realize E ![p] finiteFormula := by
  have all := omega_induction E model omegaSpec finitePowerRange Fin.elim0 (by
    intro d _ empty
    apply (realize_finitePowerRange E d).mpr
    intro f graph p spec
    obtain ⟨emptySet, emptyRaw⟩ := model emptySet IsZFAxiom.emptySet
    have emptySpec := (realize_empty E _ 0).mp emptyRaw
    obtain ⟨single, singleSpec⟩ := exists_adjoin E model emptySet emptySet
    have singleFinite := adjoin_is_finite E model (empty_is_finite E model emptySpec) (emptySpec emptySet) singleSpec
    apply finite_of_subset E model singleFinite
    intro s hs
    have sEmpty : EmptySpec E s := by
      intro x hx
      obtain ⟨i, hi, _⟩ := (spec s).mp hs x hx
      exact empty i hi
    have eq : s = emptySet := model_extensionality E model fun x =>
      ⟨fun hx => (sEmpty x hx).elim, fun hx => (emptySpec x hx).elim⟩
    exact (singleSpec s).mpr (.inr eq)) (by
    intro d d' _ _ succ ih
    apply (realize_finitePowerRange E d').mpr
    intro f graph p spec
    obtain ⟨g, a, graphG, ranges⟩ := exists_succRangeRestriction E model graph succ
    obtain ⟨old, oldSpec⟩ := exists_image E model graphG (fun _ h => h)
    obtain ⟨oldPower, oldPowerSpec⟩ := exists_powerSet E model old
    obtain ⟨new, newSpec⟩ := exists_image E model graph (fun _ h => h)
    have oldRangeSpec (s : M) : E s oldPower ↔ ∀ x, E x s → RangeAt E g d x := by
      exact (oldPowerSpec s).trans (forall_congr' fun x => imp_congr_right fun _ => oldSpec x)
    have oldFinite := (realize_finitePowerRange E d).mp ih g graphG oldPower oldRangeSpec
    have newPowerSpec (s : M) : E s p ↔ ∀ x, E x s → E x new :=
      (spec s).trans (forall_congr' fun x => imp_congr_right fun _ => (newSpec x).symm)
    have newRange (x : M) : E x new ↔ E x old ∨ x = a := (newSpec x).trans ((ranges x).trans (or_congr_left (oldSpec x).symm))
    exact finitePower_adjoin E model oldPowerSpec newPowerSpec newRange oldFinite)
  exact (realize_finitePowerRange E d).mp (all d hd) f graph p powerSpec

/-- ZF proves that the power set of any internally finite set is finite. -/
theorem finite_powerSet (model : Models E ZF) {s p : M}
    (finite : Realize E ![s] finiteFormula) (power : ∀ t, E t p ↔ ∀ x, E x t → E x s) :
    Realize E ![p] finiteFormula := by
  obtain ⟨w, hw, d, hd, f, _, surj⟩ := (realize_finiteFormula E s).mp finite
  have onto := (realize_surjection E ![f, d, s] 0 1 2).mp surj
  have map := (realize_mapsTo E ![f, d, s] 0 1 2).mp onto.1
  have range (x : M) : E x s ↔ RangeAt E f d x := by
    constructor
    · exact onto.2 x
    · rintro ⟨i, hi, edge⟩
      exact map.2 i x hi edge
  exact finite_powerOfRange E model hw hd map.1
    (fun t => (power t).trans (forall_congr' fun x => imp_congr_right fun _ => range x))




end OAI.PartitionConsistency.InternalFinitePowerSet

end

/- InternalFinitePowerGraph · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniform power sets of an internal family of finite sets. -/

namespace OAI.PartitionConsistency.InternalFinitePowerGraph

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalFiniteSets InternalFiniteRanges InternalFinitePowerSet InternalPowerSets InternalPointReachabilitySystem

variable {M : Type*} (E : M → M → Prop)

def powerImageValue : Formula 3 := .ex ((edge 0 1 3).conj (powerSetOf 3 2))

private theorem realize_powerImageValue (graph input result : M) :
    Realize E (Fin.snoc (Fin.snoc ![graph] input) result) powerImageValue ↔
      ∃ s, EdgeSpec E graph input s ∧ PowerSetSpec E s result := by
  simp [powerImageValue, Realize, realize_edge, realize_powerSetOf]

/-- An internal family of finite sets has an internal family of their
finite power sets. -/
theorem exists_finitePowerImageGraph (model : Models E ZF) {domain graph : M}
    (on : Realize E ![graph, domain] (functionOn 0 1))
    (finiteOutputs : ∀ i s, EdgeSpec E graph i s → Realize E ![s] finiteFormula) :
    ∃ powers, Realize E ![powers, domain] (functionOn 0 1) ∧
      (∀ i p, EdgeSpec E powers i p ↔ E i domain ∧ ∃ s, EdgeSpec E graph i s ∧ PowerSetSpec E s p) ∧
      ∀ i p, EdgeSpec E powers i p → Realize E ![p] finiteFormula := by
  have total (i : M) (hi : E i domain) : ∃! p,
      Realize E (Fin.snoc (Fin.snoc ![graph] i) p) powerImageValue := by
    obtain ⟨s, edge, unique⟩ := ((realize_functionOn E ![graph, domain] 0 1).mp on).2 i hi
    obtain ⟨p, powerSpec⟩ := exists_powerSet E model s
    refine ⟨p, (realize_powerImageValue E graph i p).mpr ⟨s, edge, powerSpec⟩, ?_⟩
    intro q h
    obtain ⟨other, otherEdge, otherPower⟩ := (realize_powerImageValue E graph i q).mp h
    have same := unique other otherEdge
    subst other
    exact powerSet_unique E model otherPower powerSpec
  obtain ⟨powers, powersOn, edgesRaw⟩ := exists_functionGraph E model powerImageValue ![graph] domain total
  have edges (i p : M) : EdgeSpec E powers i p ↔ E i domain ∧ ∃ s, EdgeSpec E graph i s ∧ PowerSetSpec E s p :=
    (realize_edge E ![powers, i, p] 0 1 2).symm.trans
      ((edgesRaw i p).trans (and_congr_right fun _ => realize_powerImageValue E graph i p))
  refine ⟨powers, powersOn, edges, ?_⟩
  intro i p edge
  obtain ⟨_, s, sEdge, power⟩ := (edges i p).mp edge
  exact finite_powerSet E model (finiteOutputs i s sEdge) power

/-- For every point and finite word family, collect all subsets of its
finite reachable set as a finite internal family. -/
theorem exists_reachableSubsetFamilies (model : Models E ZF)
    {w labels points transitions : M} (system : PointReachabilitySystem E w labels points transitions) :
    ∃ powers, Realize E ![powers, system.pointInputs] (functionOn 0 1) ∧
      (∀ pair p, EdgeSpec E powers pair p ↔ E pair system.pointInputs ∧ ∃ reached,
        EdgeSpec E system.pointReach pair reached ∧ PowerSetSpec E reached p) ∧
      (∀ pair p, EdgeSpec E powers pair p → Realize E ![p] finiteFormula) ∧
      ∀ pair p d, EdgeSpec E powers pair p → E d p →
        Realize E ![d] finiteFormula ∧ ∀ x, E x d → E x points := by
  have pointOn := ((realize_mapsTo E ![system.pointReach, system.pointInputs, system.finiteSets] 0 1 2).mp system.pointMap).1
  obtain ⟨powers, on, edges, finite⟩ := exists_finitePowerImageGraph E model pointOn
    (fun pair reached edge => (system.pointFinite pair reached edge).1)
  refine ⟨powers, on, edges, finite, ?_⟩
  intro pair p d edge member
  obtain ⟨_, reached, reachedEdge, power⟩ := (edges pair p).mp edge
  have sub := (power d).mp member
  have reachedFinite := system.pointFinite pair reached reachedEdge
  exact ⟨finite_of_subset E model reachedFinite.1 sub, fun x hx => reachedFinite.2 x (sub x hx)⟩




end OAI.PartitionConsistency.InternalFinitePowerGraph

end

/- InternalFiniteCharacterStages · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite unions of finite character sets at each reachability stage. -/

namespace OAI.PartitionConsistency.InternalFiniteCharacterStages

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordInduction InternalFiniteSets InternalFiniteFamilyUnion

variable {M : Type*} (E : M → M → Prop)

def stageValue : Formula 4 :=
  .ex ((edge 0 2 4).conj (.all ((Formula.mem 5 3).iff
    (.ex (.ex ((Formula.mem 6 4).conj ((edge 1 6 7).conj (Formula.mem 5 7))))))))

private theorem realize_stageValue (families characters input result : M) :
    Realize E (Fin.snoc (Fin.snoc ![families, characters] input) result) stageValue ↔
      ∃ family, EdgeSpec E families input family ∧ ∀ x, E x result ↔
        ∃ d values, E d family ∧ EdgeSpec E characters d values ∧ E x values := by
  simp [stageValue, Realize, realize_edge, iff_def]

/-- If a finite family of coordinate subsets and a finite character set for
each subset are supplied internally, their union is a finite internal stage. -/
theorem exists_finiteCharacterStages (model : Models E ZF)
    {inputs families subsetDomain characters : M}
    (familiesOn : Realize E ![families, inputs] (functionOn 0 1))
    (familyFinite : ∀ i f, EdgeSpec E families i f → Realize E ![f] finiteFormula)
    (familySub : ∀ i f d, EdgeSpec E families i f → E d f → E d subsetDomain)
    (charactersOn : Realize E ![characters, subsetDomain] (functionOn 0 1))
    (characterFinite : ∀ d values, EdgeSpec E characters d values → Realize E ![values] finiteFormula) :
    ∃ stages, Realize E ![stages, inputs] (functionOn 0 1) ∧
      (∀ i stage, EdgeSpec E stages i stage ↔ E i inputs ∧ ∃ family,
        EdgeSpec E families i family ∧ ∀ x, E x stage ↔
          ∃ d values, E d family ∧ EdgeSpec E characters d values ∧ E x values) ∧
      ∀ i stage, EdgeSpec E stages i stage → Realize E ![stage] finiteFormula := by
  have stageExists (i family : M) (edge : EdgeSpec E families i family) :
      ∃ stage, Realize E ![stage] finiteFormula ∧ ∀ x, E x stage ↔
        ∃ d values, E d family ∧ EdgeSpec E characters d values ∧ E x values := by
    have sub (d : M) (hd : E d family) : E d subsetDomain := familySub i family d edge hd
    obtain ⟨restricted, restrictedOn, restriction⟩ := exists_graphRestriction E model charactersOn sub
    obtain ⟨range, rangeSpec⟩ := exists_image E model restrictedOn (fun _ h => h)
    obtain ⟨stage, stageSpec⟩ := exists_union E model range
    have stageEdges (x : M) : E x stage ↔ ∃ d values, E d family ∧ EdgeSpec E characters d values ∧ E x values := by
      rw [stageSpec x]
      constructor
      · rintro ⟨values, inRange, hx⟩
        obtain ⟨d, hd, ed⟩ := (rangeSpec values).mp inRange
        exact ⟨d, values, hd, ((restriction d values).mp ed).2, hx⟩
      · rintro ⟨d, values, hd, ed, hx⟩
        exact ⟨values, (rangeSpec values).mpr ⟨d, hd, (restriction d values).mpr ⟨hd, ed⟩⟩, hx⟩
    have unionMeaning (x : M) : E x stage ↔ ∃ d values, E d family ∧ EdgeSpec E restricted d values ∧ E x values := by
      rw [stageSpec x]
      constructor
      · rintro ⟨values, inRange, hx⟩
        obtain ⟨d, hd, ed⟩ := (rangeSpec values).mp inRange
        exact ⟨d, values, hd, ed, hx⟩
      · rintro ⟨d, values, hd, ed, hx⟩
        exact ⟨values, (rangeSpec values).mpr ⟨d, hd, ed⟩, hx⟩
    have finite := finite_union_of_finite_family E model (familyFinite i family edge) restrictedOn
      (fun d values _ ed => characterFinite d values ((restriction d values).mp ed).2) unionMeaning
    exact ⟨stage, finite, stageEdges⟩
  have total (i : M) (hi : E i inputs) : ∃! stage,
      Realize E (Fin.snoc (Fin.snoc ![families, characters] i) stage) stageValue := by
    obtain ⟨family, familyEdge, uniqueFamily⟩ := ((realize_functionOn E ![families, inputs] 0 1).mp familiesOn).2 i hi
    obtain ⟨stage, _, stageEdges⟩ := stageExists i family familyEdge
    refine ⟨stage, (realize_stageValue E families characters i stage).mpr ⟨family, familyEdge, stageEdges⟩, ?_⟩
    intro other h
    obtain ⟨family', familyEdge', otherEdges⟩ := (realize_stageValue E families characters i other).mp h
    have same := uniqueFamily family' familyEdge'
    subst family'
    exact model_extensionality E model fun x => (otherEdges x).trans (stageEdges x).symm
  obtain ⟨stages, stagesOn, edgesRaw⟩ := exists_functionGraph E model stageValue ![families, characters] inputs total
  have edges (i stage : M) : EdgeSpec E stages i stage ↔ E i inputs ∧ ∃ family,
      EdgeSpec E families i family ∧ ∀ x, E x stage ↔
        ∃ d values, E d family ∧ EdgeSpec E characters d values ∧ E x values :=
    (realize_edge E ![stages, i, stage] 0 1 2).symm.trans
      ((edgesRaw i stage).trans (and_congr_right fun _ => realize_stageValue E families characters i stage))
  refine ⟨stages, stagesOn, edges, ?_⟩
  intro i stage edge
  obtain ⟨_, family, familyEdge, stageEdges⟩ := (edges i stage).mp edge
  obtain ⟨other, finite, otherEdges⟩ := stageExists i family familyEdge
  have same := model_extensionality E model fun x => (stageEdges x).trans (otherEdges x).symm
  exact same.symm ▸ finite



end OAI.PartitionConsistency.InternalFiniteCharacterStages

end

/- InternalCompressedCharacterStages · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite character stages, conditional on the compressed-character bound. -/

namespace OAI.PartitionConsistency.InternalCompressedCharacterStages

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalOwnerHartogs InternalPowerSets InternalPointReachabilitySystem
open InternalFinitePowerGraph InternalFiniteCharacterStages InternalCompressedCharacters

variable {M : Type*} (E : M → M → Prop)

/-- Assuming each compressed-character set on a finite coordinate subset is
finite, construct the finite character stages associated with reachability. -/
theorem exists_finiteCompressedCharacterStages (model : Models E ZF)
    {w labels vectors basis scalarZero zero indices family coefficientMap characters transitions : M}
    (system : PointReachabilitySystem E w labels basis transitions)
    (bound : ∀ d, (∀ b, E b d → E b basis) → Realize E ![d] finiteFormula →
      ∀ result, (∀ character, E character result ↔ E character characters ∧
        CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character) →
        Realize E ![result] finiteFormula) :
    ∃ subsets characterGraph powers stages,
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
      ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula := by
  obtain ⟨subsets, subsetSpec⟩ := exists_finiteSubsetSet E model basis
  obtain ⟨characterGraph, characterOn, characterEdges⟩ :=
    exists_compressedCharacterGraph E model vectors basis scalarZero zero indices family coefficientMap characters subsets
  obtain ⟨powers, powerOn, powerEdges, powerFinite, powerMembers⟩ := exists_reachableSubsetFamilies E model system
  have familySub (pair p d : M) (edge : EdgeSpec E powers pair p) (hd : E d p) : E d subsets := by
    have properties := powerMembers pair p d edge hd
    exact (subsetSpec d).mpr ⟨properties.2, properties.1⟩
  have charFinite (d values : M) (edge : EdgeSpec E characterGraph d values) : Realize E ![values] finiteFormula := by
    obtain ⟨hd, spec⟩ := (characterEdges d values).mp edge
    exact bound d ((subsetSpec d).mp hd).1 ((subsetSpec d).mp hd).2 values spec
  obtain ⟨stages, stageOn, stageEdges, stageFinite⟩ :=
    exists_finiteCharacterStages E model powerOn powerFinite familySub characterOn charFinite
  exact ⟨subsets, characterGraph, powers, stages, subsetSpec, characterOn, characterEdges, powerOn, powerEdges,
    stageOn, stageEdges, stageFinite⟩



end OAI.PartitionConsistency.InternalCompressedCharacterStages

end

/- InternalFiniteCompressedWitnesses · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite choice of witnesses for compressed characters in a ZF model. -/

namespace OAI.PartitionConsistency.InternalFiniteCompressedWitnesses

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalBasisCoordinates InternalFiniteChoice
open InternalCompressedCharacters InternalCompressedWitnessUnique

variable {M : Type*} (E : M → M → Prop)

def witnessSupport : Formula 11 :=
  .all (.all (((Formula.mem 11 1).conj ((edge 10 11 12).conj ((Formula.equal 12 2).neg))).imp (Formula.mem 11 7)))

def witnessEigen : Formula 11 :=
  let premises : Formula 18 := (Formula.mem 11 4).conj ((edge 5 11 12).conj ((edge 12 9 13).conj
    ((edge 6 13 14).conj ((Formula.mem 15 7).conj ((edge 10 15 16).conj (edge 14 15 17))))))
  let conclusions : Formula 18 := ((Formula.mem 11 8).imp (Formula.equal 17 16)).conj
    (((Formula.mem 11 8).neg).imp (Formula.equal 17 2))
  .all <| .all <| .all <| .all <| .all <| .all <| .all <| premises.imp conclusions

def witnessFormula : Formula 10 :=
  .ex ((Formula.mem 9 0).conj (((Formula.equal 9 3).neg).conj
    ((edge 6 9 10).conj (witnessSupport.conj witnessEigen))))

private theorem realize_witnessFormula (vectors basis scalarZero zero indices family coefficientMap d character vector : M) :
    Realize E ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, character, vector] witnessFormula ↔
      ∃ graph, CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph := by
  simp [witnessFormula, witnessSupport, witnessEigen, CompressedWitness, Realize, realize_edge,
    Fin.snoc, Fin.castLT, Fin.castPred, and_imp]

def enumeratedWitness : Formula 11 :=
  .ex ((edge 8 9 11).conj (rename ![0, 1, 2, 3, 4, 5, 6, 7, 11, 10] witnessFormula))

private theorem realize_enumeratedWitness
    (vectors basis scalarZero zero indices family coefficientMap d enumeration i vector : M) :
    Realize E (Fin.snoc (Fin.snoc ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, enumeration] i) vector)
      enumeratedWitness ↔ ∃ character graph, EdgeSpec E enumeration i character ∧
        CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph := by
  have env (character : M) :
      ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, enumeration, i, vector, character] ∘
        ![0, 1, 2, 3, 4, 5, 6, 7, 11, 10] =
          ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, character, vector] := by
    funext j; fin_cases j <;> rfl
  simp [enumeratedWitness, Realize, realize_edge, realize_rename, env, realize_witnessFormula,
    ]

/-- From any internally finite enumeration of compressed characters, finite
choice selects a witness vector at every position. No choice over an infinite
character set is assumed. -/
theorem exists_finiteCompressedWitnesses (model : Models E ZF)
    {w n vectors basis scalarZero zero indices family coefficientMap d characterSet enumeration : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (enumerationMap : Realize E ![enumeration, n, characterSet] (mapsTo 0 1 2))
    (characters : ∀ character, E character characterSet →
      CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character) :
    ∃ witnesses, Realize E ![witnesses, n, vectors] (mapsTo 0 1 2) ∧
      ∀ i vector, E i n → EdgeSpec E witnesses i vector → ∃ character graph,
        EdgeSpec E enumeration i character ∧
          CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph := by
  have enumInfo := (realize_mapsTo E ![enumeration, n, characterSet] 0 1 2).mp enumerationMap
  have candidates (i : M) (hi : E i n) : ∃ vector, E vector vectors ∧
      Realize E (Fin.snoc (Fin.snoc ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, enumeration] i) vector)
        enumeratedWitness := by
    obtain ⟨character, edge, _⟩ := ((realize_functionOn E ![enumeration, n] 0 1).mp enumInfo.1).2 i hi
    have charIn := enumInfo.2 i character hi edge
    obtain ⟨vector, graph, witness⟩ := (compressedCharacter_iff_witness E).mp (characters character charIn)
    exact ⟨vector, witness.1, (realize_enumeratedWitness E vectors basis scalarZero zero indices family coefficientMap d enumeration i vector).mpr
      ⟨character, graph, edge, witness⟩⟩
  obtain ⟨witnesses, on, picked⟩ := exists_bounded_finiteChoiceGraph E model omegaSpec hn enumeratedWitness
    ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, enumeration] candidates
  have maps : Realize E ![witnesses, n, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![witnesses, n, vectors] 0 1 2).mpr ⟨on, fun i v hi edge => (picked i v hi edge).1⟩
  refine ⟨witnesses, maps, ?_⟩
  intro i vector hi edge
  exact (realize_enumeratedWitness E vectors basis scalarZero zero indices family coefficientMap d enumeration i vector).mp
    (picked i vector hi edge).2

/-- Witnesses selected for an injective finite character enumeration are
injectively indexed: a nonzero vector cannot witness two distinct characters. -/
theorem finiteCompressedWitnesses_injective (model : Models E ZF)
    {w n scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d characterSet enumeration witnesses : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : InternalFunctionVectorSpace.VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : InternalLinearBasis.CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : InternalLinearBasis.BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (operatorMap : ∀ i op, EdgeSpec E family i op → Realize E ![op, vectors, vectors] (mapsTo 0 1 2))
    (coeffOn : Realize E ![coefficientMap, vectors] (functionOn 0 1))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (coefficientMaps : ∀ vector graph, EdgeSpec E coefficientMap vector graph → Realize E ![graph, basis, scalars] (mapsTo 0 1 2))
    (charSub : ∀ character, E character characterSet → ∀ i, E i character → E i indices)
    (enumerationInj : Realize E ![enumeration, n, characterSet] (injection 0 1 2))
    (witnessMap : Realize E ![witnesses, n, vectors] (mapsTo 0 1 2))
    (selected : ∀ i vector, E i n → EdgeSpec E witnesses i vector → ∃ character graph,
      EdgeSpec E enumeration i character ∧
        CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph) :
    Realize E ![witnesses, n, vectors] (injection 0 1 2) := by
  have enumInfo := (realize_injection E ![enumeration, n, characterSet] 0 1 2).mp enumerationInj
  have enumMap := (realize_mapsTo E ![enumeration, n, characterSet] 0 1 2).mp enumInfo.1
  refine (realize_injection E ![witnesses, n, vectors] 0 1 2).mpr ⟨witnessMap, ?_⟩
  intro i j vector hi hj first second
  obtain ⟨a, ga, ea, wa⟩ := selected i vector hi first
  obtain ⟨b, gb, eb, wb⟩ := selected j vector hj second
  have vectorIn := wa.1
  obtain ⟨_, _, uniqueGraph⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffOn).2 vector vectorIn
  have sameGraph := (uniqueGraph ga wa.2.2.1).trans (uniqueGraph gb wb.2.2.1).symm
  subst gb
  have aIn := enumMap.2 i a hi ea
  have bIn := enumMap.2 j b hj eb
  have equal := compressedWitness_character_unique E model omegaSpec field space setup basisSpec familyOn operatorMap
    coeffOn coeffSpec coefficientMaps (charSub a aIn) (charSub b bIn) wa wb
  subst b
  exact enumInfo.2 i j a hi hj ea eb




end OAI.PartitionConsistency.InternalFiniteCompressedWitnesses

end

/- InternalCompressedOperatorFamily · Frederico Cançado, CC BY 4.0. -/
section

/-! A uniform family of operators compressed by one internal projection. -/

namespace OAI.PartitionConsistency.InternalCompressedOperatorFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalProjectionLinearity InternalLinearMapComposition InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

def composedFamilyValue : Formula 5 :=
  .ex ((edge 0 3 5).conj ((mapsTo 4 2 2).conj (.all (.all
    ((edge 4 6 7).iff ((Formula.mem 6 2).conj (.ex ((edge 5 6 8).conj (edge 1 8 7)))))))))

private theorem realize_composedFamilyValue (family projection vectors i result : M) :
    Realize E (Fin.snoc (Fin.snoc ![family, projection, vectors] i) result) composedFamilyValue ↔
      ∃ operator, EdgeSpec E family i operator ∧ Realize E ![result, vectors, vectors] (mapsTo 0 1 2) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x vectors ∧ ∃ middle,
          EdgeSpec E operator x middle ∧ EdgeSpec E projection middle y := by
  simp [composedFamilyValue, Realize, realize_edge, realize_mapsTo, Fin.snoc, Fin.castLT, Fin.castPred, iff_def, and_imp]

/-- Replacement collects all compositions of a linear operator family with
a single linear projection into one internal function. -/
theorem exists_compressedOperatorFamily (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action indices family projection : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (operatorLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (projectionLinear : LinearMapSpec E scalars vectors add action projection) :
    ∃ compressedFamily, Realize E ![compressedFamily, indices] (functionOn 0 1) ∧
      ∀ i compressed, EdgeSpec E compressedFamily i compressed ↔ E i indices ∧
        ∃ operator, EdgeSpec E family i operator ∧ LinearMapSpec E scalars vectors add action compressed ∧
          ∀ x y, EdgeSpec E compressed x y ↔ E x vectors ∧ ∃ middle,
            EdgeSpec E operator x middle ∧ EdgeSpec E projection middle y := by
  have total (i : M) (hi : E i indices) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![family, projection, vectors] i) result) composedFamilyValue := by
    obtain ⟨op, opEdge, uniqueOp⟩ := ((realize_functionOn E ![family, indices] 0 1).mp familyOn).2 i hi
    obtain ⟨result, linear, edges⟩ := exists_composedLinearMap E model space (operatorLinear i op hi opEdge) projectionLinear
    refine ⟨result, (realize_composedFamilyValue E family projection vectors i result).mpr ⟨op, opEdge, linear.1, edges⟩, ?_⟩
    intro other h
    obtain ⟨op', opEdge', otherMap, otherEdges⟩ := (realize_composedFamilyValue E family projection vectors i other).mp h
    have sameOp := uniqueOp op' opEdge'
    subst op'
    apply graph_eq_of_edges E model ((realize_mapsTo E ![other, vectors, vectors] 0 1 2).mp otherMap).1
      ((realize_mapsTo E ![result, vectors, vectors] 0 1 2).mp linear.1).1
    intro x y
    exact (otherEdges x y).trans (edges x y).symm
  obtain ⟨compressedFamily, on, values⟩ := exists_functionGraph E model composedFamilyValue
    ![family, projection, vectors] indices total
  have raw (i result : M) : EdgeSpec E compressedFamily i result ↔ E i indices ∧
      ∃ op, EdgeSpec E family i op ∧ Realize E ![result, vectors, vectors] (mapsTo 0 1 2) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x vectors ∧ ∃ middle,
          EdgeSpec E op x middle ∧ EdgeSpec E projection middle y :=
    (realize_edge E ![compressedFamily, i, result] 0 1 2).symm.trans
      ((values i result).trans (and_congr_right fun _ => realize_composedFamilyValue E family projection vectors i result))
  refine ⟨compressedFamily, on, ?_⟩
  intro i result
  constructor
  · intro edge
    obtain ⟨hi, op, opEdge, resultMap, resultEdges⟩ := (raw i result).mp edge
    obtain ⟨canonical, canonicalLinear, canonicalEdges⟩ :=
      exists_composedLinearMap E model space (operatorLinear i op hi opEdge) projectionLinear
    have same : result = canonical := graph_eq_of_edges E model
      ((realize_mapsTo E ![result, vectors, vectors] 0 1 2).mp resultMap).1
      ((realize_mapsTo E ![canonical, vectors, vectors] 0 1 2).mp canonicalLinear.1).1
      (fun x y => (resultEdges x y).trans (canonicalEdges x y).symm)
    exact ⟨hi, op, opEdge, same.symm ▸ canonicalLinear, resultEdges⟩
  · rintro ⟨hi, op, opEdge, resultLinear, resultEdges⟩
    exact (raw i result).mpr ⟨hi, op, opEdge, resultLinear.1, resultEdges⟩



end OAI.PartitionConsistency.InternalCompressedOperatorFamily

end

/- InternalCompressedLinearOperator · Frederico Cançado, CC BY 4.0. -/
section

/-! Composition of an internal operator with a basis-coordinate projection. -/

namespace OAI.PartitionConsistency.InternalCompressedLinearOperator

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalBasisLinearProjection InternalLinearMapComposition

variable {M : Type*} (E : M → M → Prop)

/-- An internal linear operator followed by the projection onto a selected
basis subset is an internal linear operator, with the exact projection and
composition laws. -/
theorem exists_compressedLinearOperator (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval selected operator : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (operatorLinear : LinearMapSpec E scalars vectors add action operator) :
    ∃ finiteSpace coefficientMap projection compressed,
      (∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) ∧
      Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      LinearMapSpec E scalars vectors add action projection ∧
      (∀ vector result original masked, EdgeSpec E projection vector result →
        EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap result masked →
        ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
          ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero))) ∧
      (∀ vector first second, E vector vectors → EdgeSpec E projection vector first →
        EdgeSpec E projection first second → second = first) ∧
      LinearMapSpec E scalars vectors add action compressed ∧
      ∀ x y, EdgeSpec E compressed x y ↔ E x vectors ∧ ∃ middle,
        EdgeSpec E operator x middle ∧ EdgeSpec E projection middle y := by
  obtain ⟨finiteSpace, coefficientMap, projection, finiteSpec, inj, coeffSpec, linear, coords, idem⟩ :=
    exists_basisLinearProjection E model omegaSpec field space setup basisSpec (selected := selected)
  obtain ⟨compressed, compLinear, edges⟩ := exists_composedLinearMap E model space operatorLinear linear
  exact ⟨finiteSpace, coefficientMap, projection, compressed, finiteSpec, inj, coeffSpec, linear,
    coords, idem, compLinear, edges⟩



end OAI.PartitionConsistency.InternalCompressedLinearOperator

end

/- InternalCompressedWitnessEigen · Frederico Cançado, CC BY 4.0. -/
section

/-! Witnesses and compressed operators: the one-eigenvalue case. -/

namespace OAI.PartitionConsistency.InternalCompressedWitnessEigen

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalBasisMaskLinearHelpers InternalCompressedWitnessUnique InternalBasisCoordinateUniqueness

variable {M : Type*} (E : M → M → Prop)

/-- If the bit of a compressed character is one, the corresponding
compressed operator fixes its witness. -/
theorem compressedWitness_fixed (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d character vector graph
      i op output outputGraph result resultGraph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (witness : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph)
    (indexIn : E i indices) (bit : E i character) (opEdge : EdgeSpec E family i op)
    (outputEdge : EdgeSpec E op vector output) (outputGraphEdge : EdgeSpec E coefficientMap output outputGraph)
    (graphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (resultSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval result resultGraph)
    (graphMap : Realize E ![graph, basis, scalars] (mapsTo 0 1 2))
    (outputMap : Realize E ![outputGraph, basis, scalars] (mapsTo 0 1 2))
    (resultMap : Realize E ![resultGraph, basis, scalars] (mapsTo 0 1 2))
    (maskLaw : ∀ b a, EdgeSpec E resultGraph b a ↔ E b basis ∧
      ((E b d ∧ EdgeSpec E outputGraph b a) ∨ (¬ E b d ∧ a = scalarZero))) :
    result = vector := by
  classical
  apply vectors_eq_of_coordinate_values E model omegaSpec field space setup basisSpec.1 resultSpec graphSpec resultMap graphMap
  intro b c a hb resultValue graphValue
  obtain ⟨t, outputValue, _⟩ := ((realize_functionOn E ![outputGraph, basis] 0 1).mp
    ((realize_mapsTo E ![outputGraph, basis, scalars] 0 1 2).mp outputMap).1).2 b hb
  have mask := mask_coordinate_value E outputMap maskLaw hb outputValue resultValue
  by_cases selected : E b d
  · exact (mask.1 selected).trans ((witness.2.2.2.2 i op output outputGraph b a t indexIn opEdge outputEdge outputGraphEdge selected graphValue outputValue).1 bit)
  · have aZero : a = scalarZero := by
      by_contra nonzero
      exact selected (witness.2.2.2.1 b a hb graphValue nonzero)
    exact (mask.2 selected).trans aZero.symm

/-- If the bit of a compressed character is zero, the corresponding
compressed operator sends its witness to the zero vector. -/
theorem compressedWitness_killed (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d character vector graph
      i op output outputGraph result resultGraph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (witness : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph)
    (indexIn : E i indices) (bit : ¬ E i character) (opEdge : EdgeSpec E family i op)
    (outputEdge : EdgeSpec E op vector output) (outputGraphEdge : EdgeSpec E coefficientMap output outputGraph)
    (resultIn : E result vectors)
    (resultSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval result resultGraph)
    (graphMap : Realize E ![graph, basis, scalars] (mapsTo 0 1 2))
    (outputMap : Realize E ![outputGraph, basis, scalars] (mapsTo 0 1 2))
    (maskLaw : ∀ b a, EdgeSpec E resultGraph b a ↔ E b basis ∧
      ((E b d ∧ EdgeSpec E outputGraph b a) ∨ (¬ E b d ∧ a = scalarZero))) :
    result = zero := by
  classical
  by_contra nonzero
  obtain ⟨b, coordinate, value, otherMap, bIn, _, coordinateEdge, valueNe, otherSpec, coordinateSpec⟩ :=
    nonzero_has_nonzero_basisCoordinate E model omegaSpec field space setup basisSpec resultIn nonzero
  obtain ⟨_, otherGraph, otherEdge, valueEdge⟩ := (coordinateSpec result value).mp coordinateEdge
  obtain ⟨code, graphCode, fold⟩ := resultSpec
  obtain ⟨otherCode, otherGraphCode, otherFold⟩ := ((otherSpec result otherGraph).mp otherEdge).2
  have same := basisCombinationGraph_unique E model omegaSpec field space setup basisSpec graphCode otherGraphCode fold otherFold
  subst otherGraph
  obtain ⟨a, graphValue, _⟩ := ((realize_functionOn E ![graph, basis] 0 1).mp
    ((realize_mapsTo E ![graph, basis, scalars] 0 1 2).mp graphMap).1).2 b bIn
  obtain ⟨t, outputValue, _⟩ := ((realize_functionOn E ![outputGraph, basis] 0 1).mp
    ((realize_mapsTo E ![outputGraph, basis, scalars] 0 1 2).mp outputMap).1).2 b bIn
  have mask := mask_coordinate_value E outputMap maskLaw bIn outputValue valueEdge
  apply valueNe
  by_cases selected : E b d
  · exact (mask.1 selected).trans ((witness.2.2.2.2 i op output outputGraph b a t indexIn opEdge outputEdge outputGraphEdge selected graphValue outputValue).2 bit)
  · exact mask.2 selected




end OAI.PartitionConsistency.InternalCompressedWitnessEigen

end

/- InternalCompressedFamilyEigen · Frederico Cançado, CC BY 4.0. -/
section

/-! Compressed character witnesses are eigenvectors of a uniform family. -/

namespace OAI.PartitionConsistency.InternalCompressedFamilyEigen

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalProjectionLinearity InternalCompressedWitnessUnique InternalCompressedWitnessEigen

variable {M : Type*} (E : M → M → Prop)

/-- A witness of a compressed character is fixed or killed by each
corresponding member of the uniformly compressed operator family. -/
theorem compressedWitness_family_eigen (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap projection d character vector graph i compressed : M}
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
    (projectionMap : Realize E ![projection, vectors, vectors] (mapsTo 0 1 2))
    (projectionLaw : ∀ v result original masked, EdgeSpec E projection v result →
      EdgeSpec E coefficientMap v original → EdgeSpec E coefficientMap result masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b d ∧ EdgeSpec E original b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (witness : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph)
    (indexIn : E i indices) (operator : M) (operatorEdge : EdgeSpec E family i operator)
    (compressedLinear : LinearMapSpec E scalars vectors add action compressed)
    (compressedEdges : ∀ x y, EdgeSpec E compressed x y ↔ E x vectors ∧ ∃ middle,
      EdgeSpec E operator x middle ∧ EdgeSpec E projection middle y) :
    (E i character → EdgeSpec E compressed vector vector) ∧
      (¬ E i character → EdgeSpec E compressed vector zero) := by
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have compInfo := (realize_mapsTo E ![compressed, vectors, vectors] 0 1 2).mp compressedLinear.1
  have graphProps (v g : M) (hv : E v vectors) (edge : EdgeSpec E coefficientMap v g) :
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g ∧
      Realize E ![g, basis, scalars] (mapsTo 0 1 2) :=
    ⟨((coeffSpec v g).mp edge).2, ((finiteSpec g).mp (coeffInfo.2 v g hv edge)).1⟩
  obtain ⟨result, resultEdge, _⟩ := ((realize_functionOn E ![compressed, vectors] 0 1).mp compInfo.1).2 vector witness.1
  have resultIn := compInfo.2 vector result witness.1 resultEdge
  obtain ⟨_, output, outputEdge, projectionEdge⟩ := (compressedEdges vector result).mp resultEdge
  have outputIn : E output vectors := edge_mem_domain E
    ((realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionMap).1 projectionEdge
  obtain ⟨outputGraph, outputGraphEdge, _⟩ :=
    ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 output outputIn
  obtain ⟨resultGraph, resultGraphEdge, _⟩ :=
    ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 result resultIn
  have graphP := graphProps vector graph witness.1 witness.2.2.1
  have outputP := graphProps output outputGraph outputIn outputGraphEdge
  have resultP := graphProps result resultGraph resultIn resultGraphEdge
  have mask := projectionLaw output result outputGraph resultGraph projectionEdge outputGraphEdge resultGraphEdge
  constructor
  · intro bit
    have eq := compressedWitness_fixed E model omegaSpec field space setup basisSpec witness indexIn bit operatorEdge
      outputEdge outputGraphEdge graphP.1 resultP.1 graphP.2 outputP.2 resultP.2 mask
    exact eq ▸ resultEdge
  · intro bit
    have eq := compressedWitness_killed E model omegaSpec field space setup basisSpec witness indexIn bit operatorEdge
      outputEdge outputGraphEdge resultIn resultP.1 graphP.2 outputP.2 mask
    exact eq ▸ resultEdge



end OAI.PartitionConsistency.InternalCompressedFamilyEigen

end

/- InternalLinearSeparator · Frederico Cançado, CC BY 4.0. -/
section

/-! Separating two zero-one eigenvectors of an internal linear map. -/

namespace OAI.PartitionConsistency.InternalLinearSeparator

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalProjectionLinearity InternalLinearComplement InternalLinearMapComposition InternalLinearMapZero

variable {M : Type*} (E : M → M → Prop)

/-- Opposite zero-one eigenvalues yield a linear map that fixes the first
vector and kills the second. -/
theorem opposite_eigenvectors_separated (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action operator first second : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (firstIn : E first vectors) (secondIn : E second vectors)
    (opposite : (EdgeSpec E operator first first ∧ EdgeSpec E operator second zero) ∨
      (EdgeSpec E operator first zero ∧ EdgeSpec E operator second second)) :
    ∃ separator, LinearMapSpec E scalars vectors add action separator ∧
      EdgeSpec E separator first first ∧ EdgeSpec E separator second zero := by
  rcases opposite with direct | reverse
  · exact ⟨operator, linear, direct.1, direct.2⟩
  · obtain ⟨complement, complementLinear, equation⟩ := exists_linearComplement E model space linear
    have info := (realize_mapsTo E ![complement, vectors, vectors] 0 1 2).mp complementLinear.1
    obtain ⟨a, ea, _⟩ := ((realize_functionOn E ![complement, vectors] 0 1).mp info.1).2 first firstIn
    obtain ⟨b, eb, _⟩ := ((realize_functionOn E ![complement, vectors] 0 1).mp info.1).2 second secondIn
    have eaEq := (complement_swaps_zero_and_fixed E model space complementLinear.1 equation firstIn ea).2 reverse.1
    have ebEq := (complement_swaps_zero_and_fixed E model space complementLinear.1 equation secondIn eb).1 reverse.2
    exact ⟨complement, complementLinear, eaEq ▸ ea, ebEq ▸ eb⟩

/-- An additional separator can be composed with an existing isolator when
it fixes or kills each previously isolated vector. -/
theorem extend_isolator (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      oldSeparator newSeparator target newlyKilled oldSet : M}
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (oldLinear : LinearMapSpec E scalars vectors add action oldSeparator)
    (newLinear : LinearMapSpec E scalars vectors add action newSeparator)
    (targetIn : E target vectors) (newlyIn : E newlyKilled vectors)
    (oldFixed : EdgeSpec E oldSeparator target target) (newFixed : EdgeSpec E newSeparator target target)
    (newKilled : EdgeSpec E newSeparator newlyKilled zero)
    (oldSetSub : ∀ v, E v oldSet → E v vectors)
    (oldKills : ∀ v, E v oldSet → EdgeSpec E oldSeparator v zero)
    (newStable : ∀ v, E v oldSet → EdgeSpec E newSeparator v v ∨ EdgeSpec E newSeparator v zero) :
    ∃ combined, LinearMapSpec E scalars vectors add action combined ∧
      EdgeSpec E combined target target ∧ EdgeSpec E combined newlyKilled zero ∧
      ∀ v, E v oldSet → EdgeSpec E combined v zero := by
  obtain ⟨combined, combinedLinear, edges⟩ := exists_composedLinearMap E model space newLinear oldLinear
  have oldZero := linearMap_zero E model field space oldLinear
  refine ⟨combined, combinedLinear, (edges target target).mpr ⟨targetIn, target, newFixed, oldFixed⟩,
    (edges newlyKilled zero).mpr ⟨newlyIn, zero, newKilled, oldZero⟩, ?_⟩
  intro v hv
  rcases newStable v hv with fixed | killed
  · exact (edges v zero).mpr ⟨oldSetSub v hv, v, fixed, oldKills v hv⟩
  · exact (edges v zero).mpr ⟨oldSetSub v hv, zero, killed, oldZero⟩




end OAI.PartitionConsistency.InternalLinearSeparator

end

/- InternalSingleTaggedFold · Frederico Cançado, CC BY 4.0. -/
section

/-! Isolating one tagged contribution of an internal finite group fold. -/

namespace OAI.PartitionConsistency.InternalSingleTaggedFold

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalOmegaBounds InternalOrdinalBounds InternalOrdinalOrder InternalWordCodes
open InternalWordFold InternalWordInduction InternalGroupTable InternalPrefixTracker InternalZeroWordFold

variable {M : Type*} (E : M → M → Prop)

/-- If all positions except the unique target tag carry the group identity,
the fold equals the value at that tag, even for internally nonstandard lengths. -/
theorem single_tagged_wordFold (model : Models E ZF)
    {w n carrier square op zero tags tagSet word code result target targetIndex targetValue : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (group : GroupTable E carrier square op zero)
    (tagsInj : Realize E ![tags, n, tagSet] (injection 0 1 2))
    (wordMap : Realize E ![word, n, carrier] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (fold : WordFold E w carrier op carrier zero code result)
    (targetIndexIn : E targetIndex n) (targetTag : EdgeSpec E tags targetIndex target)
    (targetEdge : EdgeSpec E word targetIndex targetValue)
    (otherZero : ∀ i tag value, E i n → EdgeSpec E tags i tag → EdgeSpec E word i value →
      tag ≠ target → value = zero) : result = targetValue := by
  classical
  obtain ⟨k, _, succK⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
  obtain ⟨tracker, trackerMap, trackerSpec⟩ := exists_prefixTracker E model omegaSpec hn succK tagsInj wordMap group.1
  have wordInfo := (realize_mapsTo E ![word, n, carrier] 0 1 2).mp wordMap
  have tagInfo := (realize_mapsTo E ![tags, n, tagSet] 0 1 2).mp
    ((realize_injection E ![tags, n, tagSet] 0 1 2).mp tagsInj).1
  have tm := (realize_mapsTo E ![tracker, k, carrier] 0 1 2).mp trackerMap
  have ordN := ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) hn
  have nextInK (i next : M) (hi : E i n) (succ : SuccessorSpec E next i) : E next k := by
    have ordI := ordinal_of_mem E model ordN hi
    have ordNext := ordinal_successor E model ordI succ
    have sub (x : M) (hx : E x next) : E x n := by
      rcases (succ x).mp hx with h | eq
      · exact ordinal_transitive E ordN hi h
      · exact eq.symm ▸ hi
    rcases ordinal_eq_or_mem_of_subset E model ordNext ordN sub with eq | lt
    · exact (succK next).mpr (.inr eq)
    · exact (succK next).mpr (.inl lt)
  have run : RunOn E op carrier zero n word k tracker := by
    refine ⟨succK, trackerMap, ?_, ?_⟩
    · intro empty emptySpec
      have emptyIn : E empty k := by
        obtain ⟨z, zw, hz⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.1
        have eq : empty = z := model_extensionality E model
          (fun x => ⟨fun h => (emptySpec x h).elim, fun h => (hz x h).elim⟩)
        have emptyW : E empty w := eq.symm ▸ zw
        have emptyOrd := ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) emptyW
        have sub : ∀ x, E x empty → E x n := fun x hx => (emptySpec x hx).elim
        rcases ordinal_eq_or_mem_of_subset E model emptyOrd ordN sub with same | before
        · exact (succK empty).mpr (.inr same)
        · exact (succK empty).mpr (.inl before)
      have noTag : ¬ HasTag E tags target empty := by
        rintro ⟨i, hi, _⟩
        exact emptySpec i hi
      exact (trackerSpec empty zero).mpr ⟨emptyIn, .inr ⟨noTag, rfl⟩⟩
    · intro i next old letter new hi succ oldEdge letterEdge newEdge
      have nextIn := nextInK i next hi succ
      have iIn : E i k := (succK i).mpr (.inl hi)
      obtain ⟨tag, tagEdge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i hi
      have letterIn := wordInfo.2 i letter hi letterEdge
      have oldIn := tm.2 i old iIn oldEdge
      by_cases same : tag = target
      · subst tag
        have changes := tracker_hit E model omegaSpec hn succK tagsInj trackerSpec hi nextIn succ tagEdge letterEdge
        obtain ⟨_, _, oldUnique⟩ := ((realize_functionOn E ![tracker, k] 0 1).mp tm.1).2 i iIn
        obtain ⟨_, _, newUnique⟩ := ((realize_functionOn E ![tracker, k] 0 1).mp tm.1).2 next nextIn
        have oldEq := (oldUnique old oldEdge).trans (oldUnique zero changes.1).symm
        have newEq := (newUnique new newEdge).trans (newUnique letter changes.2).symm
        subst old
        subst new
        exact (group.2.2.2.2.1 letter letterIn).1
      · have prefixSub : ∀ j, E j i → E j n := fun j hj => ordinal_transitive E ordN hi hj
        have sameValue := tracker_miss E tagsInj wordMap trackerSpec prefixSub hi succ tagEdge same oldEdge newEdge
        subst new
        have letterZero := otherZero i tag letter hi tagEdge letterEdge same
        subst letter
        exact (group.2.2.2.2.1 old oldIn).2
  have finalEdge : EdgeSpec E tracker n targetValue :=
    (trackerSpec n targetValue).mpr ⟨(succK n).mpr (.inr rfl),
      .inl ⟨targetIndex, targetIndexIn, targetTag, targetEdge⟩⟩
  have targetFold : WordFold E w carrier op carrier zero code targetValue :=
    ⟨n, word, tracker, ⟨n, word, k, hn, pair, wordMap, run⟩, pair, finalEdge⟩
  have codeSpec := (realize_wordCode E ![w, carrier, code] 0 1 2).mpr ⟨n, hn, word, wordMap, pair⟩
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  obtain ⟨_, _, unique⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeSpec
  have value (x : M) (h : WordFold E w carrier op carrier zero code x) :
      E x carrier ∧ Realize E ![w, carrier, op, carrier, zero, code, x] (wordFold 0 1 2 3 4 5 6) :=
    ⟨wordFold_result_mem E h, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr h⟩
  exact (unique result (value result fold)).trans (unique targetValue (value targetValue targetFold)).symm



end OAI.PartitionConsistency.InternalSingleTaggedFold

end

/- InternalLinearIsolator · Frederico Cançado, CC BY 4.0. -/
section

/-! Isolating one coefficient of an internal finite linear relation. -/

namespace OAI.PartitionConsistency.InternalLinearIsolator

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalFields InternalLinearBasis InternalProjectionLinearity
open InternalLinearMapZero InternalLinearMapLetters InternalScalarVectorCancellation InternalSingleTaggedFold
open InternalAlignedCombinationAddition InternalCombinationReordering InternalIndependentSubsets

variable {M : Type*} (E : M → M → Prop)

/-- A linear map that fixes one nonzero term and kills all other terms in a
finite linear relation forces that term's coefficient to vanish. -/
theorem isolator_forces_coefficient_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator n tags word code coefficients target targetIndex targetCoefficient : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tagsInj : Realize E ![tags, n, generating] (injection 0 1 2))
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (terms : ∀ i, E i n → ∃ scalar vector letter, EdgeSpec E coefficients i scalar ∧
      EdgeSpec E tags i vector ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter scalar vector)
    (zeroFold : WordFold E w alphabet eval vectors zero code zero)
    (targetIn : E target vectors) (targetNe : target ≠ zero)
    (fixed : EdgeSpec E operator target target)
    (kills : ∀ i vector, E i n → EdgeSpec E tags i vector → vector ≠ target → EdgeSpec E operator vector zero)
    (targetIndexIn : E targetIndex n) (targetTag : EdgeSpec E tags targetIndex target)
    (targetCoeff : EdgeSpec E coefficients targetIndex targetCoefficient) : targetCoefficient = scalarZero := by
  classical
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tagsInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  obtain ⟨mapped, mappedCode, mappedMap, mappedPair, aligned, mappedFold⟩ :=
    exists_mappedCombinationFold E model omegaSpec hn field space setup linear wordMap pair zeroFold
      (linearMap_zero E model field space linear)
  obtain ⟨letterMap, letterMapSpec, letterSpec⟩ :=
    exists_scaledLetterMap E model setup.1 space.productCart space.actionMap
  obtain ⟨scaled, scaledCode, scaledMap, scaledPair, scaledEdges, scaledFold⟩ :=
    exists_scaledWordFold E model omegaSpec hn space.additiveGroup space.actionMap setup letterMapSpec letterSpec
      mappedMap mappedPair mappedFold
  have mappedInfo := (realize_mapsTo E ![mapped, n, alphabet] 0 1 2).mp mappedMap
  have scaledInfo := (realize_mapsTo E ![scaled, n, vectors] 0 1 2).mp scaledMap
  have term (i scalar vector value : M) (hi : E i n) (ec : EdgeSpec E coefficients i scalar)
      (ev : EdgeSpec E tags i vector) (es : EdgeSpec E scaled i value) :
      ∃ image, EdgeSpec E operator vector image ∧ StepValue E action scalar image value := by
    obtain ⟨scalar', vector', letter, ec', ev', el, letterPair⟩ := terms i hi
    obtain ⟨_, _, cu⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp coeffInfo.1).2 i hi
    obtain ⟨_, _, vu⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagsInfo.1).2 i hi
    have sameScalar := (cu scalar' ec').trans (cu scalar ec).symm
    have sameVector := (vu vector' ev').trans (vu vector ev).symm
    subst scalar'
    subst vector'
    obtain ⟨_, mappedLetter, mappedEdge, scaledLetterEdge⟩ := (scaledEdges i value).mp es
    obtain ⟨scalar', vector', image, inputPair, outputPair, opEdge⟩ := aligned i letter mappedLetter hi el mappedEdge
    obtain ⟨ea, ev⟩ := orderedPair_injective E inputPair letterPair
    subst scalar'
    subst vector'
    obtain ⟨_, s, u, pair', scale⟩ := (letterSpec mappedLetter value).mp scaledLetterEdge
    obtain ⟨es, eu⟩ := orderedPair_injective E pair' outputPair
    subst s
    subst u
    exact ⟨image, opEdge, scale⟩
  obtain ⟨targetValue, targetValueEdge, _⟩ :=
    ((realize_functionOn E ![scaled, n] 0 1).mp scaledInfo.1).2 targetIndex targetIndexIn
  obtain ⟨targetImage, targetImageEdge, targetScale⟩ :=
    term targetIndex targetCoefficient target targetValue targetIndexIn targetCoeff targetTag targetValueEdge
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  obtain ⟨_, _, opUnique⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 target targetIn
  have sameImage := (opUnique targetImage targetImageEdge).trans (opUnique target fixed).symm
  subst targetImage
  have otherZero (i vector value : M) (hi : E i n) (tag : EdgeSpec E tags i vector)
      (edge : EdgeSpec E scaled i value) (different : vector ≠ target) : value = zero := by
    obtain ⟨scalar, scalarEdge, _⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp coeffInfo.1).2 i hi
    obtain ⟨image, imageEdge, scale⟩ := term i scalar vector value hi scalarEdge tag edge
    have opZero := kills i vector hi tag different
    have vectorIn := edge_mem_domain E opInfo.1 imageEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 vector vectorIn
    have same := (unique image imageEdge).trans (unique zero opZero).symm
    subst image
    exact scalar_action_zero E model field space (coeffInfo.2 i scalar hi scalarEdge) scale
  have zeroEq := single_tagged_wordFold E model omegaSpec hn space.additiveGroup tagsInj scaledMap scaledPair
    scaledFold targetIndexIn targetTag targetValueEdge otherZero
  subst targetValue
  by_contra nonzero
  exact targetNe (nonzero_scalar_action_eq_zero E model field space
    (coeffInfo.2 targetIndex targetCoefficient targetIndexIn targetCoeff) nonzero targetIn targetScale)

/-- A family is independent when every member of every internally finite
injective list can be isolated by a linear endomorphism. -/
theorem independent_of_finite_isolators (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (sub : ∀ v, E v generating → E v vectors)
    (nonzero : ∀ v, E v generating → v ≠ zero)
    (isolators : ∀ n tags targetIndex target, E n w →
      Realize E ![tags, n, generating] (injection 0 1 2) → E targetIndex n → EdgeSpec E tags targetIndex target →
      ∃ operator, LinearMapSpec E scalars vectors add action operator ∧ EdgeSpec E operator target target ∧
        ∀ i vector, E i n → EdgeSpec E tags i vector → vector ≠ target → EdgeSpec E operator vector zero) :
    Independent E w scalars vectors generating scalarZero zero alphabet eval := by
  refine ⟨sub, ?_⟩
  intro code coefficients combination zeroFold i c coefficientEdge
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have iIn := edge_mem_domain E coeffInfo.1 coefficientEdge
  have tagsInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  obtain ⟨target, tagEdge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagsInfo.1).2 i iIn
  have targetGenerating := tagsInfo.2 i target iIn tagEdge
  obtain ⟨operator, linear, fixed, kills⟩ := isolators n tags i target hn tagsInj iIn tagEdge
  exact isolator_forces_coefficient_zero E model omegaSpec hn field space setup linear coeffMap tagsInj wordMap
    pair terms zeroFold (sub target targetGenerating) (nonzero target targetGenerating) fixed kills iIn tagEdge coefficientEdge




end OAI.PartitionConsistency.InternalLinearIsolator

end

/- InternalFiniteSeparatorIteration · Frederico Cançado, CC BY 4.0. -/
section

/-! Iterating stable separators over an internal finite list. -/

namespace OAI.PartitionConsistency.InternalFiniteSeparatorIteration

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFields InternalProjectionLinearity
open InternalLinearSeparator InternalIdentityLinear InternalLinearMapFormulas InternalFiniteRanges
open InternalLinearIsolator InternalIndependentSubsets
open InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)
set_option maxHeartbeats 400000

/-- The existence of a linear isolator for a prefix, guarded by the prefix
being at most the length. The bound makes induction valid beyond that length. -/
def prefixIsolator : Formula 9 :=
  let kills : Formula 10 := .all (.all ((Formula.mem 10 8).imp
    ((edge 6 10 11).imp (((Formula.equal 11 7).neg).imp (edge 9 11 5)))))
  let existsIso : Formula 9 := .ex ((linearMap 1 2 3 4 9).conj ((edge 9 7 7).conj kills))
  ((Formula.mem 8 0).disj (Formula.equal 8 0)).imp existsIso

private theorem realize_prefixIsolator (n scalars vectors add action zero tags target segment : M) :
    Realize E ![n, scalars, vectors, add, action, zero, tags, target, segment] prefixIsolator ↔
      (E segment n ∨ segment = n) → ∃ operator, LinearMapSpec E scalars vectors add action operator ∧
        EdgeSpec E operator target target ∧ ∀ i v, E i segment → EdgeSpec E tags i v → v ≠ target → EdgeSpec E operator v zero := by
  simp [prefixIsolator, Realize, realize_linearMap, realize_edge, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Stable pairwise separators can be accumulated over the model's own finite
list, without choosing an infinite family of separators. -/
theorem finite_stable_separators_isolator (model : Models E ZF)
    {w n scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating tags target : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (tagsMap : Realize E ![tags, n, generating] (mapsTo 0 1 2))
    (sub : ∀ v, E v generating → E v vectors) (targetIn : E target vectors)
    (separators : ∀ i v, E i n → EdgeSpec E tags i v → v ≠ target →
      ∃ operator, LinearMapSpec E scalars vectors add action operator ∧ EdgeSpec E operator target target ∧
        EdgeSpec E operator v zero ∧ ∀ j u, E j n → EdgeSpec E tags j u →
          EdgeSpec E operator u u ∨ EdgeSpec E operator u zero) :
    ∃ operator, LinearMapSpec E scalars vectors add action operator ∧ EdgeSpec E operator target target ∧
      ∀ i v, E i n → EdgeSpec E tags i v → v ≠ target → EdgeSpec E operator v zero := by
  classical
  have tagsInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp tagsMap
  have ordN := ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) hn
  let params := ![n, scalars, vectors, add, action, zero, tags, target]
  have atPrefix (segment : M) : Realize E (Fin.snoc params segment) prefixIsolator ↔
      (E segment n ∨ segment = n) → ∃ operator, LinearMapSpec E scalars vectors add action operator ∧
        EdgeSpec E operator target target ∧ ∀ i v, E i segment → EdgeSpec E tags i v → v ≠ target → EdgeSpec E operator v zero :=
    by
      have env : Fin.snoc params segment = ![n, scalars, vectors, add, action, zero, tags, target, segment] := by
        funext i; fin_cases i <;> rfl
      rw [env]
      exact realize_prefixIsolator E n scalars vectors add action zero tags target segment
  have all := omega_induction E model omegaSpec prefixIsolator params (by
    intro empty _ emptySpec
    apply (atPrefix empty).mpr
    intro _
    obtain ⟨identity, identityLinear, identitySpec⟩ := exists_identityLinearMap E model space
    exact ⟨identity, identityLinear, (identitySpec target target).mpr ⟨targetIn, rfl⟩,
      fun i _ hi => (emptySpec i hi).elim⟩) (by
    intro i j _ _ succ ih
    apply (atPrefix j).mpr
    intro jBound
    have iInN : E i n := by
      have iInJ := (succ i).mpr (.inr rfl)
      rcases jBound with jIn | eq
      · exact ordinal_transitive E ordN jIn iInJ
      · exact eq ▸ iInJ
    have prefixSub (k : M) (hk : E k i) : E k n := ordinal_transitive E ordN iInN hk
    obtain ⟨old, oldLinear, oldFixed, oldKills⟩ := (atPrefix i).mp ih (.inl iInN)
    obtain ⟨current, currentEdge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagsInfo.1).2 i iInN
    have currentGenerating := tagsInfo.2 i current iInN currentEdge
    by_cases eq : current = target
    · refine ⟨old, oldLinear, oldFixed, ?_⟩
      intro k v hk edge different
      rcases (succ k).mp hk with before | same
      · exact oldKills k v before edge different
      · subst k
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagsInfo.1).2 i iInN
        have sameValue := (unique v edge).trans (unique current currentEdge).symm
        exact (different (sameValue.trans eq)).elim
    · obtain ⟨separator, separatorLinear, separatorFixed, separatorKills, stable⟩ := separators i current iInN currentEdge eq
      let p : Formula 4 := (rangeAt 0 1 3).conj ((Formula.equal 3 2).neg)
      obtain ⟨oldSet, oldSetSpec⟩ := (realize_separation E p).mp
        (model _ (IsZFAxiom.separation p)) ![tags, i, target] generating
      have oldSetMember (v : M) : E v oldSet ↔ E v generating ∧ (∃ k, E k i ∧ EdgeSpec E tags k v) ∧ v ≠ target := by
        have eval : Realize E (Fin.snoc ![tags, i, target] v) p ↔
            (∃ k, E k i ∧ EdgeSpec E tags k v) ∧ v ≠ target := by
          simp [p, Realize, realize_rangeAt, RangeAt, Fin.snoc, Fin.castPred, Fin.castLT]
        exact (oldSetSpec v).trans (and_congr_right fun _ => eval)
      have oldSub (v : M) (hv : E v oldSet) : E v vectors := sub v ((oldSetMember v).mp hv).1
      have oldKillSet (v : M) (hv : E v oldSet) : EdgeSpec E old v zero := by
        obtain ⟨_, ⟨k, hk, tag⟩, ne⟩ := (oldSetMember v).mp hv
        exact oldKills k v hk tag ne
      have newStable (v : M) (hv : E v oldSet) : EdgeSpec E separator v v ∨ EdgeSpec E separator v zero := by
        obtain ⟨_, ⟨k, hk, tag⟩, _⟩ := (oldSetMember v).mp hv
        exact stable k v (prefixSub k hk) tag
      obtain ⟨combined, combinedLinear, combinedFixed, combinedCurrent, combinedOld⟩ :=
        extend_isolator E model field space oldLinear separatorLinear targetIn (sub current currentGenerating)
          oldFixed separatorFixed separatorKills oldSub oldKillSet newStable
      refine ⟨combined, combinedLinear, combinedFixed, ?_⟩
      intro k v hk tag different
      rcases (succ k).mp hk with before | same
      · have vGenerating := tagsInfo.2 k v (prefixSub k before) tag
        exact combinedOld v ((oldSetMember v).mpr ⟨vGenerating, ⟨k, before, tag⟩, different⟩)
      · subst k
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagsInfo.1).2 i iInN
        have sameValue := (unique v tag).trans (unique current currentEdge).symm
        exact sameValue.symm ▸ combinedCurrent)
  exact (atPrefix n).mp (all n hn) (.inr rfl)

/-- Stable separators for each pair in every internal finite list imply that
the family is internally linearly independent. -/
theorem independent_of_stable_pairwise_separators (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : InternalLinearBasis.CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (sub : ∀ v, E v generating → E v vectors)
    (nonzero : ∀ v, E v generating → v ≠ zero)
    (separators : ∀ n tags targetIndex target, E n w →
      Realize E ![tags, n, generating] (injection 0 1 2) → E targetIndex n → EdgeSpec E tags targetIndex target →
      ∀ i v, E i n → EdgeSpec E tags i v → v ≠ target →
        ∃ operator, LinearMapSpec E scalars vectors add action operator ∧ EdgeSpec E operator target target ∧
          EdgeSpec E operator v zero ∧ ∀ j u, E j n → EdgeSpec E tags j u →
            EdgeSpec E operator u u ∨ EdgeSpec E operator u zero) :
    Independent E w scalars vectors generating scalarZero zero alphabet eval := by
  apply independent_of_finite_isolators E model omegaSpec field space setup sub nonzero
  intro n tags targetIndex target hn tagsInj targetIndexIn targetTag
  have tagsMap := ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  have tagsInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp tagsMap
  have targetIn := sub target (tagsInfo.2 targetIndex target targetIndexIn targetTag)
  obtain ⟨operator, linear, fixed, kills⟩ :=
    finite_stable_separators_isolator E model omegaSpec hn field space tagsMap sub targetIn
      (separators n tags targetIndex target hn tagsInj targetIndexIn targetTag)
  exact ⟨operator, linear, fixed, kills⟩




end OAI.PartitionConsistency.InternalFiniteSeparatorIteration

end

/- InternalBitCharacterIndependence · Frederico Cançado, CC BY 4.0. -/
section

/-! Internal independence from distinct zero-one operator characters. -/

namespace OAI.PartitionConsistency.InternalBitCharacterIndependence

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFields InternalLinearBasis
open InternalProjectionLinearity InternalLinearComplement InternalIndependentSubsets InternalFiniteSeparatorIteration

variable {M : Type*} (E : M → M → Prop)

/-- Nonzero common zero-one eigenvectors carrying distinct internal character
sets are internally linearly independent. -/
theorem independent_of_distinct_bitCharacters (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval indices family labels characters : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (sub : ∀ v, E v generating → E v vectors)
    (nonzero : ∀ v, E v generating → v ≠ zero)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (operatorLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (labelsMap : Realize E ![labels, generating, characters] (mapsTo 0 1 2))
    (labelSub : ∀ v label, E v generating → EdgeSpec E labels v label → ∀ i, E i label → E i indices)
    (labelInjective : ∀ u v lu lv, E u generating → E v generating →
      EdgeSpec E labels u lu → EdgeSpec E labels v lv → lu = lv → u = v)
    (eigen : ∀ i op v label, E i indices → EdgeSpec E family i op → E v generating → EdgeSpec E labels v label →
      (E i label → EdgeSpec E op v v) ∧ (¬ E i label → EdgeSpec E op v zero)) :
    Independent E w scalars vectors generating scalarZero zero alphabet eval := by
  classical
  have labelInfo := (realize_mapsTo E ![labels, generating, characters] 0 1 2).mp labelsMap
  apply independent_of_stable_pairwise_separators E model omegaSpec field space setup sub nonzero
  intro n tags targetIndex target hn tagsInj targetIndexIn targetTag i v hi tag different
  have tagInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  have targetGen := tagInfo.2 targetIndex target targetIndexIn targetTag
  have vGen := tagInfo.2 i v hi tag
  obtain ⟨targetLabel, targetLabelEdge, _⟩ := ((realize_functionOn E ![labels, generating] 0 1).mp labelInfo.1).2 target targetGen
  obtain ⟨vLabel, vLabelEdge, _⟩ := ((realize_functionOn E ![labels, generating] 0 1).mp labelInfo.1).2 v vGen
  have labelsNe : targetLabel ≠ vLabel := by
    intro eq
    exact different (labelInjective v target vLabel targetLabel vGen targetGen vLabelEdge targetLabelEdge eq.symm)
  have difference : ∃ k, E k indices ∧ ((E k targetLabel ∧ ¬ E k vLabel) ∨ (¬ E k targetLabel ∧ E k vLabel)) := by
    by_contra absent
    apply labelsNe
    apply model_extensionality E model
    intro k
    constructor
    · intro kt
      by_contra kv
      exact absent ⟨k, labelSub target targetLabel targetGen targetLabelEdge k kt, .inl ⟨kt, kv⟩⟩
    · intro kv
      by_contra kt
      exact absent ⟨k, labelSub v vLabel vGen vLabelEdge k kv, .inr ⟨kt, kv⟩⟩
  obtain ⟨k, kIn, opposite⟩ := difference
  obtain ⟨op, opEdge, _⟩ := ((realize_functionOn E ![family, indices] 0 1).mp familyOn).2 k kIn
  have linear := operatorLinear k op kIn opEdge
  rcases opposite with ⟨targetBit, vBit⟩ | ⟨targetBit, vBit⟩
  · refine ⟨op, linear, (eigen k op target targetLabel kIn opEdge targetGen targetLabelEdge).1 targetBit,
      (eigen k op v vLabel kIn opEdge vGen vLabelEdge).2 vBit, ?_⟩
    intro j u hj tagU
    have uGen := tagInfo.2 j u hj tagU
    obtain ⟨uLabel, uLabelEdge, _⟩ := ((realize_functionOn E ![labels, generating] 0 1).mp labelInfo.1).2 u uGen
    by_cases bit : E k uLabel
    · exact .inl ((eigen k op u uLabel kIn opEdge uGen uLabelEdge).1 bit)
    · exact .inr ((eigen k op u uLabel kIn opEdge uGen uLabelEdge).2 bit)
  · obtain ⟨complement, complementLinear, equation⟩ := exists_linearComplement E model space linear
    have complementInfo := (realize_mapsTo E ![complement, vectors, vectors] 0 1 2).mp complementLinear.1
    have compValues (u : M) (hu : E u generating) : ∃ out, EdgeSpec E complement u out ∧
        (EdgeSpec E op u u → out = zero) ∧ (EdgeSpec E op u zero → out = u) := by
      have uIn := sub u hu
      obtain ⟨out, edge, _⟩ := ((realize_functionOn E ![complement, vectors] 0 1).mp complementInfo.1).2 u uIn
      exact ⟨out, edge, complement_swaps_zero_and_fixed E model space complementLinear.1 equation uIn edge⟩
    obtain ⟨targetOut, targetOutEdge, _, targetKilled⟩ := compValues target targetGen
    obtain ⟨vOut, vOutEdge, vFixed, _⟩ := compValues v vGen
    have targetEq := targetKilled ((eigen k op target targetLabel kIn opEdge targetGen targetLabelEdge).2 targetBit)
    have vEq := vFixed ((eigen k op v vLabel kIn opEdge vGen vLabelEdge).1 vBit)
    refine ⟨complement, complementLinear, targetEq ▸ targetOutEdge, vEq ▸ vOutEdge, ?_⟩
    intro j u hj tagU
    have uGen := tagInfo.2 j u hj tagU
    obtain ⟨uLabel, uLabelEdge, _⟩ := ((realize_functionOn E ![labels, generating] 0 1).mp labelInfo.1).2 u uGen
    obtain ⟨out, outEdge, wasFixed, wasKilled⟩ := compValues u uGen
    by_cases bit : E k uLabel
    · exact .inr ((wasFixed ((eigen k op u uLabel kIn opEdge uGen uLabelEdge).1 bit)) ▸ outEdge)
    · exact .inl ((wasKilled ((eigen k op u uLabel kIn opEdge uGen uLabelEdge).2 bit)) ▸ outEdge)



end OAI.PartitionConsistency.InternalBitCharacterIndependence

end

/- InternalFiniteCompressedIndependence · Frederico Cançado, CC BY 4.0. -/
section

/-! Independence of finitely selected compressed-character witnesses. -/

namespace OAI.PartitionConsistency.InternalFiniteCompressedIndependence

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalProjectionLinearity InternalIndependentSubsets InternalCoordinateTags
open InternalFiniteCompressedWitnesses InternalCompressedOperatorFamily InternalCompressedFamilyEigen
open InternalBitCharacterIndependence InternalCompressedCharacters InternalCompressedWitnessUnique

variable {M : Type*} (E : M → M → Prop)

/-- An internally finite injective enumeration of compressed characters has
an injectively indexed, internally independent family of witnesses. -/
theorem exists_independent_finiteCompressedWitnesses (model : Models E ZF)
    {w n scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap projection d characterSet enumeration : M}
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
    (enumerationInj : Realize E ![enumeration, n, characterSet] (injection 0 1 2))
    (characters : ∀ character, E character characterSet →
      CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character)
    (charSub : ∀ character, E character characterSet → ∀ i, E i character → E i indices) :
    ∃ witnesses image, Realize E ![witnesses, n, vectors] (injection 0 1 2) ∧
      (∀ v, E v image ↔ ∃ i, E i n ∧ EdgeSpec E witnesses i v) ∧
      (∀ i vector, E i n → EdgeSpec E witnesses i vector → ∃ character graph,
        EdgeSpec E enumeration i character ∧
          CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph) ∧
      Independent E w scalars vectors image scalarZero zero alphabet eval := by
  have enumMap := ((realize_injection E ![enumeration, n, characterSet] 0 1 2).mp enumerationInj).1
  have enumInfo := (realize_injection E ![enumeration, n, characterSet] 0 1 2).mp enumerationInj
  have enumMaps := (realize_mapsTo E ![enumeration, n, characterSet] 0 1 2).mp enumMap
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have coefficientMaps (v g : M) (edge : EdgeSpec E coefficientMap v g) :
      Realize E ![g, basis, scalars] (mapsTo 0 1 2) := by
    have vIn := edge_mem_domain E coeffInfo.1 edge
    exact ((finiteSpec g).mp (coeffInfo.2 v g vIn edge)).1
  have operatorMap (i op : M) (edge : EdgeSpec E family i op) : Realize E ![op, vectors, vectors] (mapsTo 0 1 2) := by
    have iIn := edge_mem_domain E familyOn edge
    exact (familyLinear i op iIn edge).1
  obtain ⟨witnesses, witnessMap, selected⟩ :=
    exists_finiteCompressedWitnesses E model omegaSpec hn enumMap characters
  have witnessInj := finiteCompressedWitnesses_injective E model omegaSpec field space setup basisSpec familyOn
    operatorMap coeffInfo.1 coeffSpec coefficientMaps charSub enumerationInj witnessMap selected
  obtain ⟨image, inverse, imageSpec, inverseInj, inverseEdges⟩ := exists_injectionImageInverse E model witnessInj
  have inverseMap := ((realize_injection E ![inverse, image, n] 0 1 2).mp inverseInj).1
  obtain ⟨labels, labelsMap, labelEdges⟩ := exists_composition E model inverseMap enumMap
  obtain ⟨compressedFamily, compressedOn, compressedEdges⟩ :=
    exists_compressedOperatorFamily E model space familyOn familyLinear projectionLinear
  have witnessInfo := (realize_mapsTo E ![witnesses, n, vectors] 0 1 2).mp witnessMap
  have inverseInfo := (realize_injection E ![inverse, image, n] 0 1 2).mp inverseInj
  have imageSub (v : M) (hv : E v image) : E v vectors := by
    obtain ⟨i, hi, edge⟩ := (imageSpec v).mp hv
    exact witnessInfo.2 i v hi edge
  have imageNonzero (v : M) (hv : E v image) : v ≠ zero := by
    obtain ⟨i, hi, edge⟩ := (imageSpec v).mp hv
    obtain ⟨_, _, _, witness⟩ := selected i v hi edge
    exact witness.2.1
  have labelSub (v label : M) (hv : E v image) (edge : EdgeSpec E labels v label) : ∀ i, E i label → E i indices := by
    obtain ⟨_, j, inverseEdge, enumEdge⟩ := (labelEdges v label).mp edge
    have jIn := ((inverseEdges v j).mp inverseEdge).2.1
    exact charSub label (enumMaps.2 j label jIn enumEdge)
  have labelInjective (u v lu lv : M) (hu : E u image) (hv : E v image)
      (eu : EdgeSpec E labels u lu) (ev : EdgeSpec E labels v lv) (same : lu = lv) : u = v := by
    obtain ⟨_, i, ui, ie⟩ := (labelEdges u lu).mp eu
    obtain ⟨_, j, vj, je⟩ := (labelEdges v lv).mp ev
    have iIn := ((inverseEdges u i).mp ui).2.1
    have jIn := ((inverseEdges v j).mp vj).2.1
    subst lv
    have sameIndex := enumInfo.2 i j lu iIn jIn ie je
    subst j
    exact inverseInfo.2 u v i hu hv ui vj
  have eigen (i op v label : M) (hi : E i indices) (edge : EdgeSpec E compressedFamily i op)
      (hv : E v image) (labelEdge : EdgeSpec E labels v label) :
      (E i label → EdgeSpec E op v v) ∧ (¬ E i label → EdgeSpec E op v zero) := by
    obtain ⟨_, j, invEdge, enumEdge⟩ := (labelEdges v label).mp labelEdge
    obtain ⟨_, jIn, witnessEdge⟩ := (inverseEdges v j).mp invEdge
    obtain ⟨character, graph, charEdge, witness⟩ := selected j v jIn witnessEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![enumeration, n] 0 1).mp enumMaps.1).2 j jIn
    have sameLabel := (unique character charEdge).trans (unique label enumEdge).symm
    subst character
    obtain ⟨_, original, originalEdge, opLinear, opEdges⟩ := (compressedEdges i op).mp edge
    exact compressedWitness_family_eigen E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
      projectionLinear.1 projectionLaw witness hi original originalEdge opLinear opEdges
  have indep := independent_of_distinct_bitCharacters E model omegaSpec field space setup imageSub imageNonzero
    compressedOn (fun i op _ edge => ((compressedEdges i op).mp edge).2.choose_spec.2.1)
    labelsMap labelSub labelInjective eigen
  exact ⟨witnesses, image, witnessInj, imageSpec, selected, indep⟩



end OAI.PartitionConsistency.InternalFiniteCompressedIndependence

end

/- InternalCompressedRankBridge · Frederico Cançado, CC BY 4.0. -/
section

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



end OAI.PartitionConsistency.InternalCompressedRankBridge

end

/- InternalCompressedCharacterFinite · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite compressed joint-character sets in arbitrary ZF models. -/

namespace OAI.PartitionConsistency.InternalCompressedCharacterFinite

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalProjectionLinearity InternalIndependentSubsets InternalLinearSpan
open InternalFiniteSets InternalFiniteOrdinalTypes InternalFiniteRank InternalCompressedRankBridge InternalCompressedCharacters

variable {M : Type*} (E : M → M → Prop)

/-- For a finite subset of a basis, every set of compressed bit-valued
joint characters is internally finite. -/
theorem compressedCharacters_finite (model : Models E ZF)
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
    Realize E ![characterSet] finiteFormula := by
  obtain ⟨w', hw', m, hm, coordEnum, coordInj, coordSurj⟩ := (realize_finiteFormula E d).mp selectedFinite
  have omegaEq := omega_unique E model hw' omegaSpec
  subst w'
  obtain ⟨n, hn, succ⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 m hm
  apply compressedCharacters_finite_of_rankBound E model omegaSpec hn field space setup basisSpec finiteSpec
    coeffMap coeffSpec projectionLinear projectionLaw familyOn familyLinear characters charSub
  intro witnesses image witnessInj imageSpec independent imageSpan
  have witnessInfo := (realize_injection E ![witnesses, n, vectors] 0 1 2).mp witnessInj
  have witnessMap := (realize_mapsTo E ![witnesses, n, vectors] 0 1 2).mp witnessInfo.1
  have intoImage : Realize E ![witnesses, n, image] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![witnesses, n, image] 0 1 2).mpr
      ⟨witnessMap.1, fun i v hi edge => (imageSpec v).mpr ⟨i, hi, edge⟩⟩
  have imageInj : Realize E ![witnesses, n, image] (injection 0 1 2) :=
    (realize_injection E ![witnesses, n, image] 0 1 2).mpr ⟨intoImage, witnessInfo.2⟩
  have imageSurj : Realize E ![witnesses, n, image] (surjection 0 1 2) :=
    (realize_surjection E ![witnesses, n, image] 0 1 2).mpr ⟨intoImage, fun v hv => (imageSpec v).mp hv⟩
  exact finite_rank_no_successor_family E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    m hm d image coordEnum witnesses n succ coordInj coordSurj imageInj imageSurj selectedSub independent imageSpan



end OAI.PartitionConsistency.InternalCompressedCharacterFinite

end

/- InternalFiniteCompressedStagesComplete · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite compressed-character stages without a separate rank assumption. -/

namespace OAI.PartitionConsistency.InternalFiniteCompressedStagesComplete

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalBasisLinearProjection InternalPointwiseOperations InternalFiniteSets
open InternalOwnerHartogs InternalPowerSets InternalPointReachabilitySystem InternalCompressedCharacters
open InternalCompressedCharacterStages InternalCompressedCharacterFinite

variable {M : Type*} (E : M → M → Prop)

/-- A basis and linear operator family yield finite compressed-character
stages for every point-reachability system, with no assumed character bound. -/
theorem exists_finiteCompressedCharacterStages_of_basis (model : Models E ZF)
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
    (charactersSub : ∀ character, E character characters → ∀ i, E i character → E i indices)
    (system : PointReachabilitySystem E w labels basis transitions) :
    ∃ subsets characterGraph powers stages,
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
      ∀ pair stage, EdgeSpec E stages pair stage → Realize E ![stage] finiteFormula := by
  apply exists_finiteCompressedCharacterStages E model system
  intro d dSub dFinite result resultSpec
  obtain ⟨finiteSpace, canonical, projection, finiteSpec, canonicalInj, canonicalSpec, projectionLinear, projectionLaw, _⟩ :=
    exists_basisLinearProjection E model omegaSpec field space setup basisSpec (selected := d)
  have canonicalMap := ((realize_injection E ![canonical, vectors, finiteSpace] 0 1 2).mp canonicalInj).1
  have canonicalOn := ((realize_mapsTo E ![canonical, vectors, finiteSpace] 0 1 2).mp canonicalMap).1
  have same : canonical = coefficientMap := graph_eq_of_edges E model canonicalOn coeffOn (by
    intro v g
    exact (canonicalSpec v g).trans (coeffSpec v g).symm)
  subst canonical
  apply compressedCharacters_finite E model omegaSpec field space setup basisSpec finiteSpec canonicalMap coeffSpec
    projectionLinear projectionLaw familyOn familyLinear dFinite dSub
  · intro character h
    exact ((resultSpec character).mp h).2
  · intro character h i hi
    exact charactersSub character ((resultSpec character).mp h).1 i hi



end OAI.PartitionConsistency.InternalFiniteCompressedStagesComplete

end

/- InternalUniformStagePriorityComplete · Frederico Cançado, CC BY 4.0. -/
section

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





end OAI.PartitionConsistency.InternalUniformStagePriorityComplete

end

/- InternalCompressedEligibilityMeaning · Frederico Cançado, CC BY 4.0. -/
section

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





end OAI.PartitionConsistency.InternalCompressedEligibilityMeaning

end
