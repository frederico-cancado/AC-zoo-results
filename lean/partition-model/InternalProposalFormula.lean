import InternalProposalTailUnique

/-! First-order encoding of the canonical proposal relation. -/

namespace OAI.PartitionConsistency.InternalProposalFormula

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalBasisCoordinates InternalPowerSets InternalMinimalDependentDeletion
open InternalIndependentImageKernel InternalUniformSourceBlocks InternalCanonicalBasisProjection
open InternalFirstDependentFormula InternalLeastDependentSubset
open InternalProposalTailUnique InternalZeroWordFold InternalSetOperations
open InternalWellOrderCodes

variable {M : Type*} (E : M → M → Prop)

/-- First-order proposal relation. Parameters are the ambient structures,
history, fixed order and support transitions, followed by the output block. -/
def proposalBody : Formula 30 :=
    ((rename ![12,13,20] pastBlockUnion).conj
    ((rename ![3,4,20,2,11,21] coordinateProjection).conj
    ((rename ![10,21,9,2,22] projectedFamily).conj
    ((rename ![0,1,2,4,5,7,8,22,14,15,16,23] (firstOrDefault indexedDependent)).conj
    ((Formula.all ((Formula.mem 30 23).imp (Formula.mem 30 9))).conj
    ((rename ![23,24] firstIndex).conj
    ((subsetImage 10 23 25).conj ((edge 10 24 26).conj
    ((rename ![0,1,2,25,4,5,6,7,8,21,26,27] normalizedKernel).conj
    ((Formula.all ((rename ![0,1,2,25,4,5,6,7,8,21,26,30] normalizedKernel).imp (Formula.equal 30 27))).conj
    ((edge 11 27 28).conj ((supportSpec 3 4 28 29).conj
      (rename ![17,18,29,19] sourceBlockValue)))))))))))))

def proposalFormula : Formula 20 :=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex proposalBody)))))))))

/-- Semantic reading of the first-order proposal relation. -/
def ProposalMeaning (w scalars vectors basis scalarZero zero one alphabet eval theta original
    coefficientMap previous blocks finiteSets priority fallback indices transitions block : M) : Prop :=
  ∃ selected projection projected chosen point generating pivot vector graph support,
    Realize E ![previous, blocks, selected] pastBlockUnion ∧
    Realize E ![basis, scalarZero, selected, vectors, coefficientMap, projection] coordinateProjection ∧
    Realize E ![original, projection, theta, vectors, projected] projectedFamily ∧
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, scalarZero, zero, alphabet, eval, projected] finiteSets) priority) fallback) chosen)
      (firstOrDefault indexedDependent) ∧
    (∀ i, E i chosen → E i theta) ∧ Realize E (Fin.snoc ![chosen] point) firstIndex ∧
    (∀ v, E v generating ↔ ∃ i, E i chosen ∧ EdgeSpec E original i v) ∧ EdgeSpec E original point pivot ∧
    Realize E (Fin.snoc ![w, scalars, vectors, generating, scalarZero, zero, one,
      alphabet, eval, projection, pivot] vector) normalizedKernel ∧
    (∀ other, Realize E (Fin.snoc ![w, scalars, vectors, generating, scalarZero, zero, one,
      alphabet, eval, projection, pivot] other) normalizedKernel → other = vector) ∧
    EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph support ∧
    Realize E ![indices, transitions, support, block] sourceBlockValue

def ProposalBodyMeaning (v : Fin 30 → M) : Prop :=
     Realize E ![v 12, v 13, v 20] pastBlockUnion ∧
      Realize E ![v 3, v 4, v 20, v 2, v 11, v 21] coordinateProjection ∧
      Realize E ![v 10, v 21, v 9, v 2, v 22] projectedFamily ∧
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![v 0, v 1, v 2, v 4, v 5, v 7, v 8, v 22] (v 14)) (v 15)) (v 16)) (v 23))
        (firstOrDefault indexedDependent) ∧
      (∀ i, E i (v 23) → E i (v 9)) ∧ Realize E (Fin.snoc ![v 23] (v 24)) firstIndex ∧
      (∀ x, E x (v 25) ↔ ∃ i, E i (v 23) ∧ EdgeSpec E (v 10) i x) ∧ EdgeSpec E (v 10) (v 24) (v 26) ∧
      Realize E (Fin.snoc ![v 0, v 1, v 2, v 25, v 4, v 5, v 6, v 7, v 8, v 21, v 26] (v 27)) normalizedKernel ∧
      (∀ other, Realize E (Fin.snoc ![v 0, v 1, v 2, v 25, v 4, v 5, v 6, v 7, v 8, v 21, v 26] other) normalizedKernel → other = v 27) ∧
      EdgeSpec E (v 11) (v 27) (v 28) ∧ SupportSpec E (v 3) (v 4) (v 28) (v 29) ∧
      Realize E ![v 17, v 18, v 29, v 19] sourceBlockValue

theorem realize_proposalBody (v : Fin 30 → M) :
    Realize E v proposalBody ↔ ProposalBodyMeaning E v := by
  have env0 : v ∘ ![12, 13, 20] = ![v 12, v 13, v 20] := by
    funext i; fin_cases i <;> rfl
  have env1 : v ∘ ![3, 4, 20, 2, 11, 21] = ![v 3, v 4, v 20, v 2, v 11, v 21] := by
    funext i; fin_cases i <;> rfl
  have env2 : v ∘ ![10, 21, 9, 2, 22] = ![v 10, v 21, v 9, v 2, v 22] := by
    funext i; fin_cases i <;> rfl
  have env3 : v ∘ ![0, 1, 2, 4, 5, 7, 8, 22, 14, 15, 16, 23] = ![v 0, v 1, v 2, v 4, v 5, v 7, v 8, v 22, v 14, v 15, v 16, v 23] := by
    funext i; fin_cases i <;> rfl
  have env4 : v ∘ ![23, 24] = ![v 23, v 24] := by
    funext i; fin_cases i <;> rfl
  have env5 : v ∘ ![0, 1, 2, 25, 4, 5, 6, 7, 8, 21, 26, 27] = ![v 0, v 1, v 2, v 25, v 4, v 5, v 6, v 7, v 8, v 21, v 26, v 27] := by
    funext i; fin_cases i <;> rfl
  have env6 : v ∘ ![17, 18, 29, 19] = ![v 17, v 18, v 29, v 19] := by
    funext i; fin_cases i <;> rfl
  have envOther (x : M) : Fin.snoc v x ∘ ![0, 1, 2, 25, 4, 5, 6, 7, 8, 21, 26, 30] = ![v 0, v 1, v 2, v 25, v 4, v 5, v 6, v 7, v 8, v 21, v 26, x] := by
    funext i; fin_cases i <;> rfl
  have snoc9 (x : M) : (Fin.snoc v x : Fin 31 → M) 9 = v 9 := by rfl
  have snoc23 (x : M) : (Fin.snoc v x : Fin 31 → M) 23 = v 23 := by rfl
  have snoc27 (x : M) : (Fin.snoc v x : Fin 31 → M) 27 = v 27 := by rfl
  have snoc30 (x : M) : (Fin.snoc v x : Fin 31 → M) 30 = x := by rfl
  have eqChoice : ![v 0, v 1, v 2, v 4, v 5, v 7, v 8, v 22, v 14, v 15, v 16, v 23] =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![v 0, v 1, v 2, v 4, v 5, v 7, v 8, v 22] (v 14)) (v 15)) (v 16)) (v 23) := by
    funext i; fin_cases i <;> rfl
  have eqPoint : ![v 23, v 24] = Fin.snoc ![v 23] (v 24) := by
    funext i; fin_cases i <;> rfl
  have eqVector (x : M) : ![v 0, v 1, v 2, v 25, v 4, v 5, v 6, v 7, v 8, v 21, v 26, x] =
      Fin.snoc ![v 0, v 1, v 2, v 25, v 4, v 5, v 6, v 7, v 8, v 21, v 26] x := by
    funext i; fin_cases i <;> rfl
  simp only [proposalBody, ProposalBodyMeaning, Realize, realize_rename, realize_edge, realize_subsetImage, realize_supportSpec,
    env0, env1, env2, env3, env4, env5, env6, envOther, snoc9, snoc23, snoc27, snoc30, eqChoice, eqPoint, eqVector]

/-- Semantic reading before naming the ten existential witnesses. -/
def ProposalFormulaMeaning (params : Fin 20 → M) : Prop :=
  ∃ selected projection projected chosen point generating pivot vector graph support,
    ProposalBodyMeaning E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params selected) projection) projected)
        chosen) point) generating) pivot) vector) graph) support)

theorem realize_proposalFormula (params : Fin 20 → M) :
    Realize E params proposalFormula ↔ ProposalFormulaMeaning E params := by
  simp only [proposalFormula, ProposalFormulaMeaning, Realize, realize_proposalBody]

theorem proposalFormulaMeaning_named (w scalars vectors basis scalarZero zero one alphabet eval theta original
    coefficientMap previous blocks finiteSets priority fallback indices transitions block : M) :
    ProposalFormulaMeaning E ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap, previous, blocks, finiteSets, priority, fallback, indices, transitions, block] ↔
    ProposalMeaning E w scalars vectors basis scalarZero zero one alphabet eval theta original
      coefficientMap previous blocks finiteSets priority fallback indices transitions block := by
  simp only [ProposalFormulaMeaning, ProposalMeaning]
  apply exists_congr; intro selected
  apply exists_congr; intro projection
  apply exists_congr; intro projected
  apply exists_congr; intro chosen
  apply exists_congr; intro point
  apply exists_congr; intro generating
  apply exists_congr; intro pivot
  apply exists_congr; intro vector
  apply exists_congr; intro graph
  apply exists_congr; intro support
  let env : Fin 30 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap, previous, blocks, finiteSets, priority, fallback, indices, transitions, block]) selected) projection) projected) chosen) point) generating) pivot) vector) graph) support
  change ProposalBodyMeaning E env ↔ _
  have e0 : env 0 = w := by rfl
  have e1 : env 1 = scalars := by rfl
  have e2 : env 2 = vectors := by rfl
  have e3 : env 3 = basis := by rfl
  have e4 : env 4 = scalarZero := by rfl
  have e5 : env 5 = zero := by rfl
  have e6 : env 6 = one := by rfl
  have e7 : env 7 = alphabet := by rfl
  have e8 : env 8 = eval := by rfl
  have e9 : env 9 = theta := by rfl
  have e10 : env 10 = original := by rfl
  have e11 : env 11 = coefficientMap := by rfl
  have e12 : env 12 = previous := by rfl
  have e13 : env 13 = blocks := by rfl
  have e14 : env 14 = finiteSets := by rfl
  have e15 : env 15 = priority := by rfl
  have e16 : env 16 = fallback := by rfl
  have e17 : env 17 = indices := by rfl
  have e18 : env 18 = transitions := by rfl
  have e19 : env 19 = block := by rfl
  have e20 : env 20 = selected := by rfl
  have e21 : env 21 = projection := by rfl
  have e22 : env 22 = projected := by rfl
  have e23 : env 23 = chosen := by rfl
  have e24 : env 24 = point := by rfl
  have e25 : env 25 = generating := by rfl
  have e26 : env 26 = pivot := by rfl
  have e27 : env 27 = vector := by rfl
  have e28 : env 28 = graph := by rfl
  have e29 : env 29 = support := by rfl
  simp only [ProposalBodyMeaning, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29]

theorem proposalMeaning_iff_witness (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta original coefficientMap
      previous blocks finiteSets priority fallback indices transitions block : M}
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g) :
    ProposalMeaning E w scalars vectors basis scalarZero zero one alphabet eval theta original
      coefficientMap previous blocks finiteSets priority fallback indices transitions block ↔
    ProposalWitness E w scalars vectors basis scalarZero zero one alphabet eval theta original
      coefficientMap previous blocks finiteSets priority fallback indices transitions block := by
  constructor
  · rintro ⟨selected, projection, projected, chosen, point, generating, pivot, vector, graph, support,
      unionSpec, projectionSpec, projectedSpec, chosenSpec, chosenSub, pointSpec, generatingSpec, pivotSpec,
      normalized, normalizedUnique, coeffEdge, supportSpec, blockValue⟩
    obtain ⟨square, edges, squareSpec, adj, blockSpec⟩ :=
      (realize_sourceBlockValue E indices transitions support block).mp blockValue
    exact ⟨selected, projection, projected, chosen, point, generating, pivot, vector, graph, support, edges,
      unionSpec, projectionSpec, projectedSpec, chosenSpec, chosenSub, pointSpec, generatingSpec, pivotSpec,
      normalized, normalizedUnique, ((coeffSpec vector graph).mp coeffEdge).2, supportSpec,
      adjacency_edges E model squareSpec adj, blockSpec⟩
  · rintro ⟨selected, projection, projected, chosen, point, generating, pivot, vector, graph, support, edges,
      unionSpec, projectionSpec, projectedSpec, chosenSpec, chosenSub, pointSpec, generatingSpec, pivotSpec,
      normalized, normalizedUnique, graphSpec, supportSpec, edgeSpec, blockSpec⟩
    have vectorIn : E vector vectors := by
      obtain ⟨_, _, fold⟩ := graphSpec
      exact wordFold_result_mem E fold
    obtain ⟨single, singleSpec⟩ := unorderedPair_exists E model support support
    have supportIn : E support single := (singleSpec support).mpr (.inl rfl)
    obtain ⟨blockMap, blockOn, blockMapSpec⟩ := exists_uniformSourceBlocks E model indices transitions single
    obtain ⟨canonical, canonicalEdge, _⟩ := ((realize_functionOn E ![blockMap, single] 0 1).mp blockOn).2 support supportIn
    obtain ⟨_, square, canonicalEdges, squareSpec, adj, canonicalSpec⟩ := (blockMapSpec support canonical).mp canonicalEdge
    have value := (realize_sourceBlockValue E indices transitions support canonical).mpr
      ⟨square, canonicalEdges, squareSpec, adj, canonicalSpec⟩
    have same := sourceBlock_eq_of_adjacency E model value edgeSpec blockSpec
    subst canonical
    exact ⟨selected, projection, projected, chosen, point, generating, pivot, vector, graph, support,
      unionSpec, projectionSpec, projectedSpec, chosenSpec, chosenSub, pointSpec, generatingSpec, pivotSpec,
      normalized, normalizedUnique, (coeffSpec vector graph).mpr ⟨vectorIn, graphSpec⟩, supportSpec, value⟩

theorem realize_proposalFormula_iff_witness (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta original coefficientMap
      previous blocks finiteSets priority fallback indices transitions block : M}
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g) :
    Realize E ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original,
      coefficientMap, previous, blocks, finiteSets, priority, fallback, indices, transitions, block] proposalFormula ↔
    ProposalWitness E w scalars vectors basis scalarZero zero one alphabet eval theta original
      coefficientMap previous blocks finiteSets priority fallback indices transitions block :=
  (realize_proposalFormula E _).trans ((proposalFormulaMeaning_named E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).trans
    (proposalMeaning_iff_witness E model coeffSpec))

/-- Totalize any first-order relation with at most one value using a fallback. -/
def uniqueOrDefault {n : ℕ} (candidate : Formula (n + 1)) : Formula (n + 2) :=
  let selected : Fin (n + 2) := Fin.last (n + 1)
  let fallback : Fin (n + 2) := (Fin.last n).castSucc
  let args : Fin (n + 1) → Fin (n + 2) :=
    Fin.snoc (fun i : Fin n => i.castSucc.castSucc) selected
  let other : Fin (n + 3) := Fin.last (n + 2)
  let otherArgs : Fin (n + 1) → Fin (n + 3) :=
    Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc) other
  (rename args candidate).disj ((Formula.all (rename otherArgs candidate).neg).conj (Formula.equal selected fallback))

theorem realize_uniqueOrDefault {n : ℕ} (candidate : Formula (n + 1)) (params : Fin n → M)
    (fallback selected : M) :
    Realize E (Fin.snoc (Fin.snoc params fallback) selected) (uniqueOrDefault candidate) ↔
      Realize E (Fin.snoc params selected) candidate ∨
        ((∀ other, ¬ Realize E (Fin.snoc params other) candidate) ∧ selected = fallback) := by
  have selectedEnv : (Fin.snoc (Fin.snoc params fallback) selected) ∘
      Fin.snoc (fun i : Fin n => i.castSucc.castSucc) (Fin.last (n + 1)) = Fin.snoc params selected := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Function.comp_apply]
  have otherEnv (other : M) : (Fin.snoc (Fin.snoc (Fin.snoc params fallback) selected) other) ∘
      Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc) (Fin.last (n + 2)) = Fin.snoc params other := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Function.comp_apply]
  simp [uniqueOrDefault, Realize, realize_rename, selectedEnv, otherEnv]

theorem existsUnique_uniqueOrDefault {n : ℕ} (candidate : Formula (n + 1)) (params : Fin n → M)
    (fallback : M) (atMostOne : ∀ x y, Realize E (Fin.snoc params x) candidate →
      Realize E (Fin.snoc params y) candidate → x = y) :
    ∃! selected, Realize E (Fin.snoc (Fin.snoc params fallback) selected) (uniqueOrDefault candidate) := by
  classical
  by_cases has : ∃ x, Realize E (Fin.snoc params x) candidate
  · obtain ⟨x, hx⟩ := has
    refine ⟨x, (realize_uniqueOrDefault E candidate params fallback x).mpr (.inl hx), ?_⟩
    intro y hy
    rcases (realize_uniqueOrDefault E candidate params fallback y).mp hy with candidateY | ⟨none, _⟩
    · exact atMostOne y x candidateY hx
    · exact (none x hx).elim
  · have none : ∀ x, ¬ Realize E (Fin.snoc params x) candidate := fun x hx => has ⟨x, hx⟩
    refine ⟨fallback, (realize_uniqueOrDefault E candidate params fallback fallback).mpr (.inr ⟨none, rfl⟩), ?_⟩
    intro y hy
    rcases (realize_uniqueOrDefault E candidate params fallback y).mp hy with candidateY | ⟨_, equal⟩
    · exact (none y candidateY).elim
    · exact equal

/-- When a candidate exists, the totalized rule selects a candidate. -/
theorem uniqueOrDefault_correct_of_exists {n : ℕ} (candidate : Formula (n + 1)) (params : Fin n → M)
    (fallback selected : M) (has : ∃ x, Realize E (Fin.snoc params x) candidate)
    (result : Realize E (Fin.snoc (Fin.snoc params fallback) selected) (uniqueOrDefault candidate)) :
    Realize E (Fin.snoc params selected) candidate := by
  rcases (realize_uniqueOrDefault E candidate params fallback selected).mp result with valid | ⟨none, _⟩
  · exact valid
  · obtain ⟨x, hx⟩ := has
    exact (none x hx).elim

/-- The proposal formula has at most one value for every history; a fixed
fallback therefore gives a total first-order rule for arbitrary histories. -/
theorem existsUnique_totalProposalFormula (model : Models E ZF)
    {w scalars vectors basis scalarZero zero one alphabet eval theta original coefficientMap
      previous blocks finiteSets priority fallback indices transitions finiteSpace : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (originalOn : Realize E ![original, theta] (functionOn 0 1))
    (coeffInj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2))
    (finiteMaps : ∀ g, E g finiteSpace → Realize E ![g, basis, scalars] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (order : WellOrderCode E finiteSets priority) (defaultBlock : M) :
    ∃! block, Realize E (Fin.snoc (Fin.snoc
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        previous, blocks, finiteSets, priority, fallback, indices, transitions] defaultBlock) block)
      (uniqueOrDefault proposalFormula) := by
  let params : Fin 19 → M := ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta,
    original, coefficientMap, previous, blocks, finiteSets, priority, fallback, indices, transitions]
  have env (block : M) : Fin.snoc params block =
      ![w, scalars, vectors, basis, scalarZero, zero, one, alphabet, eval, theta, original, coefficientMap,
        previous, blocks, finiteSets, priority, fallback, indices, transitions, block] := by
    funext i; fin_cases i <;> rfl
  apply existsUnique_uniqueOrDefault E proposalFormula params defaultBlock
  intro x y hx hy
  rw [env] at hx hy
  have xWitness := (realize_proposalFormula_iff_witness E model coeffSpec).mp hx
  have yWitness := (realize_proposalFormula_iff_witness E model coeffSpec).mp hy
  exact proposalWitness_block_unique E model ordinalTheta originalOn coeffInj finiteMaps coeffSpec order yWitness xWitness

#print axioms uniqueOrDefault_correct_of_exists
#print axioms existsUnique_totalProposalFormula
#print axioms existsUnique_uniqueOrDefault
#print axioms realize_proposalFormula_iff_witness
#print axioms proposalMeaning_iff_witness
#print axioms proposalFormulaMeaning_named

#print axioms realize_proposalFormula

end OAI.PartitionConsistency.InternalProposalFormula
