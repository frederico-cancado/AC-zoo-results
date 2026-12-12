import InternalBasisSupportMap

/-! Finite basis-coordinate transitions for an internal family of operators. -/

namespace OAI.PartitionConsistency.InternalBasisTransitionFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalWordFold InternalWordInduction InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates InternalFunctionVectorSpace InternalBasisSupportMap

variable {M : Type*} (E : M → M → Prop)

private def transitionValue : Formula 4 :=
  .ex (.ex (.ex (.ex ((orderedPair 2 4 5).conj
    ((edge 0 4 6).conj ((edge 6 5 7).conj (edge 1 7 3)))))))

private theorem realize_transitionValue (family supports pair support : M) :
    Realize E (Fin.snoc (Fin.snoc ![family, supports] pair) support) transitionValue ↔
      ∃ index basisVector operator vector, OrderedPairSpec E pair index basisVector ∧
        EdgeSpec E family index operator ∧ EdgeSpec E operator basisVector vector ∧ EdgeSpec E supports vector support := by
  simp [transitionValue, Realize, realize_orderedPair, realize_edge]

/-- Every operator in an internal family determines, simultaneously, finite
basis-coordinate transitions for each basis element. -/
theorem exists_basisTransitionFamily (model : Models E ZF)
    {vectors basis scalarZero coefficientMap supports indices family : M}
    (basisSub : ∀ b, E b basis → E b vectors)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (operatorMap : ∀ i op, EdgeSpec E family i op → Realize E ![op, vectors, vectors] (mapsTo 0 1 2))
    (supportOn : Realize E ![supports, vectors] (functionOn 0 1))
    (supportEdges : ∀ vector support, EdgeSpec E supports vector support ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph support)
    (supportFinite : ∀ vector support, EdgeSpec E supports vector support → Realize E ![support] finiteFormula) :
    ∃ product transitions, Realize E ![product, indices, basis] (cartesian 0 1 2) ∧
      Realize E ![transitions, product] (functionOn 0 1) ∧
      (∀ pair support, EdgeSpec E transitions pair support ↔ E pair product ∧ ∃ i b op vector,
        OrderedPairSpec E pair i b ∧ EdgeSpec E family i op ∧ EdgeSpec E op b vector ∧ EdgeSpec E supports vector support) ∧
      ∀ pair support, EdgeSpec E transitions pair support →
        Realize E ![support] finiteFormula ∧ ∀ c, E c support → E c basis := by
  obtain ⟨product, cart⟩ := exists_cartesian E model indices basis
  have total (pair : M) (hp : E pair product) : ∃! support,
      Realize E (Fin.snoc (Fin.snoc ![family, supports] pair) support) transitionValue := by
    obtain ⟨i, b, hi, hb, pairSpec⟩ := ((realize_cartesian E ![product, indices, basis] 0 1 2).mp cart pair).mp hp
    obtain ⟨op, opEdge, opUnique⟩ := ((realize_functionOn E ![family, indices] 0 1).mp familyOn).2 i hi
    have opInfo := (realize_mapsTo E ![op, vectors, vectors] 0 1 2).mp (operatorMap i op opEdge)
    obtain ⟨vector, vectorEdge, vectorUnique⟩ := ((realize_functionOn E ![op, vectors] 0 1).mp opInfo.1).2 b (basisSub b hb)
    have vectorIn := opInfo.2 b vector (basisSub b hb) vectorEdge
    obtain ⟨support, supportEdge, supportUnique⟩ := ((realize_functionOn E ![supports, vectors] 0 1).mp supportOn).2 vector vectorIn
    refine ⟨support, (realize_transitionValue E family supports pair support).mpr ⟨i, b, op, vector, pairSpec, opEdge, vectorEdge, supportEdge⟩, ?_⟩
    intro other h
    obtain ⟨j, c, op', vector', pair', opEdge', vectorEdge', supportEdge'⟩ :=
      (realize_transitionValue E family supports pair other).mp h
    obtain ⟨ei, eb⟩ := orderedPair_injective E pair' pairSpec
    subst j
    subst c
    have eo := opUnique op' opEdge'
    subst op'
    have ev := vectorUnique vector' vectorEdge'
    subst vector'
    exact supportUnique other supportEdge'
  obtain ⟨transitions, on, edgesRaw⟩ := exists_functionGraph E model transitionValue ![family, supports] product total
  have edges (pair support : M) : EdgeSpec E transitions pair support ↔ E pair product ∧ ∃ i b op vector,
      OrderedPairSpec E pair i b ∧ EdgeSpec E family i op ∧ EdgeSpec E op b vector ∧ EdgeSpec E supports vector support :=
    (realize_edge E ![transitions, pair, support] 0 1 2).symm.trans
      ((edgesRaw pair support).trans (and_congr_right fun _ => realize_transitionValue E family supports pair support))
  refine ⟨product, transitions, cart, on, edges, ?_⟩
  intro pair support edge
  obtain ⟨_, i, b, op, vector, _, _, _, supportEdge⟩ := (edges pair support).mp edge
  obtain ⟨_, graph, _, spec⟩ := (supportEdges vector support).mp supportEdge
  exact ⟨supportFinite vector support supportEdge, fun c hc => ((spec c).mp hc).1⟩

/-- Construct the finite transition family directly from an internal basis. -/
theorem exists_basisTransitions (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (operatorMap : ∀ i op, EdgeSpec E family i op → Realize E ![op, vectors, vectors] (mapsTo 0 1 2)) :
    ∃ coefficientMap supports pairSpace transitions,
      Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
      Realize E ![supports, vectors] (functionOn 0 1) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      (∀ vector support, EdgeSpec E supports vector support ↔ E vector vectors ∧ ∃ graph,
        EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph support) ∧
      Realize E ![pairSpace, indices, basis] (cartesian 0 1 2) ∧
      Realize E ![transitions, pairSpace] (functionOn 0 1) ∧
      (∀ pair support, EdgeSpec E transitions pair support ↔ E pair pairSpace ∧ ∃ i b op vector,
        OrderedPairSpec E pair i b ∧ EdgeSpec E family i op ∧ EdgeSpec E op b vector ∧ EdgeSpec E supports vector support) ∧
      ∀ pair support, EdgeSpec E transitions pair support →
        Realize E ![support] finiteFormula ∧ ∀ c, E c support → E c basis := by
  obtain ⟨coefficientMap, supports, coeffOn, supportOn, coeffEdges, supportEdges, finite, _⟩ :=
    exists_basisSupportMap E model omegaSpec field space setup basisSpec
  obtain ⟨pairSpace, transitions, cart, transitionOn, transitionEdges, transitionFinite⟩ :=
    exists_basisTransitionFamily E model basisSpec.1 familyOn operatorMap supportOn supportEdges finite
  exact ⟨coefficientMap, supports, pairSpace, transitions, coeffOn, supportOn, coeffEdges, supportEdges,
    cart, transitionOn, transitionEdges, transitionFinite⟩

#print axioms exists_basisTransitions
#print axioms exists_basisTransitionFamily

end OAI.PartitionConsistency.InternalBasisTransitionFamily
