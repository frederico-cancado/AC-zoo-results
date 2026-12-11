import InternalBasisNonzero
import InternalFiniteRanges
import InternalVectorSupports

/-! Construct the finite-support coefficient graph of a supplied combination. -/

namespace OAI.PartitionConsistency.InternalBasisCoefficientGraph

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalLinearBasis InternalFiniteRanges InternalVectorSupports InternalFunctionSpaces

variable {M : Type*} (E : M → M → Prop)

def CoefficientValue (tags coefficients zero vector value : M) : Prop :=
  (∃ i, EdgeSpec E tags i vector ∧ EdgeSpec E coefficients i value) ∨
    ((¬ ∃ i, EdgeSpec E tags i vector) ∧ value = zero)

def coefficientValue : Formula 5 :=
  (Formula.ex ((edge 0 5 3).conj (edge 1 5 4))).disj
    (((Formula.ex (edge 0 5 3)).neg).conj (Formula.equal 4 2))

theorem realize_coefficientValue (tags coefficients zero vector value : M) :
    Realize E (Fin.snoc (Fin.snoc ![tags, coefficients, zero] vector) value) coefficientValue ↔
      CoefficientValue E tags coefficients zero vector value := by
  simp [coefficientValue, CoefficientValue, Realize, realize_edge]

def CoefficientAssignment (tags coefficients zero basis graph : M) : Prop :=
  Realize E ![graph, basis] (functionOn 0 1) ∧
  ∀ vector value, EdgeSpec E graph vector value ↔ E vector basis ∧ CoefficientValue E tags coefficients zero vector value

def coefficientAssignment : Formula 5 :=
  (functionOn 4 3).conj (.all (.all ((edge 4 5 6).iff
    ((mem 5 3).conj (rename ![0, 1, 2, 5, 6] coefficientValue)))))

theorem realize_coefficientAssignment (tags coefficients zero basis graph : M) :
    Realize E ![tags, coefficients, zero, basis, graph] coefficientAssignment ↔
      CoefficientAssignment E tags coefficients zero basis graph := by
  simp [coefficientAssignment, CoefficientAssignment, coefficientValue, CoefficientValue, Realize,
    realize_functionOn, realize_edge, iff_def, Fin.snoc, Fin.castPred, Fin.castLT, Function.comp_def]

/-- A finite injectively tagged coefficient list extends by zero to a
finitely supported graph on the entire basis. -/
theorem exists_coefficientAssignment (model : Models E ZF)
    {w n scalars basis scalarZero tags coefficients : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w) (zeroIn : E scalarZero scalars)
    (tagsInj : Realize E ![tags, n, basis] (injection 0 1 2))
    (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2)) :
    ∃ graph, Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      (∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) ∧
      CoefficientAssignment E tags coefficients scalarZero basis graph := by
  classical
  have ti := (realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj
  have tm := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp ti.1
  have cm := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tagDomain {i vector : M} (edge : EdgeSpec E tags i vector) : E i n := edge_mem_domain E tm.1 edge
  have total (vector : M) (_ : E vector basis) : ∃! value,
      Realize E (Fin.snoc (Fin.snoc ![tags, coefficients, scalarZero] vector) value) coefficientValue := by
    by_cases appears : ∃ i, EdgeSpec E tags i vector
    · obtain ⟨i, tag⟩ := appears
      have hi := tagDomain tag
      obtain ⟨value, cv, uniqueValue⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp cm.1).2 i hi
      refine ⟨value, (realize_coefficientValue E tags coefficients scalarZero vector value).mpr (.inl ⟨i, tag, cv⟩), ?_⟩
      intro other h
      rcases (realize_coefficientValue E tags coefficients scalarZero vector other).mp h with ⟨j, tj, cj⟩ | ⟨absent, _⟩
      · have eq := ti.2 j i vector (tagDomain tj) hi tj tag
        subst j
        exact uniqueValue other cj
      · exact (absent ⟨i, tag⟩).elim
    · refine ⟨scalarZero, (realize_coefficientValue E tags coefficients scalarZero vector scalarZero).mpr (.inr ⟨appears, rfl⟩), ?_⟩
      intro other h
      rcases (realize_coefficientValue E tags coefficients scalarZero vector other).mp h with ⟨i, tag, _⟩ | ⟨_, eq⟩
      · exact (appears ⟨i, tag⟩).elim
      · exact eq
  obtain ⟨graph, graphOn, graphEdges⟩ :=
    exists_functionGraph E model coefficientValue ![tags, coefficients, scalarZero] basis total
  have edges (vector value : M) : EdgeSpec E graph vector value ↔
      E vector basis ∧ CoefficientValue E tags coefficients scalarZero vector value :=
    (realize_edge E ![graph, vector, value] 0 1 2).symm.trans
      ((graphEdges vector value).trans (and_congr_right fun _ => realize_coefficientValue E tags coefficients scalarZero vector value))
  have maps : Realize E ![graph, basis, scalars] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![graph, basis, scalars] 0 1 2).mpr ⟨graphOn, ?_⟩
    intro vector value _ edge
    rcases ((edges vector value).mp edge).2 with ⟨i, tag, coefficient⟩ | ⟨_, eq⟩
    · exact cm.2 i value (tagDomain tag) coefficient
    · exact eq.symm ▸ zeroIn
  obtain ⟨range, rangeSpec⟩ := exists_image E model tm.1 (fun _ h => h)
  have rangeFinite : Realize E ![range] finiteFormula :=
    finite_subrange E model omegaSpec hn tm.1 (fun vector hv => (rangeSpec vector).mp hv)
  obtain ⟨support, supportSpec⟩ := exists_vectorSupport E model graph scalarZero basis
  have supportFinite : Realize E ![support] finiteFormula := finite_of_subset E model rangeFinite (by
    intro vector hv
    obtain ⟨_, value, edge, nonzero⟩ := (supportSpec vector).mp hv
    rcases ((edges vector value).mp edge).2 with ⟨i, tag, _⟩ | ⟨_, eq⟩
    · exact (rangeSpec vector).mpr ⟨i, tagDomain tag, tag⟩
    · exact (nonzero eq).elim)
  exact ⟨graph, maps, ⟨support, supportFinite, supportSpec⟩, graphOn, edges⟩

/-- Every supplied basis combination has a finitely supported coefficient
graph realizing its tagged list. -/
theorem combination_has_coefficientAssignment (model : Models E ZF)
    {w scalars basis scalarZero alphabet code coefficients : M}
    (omegaSpec : Realize E ![w] (omega 0)) (zeroIn : E scalarZero scalars)
    (combination : Combination E w scalars basis alphabet code coefficients) :
    ∃ n tags word graph, E n w ∧
      Realize E ![coefficients, n, scalars] (mapsTo 0 1 2) ∧
      Realize E ![tags, n, basis] (injection 0 1 2) ∧
      Realize E ![word, n, alphabet] (mapsTo 0 1 2) ∧
      OrderedPairSpec E code n word ∧
      (∀ i, E i n → ∃ scalar vector letter, EdgeSpec E coefficients i scalar ∧
        EdgeSpec E tags i vector ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter scalar vector) ∧
      Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      (∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) ∧
      CoefficientAssignment E tags coefficients scalarZero basis graph := by
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
  obtain ⟨graph, maps, finite, assignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn zeroIn tagsInj coeffMap
  exact ⟨n, tags, word, graph, hn, coeffMap, tagsInj, wordMap, pair, terms, maps, finite, assignment⟩

/-- For a basis expansion, its coefficient assignment is the zero graph
exactly when the expansion has value zero. The tagged list, coefficient
map, and graph are supplied explicitly. -/
theorem basis_fold_zero_iff_coefficientAssignment_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval code coefficients result n tags graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : InternalFunctionVectorSpace.VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (combination : Combination E w scalars basis alphabet code coefficients)
    (fold : WordFold E w alphabet eval vectors zero code result)
    (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tagsMap : Realize E ![tags, n, basis] (mapsTo 0 1 2))
    (assignment : CoefficientAssignment E tags coefficients scalarZero basis graph) :
    result = zero ↔ ∀ vector value, EdgeSpec E graph vector value → value = scalarZero := by
  have cm := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tm := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp tagsMap
  constructor
  · intro eq vector value graphEdge
    subst result
    rcases ((assignment.2 vector value).mp graphEdge).2 with ⟨i, _, coefficient⟩ | ⟨_, eq⟩
    · exact basisSpec.2.2 code coefficients combination fold i value coefficient
    · exact eq
  · intro graphZero
    apply InternalBasisNonzero.combination_allZero_value E model omegaSpec field space setup combination fold
    intro i value coefficient
    have hi : E i n := edge_mem_domain E cm.1 coefficient
    obtain ⟨vector, tag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 i hi
    have vectorIn := tm.2 i vector hi tag
    exact graphZero vector value ((assignment.2 vector value).mpr ⟨vectorIn, .inl ⟨i, tag, coefficient⟩⟩)

#print axioms basis_fold_zero_iff_coefficientAssignment_zero

#print axioms combination_has_coefficientAssignment
#print axioms exists_coefficientAssignment

end OAI.PartitionConsistency.InternalBasisCoefficientGraph
