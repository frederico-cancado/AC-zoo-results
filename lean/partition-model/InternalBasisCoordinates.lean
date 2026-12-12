import InternalBasisCoordinateUniqueness

/-! Internal coefficient graphs for all vectors in a basis-spanned space. -/

namespace OAI.PartitionConsistency.InternalBasisCoordinates

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalLinearBasis InternalFunctionVectorSpace InternalFunctionSpaces
open InternalCombinationCodeUnique InternalBasisCoordinateUniqueness InternalBasisCoefficientGraph InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

def VectorCoefficientGraph (w scalars vectors basis scalarZero zero alphabet eval vector graph : M) : Prop :=
  ∃ code, CombinationGraph E w scalars basis scalarZero alphabet code graph ∧
    WordFold E w alphabet eval vectors zero code vector

def vectorCoefficientGraph : Formula 10 :=
  .ex ((rename ![0, 1, 3, 4, 6, 10, 9] combinationGraph).conj (wordFold 0 6 7 2 5 10 8))

theorem realize_vectorCoefficientGraph (w scalars vectors basis scalarZero zero alphabet eval vector graph : M) :
    Realize E ![w, scalars, vectors, basis, scalarZero, zero, alphabet, eval, vector, graph] vectorCoefficientGraph ↔
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph := by
  have env (code : M) : Fin.snoc ![w, scalars, vectors, basis, scalarZero, zero, alphabet, eval, vector, graph] code ∘
      ![0, 1, 3, 4, 6, 10, 9] = ![w, scalars, basis, scalarZero, alphabet, code, graph] := by
    funext i; fin_cases i <;> rfl
  simp only [vectorCoefficientGraph, VectorCoefficientGraph, Realize, realize_rename, env,
    realize_combinationGraph, realize_wordFold]
  rfl

/-- Every vector has exactly one coefficient graph, and it is a scalar-valued
function with internally finite support. -/
theorem existsUnique_vectorCoefficientGraph (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (vectorIn : E vector vectors) :
    ∃! graph, VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph ∧
      Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support := by
  obtain ⟨code, coefficients, combination, fold⟩ := basisSpec.2.1 vector vectorIn
  obtain ⟨graph, ⟨graphSpec, maps, finite⟩, _⟩ :=
    existsUnique_combinationGraph E model omegaSpec field.scalarLaws.addGroup.1 combination
  refine ⟨graph, ⟨⟨code, graphSpec, fold⟩, maps, finite⟩, ?_⟩
  rintro other ⟨⟨otherCode, otherGraph, otherFold⟩, _, _⟩
  exact basisCombinationGraph_unique E model omegaSpec field space setup basisSpec otherGraph graphSpec otherFold fold

/-- Replacement constructs a single internal function assigning the unique
finite-support coefficient graph to every vector. -/
theorem exists_basisCoefficientMap (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval) :
    ∃ coefficientMap, Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph →
        Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) := by
  let params : Fin 8 → M := ![w, scalars, vectors, basis, scalarZero, zero, alphabet, eval]
  have env (vector graph : M) : Fin.snoc (Fin.snoc params vector) graph =
      ![w, scalars, vectors, basis, scalarZero, zero, alphabet, eval, vector, graph] := by
    funext i; fin_cases i <;> rfl
  have total (vector : M) (hv : E vector vectors) : ∃! graph,
      Realize E (Fin.snoc (Fin.snoc params vector) graph) vectorCoefficientGraph := by
    obtain ⟨graph, ⟨spec, _, _⟩, _⟩ := existsUnique_vectorCoefficientGraph E model omegaSpec field space setup basisSpec hv
    refine ⟨graph, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc params vector) graph) vectorCoefficientGraph
      rw [env]
      exact (realize_vectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph).mpr spec
    · intro other h
      rw [env] at h
      obtain ⟨code, graphOther, foldOther⟩ :=
        (realize_vectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector other).mp h
      obtain ⟨code', graph', fold'⟩ := spec
      exact basisCombinationGraph_unique E model omegaSpec field space setup basisSpec graphOther graph' foldOther fold'
  obtain ⟨coefficientMap, on, edges⟩ := exists_functionGraph E model vectorCoefficientGraph params vectors total
  have spec (vector graph : M) : EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph := by
    have edge := edges vector graph
    rw [env] at edge
    exact (realize_edge E ![coefficientMap, vector, graph] 0 1 2).symm.trans
      (edge.trans (and_congr_right fun _ => realize_vectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph))
  refine ⟨coefficientMap, on, spec, ?_⟩
  intro vector graph edge
  have ⟨hv, ⟨code, graphSpec, fold⟩⟩ := (spec vector graph).mp edge
  obtain ⟨canonical, ⟨⟨code', graphSpec', fold'⟩, maps, finite⟩, _⟩ :=
    existsUnique_vectorCoefficientGraph E model omegaSpec field space setup basisSpec hv
  have same := basisCombinationGraph_unique E model omegaSpec field space setup basisSpec graphSpec graphSpec' fold fold'
  exact same.symm ▸ ⟨maps, finite⟩

private def coordinateValue : Formula 4 := .ex ((edge 0 2 4).conj (edge 4 1 3))

private theorem realize_coordinateValue (coefficientMap basisVector vector value : M) :
    Realize E (Fin.snoc (Fin.snoc ![coefficientMap, basisVector] vector) value) coordinateValue ↔
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ EdgeSpec E graph basisVector value := by
  simp [coordinateValue, Realize, realize_edge]

/-- Evaluation at a supplied basis vector gives an internal scalar-valued
coordinate function. Linearity is not asserted here. -/
theorem exists_basisCoordinateFunction (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval basisVector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (basisVectorIn : E basisVector basis) :
    ∃ coefficientMap coordinate,
      Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
      Realize E ![coordinate, vectors, scalars] (mapsTo 0 1 2) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      (∀ vector value, EdgeSpec E coordinate vector value ↔ E vector vectors ∧
        ∃ graph, EdgeSpec E coefficientMap vector graph ∧ EdgeSpec E graph basisVector value) := by
  obtain ⟨coefficientMap, coeffOn, coeffSpec, graphProperties⟩ :=
    exists_basisCoefficientMap E model omegaSpec field space setup basisSpec
  have total (vector : M) (hv : E vector vectors) : ∃! value,
      Realize E (Fin.snoc (Fin.snoc ![coefficientMap, basisVector] vector) value) coordinateValue := by
    obtain ⟨graph, graphEdge, graphUnique⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffOn).2 vector hv
    have graphMap := (realize_mapsTo E ![graph, basis, scalars] 0 1 2).mp (graphProperties vector graph graphEdge).1
    obtain ⟨value, valueEdge, valueUnique⟩ := ((realize_functionOn E ![graph, basis] 0 1).mp graphMap.1).2 basisVector basisVectorIn
    refine ⟨value, (realize_coordinateValue E coefficientMap basisVector vector value).mpr ⟨graph, graphEdge, valueEdge⟩, ?_⟩
    intro other h
    obtain ⟨graph', graphEdge', valueEdge'⟩ := (realize_coordinateValue E coefficientMap basisVector vector other).mp h
    have same := graphUnique graph' graphEdge'
    subst graph'
    exact valueUnique other valueEdge'
  obtain ⟨coordinate, on, edges⟩ := exists_functionGraph E model coordinateValue ![coefficientMap, basisVector] vectors total
  have spec (vector value : M) : EdgeSpec E coordinate vector value ↔ E vector vectors ∧
      ∃ graph, EdgeSpec E coefficientMap vector graph ∧ EdgeSpec E graph basisVector value :=
    (realize_edge E ![coordinate, vector, value] 0 1 2).symm.trans
      ((edges vector value).trans (and_congr_right fun _ => realize_coordinateValue E coefficientMap basisVector vector value))
  have maps : Realize E ![coordinate, vectors, scalars] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![coordinate, vectors, scalars] 0 1 2).mpr ⟨on, ?_⟩
    intro vector value _ edge
    obtain ⟨_, graph, graphEdge, valueEdge⟩ := (spec vector value).mp edge
    exact ((realize_mapsTo E ![graph, basis, scalars] 0 1 2).mp (graphProperties vector graph graphEdge).1).2
      basisVector value basisVectorIn valueEdge
  exact ⟨coefficientMap, coordinate, coeffOn, maps, coeffSpec, spec⟩

/-- Every nonzero vector has a basis coordinate function which takes a
nonzero value there. Linearity of that function is not asserted here. -/
theorem nonzero_has_nonzero_basisCoordinate (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (vectorIn : E vector vectors) (nonzero : vector ≠ zero) :
    ∃ basisVector coordinate value coefficientMap, E basisVector basis ∧
      Realize E ![coordinate, vectors, scalars] (mapsTo 0 1 2) ∧
      EdgeSpec E coordinate vector value ∧ value ≠ scalarZero ∧
      (∀ x graph, EdgeSpec E coefficientMap x graph ↔ E x vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval x graph) ∧
      (∀ x result, EdgeSpec E coordinate x result ↔ E x vectors ∧
        ∃ graph, EdgeSpec E coefficientMap x graph ∧ EdgeSpec E graph basisVector result) := by
  obtain ⟨code, coefficients, i, value, combination, fold, coefficientEdge, valueNonzero⟩ :=
    InternalBasisNonzero.basis_nonzero_has_nonzero_coefficient E model omegaSpec field space setup basisSpec vectorIn nonzero
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tagsInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have hi := edge_mem_domain E coeffInfo.1 coefficientEdge
  obtain ⟨basisVector, tagEdge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagsInfo.1).2 i hi
  have basisIn := tagsInfo.2 i basisVector hi tagEdge
  obtain ⟨graph, _, _, assignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj coeffMap
  have graphEdge := (assignment.2 basisVector value).mpr ⟨basisIn, .inl ⟨i, tagEdge, coefficientEdge⟩⟩
  have graphSpec : CombinationGraph E w scalars basis scalarZero alphabet code graph :=
    ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩
  obtain ⟨coefficientMap, coordinate, _, coordinateMap, coeffSpec, coordinateSpec⟩ :=
    exists_basisCoordinateFunction E model omegaSpec field space setup basisSpec basisIn
  have coeffEdge := (coeffSpec vector graph).mpr ⟨vectorIn, code, graphSpec, fold⟩
  have coordinateEdge := (coordinateSpec vector value).mpr ⟨vectorIn, graph, coeffEdge, graphEdge⟩
  exact ⟨basisVector, coordinate, value, coefficientMap, basisIn, coordinateMap, coordinateEdge, valueNonzero, coeffSpec, coordinateSpec⟩

#print axioms nonzero_has_nonzero_basisCoordinate

#print axioms exists_basisCoordinateFunction

#print axioms exists_basisCoefficientMap
#print axioms existsUnique_vectorCoefficientGraph

end OAI.PartitionConsistency.InternalBasisCoordinates
