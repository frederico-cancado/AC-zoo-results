import InternalBasisCoordinates
import InternalIndexedCombination
import InternalBasisNonzero

/-!
# Bases and unique finite coordinate graphs

This compares the encoded spanning-and-independence predicate with the usual
unique-coordinate formulation inside arbitrary models of ZF. Finite support,
functions and word folds are internal to the model.
-/

namespace OAI.PartitionConsistency.InternalBasisCoordinateFaithfulness

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalWordCodes InternalWordInduction InternalLinearBasis
  InternalFunctionVectorSpace InternalFields InternalBasisCoordinates
  InternalBasisCoefficientGraph InternalCombinationCodeUnique InternalIndexedCombination
  InternalBasisCoordinateUniqueness InternalBasisNonzero InternalFunctionSpaces

variable {M : Type*} (E : M → M → Prop)

/-- Every represented coordinate graph is a scalar-valued function with
internally finite support, even without assuming a basis. -/
theorem vectorCoordinateGraph_finitelySupported (model : Models E ZF)
    {w scalars vectors basis scalarZero zero alphabet eval vector graph : M}
    (omegaSpec : Realize E ![w] (omega 0)) (zeroIn : E scalarZero scalars)
    (spec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) :
    Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support := by
  obtain ⟨code, graphSpec, _⟩ := spec
  obtain ⟨coefficients, n, tags, word, hn, cm, tm, wm, pair, terms, assignment⟩ := graphSpec
  have combination : Combination E w scalars basis alphabet code coefficients :=
    ⟨n, tags, word, hn, cm, tm, wm, pair, terms⟩
  obtain ⟨canonical, ⟨canonicalSpec, maps, support⟩, _⟩ :=
    existsUnique_combinationGraph E model omegaSpec zeroIn combination
  have same : graph = canonical := combinationGraph_unique E model
    ⟨coefficients, n, tags, word, hn, cm, tm, wm, pair, terms, assignment⟩ canonicalSpec
  exact same.symm ▸ ⟨maps, support⟩

/-- An internally presented basis is equivalent to the existence of a unique
finite-support coordinate graph for every vector. -/
theorem basisSpec_iff_uniqueCoordinates (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval) :
    BasisSpec E w scalars vectors basis scalarZero zero alphabet eval ↔
      (∀ x, E x basis → E x vectors) ∧
      ∀ vector, E vector vectors →
        ∃! graph, VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph := by
  constructor
  · intro basisSpec
    refine ⟨basisSpec.1, ?_⟩
    intro vector hv
    obtain ⟨graph, ⟨spec, _, _⟩, _⟩ :=
      existsUnique_vectorCoefficientGraph E model omegaSpec field space setup basisSpec hv
    refine ⟨graph, spec, ?_⟩
    intro other h
    obtain ⟨code, graphSpec, fold⟩ := h
    obtain ⟨code', graphSpec', fold'⟩ := spec
    exact basisCombinationGraph_unique E model omegaSpec field space setup basisSpec graphSpec graphSpec' fold fold'
  · rintro ⟨basisSub, unique⟩
    refine ⟨basisSub, ?_, ?_⟩
    · intro vector hv
      obtain ⟨graph, ⟨code, coeffGraph, fold⟩, _⟩ := unique vector hv
      obtain ⟨coeff, n, tags, word, hn, cm, tm, wm, pair, terms, _⟩ := coeffGraph
      exact ⟨code, coeff, ⟨n, tags, word, hn, cm, tm, wm, pair, terms⟩, fold⟩
    · intro code coefficients combination zeroFold i c coeffEdge
      obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combination
      have graphOn := ((realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap).1
      have hi : E i n := edge_mem_domain E graphOn coeffEdge
      have tagMap := ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
      have tagInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp tagMap
      obtain ⟨v, tagEdge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i hi
      have vIn : E v basis := tagInfo.2 i v hi tagEdge
      let constFormula : Formula 3 := Formula.equal 2 0
      obtain ⟨zeros, zeroGraph, zeroEdges⟩ :=
        exists_functionGraph E model constFormula ![scalarZero] n (by
          intro j _
          exact ⟨scalarZero, rfl, fun a h => h⟩)
      have zeroSpec (j a : M) : EdgeSpec E zeros j a ↔ E j n ∧ a = scalarZero := by
        have meaning : Realize E (Fin.snoc (Fin.snoc ![scalarZero] j) a) constFormula ↔
            a = scalarZero := by rfl
        exact (realize_edge E ![zeros, j, a] 0 1 2).symm.trans
          ((zeroEdges j a).trans (and_congr_right fun _ => meaning))
      have zerosMap : Realize E ![zeros, n, scalars] (mapsTo 0 1 2) :=
        (realize_mapsTo E ![zeros, n, scalars] 0 1 2).mpr
          ⟨zeroGraph, fun j a _ edge => ((zeroSpec j a).mp edge).2.symm ▸ field.scalarLaws.addGroup.1⟩
      obtain ⟨zeroCode, zeroWord, zeroComb, zeroPair, zeroWordMap, zeroWordEdges⟩ :=
        exists_indexedCombination E model hn setup.1 basisSub tagsInj zerosMap
      have codeSpec : Realize E ![w, alphabet, zeroCode] (wordCode 0 1 2) :=
        (realize_wordCode E ![w, alphabet, zeroCode] 0 1 2).mpr ⟨n, hn, zeroWord, zeroWordMap, zeroPair⟩
      obtain ⟨result, ⟨_, fold⟩, _⟩ :=
        existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 codeSpec
      have fold' : WordFold E w alphabet eval vectors zero zeroCode result :=
        (realize_wordFold E ![w, alphabet, eval, vectors, zero, zeroCode, result] 0 1 2 3 4 5 6).mp fold
      have resultEq := combination_allZero_value E model omegaSpec field space setup zeroComb fold'
        (fun j a edge => ((zeroSpec j a).mp edge).2)
      subst result
      obtain ⟨g, _, _, assignment⟩ :=
        exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj coeffMap
      obtain ⟨g0, _, _, assign0⟩ :=
        exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj zerosMap
      have zeroTerms (j : M) (hj : E j n) : ∃ a v letter,
          EdgeSpec E zeros j a ∧ EdgeSpec E tags j v ∧ EdgeSpec E zeroWord j letter ∧
            OrderedPairSpec E letter a v := by
        obtain ⟨letter, edge, _⟩ :=
          ((realize_functionOn E ![zeroWord, n] 0 1).mp
            ((realize_mapsTo E ![zeroWord, n, alphabet] 0 1 2).mp zeroWordMap).1).2 j hj
        obtain ⟨_, a, v, ca, tv, ordered⟩ := (zeroWordEdges j letter).mp edge
        exact ⟨a, v, letter, ca, tv, edge, ordered⟩
      have gSpec : CombinationGraph E w scalars basis scalarZero alphabet code g :=
        ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩
      have g0Spec : CombinationGraph E w scalars basis scalarZero alphabet zeroCode g0 :=
        ⟨zeros, n, tags, zeroWord, hn, zerosMap, tagsInj, zeroWordMap, zeroPair, zeroTerms, assign0⟩
      obtain ⟨canonical, canonicalSpec, canonicalUnique⟩ := unique zero space.additiveGroup.1
      have same : g = g0 :=
        (canonicalUnique g ⟨code, gSpec, zeroFold⟩).trans
          (canonicalUnique g0 ⟨zeroCode, g0Spec, fold'⟩).symm
      have gEdge : EdgeSpec E g v c :=
        (assignment.2 v c).mpr ⟨vIn, Or.inl ⟨i, tagEdge, coeffEdge⟩⟩
      have g0Edge : EdgeSpec E g0 v scalarZero :=
        (assign0.2 v scalarZero).mpr
          ⟨vIn, Or.inl ⟨i, tagEdge, (zeroSpec i scalarZero).mpr ⟨hi, rfl⟩⟩⟩
      have gZero : EdgeSpec E g v scalarZero := same.symm ▸ g0Edge
      obtain ⟨value, _, valueUnique⟩ :=
        ((realize_functionOn E ![g, basis] 0 1).mp assignment.1).2 v vIn
      exact (valueUnique c gEdge).trans (valueUnique scalarZero gZero).symm

end OAI.PartitionConsistency.InternalBasisCoordinateFaithfulness
