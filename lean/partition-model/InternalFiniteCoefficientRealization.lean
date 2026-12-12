import InternalCoefficientGraphInjective
import InternalPaddedCombination
import InternalFiniteCoefficientSum

/-! Every finitely supported coefficient graph is a finite combination. -/

namespace OAI.PartitionConsistency.InternalFiniteCoefficientRealization

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalWordInduction InternalLinearBasis InternalFunctionVectorSpace
open InternalCoefficientGraphInjective InternalZeroWordFold InternalCombinationCodeUnique InternalFiniteOrdinalTypes InternalFiniteSets InternalFunctionSpaces InternalBasisCoefficientGraph InternalPaddedCombination InternalBasisCoordinates

variable {M : Type*} (E : M → M → Prop)

/-- A finitely supported scalar graph on a generating set is represented by
a finite combination, without assuming the set is independent. -/
theorem finiteCoefficientGraph_has_vector_supported (model : Models E ZF)
    {w scalars scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval graph support : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (graphMap : Realize E ![graph, generating, scalars] (mapsTo 0 1 2))
    (finite : Realize E ![support] finiteFormula) (supportSpec : SupportSpec E generating scalarZero graph support) :
    ∃ vector, VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph ∧
      ∃ code coefficients, Combination E w scalars support alphabet code coefficients ∧
        WordFold E w alphabet eval vectors zero code vector := by
  classical
  obtain ⟨w', hw', n, hn, tags, tagsInjSupport, tagsSurj⟩ := (realize_finiteFormula E support).mp finite
  have omegaEq := omega_unique E model hw' omegaSpec
  subst w'
  have tagInfo := (realize_injection E ![tags, n, support] 0 1 2).mp tagsInjSupport
  have tagMap := (realize_mapsTo E ![tags, n, support] 0 1 2).mp tagInfo.1
  have supportSub (v : M) (hv : E v support) : E v generating := ((supportSpec v).mp hv).1
  have tagsInj : Realize E ![tags, n, generating] (injection 0 1 2) :=
    (realize_injection E ![tags, n, generating] 0 1 2).mpr
      ⟨(realize_mapsTo E ![tags, n, generating] 0 1 2).mpr
        ⟨tagMap.1, fun i v hi edge => supportSub v (tagMap.2 i v hi edge)⟩, tagInfo.2⟩
  have onto := (realize_surjection E ![tags, n, support] 0 1 2).mp tagsSurj
  have graphInfo := (realize_mapsTo E ![graph, generating, scalars] 0 1 2).mp graphMap
  obtain ⟨code, coefficients, word, combination, pair, coeffEdges, wordEdges⟩ :=
    exists_combination_of_coefficientGraph E model hn setup.1 generatingSub tagsInj graphMap
  have assignment : CoefficientAssignment E tags coefficients scalarZero generating graph := by
    refine ⟨graphInfo.1, ?_⟩
    intro v a
    constructor
    · intro edge
      have vIn := edge_mem_domain E graphInfo.1 edge
      refine ⟨vIn, ?_⟩
      by_cases appears : ∃ i, EdgeSpec E tags i v
      · obtain ⟨i, tag⟩ := appears
        have hi := edge_mem_domain E tagMap.1 tag
        exact .inl ⟨i, tag, (coeffEdges i a).mpr ⟨hi, v, tag, edge⟩⟩
      · have zeroValue : a = scalarZero := by
          by_contra nonzero
          have supportIn := (supportSpec v).mpr ⟨vIn, a, edge, nonzero⟩
          obtain ⟨i, _, tag⟩ := onto.2 v supportIn
          exact appears ⟨i, tag⟩
        exact .inr ⟨appears, zeroValue⟩
    · rintro ⟨vIn, ⟨i, tag, coeff⟩ | ⟨absent, eq⟩⟩
      · obtain ⟨hi, other, otherTag, valueEdge⟩ := (coeffEdges i a).mp coeff
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagMap.1).2 i hi
        have same := (unique other otherTag).trans (unique v tag).symm
        exact same ▸ valueEdge
      · obtain ⟨value, valueEdge, _⟩ := ((realize_functionOn E ![graph, generating] 0 1).mp graphInfo.1).2 v vIn
        have same : value = scalarZero := by
          by_contra nonzero
          have supportIn := (supportSpec v).mpr ⟨vIn, value, valueEdge, nonzero⟩
          obtain ⟨i, _, tag⟩ := onto.2 v supportIn
          exact absent ⟨i, tag⟩
        exact eq.symm ▸ same ▸ valueEdge
  obtain ⟨n', tags', word', hn', coeffMap, tagsInj', wordMap, pair', terms⟩ := combination
  obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair' pair
  subst n'
  subst word'
  have codeSpec : Realize E ![w, alphabet, code] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨n, hn, word, wordMap, pair⟩
  obtain ⟨vector, ⟨_, fold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 codeSpec
  have fold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, code, vector] 0 1 2 3 4 5 6).mp fold
  have termsNew (i : M) (hi : E i n) : ∃ a v letter, EdgeSpec E coefficients i a ∧
      EdgeSpec E tags i v ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v := by
    obtain ⟨a, ca, _⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp
      ((realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap).1).2 i hi
    obtain ⟨v, tv, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagMap.1).2 i hi
    obtain ⟨letter, letterPair⟩ := orderedPair_exists E model a v
    exact ⟨a, v, letter, ca, tv, (wordEdges i letter).mpr ⟨hi, a, v, ca, tv, letterPair⟩, letterPair⟩
  have graphSpec : CombinationGraph E w scalars generating scalarZero alphabet code graph :=
    ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, termsNew, assignment⟩
  exact ⟨vector, ⟨code, graphSpec, fold'⟩, code, coefficients,
    ⟨n, tags, word, hn, coeffMap, tagsInjSupport, wordMap, pair, termsNew⟩, fold'⟩

/-- A finitely supported scalar graph has a represented vector. -/
theorem finiteCoefficientGraph_has_vector (model : Models E ZF)
    {w scalars scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval graph support : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (graphMap : Realize E ![graph, generating, scalars] (mapsTo 0 1 2))
    (finite : Realize E ![support] finiteFormula) (supportSpec : SupportSpec E generating scalarZero graph support) :
    ∃ vector, VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval vector graph := by
  obtain ⟨vector, graphSpec, _⟩ := finiteCoefficientGraph_has_vector_supported E model omegaSpec space setup generatingSub graphMap finite supportSpec
  exact ⟨vector, graphSpec⟩

/-- The coefficient map of an internal basis is a bijection onto all
finitely supported scalar graphs on that basis. -/
theorem exists_basisCoefficientBijection (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval) :
    ∃ finiteSpace coefficientMap,
      (∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) ∧
      Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2) ∧
      Realize E ![coefficientMap, vectors, finiteSpace] (surjection 0 1 2) ∧
      ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph := by
  obtain ⟨finiteSpace, finiteSpec⟩ := exists_finitelySupportedSpace E model basis scalars scalarZero
  obtain ⟨coefficientMap, on, coeffSpec, properties⟩ :=
    exists_basisCoefficientMap E model omegaSpec field space setup basisSpec
  have maps : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mpr
      ⟨on, fun vector graph _ edge => (finiteSpec graph).mpr (properties vector graph edge)⟩
  have inj : Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2) := by
    refine (realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mpr ⟨maps, ?_⟩
    intro x y graph hx hy ex ey
    exact vectorCoefficientGraph_same_implies_equal E model omegaSpec field space setup basisSpec.1
      ((coeffSpec x graph).mp ex).2 ((coeffSpec y graph).mp ey).2
  have surj : Realize E ![coefficientMap, vectors, finiteSpace] (surjection 0 1 2) := by
    refine (realize_surjection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mpr ⟨maps, ?_⟩
    intro graph hg
    obtain ⟨graphMap, support, finite, supportSpec⟩ := (finiteSpec graph).mp hg
    obtain ⟨vector, graphSpec⟩ := finiteCoefficientGraph_has_vector E model omegaSpec space setup basisSpec.1 graphMap finite supportSpec
    obtain ⟨code, graphCode, fold⟩ := graphSpec
    have vectorIn := wordFold_result_mem E fold
    exact ⟨vector, vectorIn, (coeffSpec vector graph).mpr ⟨vectorIn, code, graphCode, fold⟩⟩
  exact ⟨finiteSpace, coefficientMap, finiteSpec, inj, surj, coeffSpec⟩

#print axioms exists_basisCoefficientBijection
#print axioms finiteCoefficientGraph_has_vector
#print axioms finiteCoefficientGraph_has_vector_supported

end OAI.PartitionConsistency.InternalFiniteCoefficientRealization
