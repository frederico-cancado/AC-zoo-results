import InternalBasisCoefficientGraph
import InternalPointwiseOperations

/-! An encoded combination determines its tagged coefficients. -/

namespace OAI.PartitionConsistency.InternalCombinationCodeUnique

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalLinearBasis InternalBasisCoefficientGraph InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- Two presentations of the same encoded combination have the same tag
and coefficient graphs. No independence or choice of basis is needed. -/
theorem combination_presentations_unique (model : Models E ZF)
    {w scalars basis alphabet code n tags word coefficients n' tags' word' coefficients' : M}
    (_hn : E n w)
    (cm : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tm : Realize E ![tags, n, basis] (injection 0 1 2))
    (wm : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (terms : ∀ i, E i n → ∃ a v letter, EdgeSpec E coefficients i a ∧
      EdgeSpec E tags i v ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v)
    (hn' : E n' w)
    (cm' : Realize E ![coefficients', n', scalars] (mapsTo 0 1 2))
    (tm' : Realize E ![tags', n', basis] (injection 0 1 2))
    (wm' : Realize E ![word', n', alphabet] (mapsTo 0 1 2))
    (pair' : OrderedPairSpec E code n' word')
    (terms' : ∀ i, E i n' → ∃ a v letter, EdgeSpec E coefficients' i a ∧
      EdgeSpec E tags' i v ∧ EdgeSpec E word' i letter ∧ OrderedPairSpec E letter a v) :
    n = n' ∧ tags = tags' ∧ coefficients = coefficients' := by
  obtain ⟨ne, we⟩ := orderedPair_injective E pair pair'
  subst n'
  subst word'
  have tagMap := ((realize_injection E ![tags, n, basis] 0 1 2).mp tm).1
  have tagMap' := ((realize_injection E ![tags', n, basis] 0 1 2).mp tm').1
  have cv := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp cm
  have cv' := (realize_mapsTo E ![coefficients', n, scalars] 0 1 2).mp cm'
  have tv := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp tagMap
  have tv' := (realize_mapsTo E ![tags', n, basis] 0 1 2).mp tagMap'
  have wv := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wm
  have matchingTerms (i : M) (hi : E i n) :
      ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E coefficients' i a ∧
        EdgeSpec E tags i v ∧ EdgeSpec E tags' i v := by
    obtain ⟨a, v, l, ca, tv, wl, pl⟩ := terms i hi
    obtain ⟨a', v', l', ca', tv', wl', pl'⟩ := terms' i hi
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![word, n] 0 1).mp wv.1).2 i hi
    have le := (unique l wl).trans (unique l' wl').symm
    subst l'
    obtain ⟨ae, ve⟩ := orderedPair_injective E pl pl'
    subst a'
    subst v'
    exact ⟨a, v, ca, ca', tv, tv'⟩
  have tagsEq : tags = tags' := by
    apply graph_eq_of_edges E model tv.1 tv'.1
    intro i v
    constructor
    · intro edge
      have hi := edge_mem_domain E tv.1 edge
      obtain ⟨a, x, _, _, t, t'⟩ := matchingTerms i hi
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tv.1).2 i hi
      have eq := (unique v edge).trans (unique x t).symm
      exact eq.symm ▸ t'
    · intro edge
      have hi := edge_mem_domain E tv'.1 edge
      obtain ⟨a, x, _, _, t, t'⟩ := matchingTerms i hi
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags', n] 0 1).mp tv'.1).2 i hi
      have eq := (unique v edge).trans (unique x t').symm
      exact eq.symm ▸ t
  have coeffEq : coefficients = coefficients' := by
    apply graph_eq_of_edges E model cv.1 cv'.1
    intro i a
    constructor
    · intro edge
      have hi := edge_mem_domain E cv.1 edge
      obtain ⟨b, v, c, c', _, _⟩ := matchingTerms i hi
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp cv.1).2 i hi
      have eq := (unique a edge).trans (unique b c).symm
      exact eq.symm ▸ c'
    · intro edge
      have hi := edge_mem_domain E cv'.1 edge
      obtain ⟨b, v, c, c', _, _⟩ := matchingTerms i hi
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![coefficients', n] 0 1).mp cv'.1).2 i hi
      have eq := (unique a edge).trans (unique b c').symm
      exact eq.symm ▸ c
  exact ⟨rfl, tagsEq, coeffEq⟩

/-- Once tags and coefficients are fixed, the associated graph on the basis
is unique. -/
theorem coefficientAssignment_unique (model : Models E ZF)
    {tags coefficients zero basis graph graph' : M}
    (h : CoefficientAssignment E tags coefficients zero basis graph)
    (h' : CoefficientAssignment E tags coefficients zero basis graph') : graph = graph' := by
  apply graph_eq_of_edges E model h.1 h'.1
  intro vector value
  exact (h.2 vector value).trans (h'.2 vector value).symm

/-- A graph obtained from an encoded combination, retaining its witnesses. -/
def CombinationGraph (w scalars basis zero alphabet code graph : M) : Prop :=
  ∃ coefficients n tags word, E n w ∧
    Realize E ![coefficients, n, scalars] (mapsTo 0 1 2) ∧
    Realize E ![tags, n, basis] (injection 0 1 2) ∧
    Realize E ![word, n, alphabet] (mapsTo 0 1 2) ∧
    OrderedPairSpec E code n word ∧
    (∀ i, E i n → ∃ a v letter, EdgeSpec E coefficients i a ∧
      EdgeSpec E tags i v ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v) ∧
    CoefficientAssignment E tags coefficients zero basis graph

/-- Formula defining the coefficient graph of one encoded combination. -/
def combinationGraph : Formula 7 :=
  let terms : Formula 11 := .all ((mem 11 8).imp (.ex (.ex (.ex
    ((edge 7 11 12).conj ((edge 9 11 13).conj ((edge 10 11 14).conj (orderedPair 14 12 13))))))))
  let body : Formula 11 := (mem 8 0).conj ((mapsTo 7 8 1).conj
    ((injection 9 8 2).conj ((mapsTo 10 8 4).conj ((orderedPair 5 8 10).conj
      (terms.conj (rename ![9, 7, 3, 2, 6] coefficientAssignment))))))
  .ex (.ex (.ex (.ex body)))

theorem realize_combinationGraph (w scalars basis zero alphabet code graph : M) :
    Realize E ![w, scalars, basis, zero, alphabet, code, graph] combinationGraph ↔
      CombinationGraph E w scalars basis zero alphabet code graph := by
  have env (coefficients n tags word : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![w, scalars, basis, zero, alphabet, code, graph]
        coefficients) n) tags) word ∘ ![9, 7, 3, 2, 6] = ![tags, coefficients, zero, basis, graph] := by
    funext i; fin_cases i <;> rfl
  simp only [combinationGraph, CombinationGraph, Realize, realize_mapsTo, realize_injection,
    realize_orderedPair, realize_edge, realize_rename, env, realize_coefficientAssignment]
  simp [Fin.snoc, Fin.castLT, Fin.castPred]

/-- An encoded combination has at most one coefficient graph. This is
uniqueness for one code, not uniqueness across different expansions. -/
theorem combinationGraph_unique (model : Models E ZF)
    {w scalars basis zero alphabet code graph graph' : M}
    (h : CombinationGraph E w scalars basis zero alphabet code graph)
    (h' : CombinationGraph E w scalars basis zero alphabet code graph') : graph = graph' := by
  obtain ⟨coefficients, n, tags, word, hn, cm, tm, wm, pair, terms, assignment⟩ := h
  obtain ⟨coefficients', n', tags', word', hn', cm', tm', wm', pair', terms', assignment'⟩ := h'
  obtain ⟨_, tagsEq, coeffEq⟩ := combination_presentations_unique E model hn cm tm wm pair terms
    hn' cm' tm' wm' pair' terms'
  subst tags'
  subst coefficients'
  exact coefficientAssignment_unique E model assignment assignment'

/-- Every encoded combination determines a unique graph, whose support
is internally finite. -/
theorem existsUnique_combinationGraph (model : Models E ZF)
    {w scalars basis zero alphabet code coefficients : M}
    (omegaSpec : Realize E ![w] (omega 0)) (zeroIn : E zero scalars)
    (combination : Combination E w scalars basis alphabet code coefficients) :
    ∃! graph, CombinationGraph E w scalars basis zero alphabet code graph ∧
      Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ InternalFunctionSpaces.SupportSpec E basis zero graph support := by
  obtain ⟨n, tags, word, graph, hn, cm, tm, wm, pair, terms, maps, finite, assignment⟩ :=
    combination_has_coefficientAssignment E model omegaSpec zeroIn combination
  refine ⟨graph, ⟨⟨coefficients, n, tags, word, hn, cm, tm, wm, pair, terms, assignment⟩, maps, finite⟩, ?_⟩
  intro other h
  exact combinationGraph_unique E model h.1 ⟨coefficients, n, tags, word, hn, cm, tm, wm, pair, terms, assignment⟩

/-- Replacement builds the internal map assigning coefficient graphs to a
supplied set of valid combination codes. -/
theorem exists_combinationGraphMap (model : Models E ZF)
    {w scalars basis zero alphabet codes : M}
    (omegaSpec : Realize E ![w] (omega 0)) (zeroIn : E zero scalars)
    (valid : ∀ code, E code codes → ∃ coefficients,
      Combination E w scalars basis alphabet code coefficients) :
    ∃ graphMap, Realize E ![graphMap, codes] (functionOn 0 1) ∧
      ∀ code graph, EdgeSpec E graphMap code graph ↔
        E code codes ∧ CombinationGraph E w scalars basis zero alphabet code graph := by
  have env (code graph : M) : Fin.snoc (Fin.snoc ![w, scalars, basis, zero, alphabet] code) graph =
      ![w, scalars, basis, zero, alphabet, code, graph] := by
    funext i; fin_cases i <;> rfl
  have total (code : M) (hc : E code codes) : ∃! graph,
      Realize E (Fin.snoc (Fin.snoc ![w, scalars, basis, zero, alphabet] code) graph) combinationGraph := by
    obtain ⟨coefficients, combination⟩ := valid code hc
    obtain ⟨graph, ⟨spec, _, _⟩, _⟩ :=
      existsUnique_combinationGraph E model omegaSpec zeroIn combination
    refine ⟨graph, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![w, scalars, basis, zero, alphabet] code) graph) combinationGraph
      rw [env]
      exact (realize_combinationGraph E w scalars basis zero alphabet code graph).mpr spec
    intro other h
    rw [env] at h
    exact combinationGraph_unique E model
      ((realize_combinationGraph E w scalars basis zero alphabet code other).mp h) spec
  obtain ⟨graphMap, map, edges⟩ :=
    exists_functionGraph E model combinationGraph ![w, scalars, basis, zero, alphabet] codes total
  refine ⟨graphMap, map, ?_⟩
  intro code graph
  have edge := edges code graph
  rw [env] at edge
  exact (realize_edge E ![graphMap, code, graph] 0 1 2).symm.trans
    (edge.trans (and_congr_right fun _ => realize_combinationGraph E w scalars basis zero alphabet code graph))

#print axioms exists_combinationGraphMap

#print axioms existsUnique_combinationGraph

#print axioms combination_presentations_unique
#print axioms coefficientAssignment_unique

end OAI.PartitionConsistency.InternalCombinationCodeUnique
