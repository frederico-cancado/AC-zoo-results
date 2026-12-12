import InternalFiniteTransitionAction
import InternalWordFoldAllStarts

/-! Uniform finite-word-family reachability. -/

namespace OAI.PartitionConsistency.InternalUniformFiniteReachability

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordCodes InternalWordFold InternalWordInduction InternalFiniteSets InternalFiniteFamilyUnion
open InternalOwnerHartogs InternalFiniteTransitionAction InternalWordFoldAllStarts

variable {M : Type*} (E : M → M → Prop)

private def reachValue : Formula 3 :=
  .ex (.ex ((orderedPair 1 3 4).conj (.all ((Formula.mem 5 2).iff
    (.ex (.ex (.ex ((Formula.mem 6 4).conj ((orderedPair 7 3 6).conj
      ((edge 0 7 8).conj (Formula.mem 5 8)))))))))))

private theorem realize_reachValue (evaluation pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![evaluation] pair) result) reachValue ↔
      ∃ source wordFamily, OrderedPairSpec E pair source wordFamily ∧ ∀ x, E x result ↔
        ∃ code input output, E code wordFamily ∧ OrderedPairSpec E input source code ∧
          EdgeSpec E evaluation input output ∧ E x output := by
  simp [reachValue, Realize, realize_orderedPair, realize_edge, iff_def]

private def evalAt : Formula 4 := .ex ((orderedPair 4 0 2).conj (edge 1 4 3))

private theorem realize_evalAt (source evaluation code output : M) :
    Realize E (Fin.snoc (Fin.snoc ![source, evaluation] code) output) evalAt ↔
      ∃ input, OrderedPairSpec E input source code ∧ EdgeSpec E evaluation input output := by
  simp [evalAt, Realize, realize_orderedPair, realize_edge]

/-- Given a finite-set transition action, one internal graph assigns each
finite start set and finite family of words its finite reachable set. -/
theorem exists_uniformFiniteReachability (model : Models E ZF)
    {w labels points finiteSets product action words : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (finiteSpec : ∀ s, E s finiteSets ↔ (∀ x, E x s → E x points) ∧ Realize E ![s] finiteFormula)
    (cart : Realize E ![product, finiteSets, labels] (cartesian 0 1 2))
    (maps : Realize E ![action, product, finiteSets] (mapsTo 0 1 2))
    (wordsSpec : Realize E ![words, w, labels] (wordCodesSet 0 1 2)) :
    ∃ wordFamilies evalInputs evaluation reachInputs reachable,
      (∀ l, E l wordFamilies ↔ (∀ code, E code l → E code words) ∧ Realize E ![l] finiteFormula) ∧
      Realize E ![evalInputs, finiteSets, words] (cartesian 0 1 2) ∧
      Realize E ![evaluation, evalInputs, finiteSets] (mapsTo 0 1 2) ∧
      (∀ pair output, EdgeSpec E evaluation pair output ↔ E pair evalInputs ∧
        ∃ source code, OrderedPairSpec E pair source code ∧ WordFold E w labels action finiteSets source code output) ∧
      Realize E ![reachInputs, finiteSets, wordFamilies] (cartesian 0 1 2) ∧
      Realize E ![reachable, reachInputs, finiteSets] (mapsTo 0 1 2) ∧
      ∀ pair result, EdgeSpec E reachable pair result ↔ E pair reachInputs ∧
        ∃ source family, OrderedPairSpec E pair source family ∧ ∀ x, E x result ↔
          ∃ code input output, E code family ∧ OrderedPairSpec E input source code ∧
            EdgeSpec E evaluation input output ∧ E x output := by
  obtain ⟨wordFamilies, wordFamilySpec⟩ := exists_finiteSubsetSet E model words
  obtain ⟨evalInputs, evaluation, evalCart, evalMap, evalEdges⟩ :=
    exists_wordFoldAllStarts E model omegaSpec cart maps wordsSpec
  obtain ⟨reachInputs, reachCart⟩ := exists_cartesian E model finiteSets wordFamilies
  have evalInfo := (realize_mapsTo E ![evaluation, evalInputs, finiteSets] 0 1 2).mp evalMap
  have evalFamily (source family : M) (sourceIn : E source finiteSets) (familyIn : E family wordFamilies) :
      ∃ graph, Realize E ![graph, family, finiteSets] (mapsTo 0 1 2) ∧
        ∀ code output, EdgeSpec E graph code output ↔ E code family ∧ ∃ input,
          OrderedPairSpec E input source code ∧ EdgeSpec E evaluation input output := by
    have total (code : M) (hc : E code family) : ∃! output,
        Realize E (Fin.snoc (Fin.snoc ![source, evaluation] code) output) evalAt := by
      obtain ⟨input, ordered⟩ := orderedPair_exists E model source code
      have inputIn := ((realize_cartesian E ![evalInputs, finiteSets, words] 0 1 2).mp evalCart input).mpr
        ⟨source, code, sourceIn, ((wordFamilySpec family).mp familyIn).1 code hc, ordered⟩
      obtain ⟨output, edge, unique⟩ := ((realize_functionOn E ![evaluation, evalInputs] 0 1).mp evalInfo.1).2 input inputIn
      refine ⟨output, (realize_evalAt E source evaluation code output).mpr ⟨input, ordered, edge⟩, ?_⟩
      intro other h
      obtain ⟨input', ordered', edge'⟩ := (realize_evalAt E source evaluation code other).mp h
      have same := orderedPair_unique E model ordered' ordered
      subst input'
      exact unique other edge'
    obtain ⟨graph, on, edgesRaw⟩ := exists_functionGraph E model evalAt ![source, evaluation] family total
    have edges (code output : M) : EdgeSpec E graph code output ↔ E code family ∧ ∃ input,
        OrderedPairSpec E input source code ∧ EdgeSpec E evaluation input output :=
      (realize_edge E ![graph, code, output] 0 1 2).symm.trans
        ((edgesRaw code output).trans (and_congr_right fun _ => realize_evalAt E source evaluation code output))
    have map : Realize E ![graph, family, finiteSets] (mapsTo 0 1 2) := by
      refine (realize_mapsTo E ![graph, family, finiteSets] 0 1 2).mpr ⟨on, ?_⟩
      intro code output hc edge
      obtain ⟨_, input, ordered, inputEdge⟩ := (edges code output).mp edge
      have inputIn := edge_mem_domain E evalInfo.1 inputEdge
      exact evalInfo.2 input output inputIn inputEdge
    exact ⟨graph, map, edges⟩
  have reachExists (source family : M) (sourceIn : E source finiteSets) (familyIn : E family wordFamilies) :
      ∃ result, E result finiteSets ∧ ∀ x, E x result ↔ ∃ code input output,
        E code family ∧ OrderedPairSpec E input source code ∧ EdgeSpec E evaluation input output ∧ E x output := by
    obtain ⟨graph, graphMap, graphEdges⟩ := evalFamily source family sourceIn familyIn
    have graphInfo := (realize_mapsTo E ![graph, family, finiteSets] 0 1 2).mp graphMap
    obtain ⟨range, rangeSpec⟩ := exists_image E model graphInfo.1 (fun _ h => h)
    obtain ⟨result, resultSpec⟩ := exists_union E model range
    have relation (x : M) : E x result ↔ ∃ code output, E code family ∧ EdgeSpec E graph code output ∧ E x output := by
      rw [resultSpec x]
      constructor
      · rintro ⟨output, hr, hx⟩
        obtain ⟨code, hc, he⟩ := (rangeSpec output).mp hr
        exact ⟨code, output, hc, he, hx⟩
      · rintro ⟨code, output, hc, he, hx⟩
        exact ⟨output, (rangeSpec output).mpr ⟨code, hc, he⟩, hx⟩
    have finiteResult := finite_union_of_finite_family E model ((wordFamilySpec family).mp familyIn).2 graphInfo.1
      (fun code output hc edge => ((finiteSpec output).mp (graphInfo.2 code output hc edge)).2) relation
    have subResult (x : M) (hx : E x result) : E x points := by
      obtain ⟨code, output, hc, edge, member⟩ := (relation x).mp hx
      exact ((finiteSpec output).mp (graphInfo.2 code output hc edge)).1 x member
    refine ⟨result, (finiteSpec result).mpr ⟨subResult, finiteResult⟩, ?_⟩
    intro x
    rw [relation x]
    constructor
    · rintro ⟨code, output, hc, edge, hx⟩
      obtain ⟨_, input, ordered, inputEdge⟩ := (graphEdges code output).mp edge
      exact ⟨code, input, output, hc, ordered, inputEdge, hx⟩
    · rintro ⟨code, input, output, hc, ordered, inputEdge, hx⟩
      exact ⟨code, output, hc, (graphEdges code output).mpr ⟨hc, input, ordered, inputEdge⟩, hx⟩
  have total (pair : M) (hp : E pair reachInputs) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![evaluation] pair) result) reachValue := by
    obtain ⟨source, family, sourceIn, familyIn, ordered⟩ :=
      ((realize_cartesian E ![reachInputs, finiteSets, wordFamilies] 0 1 2).mp reachCart pair).mp hp
    obtain ⟨result, _, spec⟩ := reachExists source family sourceIn familyIn
    refine ⟨result, (realize_reachValue E evaluation pair result).mpr ⟨source, family, ordered, spec⟩, ?_⟩
    intro other h
    obtain ⟨source', family', ordered', otherSpec⟩ := (realize_reachValue E evaluation pair other).mp h
    obtain ⟨es, ef⟩ := orderedPair_injective E ordered' ordered
    subst source'
    subst family'
    exact model_extensionality E model fun x => (otherSpec x).trans (spec x).symm
  obtain ⟨reachable, on, edgesRaw⟩ := exists_functionGraph E model reachValue ![evaluation] reachInputs total
  have edges (pair result : M) : EdgeSpec E reachable pair result ↔ E pair reachInputs ∧
      ∃ source family, OrderedPairSpec E pair source family ∧ ∀ x, E x result ↔
        ∃ code input output, E code family ∧ OrderedPairSpec E input source code ∧ EdgeSpec E evaluation input output ∧ E x output :=
    (realize_edge E ![reachable, pair, result] 0 1 2).symm.trans
      ((edgesRaw pair result).trans (and_congr_right fun _ => realize_reachValue E evaluation pair result))
  have reachMap : Realize E ![reachable, reachInputs, finiteSets] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![reachable, reachInputs, finiteSets] 0 1 2).mpr ⟨on, ?_⟩
    intro pair result hp edge
    obtain ⟨source, family, sourceIn, familyIn, ordered⟩ :=
      ((realize_cartesian E ![reachInputs, finiteSets, wordFamilies] 0 1 2).mp reachCart pair).mp hp
    obtain ⟨_, source', family', ordered', spec⟩ := (edges pair result).mp edge
    obtain ⟨es, ef⟩ := orderedPair_injective E ordered' ordered
    subst source'
    subst family'
    obtain ⟨other, otherIn, otherSpec⟩ := reachExists source family sourceIn familyIn
    have same := model_extensionality E model fun x => (spec x).trans (otherSpec x).symm
    exact same.symm ▸ otherIn
  exact ⟨wordFamilies, evalInputs, evaluation, reachInputs, reachable, wordFamilySpec, evalCart, evalMap, evalEdges, reachCart, reachMap, edges⟩

#print axioms exists_uniformFiniteReachability

end OAI.PartitionConsistency.InternalUniformFiniteReachability
