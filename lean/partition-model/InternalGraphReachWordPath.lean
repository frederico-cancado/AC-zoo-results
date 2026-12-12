import InternalFiniteGraphReachability
import InternalPointReachabilitySystem
import InternalWordFoldLaws

/-! A finite-graph reachability witness yields a finite labeled word path. -/

namespace OAI.PartitionConsistency.InternalGraphReachWordPath

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalFiniteSets InternalWordCodes InternalWordOperations InternalWordFold InternalWordFoldLaws
open InternalFiniteGraphReachability InternalPointReachabilitySystem

variable {M : Type*} (E : M → M → Prop)

def WordReach (w labels action states initial target : M) : Prop :=
  ∃ code output, WordFold E w labels action states initial code output ∧ E target output

def wordReach {n : ℕ} (w labels action states initial target : Fin n) : Formula n :=
  rename ![w, labels, action, states, initial, target]
    (.ex (.ex ((wordFold 0 1 2 3 4 6 7).conj (Formula.mem 5 7))) : Formula 6)

theorem realize_wordReach {n : ℕ} (env : Fin n → M) (w labels action states initial target : Fin n) :
    Realize E env (wordReach w labels action states initial target) ↔
      WordReach E (env w) (env labels) (env action) (env states) (env initial) (env target) := by
  simp [wordReach, WordReach, Realize, realize_wordFold, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

private theorem fold_is_word {w labels action states initial code output : M}
    (fold : WordFold E w labels action states initial code output) :
    Realize E ![w, labels, code] (wordCode 0 1 2) := by
  obtain ⟨n, graph, trace, run, codePair, _⟩ := fold
  obtain ⟨n', graph', k, nIn, runPair, wordMap, runSpec⟩ := run
  obtain ⟨sameN, sameGraph⟩ := orderedPair_injective E runPair codePair
  subst n'
  subst graph'
  exact (realize_wordCode E ![w, labels, code] 0 1 2).mpr ⟨n, nIn, graph, wordMap, codePair⟩

/-- If every graph edge is supplied by a labeled transition, graph reachability
implies reachability by a finite word of transition labels. -/
theorem graphReach_has_word (model : Models E ZF)
    {w labels points transitions vertices edges center target : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (system : PointReachabilitySystem E w labels points transitions)
    (verticesSub : ∀ x, E x vertices → E x points)
    (edgeLabels : ∀ x y, E x vertices → E y vertices → EdgeSpec E edges x y →
      ∃ label pair out, E label labels ∧ OrderedPairSpec E pair label x ∧ EdgeSpec E transitions pair out ∧ E y out)
    (reachable : Reach E vertices edges center target) :
    ∃ singleton code output, EdgeSpec E system.singletons center singleton ∧ E code system.words ∧
      WordFold E w labels system.action system.finiteSets singleton code output ∧ E target output := by
  have centerIn := reachable.1
  have singletonInfo := (realize_mapsTo E ![system.singletons, points, system.finiteSets] 0 1 2).mp system.singletonMap
  obtain ⟨singleton, singletonEdge, _⟩ :=
    ((realize_functionOn E ![system.singletons, points] 0 1).mp singletonInfo.1).2 center (verticesSub center centerIn)
  have singletonIn := singletonInfo.2 center singleton (verticesSub center centerIn) singletonEdge
  let pathFormula : Formula 6 := wordReach 0 1 2 3 4 5
  obtain ⟨pathSet, pathRaw⟩ := (realize_separation E pathFormula).mp
    (model _ (IsZFAxiom.separation pathFormula)) ![w, labels, system.action, system.finiteSets, singleton] vertices
  have pathSpec (x : M) : E x pathSet ↔ E x vertices ∧ WordReach E w labels system.action system.finiteSets singleton x :=
    (pathRaw x).trans (and_congr_right fun _ => realize_wordReach E
      (Fin.snoc ![w, labels, system.action, system.finiteSets, singleton] x) 0 1 2 3 4 5)
  obtain ⟨zero, zeroIn, zeroEmpty⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.1
  obtain ⟨emptyGraph, emptyRealize⟩ := model emptySet IsZFAxiom.emptySet
  have graphEmpty := (realize_empty E ![emptyGraph] 0).mp emptyRealize
  have emptyOn : Realize E ![emptyGraph, zero] (functionOn 0 1) :=
    (realize_functionOn E ![emptyGraph, zero] 0 1).mpr
      ⟨fun p hp => (graphEmpty p hp).elim, fun i hi => (zeroEmpty i hi).elim⟩
  have emptyMap : Realize E ![emptyGraph, zero, labels] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![emptyGraph, zero, labels] 0 1 2).mpr
      ⟨emptyOn, fun i x hi _ => (zeroEmpty i hi).elim⟩
  obtain ⟨emptyCode, emptyPair⟩ := orderedPair_exists E model zero emptyGraph
  have emptyWord := (realize_wordCode E ![w, labels, emptyCode] 0 1 2).mpr ⟨zero, zeroIn, emptyGraph, emptyMap, emptyPair⟩
  obtain ⟨emptyOut, ⟨_, emptyFoldRaw⟩, _⟩ :=
    existsUnique_wordFold E model omegaSpec system.actionCart system.actionMap singletonIn emptyWord
  have emptyFold := (realize_wordFold E ![w, labels, system.action, system.finiteSets, singleton, emptyCode, emptyOut] 0 1 2 3 4 5 6).mp emptyFoldRaw
  have emptyResult : emptyOut = singleton := wordFold_empty_value E zeroEmpty emptyPair emptyFold
  have centerSingleton := ((system.singletonEdges center singleton).mp singletonEdge).2 center |>.mpr rfl
  have centerPath : E center pathSet := (pathSpec center).mpr ⟨centerIn, emptyCode, emptyOut, emptyFold, emptyResult.symm ▸ centerSingleton⟩
  have pathSub (x : M) (hx : E x pathSet) : E x vertices := ((pathSpec x).mp hx).1
  have closed (x y : M) (xPath : E x pathSet) (yIn : E y vertices) (xy : EdgeSpec E edges x y) : E y pathSet := by
    obtain ⟨xIn, code, output, fold, xOutput⟩ := (pathSpec x).mp xPath
    obtain ⟨label, pair, transition, labelIn, pairSpec, transitionEdge, yTransition⟩ := edgeLabels x y xIn yIn xy
    have word := fold_is_word E fold
    obtain ⟨oldLen, oldGraph, next, nextGraph, appended, oldPair, _, _, nextSpec, _, appendPair, appendMap, appendedWord, appendEdges⟩ :=
      append_wordCode E model omegaSpec word labelIn
    have appendedRel : Realize E ![code, label, appended] (wordAppend 0 1 2) :=
      (realize_wordAppend E ![code, label, appended] 0 1 2).mpr
        ⟨oldLen, oldGraph, next, nextGraph, oldPair, nextSpec, appendPair,
          ((realize_mapsTo E ![nextGraph, next, labels] 0 1 2).mp appendMap).1, appendEdges⟩
    obtain ⟨nextOutput, ⟨_, nextFoldRaw⟩, _⟩ :=
      existsUnique_wordFold E model omegaSpec system.actionCart system.actionMap singletonIn appendedWord
    have nextFold := (realize_wordFold E ![w, labels, system.action, system.finiteSets, singleton, appended, nextOutput] 0 1 2 3 4 5 6).mp nextFoldRaw
    have step := wordFold_append_value E model omegaSpec system.actionCart system.actionMap singletonIn appendedRel fold nextFold
    have yNext := ((system.actionSpec output label nextOutput).mp step).2.2 y |>.mpr
      ⟨x, pair, transition, xOutput, pairSpec, transitionEdge, yTransition⟩
    exact (pathSpec y).mpr ⟨yIn, appended, nextOutput, nextFold, yNext⟩
  have targetPath := reachable.2.2 pathSet pathSub centerPath closed
  obtain ⟨_, code, output, fold, targetIn⟩ := (pathSpec target).mp targetPath
  have codeIn := ((realize_wordCodesSet E ![system.words, w, labels] 0 1 2).mp system.wordsSpec code).mpr
    (fold_is_word E fold)
  exact ⟨singleton, code, output, singletonEdge, codeIn, fold, targetIn⟩

#print axioms realize_wordReach
#print axioms graphReach_has_word

end OAI.PartitionConsistency.InternalGraphReachWordPath
