import InternalFiniteGraphSource
import InternalFiniteWordPathFamily

/-! Finite source components lie inside finite word-family reachability sets. -/

namespace OAI.PartitionConsistency.InternalSourceBlockWordFamilies

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalWordFold InternalPointReachabilitySystem InternalFiniteGraphReachability
open InternalFiniteGraphSource InternalGraphReachWordPath InternalFiniteWordPathFamily

variable {M : Type*} (E : M → M → Prop)

/-- A finite set of vertices reachable from one center by labeled edges is
contained in the output for a single internally finite family of words. -/
theorem finite_graph_reach_has_wordFamily (model : Models E ZF)
    {w labels points transitions vertices edges center component : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (system : PointReachabilitySystem E w labels points transitions)
    (verticesSub : ∀ x, E x vertices → E x points)
    (edgeLabels : ∀ x y, E x vertices → E y vertices → EdgeSpec E edges x y →
      ∃ label pair out, E label labels ∧ OrderedPairSpec E pair label x ∧ EdgeSpec E transitions pair out ∧ E y out)
    (centerIn : E center vertices) (componentFinite : Realize E ![component] finiteFormula)
    (reachable : ∀ x, E x component → Reach E vertices edges center x) :
    ∃ family pair reached, E family system.wordFamilies ∧ OrderedPairSpec E pair center family ∧
      EdgeSpec E system.pointReach pair reached ∧ ∀ x, E x component → E x reached := by
  have singletonMap := (realize_mapsTo E ![system.singletons, points, system.finiteSets] 0 1 2).mp system.singletonMap
  have singletonValues := ((realize_functionOn E ![system.singletons, points] 0 1).mp singletonMap.1).2
  obtain ⟨singleton, singletonEdge, unique⟩ := singletonValues center (verticesSub center centerIn)
  apply finite_word_paths_have_family E model omegaSpec system singletonEdge componentFinite
  intro x xIn
  obtain ⟨other, code, output, otherEdge, codeIn, fold, xOutput⟩ :=
    graphReach_has_word E model omegaSpec system verticesSub edgeLabels (reachable x xIn)
  have same := (unique other otherEdge).trans (unique singleton singletonEdge).symm
  subst other
  exact ⟨code, output, codeIn, fold, xOutput⟩

/-- Every point of the finite source block has a finite, nonempty source
component contained in one finite word-family reachable set. -/
theorem exists_sourceBlock_with_wordFamilies (model : Models E ZF)
    {w labels points transitions vertices edges : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (system : PointReachabilitySystem E w labels points transitions)
    (verticesSub : ∀ x, E x vertices → E x points)
    (edgeLabels : ∀ x y, E x vertices → E y vertices → EdgeSpec E edges x y →
      ∃ label pair out, E label labels ∧ OrderedPairSpec E pair label x ∧ EdgeSpec E transitions pair out ∧ E y out)
    (finite : Realize E ![vertices] finiteFormula) (inhabited : ∃ v, E v vertices) :
    ∃ block, Realize E ![block] finiteFormula ∧ (∃ v, E v block) ∧
      (∀ v, E v block ↔ SourceVertex E vertices edges v) ∧
      ∀ center, E center block → ∃ component family pair reached,
        Realize E ![component] finiteFormula ∧ E center component ∧
        (∀ x, E x component → E x block) ∧
        (∀ u x, E u vertices → E x component → EdgeSpec E edges u x → E u component) ∧
        E family system.wordFamilies ∧ OrderedPairSpec E pair center family ∧
        EdgeSpec E system.pointReach pair reached ∧ ∀ x, E x component → E x reached := by
  obtain ⟨block, blockFinite, blockHas, blockSpec, components⟩ := exists_sourceBlock E model finite inhabited
  refine ⟨block, blockFinite, blockHas, blockSpec, ?_⟩
  intro center centerIn
  obtain ⟨component, componentFinite, componentSpec, centerComp, subBlock, reach, incoming⟩ := components center centerIn
  have centerVertex := ((blockSpec center).mp centerIn).1
  obtain ⟨family, pair, reached, familyIn, pairSpec, reachEdge, subReached⟩ :=
    finite_graph_reach_has_wordFamily E model omegaSpec system verticesSub edgeLabels centerVertex componentFinite reach
  exact ⟨component, family, pair, reached, componentFinite, centerComp, subBlock, incoming,
    familyIn, pairSpec, reachEdge, subReached⟩

#print axioms finite_graph_reach_has_wordFamily
#print axioms exists_sourceBlock_with_wordFamilies

end OAI.PartitionConsistency.InternalSourceBlockWordFamilies
