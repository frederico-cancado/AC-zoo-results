import InternalGraphReachWordPath
import InternalFiniteChoice
import InternalFiniteRanges
import InternalFiniteOrdinalTypes

/-! Assemble finitely many word paths into one finite word family. -/

namespace OAI.PartitionConsistency.InternalFiniteWordPathFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalFiniteSets InternalFiniteChoice InternalFiniteRanges InternalFiniteOrdinalTypes InternalWordFold
open InternalPointReachabilitySystem

variable {M : Type*} (E : M → M → Prop)

private def chosenWord : Formula 8 :=
  .ex (.ex ((edge 0 6 8).conj ((wordFold 1 2 3 4 5 7 9).conj (Formula.mem 8 9))))

private theorem realize_chosenWord (enumeration w labels action states singleton i code : M) :
    Realize E (Fin.snoc (Fin.snoc ![enumeration, w, labels, action, states, singleton] i) code) chosenWord ↔
      ∃ x output, EdgeSpec E enumeration i x ∧ WordFold E w labels action states singleton code output ∧ E x output := by
  simp [chosenWord, Realize, realize_edge, realize_wordFold]

/-- If each member of an internally finite set is reached by some finite
word, one internally finite word family reaches every member. -/
theorem finite_word_paths_have_family (model : Models E ZF)
    {w labels points transitions center singleton component : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (system : PointReachabilitySystem E w labels points transitions)
    (singletonEdge : EdgeSpec E system.singletons center singleton)
    (componentFinite : Realize E ![component] finiteFormula)
    (paths : ∀ x, E x component → ∃ code output, E code system.words ∧
      WordFold E w labels system.action system.finiteSets singleton code output ∧ E x output) :
    ∃ family pair reached, E family system.wordFamilies ∧ OrderedPairSpec E pair center family ∧
      EdgeSpec E system.pointReach pair reached ∧ ∀ x, E x component → E x reached := by
  obtain ⟨w', hw', n, hn, enumeration, enumInj, enumSurj⟩ := (realize_finiteFormula E component).mp componentFinite
  have sameOmega := omega_unique E model hw' omegaSpec
  subst w'
  have enumMap := (realize_mapsTo E ![enumeration, n, component] 0 1 2).mp
    ((realize_injection E ![enumeration, n, component] 0 1 2).mp enumInj).1
  have enumValues := ((realize_functionOn E ![enumeration, n] 0 1).mp enumMap.1).2
  have enumOnto := (realize_surjection E ![enumeration, n, component] 0 1 2).mp enumSurj
  have candidates (i : M) (hi : E i n) : ∃ code, E code system.words ∧
      Realize E (Fin.snoc (Fin.snoc ![enumeration, w, labels, system.action, system.finiteSets, singleton] i) code) chosenWord := by
    obtain ⟨x, xEdge, _⟩ := enumValues i hi
    have xIn := enumMap.2 i x hi xEdge
    obtain ⟨code, output, codeIn, fold, xOut⟩ := paths x xIn
    exact ⟨code, codeIn, (realize_chosenWord E enumeration w labels system.action system.finiteSets singleton i code).mpr
      ⟨x, output, xEdge, fold, xOut⟩⟩
  obtain ⟨choiceGraph, choiceOn, choiceSpec⟩ := exists_bounded_finiteChoiceGraph E model omegaSpec hn chosenWord
    ![enumeration, w, labels, system.action, system.finiteSets, singleton] candidates
  obtain ⟨inverse, inverseInj, inverseSurj, _⟩ := exists_inverse_bijection E model enumInj enumSurj
  have inverseMap := (realize_mapsTo E ![inverse, component, n] 0 1 2).mp
    ((realize_injection E ![inverse, component, n] 0 1 2).mp inverseInj).1
  have inverseOnto := (realize_surjection E ![inverse, component, n] 0 1 2).mp inverseSurj
  have nFinite : Realize E ![n] finiteFormula := finite_image_of_finite_domain E model inverseMap.1 componentFinite (fun i =>
    ⟨inverseOnto.2 i, fun ⟨x, hx, edge⟩ => inverseMap.2 x i hx edge⟩)
  obtain ⟨family, familySpec⟩ := exists_image E model choiceOn (fun _ h => h)
  have familyFinite := finite_image_of_finite_domain E model choiceOn nFinite (fun code => familySpec code)
  have familySub (code : M) (codeIn : E code family) : E code system.words := by
    obtain ⟨i, hi, edge⟩ := (familySpec code).mp codeIn
    exact (choiceSpec i code hi edge).1
  have familyIn := (system.wordFamilySpec family).mpr ⟨familySub, familyFinite⟩
  have centerIn := ((system.singletonEdges center singleton).mp singletonEdge).1
  obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model center family
  have pairIn := ((realize_cartesian E ![system.pointInputs, points, system.wordFamilies] 0 1 2).mp system.pointCart pair).mpr
    ⟨center, family, centerIn, familyIn, pairSpec⟩
  have pointMap := (realize_mapsTo E ![system.pointReach, system.pointInputs, system.finiteSets] 0 1 2).mp system.pointMap
  obtain ⟨reached, reachEdge, _⟩ := ((realize_functionOn E ![system.pointReach, system.pointInputs] 0 1).mp pointMap.1).2 pair pairIn
  obtain ⟨_, center', family', singleton', reachInput, pairSpec', singletonEdge', inputSpec, reachValue⟩ :=
    (system.pointEdges pair reached).mp reachEdge
  obtain ⟨eqCenter, eqFamily⟩ := orderedPair_injective E pairSpec' pairSpec
  subst center'
  subst family'
  have singletonOn := ((realize_mapsTo E ![system.singletons, points, system.finiteSets] 0 1 2).mp system.singletonMap).1
  obtain ⟨_, _, singletonUnique⟩ := ((realize_functionOn E ![system.singletons, points] 0 1).mp singletonOn).2 center centerIn
  have eqSingleton := (singletonUnique singleton' singletonEdge').trans (singletonUnique singleton singletonEdge).symm
  subst singleton'
  obtain ⟨_, source, family', reachPair, reachedSpec⟩ := (system.reachEdges reachInput reached).mp reachValue
  obtain ⟨eqSource, eqFamily'⟩ := orderedPair_injective E reachPair inputSpec
  subst source
  subst family'
  refine ⟨family, pair, reached, familyIn, pairSpec, reachEdge, ?_⟩
  intro x xIn
  obtain ⟨i, hi, enumEdge⟩ := enumOnto.2 x xIn
  obtain ⟨code, choiceEdge, _⟩ := ((realize_functionOn E ![choiceGraph, n] 0 1).mp choiceOn).2 i hi
  have chosen := (realize_chosenWord E enumeration w labels system.action system.finiteSets singleton i code).mp
    ((choiceSpec i code hi choiceEdge).2)
  obtain ⟨x', output, enumEdge', fold, xOut⟩ := chosen
  obtain ⟨_, _, enumUnique⟩ := enumValues i hi
  have eqX := (enumUnique x' enumEdge').trans (enumUnique x enumEdge).symm
  subst x'
  have codeIn := (choiceSpec i code hi choiceEdge).1
  have codeFamily := (familySpec code).mpr ⟨i, hi, choiceEdge⟩
  obtain ⟨evalInput, evalPair⟩ := orderedPair_exists E model singleton code
  have singletonMap := (realize_mapsTo E ![system.singletons, points, system.finiteSets] 0 1 2).mp system.singletonMap
  have singletonIn := singletonMap.2 center singleton centerIn singletonEdge
  have evalIn := ((realize_cartesian E ![system.evalInputs, system.finiteSets, system.words] 0 1 2).mp system.evalCart evalInput).mpr
    ⟨singleton, code, singletonIn, codeIn, evalPair⟩
  have evalEdge := (system.evalEdges evalInput output).mpr ⟨evalIn, singleton, code, evalPair, fold⟩
  exact (reachedSpec x).mpr ⟨code, evalInput, output, codeFamily, evalPair, evalEdge, xOut⟩

#print axioms finite_word_paths_have_family

end OAI.PartitionConsistency.InternalFiniteWordPathFamily
