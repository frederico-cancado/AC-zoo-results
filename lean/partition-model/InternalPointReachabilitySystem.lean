import InternalPointFiniteReachability
import InternalFiniteTransitionAction
import InternalWordCodes

/-! The simultaneous finite-word reachability system for a transition graph. -/

namespace OAI.PartitionConsistency.InternalPointReachabilitySystem

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalFunctionSpaces
open InternalFiniteTransitionAction InternalUniformFiniteReachability InternalPointFiniteReachability

variable {M : Type*} (E : M → M → Prop)

/-- All internal graphs needed to interpret finite-word reachability from
points, together with their exact specifications. -/
structure PointReachabilitySystem (w labels points transitions : M) where
  finiteSets : M
  actionProduct : M
  action : M
  words : M
  wordFamilies : M
  evalInputs : M
  evaluation : M
  reachInputs : M
  reachable : M
  singletons : M
  pointInputs : M
  pointReach : M
  finiteSpec : ∀ s, E s finiteSets ↔ (∀ x, E x s → E x points) ∧ Realize E ![s] finiteFormula
  actionCart : Realize E ![actionProduct, finiteSets, labels] (cartesian 0 1 2)
  actionMap : Realize E ![action, actionProduct, finiteSets] (mapsTo 0 1 2)
  actionSpec : ∀ source label result, StepValue E action source label result ↔
    E source finiteSets ∧ E label labels ∧ ∀ x, E x result ↔
      ∃ point pair out, E point source ∧ OrderedPairSpec E pair label point ∧ EdgeSpec E transitions pair out ∧ E x out
  wordsSpec : Realize E ![words, w, labels] (wordCodesSet 0 1 2)
  wordFamilySpec : ∀ l, E l wordFamilies ↔ (∀ code, E code l → E code words) ∧ Realize E ![l] finiteFormula
  evalCart : Realize E ![evalInputs, finiteSets, words] (cartesian 0 1 2)
  evalMap : Realize E ![evaluation, evalInputs, finiteSets] (mapsTo 0 1 2)
  evalEdges : ∀ pair result, EdgeSpec E evaluation pair result ↔ E pair evalInputs ∧
    ∃ source code, OrderedPairSpec E pair source code ∧ WordFold E w labels action finiteSets source code result
  reachCart : Realize E ![reachInputs, finiteSets, wordFamilies] (cartesian 0 1 2)
  reachMap : Realize E ![reachable, reachInputs, finiteSets] (mapsTo 0 1 2)
  reachEdges : ∀ pair result, EdgeSpec E reachable pair result ↔ E pair reachInputs ∧
    ∃ source family, OrderedPairSpec E pair source family ∧ ∀ x, E x result ↔
      ∃ code input output, E code family ∧ OrderedPairSpec E input source code ∧ EdgeSpec E evaluation input output ∧ E x output
  singletonMap : Realize E ![singletons, points, finiteSets] (mapsTo 0 1 2)
  singletonEdges : ∀ point singleton, EdgeSpec E singletons point singleton ↔ E point points ∧ ∀ x, E x singleton ↔ x = point
  pointCart : Realize E ![pointInputs, points, wordFamilies] (cartesian 0 1 2)
  pointMap : Realize E ![pointReach, pointInputs, finiteSets] (mapsTo 0 1 2)
  pointEdges : ∀ pair result, EdgeSpec E pointReach pair result ↔ E pair pointInputs ∧ ∃ point family singleton input,
    OrderedPairSpec E pair point family ∧ EdgeSpec E singletons point singleton ∧
      OrderedPairSpec E input singleton family ∧ EdgeSpec E reachable input result
  pointFinite : ∀ pair result, EdgeSpec E pointReach pair result →
    Realize E ![result] finiteFormula ∧ ∀ x, E x result → E x points

/-- Every internal finitely branching transition graph has a uniform
finite-word reachability system. -/
theorem exists_pointReachabilitySystem (model : Models E ZF)
    {w labels points transitionProduct transitions : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (transitionCart : Realize E ![transitionProduct, labels, points] (cartesian 0 1 2))
    (transitionOn : Realize E ![transitions, transitionProduct] (functionOn 0 1))
    (transitionFinite : ∀ pair out, EdgeSpec E transitions pair out →
      Realize E ![out] finiteFormula ∧ ∀ x, E x out → E x points) :
    Nonempty (PointReachabilitySystem E w labels points transitions) := by
  obtain ⟨finiteSets, product, action, finiteSpec, cart, maps, actionSpec⟩ :=
    exists_finiteTransitionAction E model transitionCart transitionOn transitionFinite
  obtain ⟨words, wordsMeaning⟩ := exists_wordCodes E model w labels
  have wordsSpec : Realize E ![words, w, labels] (wordCodesSet 0 1 2) :=
    (realize_wordCodesSet E ![words, w, labels] 0 1 2).mpr wordsMeaning
  obtain ⟨wordFamilies, evalInputs, evaluation, reachInputs, reachable, wordFamilySpec, evalCart, evalMap,
    evalEdges, reachCart, reachMap, reachEdges⟩ :=
      exists_uniformFiniteReachability E model omegaSpec finiteSpec cart maps wordsSpec
  obtain ⟨singletons, pointInputs, pointReach, singletonMap, singletonEdges, pointCart, pointMap, pointEdges, pointFinite⟩ :=
    exists_pointFiniteReachability E model finiteSpec reachCart reachMap
  exact ⟨⟨finiteSets, product, action, words, wordFamilies, evalInputs, evaluation, reachInputs, reachable,
    singletons, pointInputs, pointReach, finiteSpec, cart, maps, actionSpec, wordsSpec, wordFamilySpec,
    evalCart, evalMap, evalEdges, reachCart, reachMap, reachEdges, singletonMap, singletonEdges, pointCart,
    pointMap, pointEdges, pointFinite⟩⟩

#print axioms exists_pointReachabilitySystem

end OAI.PartitionConsistency.InternalPointReachabilitySystem
