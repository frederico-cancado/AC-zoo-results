import InternalFiniteTransitionStep
import InternalOwnerHartogs

/-! Internal action of labels on finite sets of transition states. -/

namespace OAI.PartitionConsistency.InternalFiniteTransitionAction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalFiniteFamilyUnion InternalWordCodes InternalWordFold InternalWordInduction InternalFiniteSets InternalOwnerHartogs InternalFiniteTransitionStep

variable {M : Type*} (E : M → M → Prop)

private def stepValue : Formula 3 :=
  .ex (.ex ((orderedPair 1 4 3).conj (.all ((Formula.mem 5 2).iff
    (.ex (.ex (.ex ((Formula.mem 6 4).conj ((orderedPair 7 3 6).conj
      ((edge 0 7 8).conj (Formula.mem 5 8)))))))))))

private theorem realize_stepValue (transitions pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![transitions] pair) result) stepValue ↔
      ∃ label source, OrderedPairSpec E pair source label ∧ ∀ x, E x result ↔
        ∃ point p out, E point source ∧ OrderedPairSpec E p label point ∧ EdgeSpec E transitions p out ∧ E x out := by
  simp [stepValue, Realize, realize_orderedPair, realize_edge, iff_def]

/-- There is a single internal operation taking a finite state set and a
label to the finite set of all states reachable in one step. -/
theorem exists_finiteTransitionAction (model : Models E ZF)
    {labels points transitionProduct transitions : M}
    (transitionCart : Realize E ![transitionProduct, labels, points] (cartesian 0 1 2))
    (transitionOn : Realize E ![transitions, transitionProduct] (functionOn 0 1))
    (transitionFinite : ∀ pair out, EdgeSpec E transitions pair out →
      Realize E ![out] finiteFormula ∧ ∀ x, E x out → E x points) :
    ∃ finiteSets product action,
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x points) ∧ Realize E ![s] finiteFormula) ∧
      Realize E ![product, finiteSets, labels] (cartesian 0 1 2) ∧
      Realize E ![action, product, finiteSets] (mapsTo 0 1 2) ∧
      ∀ source label result, StepValue E action source label result ↔
        E source finiteSets ∧ E label labels ∧ ∀ x, E x result ↔
          ∃ point pair out, E point source ∧ OrderedPairSpec E pair label point ∧ EdgeSpec E transitions pair out ∧ E x out := by
  obtain ⟨finiteSets, finiteSpec⟩ := exists_finiteSubsetSet E model points
  obtain ⟨product, cart⟩ := exists_cartesian E model finiteSets labels
  have total (pair : M) (hp : E pair product) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![transitions] pair) result) stepValue := by
    obtain ⟨source, label, sourceIn, labelIn, ordered⟩ :=
      ((realize_cartesian E ![product, finiteSets, labels] 0 1 2).mp cart pair).mp hp
    obtain ⟨result, _, resultSpec, _⟩ := exists_finiteTransitionStep E model transitionCart transitionOn transitionFinite
      labelIn ((finiteSpec source).mp sourceIn).2 ((finiteSpec source).mp sourceIn).1
    refine ⟨result, (realize_stepValue E transitions pair result).mpr ⟨label, source, ordered, resultSpec⟩, ?_⟩
    intro other h
    obtain ⟨label', source', ordered', otherSpec⟩ := (realize_stepValue E transitions pair other).mp h
    obtain ⟨es, el⟩ := orderedPair_injective E ordered' ordered
    subst source'
    subst label'
    exact model_extensionality E model fun x => (otherSpec x).trans (resultSpec x).symm
  obtain ⟨action, actionOn, edgesRaw⟩ := exists_functionGraph E model stepValue ![transitions] product total
  have edges (pair result : M) : EdgeSpec E action pair result ↔ E pair product ∧
      ∃ label source, OrderedPairSpec E pair source label ∧ ∀ x, E x result ↔
        ∃ point p out, E point source ∧ OrderedPairSpec E p label point ∧ EdgeSpec E transitions p out ∧ E x out :=
    (realize_edge E ![action, pair, result] 0 1 2).symm.trans
      ((edgesRaw pair result).trans (and_congr_right fun _ => realize_stepValue E transitions pair result))
  have maps : Realize E ![action, product, finiteSets] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![action, product, finiteSets] 0 1 2).mpr ⟨actionOn, ?_⟩
    intro pair result hp edge
    obtain ⟨source, label, sourceIn, labelIn, ordered⟩ :=
      ((realize_cartesian E ![product, finiteSets, labels] 0 1 2).mp cart pair).mp hp
    obtain ⟨_, label', source', ordered', spec⟩ := (edges pair result).mp edge
    obtain ⟨es, el⟩ := orderedPair_injective E ordered' ordered
    subst source'
    subst label'
    obtain ⟨other, otherFinite, otherSpec, otherSub⟩ := exists_finiteTransitionStep E model transitionCart transitionOn transitionFinite
      labelIn ((finiteSpec source).mp sourceIn).2 ((finiteSpec source).mp sourceIn).1
    have same := model_extensionality E model fun x => (spec x).trans (otherSpec x).symm
    exact (finiteSpec result).mpr ⟨fun x hx => otherSub x (same ▸ hx), same.symm ▸ otherFinite⟩
  refine ⟨finiteSets, product, action, finiteSpec, cart, maps, ?_⟩
  intro source label result
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨hp, label', source', ordered', spec⟩ := (edges pair result).mp edge
    obtain ⟨es, el⟩ := orderedPair_injective E ordered' ordered
    subst source'
    subst label'
    obtain ⟨s, l, hs, hl, pair'⟩ := ((realize_cartesian E ![product, finiteSets, labels] 0 1 2).mp cart pair).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' ordered
    exact ⟨hs, hl, spec⟩
  · rintro ⟨hs, hl, spec⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model source label
    have hp := ((realize_cartesian E ![product, finiteSets, labels] 0 1 2).mp cart pair).mpr ⟨source, label, hs, hl, ordered⟩
    exact ⟨pair, ordered, (edges pair result).mpr ⟨hp, label, source, ordered, spec⟩⟩

/-- Every internally finite word of labels can be folded through the
transition action, producing a finite set of states. -/
theorem exists_finiteWordTransition (model : Models E ZF)
    {w labels points transitionProduct transitions source code : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (transitionCart : Realize E ![transitionProduct, labels, points] (cartesian 0 1 2))
    (transitionOn : Realize E ![transitions, transitionProduct] (functionOn 0 1))
    (transitionFinite : ∀ pair out, EdgeSpec E transitions pair out →
      Realize E ![out] finiteFormula ∧ ∀ x, E x out → E x points)
    (sourceFinite : Realize E ![source] finiteFormula) (sourceSub : ∀ x, E x source → E x points)
    (word : Realize E ![w, labels, code] (wordCode 0 1 2)) :
    ∃ finiteSets product action result,
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x points) ∧ Realize E ![s] finiteFormula) ∧
      Realize E ![product, finiteSets, labels] (cartesian 0 1 2) ∧
      Realize E ![action, product, finiteSets] (mapsTo 0 1 2) ∧
      (∀ current label next, StepValue E action current label next ↔
        E current finiteSets ∧ E label labels ∧ ∀ x, E x next ↔
          ∃ point pair out, E point current ∧ OrderedPairSpec E pair label point ∧ EdgeSpec E transitions pair out ∧ E x out) ∧
      WordFold E w labels action finiteSets source code result ∧
      Realize E ![result] finiteFormula ∧ ∀ x, E x result → E x points := by
  obtain ⟨finiteSets, product, action, finiteSpec, cart, maps, actionSpec⟩ :=
    exists_finiteTransitionAction E model transitionCart transitionOn transitionFinite
  have sourceIn := (finiteSpec source).mpr ⟨sourceSub, sourceFinite⟩
  obtain ⟨result, ⟨resultIn, fold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart maps sourceIn word
  exact ⟨finiteSets, product, action, result, finiteSpec, cart, maps, actionSpec,
    (realize_wordFold E ![w, labels, action, finiteSets, source, code, result] 0 1 2 3 4 5 6).mp fold,
    ((finiteSpec result).mp resultIn).2, ((finiteSpec result).mp resultIn).1⟩

/-- A finite family of internally finite words reaches only finitely many
states from a finite starting set. -/
theorem exists_finiteWordFamilyReachability (model : Models E ZF)
    {w labels points transitionProduct transitions source wordFamily : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (transitionCart : Realize E ![transitionProduct, labels, points] (cartesian 0 1 2))
    (transitionOn : Realize E ![transitions, transitionProduct] (functionOn 0 1))
    (transitionFinite : ∀ pair out, EdgeSpec E transitions pair out →
      Realize E ![out] finiteFormula ∧ ∀ x, E x out → E x points)
    (sourceFinite : Realize E ![source] finiteFormula) (sourceSub : ∀ x, E x source → E x points)
    (familyFinite : Realize E ![wordFamily] finiteFormula)
    (familyWords : ∀ code, E code wordFamily → Realize E ![w, labels, code] (wordCode 0 1 2)) :
    ∃ finiteSets product action evaluation result,
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x points) ∧ Realize E ![s] finiteFormula) ∧
      Realize E ![product, finiteSets, labels] (cartesian 0 1 2) ∧
      Realize E ![action, product, finiteSets] (mapsTo 0 1 2) ∧
      (∀ current label next, StepValue E action current label next ↔
        E current finiteSets ∧ E label labels ∧ ∀ x, E x next ↔
          ∃ point pair out, E point current ∧ OrderedPairSpec E pair label point ∧ EdgeSpec E transitions pair out ∧ E x out) ∧
      Realize E ![evaluation, wordFamily, finiteSets] (mapsTo 0 1 2) ∧
      (∀ code output, EdgeSpec E evaluation code output ↔ E code wordFamily ∧ E output finiteSets ∧
        WordFold E w labels action finiteSets source code output) ∧
      Realize E ![result] finiteFormula ∧
      (∀ x, E x result ↔ ∃ code output, E code wordFamily ∧ EdgeSpec E evaluation code output ∧ E x output) ∧
      ∀ x, E x result → E x points := by
  obtain ⟨finiteSets, product, action, finiteSpec, cart, maps, actionSpec⟩ :=
    exists_finiteTransitionAction E model transitionCart transitionOn transitionFinite
  have sourceIn := (finiteSpec source).mpr ⟨sourceSub, sourceFinite⟩
  obtain ⟨words, wordSpec⟩ := exists_wordCodes E model w labels
  have wordsSpec : Realize E ![words, w, labels] (wordCodesSet 0 1 2) :=
    (realize_wordCodesSet E ![words, w, labels] 0 1 2).mpr wordSpec
  obtain ⟨allEval, allEvalMap, allEvalEdges⟩ := exists_wordFoldGraph E model omegaSpec cart maps sourceIn wordsSpec
  have sub (code : M) (h : E code wordFamily) : E code words := (wordSpec code).mpr (familyWords code h)
  obtain ⟨evaluation, on, restriction⟩ := exists_graphRestriction E model
    ((realize_mapsTo E ![allEval, words, finiteSets] 0 1 2).mp allEvalMap).1 sub
  have evalEdges (code output : M) : EdgeSpec E evaluation code output ↔ E code wordFamily ∧ E output finiteSets ∧
      WordFold E w labels action finiteSets source code output := by
    rw [restriction code output]
    change (E code wordFamily ∧ EdgeSpec E allEval code output) ↔ _
    rw [allEvalEdges code output]
    constructor
    · rintro ⟨hc, _, hr, fold⟩
      exact ⟨hc, hr, fold⟩
    · rintro ⟨hc, hr, fold⟩
      exact ⟨hc, sub code hc, hr, fold⟩
  have evalMap : Realize E ![evaluation, wordFamily, finiteSets] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![evaluation, wordFamily, finiteSets] 0 1 2).mpr
      ⟨on, fun code output _ edge => ((evalEdges code output).mp edge).2.1⟩
  obtain ⟨range, rangeSpec⟩ := exists_image E model on (fun _ h => h)
  obtain ⟨result, resultSpec⟩ := exists_union E model range
  have resultEdges (x : M) : E x result ↔ ∃ code output, E code wordFamily ∧ EdgeSpec E evaluation code output ∧ E x output := by
    rw [resultSpec x]
    constructor
    · rintro ⟨output, outputIn, hx⟩
      obtain ⟨code, hc, edge⟩ := (rangeSpec output).mp outputIn
      exact ⟨code, output, hc, edge, hx⟩
    · rintro ⟨code, output, hc, edge, hx⟩
      exact ⟨output, (rangeSpec output).mpr ⟨code, hc, edge⟩, hx⟩
  have finiteResult := finite_union_of_finite_family E model familyFinite on
    (fun code output _ edge => ((finiteSpec output).mp ((evalEdges code output).mp edge).2.1).2) resultEdges
  refine ⟨finiteSets, product, action, evaluation, result, finiteSpec, cart, maps, actionSpec, evalMap,
    evalEdges, finiteResult, resultEdges, ?_⟩
  intro x hx
  obtain ⟨code, output, _, edge, member⟩ := (resultEdges x).mp hx
  exact ((finiteSpec output).mp ((evalEdges code output).mp edge).2.1).1 x member

#print axioms exists_finiteWordFamilyReachability
#print axioms exists_finiteWordTransition
#print axioms exists_finiteTransitionAction

end OAI.PartitionConsistency.InternalFiniteTransitionAction
