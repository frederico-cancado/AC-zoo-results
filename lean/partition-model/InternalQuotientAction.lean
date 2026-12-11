import InternalDefinableQuotient

/-! Descending scalar actions through internal quotient projections. -/

namespace OAI.PartitionConsistency.InternalQuotientAction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

private def liftedActionValue : Formula 4 :=
  .ex (.ex (.ex (.ex ((orderedPair 2 4 5).conj ((edge 1 6 5).conj
    ((stepValue 0 4 6 7).conj (edge 1 7 3)))))))

private theorem realize_liftedActionValue (action projection pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![action, projection] pair) result) liftedActionValue ↔
      ∃ scalar cls vector image, OrderedPairSpec E pair scalar cls ∧ EdgeSpec E projection vector cls ∧
        StepValue E action scalar vector image ∧ EdgeSpec E projection image result := by
  simp [liftedActionValue, Realize, realize_orderedPair, realize_edge, realize_stepValue]

attribute [irreducible] liftedActionValue

/-- An action compatible with a surjective projection descends to the
quotient, without choosing representatives simultaneously. -/
theorem exists_descendedAction (model : Models E ZF)
    {scalars domain quotient projection product action : M}
    (projectionSurj : Realize E ![projection, domain, quotient] (surjection 0 1 2))
    (cart : Realize E ![product, scalars, domain] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, domain] (mapsTo 0 1 2))
    (congruent : ∀ scalar x x' z z' cls c c', E scalar scalars → E x domain → E x' domain →
      EdgeSpec E projection x cls → EdgeSpec E projection x' cls →
      StepValue E action scalar x z → StepValue E action scalar x' z' →
      EdgeSpec E projection z c → EdgeSpec E projection z' c' → c = c') :
    ∃ quotientProduct quotientAction,
      Realize E ![quotientProduct, scalars, quotient] (cartesian 0 1 2) ∧
      Realize E ![quotientAction, quotientProduct, quotient] (mapsTo 0 1 2) ∧
      ∀ scalar cls result, StepValue E quotientAction scalar cls result ↔
        E scalar scalars ∧ E cls quotient ∧ ∃ vector image, E vector domain ∧
          EdgeSpec E projection vector cls ∧ StepValue E action scalar vector image ∧
            EdgeSpec E projection image result := by
  have onto := (realize_surjection E ![projection, domain, quotient] 0 1 2).mp projectionSurj
  have pm := (realize_mapsTo E ![projection, domain, quotient] 0 1 2).mp onto.1
  have actionInfo := (realize_mapsTo E ![action, product, domain] 0 1 2).mp actionMap
  have actionOutput (scalar vector image : M) (hs : E scalar scalars) (hv : E vector domain)
      (step : StepValue E action scalar vector image) : E image domain := by
    obtain ⟨pair, ordered, edge⟩ := step
    have inProduct := ((realize_cartesian E ![product, scalars, domain] 0 1 2).mp cart pair).mpr
      ⟨scalar, vector, hs, hv, ordered⟩
    exact actionInfo.2 pair image inProduct edge
  obtain ⟨quotientProduct, quotientCart⟩ := exists_cartesian E model scalars quotient
  have total (pair : M) (hp : E pair quotientProduct) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![action, projection] pair) result) liftedActionValue := by
    obtain ⟨scalar, cls, hs, hc, ordered⟩ :=
      ((realize_cartesian E ![quotientProduct, scalars, quotient] 0 1 2).mp quotientCart pair).mp hp
    obtain ⟨vector, hv, pv⟩ := onto.2 cls hc
    obtain ⟨inputPair, inputOrdered⟩ := orderedPair_exists E model scalar vector
    have inputIn : E inputPair product :=
      ((realize_cartesian E ![product, scalars, domain] 0 1 2).mp cart inputPair).mpr
        ⟨scalar, vector, hs, hv, inputOrdered⟩
    obtain ⟨image, imageEdge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 inputPair inputIn
    have hi := actionInfo.2 inputPair image inputIn imageEdge
    have step : StepValue E action scalar vector image := ⟨inputPair, inputOrdered, imageEdge⟩
    obtain ⟨result, output, _⟩ := ((realize_functionOn E ![projection, domain] 0 1).mp pm.1).2 image hi
    refine ⟨result, (realize_liftedActionValue E action projection pair result).mpr
      ⟨scalar, cls, vector, image, ordered, pv, step, output⟩, ?_⟩
    intro other h
    obtain ⟨scalar', cls', vector', image', ordered', pv', step', output'⟩ :=
      (realize_liftedActionValue E action projection pair other).mp h
    obtain ⟨eqScalar, eqClass⟩ := orderedPair_injective E ordered' ordered
    subst scalar'; subst cls'
    have hv' := edge_mem_domain E pm.1 pv'
    exact (congruent scalar vector vector' image image' cls result other hs hv hv'
      pv pv' step step' output output').symm
  obtain ⟨quotientAction, graph, edges⟩ :=
    exists_functionGraph E model liftedActionValue ![action, projection] quotientProduct total
  have actionEdges (pair result : M) : EdgeSpec E quotientAction pair result ↔ E pair quotientProduct ∧
      ∃ scalar cls vector image, OrderedPairSpec E pair scalar cls ∧ EdgeSpec E projection vector cls ∧
        StepValue E action scalar vector image ∧ EdgeSpec E projection image result :=
    (realize_edge E ![quotientAction, pair, result] 0 1 2).symm.trans
      ((edges pair result).trans (and_congr_right fun _ => realize_liftedActionValue E action projection pair result))
  have maps : Realize E ![quotientAction, quotientProduct, quotient] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![quotientAction, quotientProduct, quotient] 0 1 2).mpr ⟨graph, ?_⟩
    intro pair result inProduct edge
    obtain ⟨scalar, cls, hs, _, ordered⟩ :=
      ((realize_cartesian E ![quotientProduct, scalars, quotient] 0 1 2).mp quotientCart pair).mp inProduct
    obtain ⟨_, scalar', cls', vector, image, ordered', pv, step, output⟩ := (actionEdges pair result).mp edge
    obtain ⟨eqScalar, eqClass⟩ := orderedPair_injective E ordered' ordered
    subst scalar'; subst cls'
    have hv := edge_mem_domain E pm.1 pv
    exact pm.2 image result (actionOutput scalar vector image hs hv step) output
  refine ⟨quotientProduct, quotientAction, quotientCart, maps, ?_⟩
  intro scalar cls result
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨inProduct, scalar', cls', vector, image, ordered', pv, step, output⟩ := (actionEdges pair result).mp edge
    obtain ⟨eqScalar, eqClass⟩ := orderedPair_injective E ordered' ordered
    subst scalar'; subst cls'
    obtain ⟨scalar', cls', hs, hc, ordered'⟩ :=
      ((realize_cartesian E ![quotientProduct, scalars, quotient] 0 1 2).mp quotientCart pair).mp inProduct
    obtain ⟨eqScalar, eqClass⟩ := orderedPair_injective E ordered' ordered
    subst scalar'; subst cls'
    exact ⟨hs, hc, vector, image, edge_mem_domain E pm.1 pv, pv, step, output⟩
  · rintro ⟨hs, hc, vector, image, _, pv, step, output⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar cls
    have inProduct := ((realize_cartesian E ![quotientProduct, scalars, quotient] 0 1 2).mp quotientCart pair).mpr
      ⟨scalar, cls, hs, hc, ordered⟩
    exact ⟨pair, ordered, (actionEdges pair result).mpr ⟨inProduct, scalar, cls, vector, image, ordered, pv, step, output⟩⟩

#print axioms exists_descendedAction

end OAI.PartitionConsistency.InternalQuotientAction
