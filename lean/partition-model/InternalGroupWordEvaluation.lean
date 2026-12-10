import InternalGroupTable
import InternalWordEvaluationLaws

/-!
# Internal evaluation in a group

A graph of signed-letter values in an internal group gives a definable
transition by right multiplication. When the assigned values of inverse
letters multiply to the identity, the resulting evaluation graph is constant
on cancellation classes.
-/

namespace OAI.PartitionConsistency.InternalGroupWordEvaluation

open Formula SetLanguage InternalGraphs InternalSlices InternalSetOperations InternalAntichains
open InternalGroupTable InternalWordCodes InternalWordFold InternalWordMonoid
open InternalRewriteCongruence InternalWordEvaluationLaws

variable {M : Type*} (E : M → M → Prop)

private def actionValue : Formula 4 :=
  .ex (.ex (.ex ((orderedPair 2 4 5).conj ((edge 1 5 6).conj (stepValue 0 4 6 3)))))

private theorem realize_actionValue (op values pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![op, values] pair) result) actionValue ↔
      ∃ state letter v, OrderedPairSpec E pair state letter ∧ EdgeSpec E values letter v ∧
        StepValue E op state v result := by
  simp [actionValue, Realize, realize_orderedPair, realize_edge, realize_stepValue]

/-- Right multiplication by the supplied letter values is an internal table. -/
theorem exists_groupLetterAction (model : Models E ZF)
    {alphabet values carrier square op unit : M}
    (group : GroupTable E carrier square op unit)
    (assigned : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2)) :
    ∃ product action, Realize E ![product, carrier, alphabet] (cartesian 0 1 2) ∧
      Realize E ![action, product, carrier] (mapsTo 0 1 2) ∧
      ∀ state letter result, StepValue E action state letter result ↔
        E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧
          StepValue E op state v result := by
  obtain ⟨product, cart⟩ := exists_cartesian E model carrier alphabet
  have ps := (realize_cartesian E ![product, carrier, alphabet] 0 1 2).mp cart
  have atLetter := (realize_mapsTo E ![values, alphabet, carrier] 0 1 2).mp assigned
  have squareSpec := (realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1
  have cartSquare : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E _ 0 1 2).mpr squareSpec
  have resultMem {a v t : M} (ha : E a carrier) (hv : E v carrier) (step : StepValue E op a v t) :
      E t carrier := by
    obtain ⟨pair, ordered, edge⟩ := step
    have pairMem := (squareSpec pair).mpr ⟨a, v, ha, hv, ordered⟩
    exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1).2 pair t pairMem edge
  have right_unique (a v : M) (ha : E a carrier) (hv : E v carrier) :
      ∃! y, StepValue E op a v y := by
    obtain ⟨y, ⟨_, step⟩, unique⟩ := existsUnique_stepValue E model cartSquare group.2.2.1 ha hv
    exact ⟨y, step, fun t ht => unique t ⟨resultMem ha hv ht, ht⟩⟩
  have unique (pair : M) (hp : E pair product) :
      ∃! t, Realize E (Fin.snoc (Fin.snoc ![op, values] pair) t) actionValue := by
    obtain ⟨s, a, hs, ha, ordered⟩ := (ps pair).mp hp
    obtain ⟨v, hv, vUnique⟩ := ((realize_functionOn E ![values, alphabet] 0 1).mp atLetter.1).2 a ha
    obtain ⟨t, action, tUnique⟩ := right_unique s v hs (atLetter.2 a v ha hv)
    refine ⟨t, (realize_actionValue E op values pair t).mpr ⟨s, a, v, ordered, hv, action⟩, ?_⟩
    intro u hu
    obtain ⟨s', a', v', pair', otherValue, otherAction⟩ := (realize_actionValue E op values pair u).mp hu
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered pair'
    exact tUnique u (vUnique v' otherValue ▸ otherAction)
  obtain ⟨action, onProduct, edges⟩ := exists_functionGraph E model actionValue ![op, values] product unique
  have facts (p t : M) : EdgeSpec E action p t ↔ E p product ∧
      ∃ s a v, OrderedPairSpec E p s a ∧ EdgeSpec E values a v ∧ StepValue E op s v t :=
    ((realize_edge E ![action, p, t] 0 1 2).symm.trans (edges p t)).trans
      (and_congr_right fun _ => realize_actionValue E op values p t)
  refine ⟨product, action, cart, (realize_mapsTo E ![action, product, carrier] 0 1 2).mpr ⟨onProduct, ?_⟩, ?_⟩
  · intro p t hp edge
    obtain ⟨s, a, v, ordered, hv, hStep⟩ := ((facts p t).mp edge).2
    obtain ⟨s', a', hs, ha, ordered'⟩ := (ps p).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered'
    exact resultMem hs (atLetter.2 a v ha hv) hStep
  · intro s a t
    constructor
    · rintro ⟨p, hp, edge⟩
      obtain ⟨hpMem, s', a', v, hp', hValue, hStep⟩ := (facts p t).mp edge
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E hp hp'
      obtain ⟨s', a', hs, ha, hp'⟩ := (ps p).mp hpMem
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E hp hp'
      exact ⟨hs, ha, v, hValue, hStep⟩
    · rintro ⟨hs, ha, v, hValue, hStep⟩
      obtain ⟨p, hp⟩ := orderedPair_exists E model s a
      exact ⟨p, hp, (facts p t).mpr ⟨(ps p).mpr ⟨s, a, hs, ha, hp⟩, s, a, v, hp, hValue, hStep⟩⟩

/-- Right multiplication by the values of successive inverse letters cancels. -/
theorem groupLetterAction_undo
    {alphabet inverse values action carrier square op unit : M}
    (group : GroupTable E carrier square op unit)
    (assigned : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (oppositeValues : ∀ a b x y, EdgeSpec E inverse a b → EdgeSpec E values a x →
      EdgeSpec E values b y → StepValue E op x y unit)
    (step : ∀ s a t, StepValue E action s a t ↔
      E s carrier ∧ E a alphabet ∧ ∃ v, EdgeSpec E values a v ∧ StepValue E op s v t)
    (s a b t u : M) (hs : E s carrier) (ha : E a alphabet) (hb : E b alphabet)
    (opposite : EdgeSpec E inverse a b) (hPrior : StepValue E action s a t)
    (hLater : StepValue E action t b u) : u = s := by
  have letterMem := (realize_mapsTo E ![values, alphabet, carrier] 0 1 2).mp assigned
  obtain ⟨_, _, x, hx, hSX⟩ := (step s a t).mp hPrior
  obtain ⟨_, _, y, hy, hTY⟩ := (step t b u).mp hLater
  exact group.2.2.2.1 s x y t unit u s hs (letterMem.2 a x ha hx) (letterMem.2 b y hb hy)
    hSX (oppositeValues a b x y opposite hx hy) hTY (group.2.2.2.2.1 s hs).2

/-- The internal word-evaluation graph into a group identifies equal
reductions, for any internal inverse-compatible assignment of letter values. -/
theorem exists_cancellation_invariant_group_evaluation (model : Models E ZF)
    {w alphabet words inverse values carrier square op unit : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op unit)
    (assigned : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (oppositeValues : ∀ a b x y, EdgeSpec E inverse a b → EdgeSpec E values a x →
      EdgeSpec E values b y → StepValue E op x y unit) :
    ∃ graph, Realize E ![graph, words, carrier] (mapsTo 0 1 2) ∧
      ∀ u v, ReductionEqual E w alphabet words inverse u v →
        ∃ z, EdgeSpec E graph u z ∧ EdgeSpec E graph v z := by
  obtain ⟨product, action, cart, maps, step⟩ := exists_groupLetterAction E model group assigned
  obtain ⟨graph, evalMaps, eval⟩ := exists_wordFoldGraph E model omegaSpec cart maps group.1 wordsSpec
  have undo := groupLetterAction_undo E group assigned oppositeValues step
  refine ⟨graph, evalMaps, ?_⟩
  intro u v related
  obtain ⟨z, hu, hv⟩ := wordFold_respects_reductionEqual E model omegaSpec wordsSpec cart maps group.1 undo related
  exact ⟨z, (eval u z).mpr ⟨related.1, wordFold_mem E hu, hu⟩,
    (eval v z).mpr ⟨related.2.1, wordFold_mem E hv, hv⟩⟩

end OAI.PartitionConsistency.InternalGroupWordEvaluation
