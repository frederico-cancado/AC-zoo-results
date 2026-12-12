import InternalEnumerationCoding

/-! Ordinal-powerset codes for injective finite histories and arbitrary values. -/

namespace OAI.PartitionConsistency.InternalFiniteHistoryCoding

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalFiniteSets InternalOrdinalBounds InternalOrdinalOrder InternalPowerSets
open InternalLeastCodes InternalEnumerationCoding InternalPartialEnumeration

variable {M : Type*} (E : M → M → Prop)

private def codeElement : Formula 6 :=
  .ex (.ex ((orderedPair 5 6 7).conj
    (((Formula.mem 6 2).conj (Formula.equal 7 4)).disj
      ((Formula.ex ((edge 0 6 8).conj (Formula.mem 7 8))).disj
        ((Formula.equal 6 3).conj (Formula.mem 7 1))))))

private theorem realize_codeElement (history value index bound kappa element : M) :
    Realize E (Fin.snoc ![history, value, index, bound, kappa] element) codeElement ↔
      ∃ j z, OrderedPairSpec E element j z ∧
        ((E j index ∧ z = kappa) ∨ (∃ v, EdgeSpec E history j v ∧ E z v) ∨
          (j = bound ∧ E z value)) := by
  simp only [codeElement, Realize, realize_orderedPair, realize_edge]
  rfl


private def codeFor : Formula 7 :=
  .all ((Formula.mem 7 6).iff ((Formula.mem 7 5).conj (rename ![0, 1, 2, 3, 4, 7] codeElement)))

private theorem realize_codeFor (history value index bound kappa columns code : M) :
    Realize E ![history, value, index, bound, kappa, columns, code] codeFor ↔
      CodeSpec E history value index bound kappa columns code := by
  have env (element : M) :
      Fin.snoc ![history, value, index, bound, kappa, columns, code] element ∘
        ![0, 1, 2, 3, 4, 7] = Fin.snoc ![history, value, index, bound, kappa] element := by
    funext j
    fin_cases j <;> rfl
  simp only [codeFor, CodeSpec, Realize, realize_rename, env, realize_codeElement]
  exact forall_congr' fun _ => iff_def.symm


private def historyValueCode : Formula 6 :=
  .ex (.ex (.ex ((orderedPair 4 6 7).conj ((Formula.mem 8 1).conj
    ((injection 6 8 0).conj ((Formula.mem 7 0).conj
      (rename ![6, 7, 8, 1, 2, 3, 5] codeFor)))))))

private theorem realize_historyValueCode (target bound kappa columns pair code : M) :
    Realize E (Fin.snoc (Fin.snoc ![target, bound, kappa, columns] pair) code) historyValueCode ↔
      ∃ history value index, OrderedPairSpec E pair history value ∧ E index bound ∧
        Realize E ![history, index, target] (injection 0 1 2) ∧ E value target ∧
        CodeSpec E history value index bound kappa columns code := by
  have codeEnv (history value index : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![target, bound, kappa, columns] pair) code) history) value) index ∘
          ![6, 7, 8, 1, 2, 3, 5] = ![history, value, index, bound, kappa, columns, code] := by
    funext j; fin_cases j <;> rfl
  simp only [historyValueCode, Realize, realize_orderedPair, realize_injection, realize_rename, codeEnv, realize_codeFor]
  rfl

/-- Any internal family of pairs consisting of an injective ordinal-length
history of subsets of an ordinal and an arbitrary subset of that ordinal
embeds in an ordinal powerset. The value may occur in the history. -/
theorem injectiveHistories_with_values_coded (model : Models E ZF)
    {target bound kappa pairs : M}
    (ordBound : Realize E ![bound] (ordinal 0)) (ordKappa : Realize E ![kappa] (ordinal 0))
    (powerTarget : PowerSetSpec E kappa target)
    (pairsData : ∀ pair, E pair pairs → ∃ history value index,
      OrderedPairSpec E pair history value ∧ E index bound ∧
        Realize E ![history, index, target] (injection 0 1 2) ∧ E value target) :
    ∃ o power graph, Realize E ![o] (ordinal 0) ∧ PowerSetSpec E o power ∧
      Realize E ![graph, pairs, power] (injection 0 1 2) := by
  obtain ⟨boundNext, nextBound⟩ := exists_adjoin E model bound bound
  obtain ⟨kappaNext, nextKappa⟩ := exists_adjoin E model kappa kappa
  obtain ⟨columns, cart⟩ := exists_cartesian E model boundNext kappaNext
  obtain ⟨codes, codesPower⟩ := exists_powerSet E model columns
  have unique (pair : M) (inPairs : E pair pairs) :
      ∃! code, Realize E (Fin.snoc (Fin.snoc ![target, bound, kappa, columns] pair) code) historyValueCode := by
    obtain ⟨history, value, index, pairSpec, hi, inj, inTarget⟩ := pairsData pair inPairs
    obtain ⟨code, codeSpec, _⟩ := existsUnique_code E model history value index bound kappa columns
    refine ⟨code, (realize_historyValueCode E target bound kappa columns pair code).mpr
      ⟨history, value, index, pairSpec, hi, inj, inTarget, codeSpec⟩, ?_⟩
    intro other h
    obtain ⟨otherHistory, otherValue, otherIndex, otherPair, _, otherInj, _, otherCode⟩ :=
      (realize_historyValueCode E target bound kappa columns pair other).mp h
    obtain ⟨histEq, valueEq⟩ := orderedPair_injective E otherPair pairSpec
    subst otherHistory; subst otherValue
    have onFirst := ((realize_mapsTo E ![history, index, target] 0 1 2).mp
      ((realize_injection E ![history, index, target] 0 1 2).mp inj).1).1
    have onOther := ((realize_mapsTo E ![history, otherIndex, target] 0 1 2).mp
      ((realize_injection E ![history, otherIndex, target] 0 1 2).mp otherInj).1).1
    have indexEq := graph_domain_unique E model onOther onFirst
    change otherIndex = index at indexEq
    subst otherIndex
    exact model_extensionality E model fun p => (otherCode p).trans (codeSpec p).symm
  obtain ⟨coded, graphOn, graphEdges⟩ :=
    exists_functionGraph E model historyValueCode ![target, bound, kappa, columns] pairs unique
  have edges (pair code : M) : EdgeSpec E coded pair code ↔ E pair pairs ∧
      ∃ history value index, OrderedPairSpec E pair history value ∧ E index bound ∧
        Realize E ![history, index, target] (injection 0 1 2) ∧ E value target ∧
        CodeSpec E history value index bound kappa columns code :=
    ((realize_edge E ![coded, pair, code] 0 1 2).symm.trans (graphEdges pair code)).trans
      (and_congr_right fun _ => realize_historyValueCode E target bound kappa columns pair code)
  have injectsCodes : Realize E ![coded, pairs, codes] (injection 0 1 2) := by
    refine (realize_injection E ![coded, pairs, codes] 0 1 2).mpr ⟨?_, ?_⟩
    · refine (realize_mapsTo E ![coded, pairs, codes] 0 1 2).mpr ⟨graphOn, fun pair code _ edge => ?_⟩
      obtain ⟨_, history, value, index, _, _, _, _, spec⟩ := (edges pair code).mp edge
      exact (codesPower code).mpr fun element member => ((spec element).mp member).1
    · intro firstPair secondPair code _ _ firstEdge secondEdge
      obtain ⟨_, f, x, i, firstPairSpec, hi, firstInj, hx, firstCode⟩ := (edges firstPair code).mp firstEdge
      obtain ⟨_, g, y, j, secondPairSpec, hj, secondInj, hy, secondCode⟩ := (edges secondPair code).mp secondEdge
      obtain ⟨_, sameGraph, sameValue⟩ := code_separates E model ordBound hi hj nextBound nextKappa
        cart powerTarget firstInj secondInj hx hy firstCode secondCode
      subst g; subst y
      exact orderedPair_unique E model firstPairSpec secondPairSpec
  have columnWO := wellorderable_ordinalProduct E model
    (ordinal_successor E model ordBound nextBound) (ordinal_successor E model ordKappa nextKappa) cart
  obtain ⟨ordinal, fromColumns, ord, fromInj, _⟩ := exists_ordinalBijection_of_wellorderable E model columnWO
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model ordinal
  obtain ⟨lift, liftInj, _⟩ := powerSet_imageInjection E model codesPower powerSpec fromInj
  obtain ⟨graph, graphInj⟩ := exists_composition_injection E model injectsCodes liftInj
  exact ⟨ordinal, power, graph, ord, powerSpec, graphInj⟩

#print axioms injectiveHistories_with_values_coded

end OAI.PartitionConsistency.InternalFiniteHistoryCoding
