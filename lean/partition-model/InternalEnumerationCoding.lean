import InternalPartialEnumeration
import InternalLeastCodes

/-!
# Coding partial enumerations by subsets of a well-order

This formalizes the coding in Section 4 of Frederico Cançado's fixed-field
bases preprint. The first column records the ordinal length, the middle
columns record the previously enumerated subsets, and the final row records
the fresh subset. The two boundary points are the ordinals themselves.
-/

namespace OAI.PartitionConsistency.InternalEnumerationCoding

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets InternalSetOperations InternalPowerSets
open InternalWordInduction InternalWordOperations InternalHartogs InternalLeastCodes
open InternalEnumerationSelector InternalPartialEnumeration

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

/-- The code is the subset of the specified rectangular column space
selected by the three disjoint cases. -/
def CodeSpec (history value index bound kappa columns code : M) : Prop :=
  ∀ element, E element code ↔ E element columns ∧
    ∃ j z, OrderedPairSpec E element j z ∧
      ((E j index ∧ z = kappa) ∨ (∃ v, EdgeSpec E history j v ∧ E z v) ∨
        (j = bound ∧ E z value))

/-- Separation constructs the unique code for any supplied data. -/
theorem existsUnique_code (model : Models E ZF) (history value index bound kappa columns : M) :
    ∃! code, CodeSpec E history value index bound kappa columns code := by
  obtain ⟨code, codeMem⟩ := (realize_separation E codeElement).mp
    (model _ (IsZFAxiom.separation codeElement)) ![history, value, index, bound, kappa] columns
  have spec : CodeSpec E history value index bound kappa columns code := fun p =>
    (codeMem p).trans (and_congr_right fun _ => realize_codeElement E history value index bound kappa p)
  exact ⟨code, spec, fun other h => model_extensionality E model fun p => (h p).trans (spec p).symm⟩

private theorem present_at (_model : Models E ZF) {history value index bound kappa columns code : M}
    (codeSpec : CodeSpec E history value index bound kappa columns code)
    {j z : M} (inColumns : ∃ p, E p columns ∧ OrderedPairSpec E p j z) :
    ∃ p, OrderedPairSpec E p j z ∧
      (E p code ↔ (E j index ∧ z = kappa) ∨ (∃ v, EdgeSpec E history j v ∧ E z v) ∨
        (j = bound ∧ E z value)) := by
  obtain ⟨p, hp, pair⟩ := inColumns
  refine ⟨p, pair, (codeSpec p).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, x, y, another, body⟩
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E another pair
    exact body
  · intro body
    exact ⟨hp, j, z, pair, body⟩

/-- A code records the domain ordinal in its boundary column. -/
theorem code_domain_column (model : Models E ZF) {history value index bound kappa columns code : M}
    (_ordBound : Realize E ![bound] (ordinal 0))
    (_inBound : E index bound)
    (historyMap : Realize E ![history, index] (functionOn 0 1))
    (valuesSubset : ∀ j v, E j index → EdgeSpec E history j v → ∀ z, E z v → E z kappa)
    (codeSpec : CodeSpec E history value index bound kappa columns code)
    {j : M} (jBound : E j bound)
    (inColumns : ∃ p, E p columns ∧ OrderedPairSpec E p j kappa) :
    ∃ p, OrderedPairSpec E p j kappa ∧ (E p code ↔ E j index) := by
  obtain ⟨p, pair, spec⟩ := present_at E model codeSpec inColumns
  refine ⟨p, pair, spec.trans ⟨?_, fun hj => .inl ⟨hj, rfl⟩⟩⟩
  rintro (first | ⟨v, edge, kv⟩ | last)
  · exact first.1
  · have hj := edge_mem_domain E historyMap edge
    exact (mem_irrefl E model kappa (valuesSubset j v hj edge kappa kv)).elim
  · exact (mem_irrefl E model bound (last.1 ▸ jBound)).elim

/-- A code records the distinguished subset in its boundary row. -/
theorem code_value_row (model : Models E ZF) {history value index bound kappa columns code : M}
    (ordBound : Realize E ![bound] (ordinal 0))
    (inBound : E index bound)
    (historyMap : Realize E ![history, index] (functionOn 0 1))
    (codeSpec : CodeSpec E history value index bound kappa columns code)
    {z : M} (_zKappa : E z kappa)
    (inColumns : ∃ p, E p columns ∧ OrderedPairSpec E p bound z) :
    ∃ p, OrderedPairSpec E p bound z ∧ (E p code ↔ E z value) := by
  obtain ⟨p, pair, spec⟩ := present_at E model codeSpec inColumns
  have notBoundIndex : ¬ E bound index :=
    fun h => mem_irrefl E model bound (ordinal_transitive E ordBound inBound h)
  refine ⟨p, pair, spec.trans ⟨?_, fun hz => .inr (.inr ⟨rfl, hz⟩)⟩⟩
  rintro (first | ⟨v, edge, _⟩ | last)
  · exact (notBoundIndex first.1).elim
  · exact (notBoundIndex (edge_mem_domain E historyMap edge)).elim
  · exact last.2

/-- The interior columns record the membership of each earlier value. -/
theorem code_history_column (model : Models E ZF) {history value index bound kappa columns code : M}
    (ordBound : Realize E ![bound] (ordinal 0))
    (inBound : E index bound)
    (codeSpec : CodeSpec E history value index bound kappa columns code)
    {j z : M} (jIndex : E j index) (zKappa : E z kappa)
    (inColumns : ∃ p, E p columns ∧ OrderedPairSpec E p j z) :
    ∃ p, OrderedPairSpec E p j z ∧
      (E p code ↔ ∃ v, EdgeSpec E history j v ∧ E z v) := by
  obtain ⟨p, pair, spec⟩ := present_at E model codeSpec inColumns
  have jBound := ordinal_transitive E ordBound inBound jIndex
  refine ⟨p, pair, spec.trans ⟨?_, fun h => .inr (.inl h)⟩⟩
  rintro (first | second | last)
  · exact (mem_irrefl E model kappa (first.2 ▸ zKappa)).elim
  · exact second
  · exact (mem_irrefl E model bound (last.1 ▸ jBound)).elim

/-- The code determines the length, the function graph, and the fresh value.
The rectangular space is the product of the two successor ordinals. -/
theorem code_separates (model : Models E ZF)
    {target bound kappa boundNext kappaNext columns code i j f g x y : M}
    (ordBound : Realize E ![bound] (ordinal 0))
    (inI : E i bound) (inJ : E j bound)
    (nextBound : SuccessorSpec E boundNext bound) (nextKappa : SuccessorSpec E kappaNext kappa)
    (cart : Realize E ![columns, boundNext, kappaNext] (cartesian 0 1 2))
    (power : PowerSetSpec E kappa target)
    (fInj : Realize E ![f, i, target] (injection 0 1 2))
    (gInj : Realize E ![g, j, target] (injection 0 1 2))
    (xTarget : E x target) (yTarget : E y target)
    (first : CodeSpec E f x i bound kappa columns code)
    (second : CodeSpec E g y j bound kappa columns code) :
    i = j ∧ f = g ∧ x = y := by
  have fMap := (realize_mapsTo E ![f, i, target] 0 1 2).mp
    ((realize_injection E ![f, i, target] 0 1 2).mp fInj).1
  have gMap := (realize_mapsTo E ![g, j, target] 0 1 2).mp
    ((realize_injection E ![g, j, target] 0 1 2).mp gInj).1
  have col (a b : M) (ha : E a bound ∨ a = bound) (hb : E b kappa ∨ b = kappa) :
      ∃ p, E p columns ∧ OrderedPairSpec E p a b := by
    obtain ⟨p, pair⟩ := orderedPair_exists E model a b
    exact ⟨p, ((realize_cartesian E ![columns, boundNext, kappaNext] 0 1 2).mp cart p).mpr
      ⟨a, b, (nextBound a).mpr ha, (nextKappa b).mpr hb, pair⟩, pair⟩
  have fSubset (a v : M) (ha : E a i) (edge : EdgeSpec E f a v) :
      ∀ z, E z v → E z kappa := (power v).mp (fMap.2 a v ha edge)
  have gSubset (a v : M) (ha : E a j) (edge : EdgeSpec E g a v) :
      ∀ z, E z v → E z kappa := (power v).mp (gMap.2 a v ha edge)
  have domainEq : i = j := by
    apply model_extensionality E model
    intro a
    constructor
    · intro ha
      have aBound := ordinal_transitive E ordBound inI ha
      obtain ⟨p, pair, firstColumn⟩ := code_domain_column E model ordBound inI fMap.1 fSubset first aBound
        (col a kappa (.inl aBound) (.inr rfl))
      obtain ⟨q, pair', secondColumn⟩ := code_domain_column E model ordBound inJ gMap.1 gSubset second aBound
        (col a kappa (.inl aBound) (.inr rfl))
      have pq := orderedPair_unique E model pair pair'
      subst q
      exact secondColumn.mp (firstColumn.mpr ha)
    · intro ha
      have aBound := ordinal_transitive E ordBound inJ ha
      obtain ⟨p, pair, firstColumn⟩ := code_domain_column E model ordBound inI fMap.1 fSubset first aBound
        (col a kappa (.inl aBound) (.inr rfl))
      obtain ⟨q, pair', secondColumn⟩ := code_domain_column E model ordBound inJ gMap.1 gSubset second aBound
        (col a kappa (.inl aBound) (.inr rfl))
      have pq := orderedPair_unique E model pair pair'
      subst q
      exact firstColumn.mp (secondColumn.mpr ha)
  subst j
  have valueEq : x = y := by
    apply model_extensionality E model
    intro z
    by_cases hz : E z kappa
    · obtain ⟨p, pair, firstRow⟩ := code_value_row E model ordBound inI fMap.1 first hz
        (col bound z (.inr rfl) (.inl hz))
      obtain ⟨q, pair', secondRow⟩ := code_value_row E model ordBound inI gMap.1 second hz
        (col bound z (.inr rfl) (.inl hz))
      have pq := orderedPair_unique E model pair pair'
      subst q
      exact firstRow.symm.trans secondRow
    · exact ⟨fun h => (hz ((power x).mp xTarget z h)).elim,
        fun h => (hz ((power y).mp yTarget z h)).elim⟩
  have graphEq : f = g := by
    apply functionGraph_ext E model fMap.1 gMap.1
    intro a v
    by_cases ha : E a i
    · obtain ⟨fValue, fEdge, fUnique⟩ := ((realize_functionOn E ![f, i] 0 1).mp fMap.1).2 a ha
      obtain ⟨gValue, gEdge, gUnique⟩ := ((realize_functionOn E ![g, i] 0 1).mp gMap.1).2 a ha
      have same : fValue = gValue := by
        apply model_extensionality E model
        intro z
        by_cases hz : E z kappa
        · have aBound := ordinal_transitive E ordBound inI ha
          obtain ⟨p, pair, firstCol⟩ := code_history_column E model ordBound inI first ha hz
            (col a z (.inl aBound) (.inl hz))
          obtain ⟨q, pair', secondCol⟩ := code_history_column E model ordBound inI second ha hz
            (col a z (.inl aBound) (.inl hz))
          have pq := orderedPair_unique E model pair pair'
          subst q
          have fRead : (∃ u, EdgeSpec E f a u ∧ E z u) ↔ E z fValue := by
            constructor
            · rintro ⟨u, edge, member⟩
              exact (fUnique u edge) ▸ member
            · exact fun member => ⟨fValue, fEdge, member⟩
          have gRead : (∃ u, EdgeSpec E g a u ∧ E z u) ↔ E z gValue := by
            constructor
            · rintro ⟨u, edge, member⟩
              exact (gUnique u edge) ▸ member
            · exact fun member => ⟨gValue, gEdge, member⟩
          exact fRead.symm.trans (firstCol.symm.trans (secondCol.trans gRead))
        · exact ⟨fun member => (hz (fSubset a fValue ha fEdge z member)).elim,
            fun member => (hz (gSubset a gValue ha gEdge z member)).elim⟩
      constructor
      · intro edge
        have eq := fUnique v edge
        exact eq.symm ▸ same ▸ gEdge
      · intro edge
        have eq := gUnique v edge
        exact eq.symm ▸ same.symm ▸ fEdge
    · exact ⟨fun edge => (ha (edge_mem_domain E fMap.1 edge)).elim,
        fun edge => (ha (edge_mem_domain E gMap.1 edge)).elim⟩
  exact ⟨rfl, graphEq, valueEq⟩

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

private def pairCode : Formula 6 :=
  .ex (.ex (.ex ((orderedPair 4 6 7).conj ((Formula.mem 8 1).conj
    ((rename ![0, 1, 1, 8, 6] properFormula).conj ((Formula.mem 7 0).conj
      (rename ![6, 7, 8, 1, 2, 3, 5] codeFor)))))))

private theorem realize_pairCode (target bound kappa columns pair code : M) :
    Realize E (Fin.snoc (Fin.snoc ![target, bound, kappa, columns] pair) code) pairCode ↔
      ∃ history value index, OrderedPairSpec E pair history value ∧ E index bound ∧
        Proper E target index history ∧ E value target ∧
        CodeSpec E history value index bound kappa columns code := by
  have properEnv (history value index : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![target, bound, kappa, columns] pair) code) history) value) index ∘
          ![0, 1, 1, 8, 6] = ![target, bound, bound, index, history] := by
    funext j
    fin_cases j <;> rfl
  have codeEnv (history value index : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![target, bound, kappa, columns] pair) code) history) value) index ∘
          ![6, 7, 8, 1, 2, 3, 5] = ![history, value, index, bound, kappa, columns, code] := by
    funext j
    fin_cases j <;> rfl
  simp only [pairCode, Realize, realize_orderedPair, realize_rename, properEnv, codeEnv,
    realize_properFormula, realize_codeFor]
  rfl

/-- Pairs of proper partial enumerations and fresh subsets embed in the
powerset of an ordinal. -/
theorem exists_ordinalPowersetCoding (model : Models E ZF) {target bound kappa histories pairs : M}
    (ordBound : Realize E ![bound] (ordinal 0)) (ordKappa : Realize E ![kappa] (ordinal 0))
    (powerTarget : PowerSetSpec E kappa target)
    (pairsSpec : ∀ pair, E pair pairs ↔
      ∃ history value, E history histories ∧ E value target ∧
        OrderedPairSpec E pair history value ∧ Eligible E target bound history value) :
    ∃ o power graph, Realize E ![o] (ordinal 0) ∧ PowerSetSpec E o power ∧
      Realize E ![graph, pairs, power] (injection 0 1 2) := by
  obtain ⟨boundNext, nextBound⟩ := exists_adjoin E model bound bound
  obtain ⟨kappaNext, nextKappa⟩ := exists_adjoin E model kappa kappa
  obtain ⟨columns, cart⟩ := exists_cartesian E model boundNext kappaNext
  obtain ⟨codes, codesPower⟩ := exists_powerSet E model columns
  have unique (pair : M) (inPairs : E pair pairs) :
      ∃! code, Realize E (Fin.snoc (Fin.snoc ![target, bound, kappa, columns] pair) code) pairCode := by
    obtain ⟨history, value, _, inTarget, pairSpec, index, hi, proper, _, _⟩ := (pairsSpec pair).mp inPairs
    obtain ⟨code, codeSpec, _⟩ := existsUnique_code E model history value index bound kappa columns
    refine ⟨code, (realize_pairCode E target bound kappa columns pair code).mpr
      ⟨history, value, index, pairSpec, hi, proper, inTarget, codeSpec⟩, ?_⟩
    intro other h
    obtain ⟨otherHistory, otherValue, otherIndex, otherPair, _, otherProper, _, otherCode⟩ :=
      (realize_pairCode E target bound kappa columns pair other).mp h
    obtain ⟨histEq, valueEq⟩ := orderedPair_injective E otherPair pairSpec
    subst otherHistory
    subst otherValue
    have onFirst := ((realize_mapsTo E ![history, index, target] 0 1 2).mp
      ((realize_injection E ![history, index, target] 0 1 2).mp proper.1).1).1
    have onOther := ((realize_mapsTo E ![history, otherIndex, target] 0 1 2).mp
      ((realize_injection E ![history, otherIndex, target] 0 1 2).mp otherProper.1).1).1
    have indexEq := graph_domain_unique E model onOther onFirst
    change otherIndex = index at indexEq
    subst otherIndex
    exact model_extensionality E model fun p => (otherCode p).trans (codeSpec p).symm
  obtain ⟨coded, graphOn, graphEdges⟩ :=
    exists_functionGraph E model pairCode ![target, bound, kappa, columns] pairs unique
  have edges (pair code : M) : EdgeSpec E coded pair code ↔ E pair pairs ∧
      ∃ history value index, OrderedPairSpec E pair history value ∧ E index bound ∧
        Proper E target index history ∧ E value target ∧
        CodeSpec E history value index bound kappa columns code :=
    ((realize_edge E ![coded, pair, code] 0 1 2).symm.trans (graphEdges pair code)).trans
      (and_congr_right fun _ => realize_pairCode E target bound kappa columns pair code)
  have injectsCodes : Realize E ![coded, pairs, codes] (injection 0 1 2) := by
    refine (realize_injection E ![coded, pairs, codes] 0 1 2).mpr ⟨?_, ?_⟩
    · refine (realize_mapsTo E ![coded, pairs, codes] 0 1 2).mpr ⟨graphOn, fun pair code _ edge => ?_⟩
      obtain ⟨_, history, value, index, _, _, _, _, spec⟩ := (edges pair code).mp edge
      exact (codesPower code).mpr fun element member => ((spec element).mp member).1
    · intro firstPair secondPair code _ _ firstEdge secondEdge
      obtain ⟨_, f, x, i, firstPairSpec, hi, firstProper, hx, firstCode⟩ := (edges firstPair code).mp firstEdge
      obtain ⟨_, g, y, j, secondPairSpec, hj, secondProper, hy, secondCode⟩ := (edges secondPair code).mp secondEdge
      obtain ⟨_, sameGraph, sameValue⟩ := code_separates E model ordBound hi hj nextBound nextKappa
        cart powerTarget firstProper.1 secondProper.1 hx hy firstCode secondCode
      subst g
      subst y
      exact orderedPair_unique E model firstPairSpec secondPairSpec
  have columnWO := wellorderable_ordinalProduct E model
    (ordinal_successor E model ordBound nextBound) (ordinal_successor E model ordKappa nextKappa) cart
  obtain ⟨ordinal, fromColumns, ord, fromInj, _⟩ := exists_ordinalBijection_of_wellorderable E model columnWO
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model ordinal
  obtain ⟨lift, liftInj, _⟩ := powerSet_imageInjection E model codesPower powerSpec fromInj
  obtain ⟨graph, graphInj⟩ := exists_composition_injection E model injectsCodes liftInj
  exact ⟨ordinal, power, graph, ord, powerSpec, graphInj⟩

end OAI.PartitionConsistency.InternalEnumerationCoding
