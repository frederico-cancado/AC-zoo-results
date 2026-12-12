import InternalEncodedSortedHistories
import InternalJointMapInjection

/-! Products of injections in an arbitrary ZF model. -/

namespace OAI.PartitionConsistency.InternalProductOfInjections

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains InternalSetOperations
open InternalFiniteSets InternalEncodedSortedHistories InternalFiniteHistoryCoding InternalCodedSections
open InternalSubsetLexOrder InternalOmegaBounds InternalJointMapInjection
open InternalWordFold InternalLinearBasis InternalFunctionVectorSpace InternalFunctionSpaces InternalFiniteLinearOrder
open InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalCanonicalSpanRows InternalLeadingCoordinateMap

variable {M : Type*} (E : M → M → Prop)

private def productValues : Formula 4 := .ex (.ex (.ex (.ex
  ((orderedPair 2 4 5).conj ((edge 0 4 6).conj ((edge 1 5 7).conj (orderedPair 3 6 7)))))))

private theorem realize_productValues (f g input output : M) :
    Realize E ![f, g, input, output] productValues ↔ ∃ a b c d,
      OrderedPairSpec E input a b ∧ EdgeSpec E f a c ∧ EdgeSpec E g b d ∧ OrderedPairSpec E output c d := by
  simp [productValues, Realize, realize_orderedPair, realize_edge]

/-- The componentwise product of two internal injections is an injection. -/
theorem exists_productOfInjections (model : Models E ZF)
    {left right leftTarget rightTarget source f g : M}
    (sourceCart : Realize E ![source, left, right] (cartesian 0 1 2))
    (fInj : Realize E ![f, left, leftTarget] (injection 0 1 2))
    (gInj : Realize E ![g, right, rightTarget] (injection 0 1 2)) :
    ∃ target h, Realize E ![target, leftTarget, rightTarget] (cartesian 0 1 2) ∧
      Realize E ![h, source, target] (injection 0 1 2) ∧
      ∀ input output, EdgeSpec E h input output ↔ E input source ∧ ∃ a b c d,
        OrderedPairSpec E input a b ∧ EdgeSpec E f a c ∧ EdgeSpec E g b d ∧ OrderedPairSpec E output c d := by
  obtain ⟨target, targetCart⟩ := exists_cartesian E model leftTarget rightTarget
  have fi := (realize_injection E ![f, left, leftTarget] 0 1 2).mp fInj
  have gi := (realize_injection E ![g, right, rightTarget] 0 1 2).mp gInj
  have fm := (realize_mapsTo E ![f, left, leftTarget] 0 1 2).mp fi.1
  have gm := (realize_mapsTo E ![g, right, rightTarget] 0 1 2).mp gi.1
  have env (input output : M) : Fin.snoc (Fin.snoc ![f, g] input) output = ![f, g, input, output] := by
    funext i; fin_cases i <;> rfl
  have total (input : M) (hin : E input source) :
      ∃! output, Realize E (Fin.snoc (Fin.snoc ![f, g] input) output) productValues := by
    obtain ⟨a, b, ha, hb, pair⟩ := ((realize_cartesian E ![source, left, right] 0 1 2).mp sourceCart input).mp hin
    obtain ⟨c, fc, uc⟩ := ((realize_functionOn E ![f, left] 0 1).mp fm.1).2 a ha
    obtain ⟨d, gd, ud⟩ := ((realize_functionOn E ![g, right] 0 1).mp gm.1).2 b hb
    obtain ⟨output, outPair⟩ := orderedPair_exists E model c d
    refine ⟨output, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![f, g] input) output) productValues
      rw [env]
      exact (realize_productValues E f g input output).mpr ⟨a, b, c, d, pair, fc, gd, outPair⟩
    · intro other h
      rw [env] at h
      obtain ⟨a', b', c', d', pair', fc', gd', otherPair⟩ := (realize_productValues E f g input other).mp h
      obtain ⟨aa, bb⟩ := orderedPair_injective E pair' pair
      subst a'; subst b'
      have cc := (uc c' fc').trans (uc c fc).symm
      have dd := (ud d' gd').trans (ud d gd).symm
      subst c'; subst d'
      exact orderedPair_unique E model otherPair outPair
  obtain ⟨h, on, raw⟩ := exists_functionGraph E model productValues ![f, g] source total
  have edges (input output : M) : EdgeSpec E h input output ↔ E input source ∧ ∃ a b c d,
      OrderedPairSpec E input a b ∧ EdgeSpec E f a c ∧ EdgeSpec E g b d ∧ OrderedPairSpec E output c d := by
    have hraw := raw input output
    rw [env] at hraw
    exact (realize_edge E ![h, input, output] 0 1 2).symm.trans
      (hraw.trans (and_congr_right fun _ => realize_productValues E f g input output))
  have maps : Realize E ![h, source, target] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![h, source, target] 0 1 2).mpr ⟨on, ?_⟩
    intro input output hin edge
    obtain ⟨_, a, b, c, d, pair, fc, gd, outPair⟩ := (edges input output).mp edge
    obtain ⟨a', b', ha, hb, pair'⟩ := ((realize_cartesian E ![source, left, right] 0 1 2).mp sourceCart input).mp hin
    obtain ⟨aa, bb⟩ := orderedPair_injective E pair' pair
    subst a'; subst b'
    exact ((realize_cartesian E ![target, leftTarget, rightTarget] 0 1 2).mp targetCart output).mpr
      ⟨c, d, fm.2 a c ha fc, gm.2 b d hb gd, outPair⟩
  have inj : Realize E ![h, source, target] (injection 0 1 2) := by
    refine (realize_injection E ![h, source, target] 0 1 2).mpr ⟨maps, ?_⟩
    intro first second output hf hs ef es
    obtain ⟨_, a, b, c, d, firstPair, fc, gd, outFirst⟩ := (edges first output).mp ef
    obtain ⟨_, a', b', c', d', secondPair, fc', gd', outSecond⟩ := (edges second output).mp es
    obtain ⟨cc, dd⟩ := orderedPair_injective E outSecond outFirst
    subst c'; subst d'
    obtain ⟨x, y, hx, hy, p⟩ := ((realize_cartesian E ![source, left, right] 0 1 2).mp sourceCart first).mp hf
    obtain ⟨xx, yy⟩ := orderedPair_injective E p firstPair
    subst x; subst y
    obtain ⟨x', y', hx', hy', p'⟩ := ((realize_cartesian E ![source, left, right] 0 1 2).mp sourceCart second).mp hs
    obtain ⟨xx', yy'⟩ := orderedPair_injective E p' secondPair
    subst x'; subst y'
    have aa := fi.2 a a' c hx hx' fc fc'
    have bb := gi.2 b b' d hy hy' gd gd'
    subst a'; subst b'
    exact orderedPair_unique E model firstPair secondPair
  exact ⟨target, h, targetCart, inj, edges⟩

/-- If a carrier embeds in an ordinal powerset, then the product of any
internal family of its finite subsets with the carrier also embeds in an
ordinal powerset, without assuming Choice. -/
theorem finiteSupports_product_coded (model : Models E ZF)
    {w carrier supports product : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (coded : CodedByOrdinalPowerset E carrier)
    (familySpec : ∀ s, E s supports → Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x carrier)
    (productCart : Realize E ![product, supports, carrier] (cartesian 0 1 2)) :
    CodedByOrdinalPowerset E product := by
  obtain ⟨kappa, target, embedding, ordKappa, targetPower, embeddingInj⟩ := coded
  obtain ⟨relation, linear⟩ := exists_order_of_subsetEmbedding E model ordKappa targetPower embeddingInj
  obtain ⟨histories, historyRange, historyInj, _, historyFinite⟩ :=
    exists_encodedSortedHistoryInjection E model omegaSpec linear familySpec embeddingInj
  obtain ⟨historyPairs, productMap, historyCart, productInj, _⟩ :=
    exists_productOfInjections E model productCart historyInj embeddingInj
  have pairData (pair : M) (hpair : E pair historyPairs) : ∃ history value index,
      OrderedPairSpec E pair history value ∧ E index w ∧
        Realize E ![history, index, target] (injection 0 1 2) ∧ E value target := by
    obtain ⟨history, value, hh, hv, pairSpec⟩ :=
      ((realize_cartesian E ![historyPairs, historyRange, target] 0 1 2).mp historyCart pair).mp hpair
    obtain ⟨n, hn, historyInj⟩ := historyFinite history hh
    exact ⟨history, value, n, pairSpec, hn, historyInj, hv⟩
  obtain ⟨ordinal, power, codes, ord, powerSpec, codeInj⟩ :=
    injectiveHistories_with_values_coded E model (omega_is_ordinal E model omegaSpec) ordKappa targetPower pairData
  obtain ⟨composed, composedInj⟩ := exists_composition_injection E model productInj codeInj
  exact ⟨ordinal, power, composed, ord, powerSpec, composedInj⟩

/-- Any set injected into such a finite-support product is itself coded by
an ordinal powerset. -/
theorem embeds_finiteSupports_product_coded (model : Models E ZF)
    {w carrier supports product rows rowMap : M}
    (omegaSpec : Realize E ![w] (omega 0)) (coded : CodedByOrdinalPowerset E carrier)
    (familySpec : ∀ s, E s supports → Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x carrier)
    (productCart : Realize E ![product, supports, carrier] (cartesian 0 1 2))
    (rowInj : Realize E ![rowMap, rows, product] (injection 0 1 2)) : CodedByOrdinalPowerset E rows := by
  obtain ⟨ordinal, power, map, ord, powerSpec, inj⟩ :=
    finiteSupports_product_coded E model omegaSpec coded familySpec productCart
  obtain ⟨composed, composedInj⟩ := exists_composition_injection E model rowInj inj
  exact ⟨ordinal, power, composed, ord, powerSpec, composedInj⟩

/-- The canonical replacement-row family is ordinal-powerset coded when
the coordinate domain is, under the stated support and leading-map hypotheses. -/
theorem canonicalRows_coded (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval supports groups relation replacements unionRows supportMap leading : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ a b, EdgeSpec E zeroVector a b ↔ E a domain ∧ b = zero)
    (linear : LinearOn E relation domain) (coded : CodedByOrdinalPowerset E domain)
    (groupsOn : Realize E ![groups, supports] (functionOn 0 1))
    (replacementsOn : Realize E ![replacements, supports] (functionOn 0 1))
    (groupSub : ∀ d group, E d supports → EdgeSpec E groups d group → ∀ v, E v group → E v vectors)
    (supportSpec : ∀ d, E d supports → Realize E ![d] finiteFormula ∧ ∀ x, E x d → E x domain)
    (groupBound : ∀ d group, E d supports → EdgeSpec E groups d group →
      ∀ v q a, E v group → EdgeSpec E v q a → a ≠ zero → E q d)
    (rowsCanonical : ∀ d group rows, E d supports → EdgeSpec E groups d group → EdgeSpec E replacements d rows →
      CanonicalSpanRows E w scalars vectors group zero zeroVector alphabet eval domain relation one rows)
    (supportMaps : Realize E ![supportMap, unionRows, supports] (mapsTo 0 1 2))
    (supportEdges : ∀ row d, EdgeSpec E supportMap row d ↔ E row unionRows ∧ E d supports ∧
      ∃ rows, EdgeSpec E replacements d rows ∧ E row rows)
    (leadingMaps : Realize E ![leading, unionRows, domain] (mapsTo 0 1 2))
    (leadingEdges : ∀ row p, EdgeSpec E leading row p ↔ E row unionRows ∧ LeadingCoordinate E domain zero relation row p) :
    CodedByOrdinalPowerset E unionRows := by
  obtain ⟨product, pairMap, cart, inj, _⟩ := canonical_rows_inject_into_supports_times_domain E model omegaSpec
    field space finite actionSpec pointwise setup zeroValues linear groupsOn replacementsOn groupSub
    (fun d hd => (supportSpec d hd).1) groupBound rowsCanonical supportMaps supportEdges leadingMaps leadingEdges
  exact embeds_finiteSupports_product_coded E model omegaSpec coded supportSpec cart inj

#print axioms canonicalRows_coded

#print axioms finiteSupports_product_coded
#print axioms embeds_finiteSupports_product_coded

#print axioms exists_productOfInjections

end OAI.PartitionConsistency.InternalProductOfInjections
