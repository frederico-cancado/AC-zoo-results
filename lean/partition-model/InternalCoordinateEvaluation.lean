import InternalCoordinateFamily
import InternalWordFoldSimulation

/-!
# Coordinate evaluation for internal linear combinations

Coordinate evaluation is an internal map from the product to its scalars.
A separate scalar transition computes the contribution of each scalar-vector
letter at the selected coordinate.
-/

namespace OAI.PartitionConsistency.InternalCoordinateEvaluation

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalWordFold InternalWordFoldSimulation
open InternalLinearBasis InternalPointwiseLaws InternalScalarActionLaws

variable {M : Type*} (E : M → M → Prop)

private def coordinateValue : Formula 3 := edge 1 0 2

private theorem realize_coordinateValue (coordinate f c : M) :
    Realize E (Fin.snoc (Fin.snoc ![coordinate] f) c) coordinateValue ↔ EdgeSpec E f coordinate c := by
  simp only [coordinateValue, realize_edge]
  rfl

/-- Evaluating all internal product functions at one internal coordinate is
itself an internal function graph. -/
theorem exists_coordinateEvaluation (model : Models E ZF)
    {domain scalars vectors coordinate : M} (coordIn : E coordinate domain)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ evaluation, Realize E ![evaluation, vectors, scalars] (mapsTo 0 1 2) ∧
      ∀ f c, EdgeSpec E evaluation f c ↔ E f vectors ∧ EdgeSpec E f coordinate c := by
  have total (f : M) (hf : E f vectors) :
      ∃! c, Realize E (Fin.snoc (Fin.snoc ![coordinate] f) c) coordinateValue := by
    have maps := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (functions f hf)
    obtain ⟨c, edge, unique⟩ := ((realize_functionOn E ![f, domain] 0 1).mp maps.1).2 coordinate coordIn
    refine ⟨c, ?_, fun other h => unique other ?_⟩
    · exact (realize_coordinateValue E coordinate f c).mpr edge
    · exact (realize_coordinateValue E coordinate f other).mp h
  obtain ⟨evaluation, graph, edges⟩ := exists_functionGraph E model coordinateValue ![coordinate] vectors total
  have spec (f c : M) : EdgeSpec E evaluation f c ↔ E f vectors ∧ EdgeSpec E f coordinate c :=
    (realize_edge E ![evaluation, f, c] 0 1 2).symm.trans
      ((edges f c).trans (and_congr_right fun _ => realize_coordinateValue E coordinate f c))
  refine ⟨evaluation, (realize_mapsTo E ![evaluation, vectors, scalars] 0 1 2).mpr ⟨graph, ?_⟩, spec⟩
  intro f c hf edge
  have fm := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (functions f hf)
  exact fm.2 coordinate c coordIn ((spec f c).mp edge).2

private def scalarCombinationStep : Formula 5 :=
  .ex (.ex (.ex (.ex (.ex (.ex ((orderedPair 3 5 6).conj ((orderedPair 6 7 8).conj ((edge 8 2 9).conj ((stepValue 1 7 9 10).conj ((stepValue 0 5 10 4)))))))))))

private theorem realize_scalarCombinationStep (add mul coordinate pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![add, mul, coordinate] pair) result) scalarCombinationStep ↔
      ∃ state letter scalar vector coefficient scaled,
        OrderedPairSpec E pair state letter ∧ OrderedPairSpec E letter scalar vector ∧
        EdgeSpec E vector coordinate coefficient ∧ StepValue E mul scalar coefficient scaled ∧
        StepValue E add state scaled result := by
  simp only [scalarCombinationStep, Realize, realize_orderedPair, realize_edge, realize_stepValue]
  rfl

/-- Construct the scalar transition that evaluates each vector letter at a
fixed coordinate before adding its weighted contribution. -/
theorem exists_scalarCombinationStep (model : Models E ZF)
    {domain scalars scalarSquare add mul vectors alphabet coordinate : M}
    (coordIn : E coordinate domain)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (addMap : Realize E ![add, scalarSquare, scalars] (mapsTo 0 1 2))
    (mulMap : Realize E ![mul, scalarSquare, scalars] (mapsTo 0 1 2))
    (alphabetCart : Realize E ![alphabet, scalars, vectors] (cartesian 0 1 2)) :
    ∃ product op,
      Realize E ![product, scalars, alphabet] (cartesian 0 1 2) ∧
      Realize E ![op, product, scalars] (mapsTo 0 1 2) ∧
      ∀ state letter result, StepValue E op state letter result ↔
        E state scalars ∧ E letter alphabet ∧ ∃ scalar vector coefficient scaled,
          OrderedPairSpec E letter scalar vector ∧ EdgeSpec E vector coordinate coefficient ∧
          StepValue E mul scalar coefficient scaled ∧ StepValue E add state scaled result := by
  obtain ⟨product, productCart⟩ := exists_cartesian E model scalars alphabet
  have output (op : M) (maps : Realize E ![op, scalarSquare, scalars] (mapsTo 0 1 2))
      (a b r : M) (ha : E a scalars) (hb : E b scalars) (step : StepValue E op a b r) : E r scalars := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mp scalarCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, scalarSquare, scalars] 0 1 2).mp maps).2 pair r hp edge
  have total (pair : M) (hp : E pair product) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc ![add, mul, coordinate] pair) result) scalarCombinationStep := by
    obtain ⟨state, letter, hs, hl, ordered⟩ :=
      ((realize_cartesian E ![product, scalars, alphabet] 0 1 2).mp productCart pair).mp hp
    obtain ⟨scalar, vector, ha, hv, letterOrder⟩ :=
      ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    have vm := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (functions vector hv)
    obtain ⟨coefficient, vc, uniqueC⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vm.1).2 coordinate coordIn
    have hc := vm.2 coordinate coefficient coordIn vc
    obtain ⟨scaled, ⟨scaledIn, scale⟩, uniqueScale⟩ := existsUnique_stepValue E model scalarCart mulMap ha hc
    obtain ⟨result, ⟨_, sum⟩, uniqueSum⟩ := existsUnique_stepValue E model scalarCart addMap hs scaledIn
    refine ⟨result, (realize_scalarCombinationStep E add mul coordinate pair result).mpr
      ⟨state, letter, scalar, vector, coefficient, scaled, ordered, letterOrder, vc, scale, sum⟩, ?_⟩
    intro result' resultSpec
    obtain ⟨state', letter', scalar', vector', coefficient', scaled', ordered', letterOrder', vc', scale', sum'⟩ :=
      (realize_scalarCombinationStep E add mul coordinate pair result').mp resultSpec
    obtain ⟨eqState, eqLetter⟩ := orderedPair_injective E ordered' ordered
    subst state'
    subst letter'
    obtain ⟨eqScalar, eqVector⟩ := orderedPair_injective E letterOrder' letterOrder
    subst scalar'
    subst vector'
    have eqC := uniqueC coefficient' vc'
    subst coefficient'
    have eqScaled := uniqueScale scaled' ⟨output mul mulMap scalar coefficient scaled' ha hc scale', scale'⟩
    subst scaled'
    exact uniqueSum result' ⟨output add addMap state scaled result' hs scaledIn sum', sum'⟩
  obtain ⟨op, graph, edges⟩ :=
    exists_functionGraph E model scalarCombinationStep ![add, mul, coordinate] product total
  have spec (pair result : M) : EdgeSpec E op pair result ↔ E pair product ∧
      ∃ state letter scalar vector coefficient scaled,
        OrderedPairSpec E pair state letter ∧ OrderedPairSpec E letter scalar vector ∧
        EdgeSpec E vector coordinate coefficient ∧ StepValue E mul scalar coefficient scaled ∧
        StepValue E add state scaled result :=
    (realize_edge E ![op, pair, result] 0 1 2).symm.trans
      ((edges pair result).trans (and_congr_right fun _ => realize_scalarCombinationStep E add mul coordinate pair result))
  have maps : Realize E ![op, product, scalars] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![op, product, scalars] 0 1 2).mpr ⟨graph, ?_⟩
    intro pair result hp edge
    obtain ⟨state, letter, hs, hl, ordered⟩ :=
      ((realize_cartesian E ![product, scalars, alphabet] 0 1 2).mp productCart pair).mp hp
    obtain ⟨scalar, vector, ha, hv, letterOrder⟩ :=
      ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    obtain ⟨_, state', letter', scalar', vector', coefficient, scaled, ordered', letterOrder', vc, scale, sum⟩ :=
      (spec pair result).mp edge
    obtain ⟨eqState, eqLetter⟩ := orderedPair_injective E ordered' ordered
    subst state'
    subst letter'
    obtain ⟨eqScalar, eqVector⟩ := orderedPair_injective E letterOrder' letterOrder
    subst scalar'
    subst vector'
    have vm := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (functions vector hv)
    exact output add addMap state scaled result hs
      (output mul mulMap scalar coefficient scaled ha (vm.2 coordinate coefficient coordIn vc) scale) sum
  refine ⟨product, op, productCart, maps, ?_⟩
  intro state letter result
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨hp, state', letter', scalar, vector, coefficient, scaled, ordered', letterOrder, vc, scale, sum⟩ :=
      (spec pair result).mp edge
    obtain ⟨eqState, eqLetter⟩ := orderedPair_injective E ordered' ordered
    subst state'
    subst letter'
    obtain ⟨state', letter', hs, hl, ordered'⟩ :=
      ((realize_cartesian E ![product, scalars, alphabet] 0 1 2).mp productCart pair).mp hp
    obtain ⟨eqState, eqLetter⟩ := orderedPair_injective E ordered' ordered
    subst state'
    subst letter'
    exact ⟨hs, hl, scalar, vector, coefficient, scaled, letterOrder, vc, scale, sum⟩
  · rintro ⟨hs, hl, scalar, vector, coefficient, scaled, letterOrder, vc, scale, sum⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model state letter
    have hp := ((realize_cartesian E ![product, scalars, alphabet] 0 1 2).mp productCart pair).mpr
      ⟨state, letter, hs, hl, ordered⟩
    exact ⟨pair, ordered, (spec pair result).mpr
      ⟨hp, state, letter, scalar, vector, coefficient, scaled, ordered, letterOrder, vc, scale, sum⟩⟩

/-- Evaluating a vector fold at one coordinate agrees with the scalar fold
that evaluates each of its terms at that coordinate. -/
theorem coordinate_wordFold_simulation (model : Models E ZF)
    {w domain scalars scalarSquare add mul vectors vectorAdd action actionProduct
      alphabet vectorProduct vectorEval zeroVector zero coordinate evaluation scalarProduct scalarEval
      code vectorResult scalarResult : M}
    (hOmega : Realize E ![w] (omega 0)) (coordIn : E coordinate domain)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (addMap : Realize E ![add, scalarSquare, scalars] (mapsTo 0 1 2))
    (mulMap : Realize E ![mul, scalarSquare, scalars] (mapsTo 0 1 2))
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (scalarCart' : Realize E ![scalarProduct, scalars, alphabet] (cartesian 0 1 2))
    (scalarMap : Realize E ![scalarEval, scalarProduct, scalars] (mapsTo 0 1 2))
    (scalarValues : ∀ state letter result, StepValue E scalarEval state letter result ↔
      E state scalars ∧ E letter alphabet ∧ ∃ scalar vector coefficient scaled,
        OrderedPairSpec E letter scalar vector ∧ EdgeSpec E vector coordinate coefficient ∧
        StepValue E mul scalar coefficient scaled ∧ StepValue E add state scaled result)
    (evaluationValues : ∀ f c, EdgeSpec E evaluation f c ↔ E f vectors ∧ EdgeSpec E f coordinate c)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (vectorFold : WordFold E w alphabet vectorEval vectors zeroVector code vectorResult)
    (scalarFold : WordFold E w alphabet scalarEval scalars zero code scalarResult) :
    EdgeSpec E vectorResult coordinate scalarResult := by
  have output (op product inputs letters outputs a b r : M)
      (cart : Realize E ![product, inputs, letters] (cartesian 0 1 2))
      (maps : Realize E ![op, product, outputs] (mapsTo 0 1 2))
      (ha : E a inputs) (hb : E b letters) (step : StepValue E op a b r) : E r outputs := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![product, inputs, letters] 0 1 2).mp cart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, product, outputs] 0 1 2).mp maps).2 pair r hp edge
  have base : EdgeSpec E evaluation zeroVector zero :=
    (evaluationValues zeroVector zero).mpr ⟨zeroIn, (zeroValues coordinate zero).mpr ⟨coordIn, rfl⟩⟩
  have simulate (state value letter next nextValue : M)
      (stateIn : E state vectors) (valueIn : E value scalars) (letterIn : E letter alphabet)
      (related : EdgeSpec E evaluation state value)
      (vectorStep : StepValue E vectorEval state letter next)
      (scalarStep : StepValue E scalarEval value letter nextValue) : EdgeSpec E evaluation next nextValue := by
    obtain ⟨_, _, scalar, vector, scaled, letterPair, scale, sum⟩ := (setup.2.2.2 state letter next).mp vectorStep
    obtain ⟨_, _, scalar', vector', coefficient, term, letterPair', vc, scalarScale, scalarSum⟩ :=
      (scalarValues value letter nextValue).mp scalarStep
    obtain ⟨eqScalar, eqVector⟩ := orderedPair_injective E letterPair' letterPair
    subst scalar'
    subst vector'
    have letterData := ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp setup.1 letter).mp letterIn
    obtain ⟨scalar', vector', scalarIn, vectorIn, letterPair'⟩ := letterData
    obtain ⟨eqScalar, eqVector⟩ := orderedPair_injective E letterPair' letterPair
    subst scalar'
    subst vector'
    have scaledIn := output action actionProduct scalars vectors vectors scalar vector scaled actionCart actionMap scalarIn vectorIn scale
    have nextIn := output vectorEval vectorProduct vectors alphabet vectors state letter next setup.2.1 setup.2.2.1 stateIn letterIn vectorStep
    have scalarNextIn := output scalarEval scalarProduct scalars alphabet scalars value letter nextValue scalarCart' scalarMap valueIn letterIn scalarStep
    have scaledMap := (realize_mapsTo E ![scaled, domain, scalars] 0 1 2).mp (functions scaled scaledIn)
    have nextMap := (realize_mapsTo E ![next, domain, scalars] 0 1 2).mp (functions next nextIn)
    have vectorMap := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (functions vector vectorIn)
    have coefficientIn := vectorMap.2 coordinate coefficient coordIn vc
    obtain ⟨scaledCoordinate, scaledEdge, _⟩ :=
      ((realize_functionOn E ![scaled, domain] 0 1).mp scaledMap.1).2 coordinate coordIn
    have scaledCoordinateIn := scaledMap.2 coordinate scaledCoordinate coordIn scaledEdge
    obtain ⟨nextCoordinate, nextEdge, _⟩ :=
      ((realize_functionOn E ![next, domain] 0 1).mp nextMap.1).2 coordinate coordIn
    have nextCoordinateIn := nextMap.2 coordinate nextCoordinate coordIn nextEdge
    have stateEdge := ((evaluationValues state value).mp related).2
    have computedScale := action_value E actionSpec scalarIn vectorIn scale coordIn vc scaledEdge
    obtain ⟨_, _, scaleUnique⟩ := existsUnique_stepValue E model scalarCart mulMap scalarIn coefficientIn
    have termIn := output mul scalarSquare scalars scalars scalars scalar coefficient term scalarCart mulMap scalarIn coefficientIn scalarScale
    have eqTerm := (scaleUnique scaledCoordinate ⟨scaledCoordinateIn, computedScale⟩).trans
      (scaleUnique term ⟨termIn, scalarScale⟩).symm
    subst term
    have computedSum := pointwise_value E addSpec stateIn scaledIn sum coordIn stateEdge scaledEdge nextEdge
    obtain ⟨_, _, sumUnique⟩ := existsUnique_stepValue E model scalarCart addMap valueIn scaledCoordinateIn
    have eqResult := (sumUnique nextCoordinate ⟨nextCoordinateIn, computedSum⟩).trans
      (sumUnique nextValue ⟨scalarNextIn, scalarSum⟩).symm
    exact (evaluationValues next nextValue).mpr ⟨nextIn, eqResult ▸ nextEdge⟩
  have related := wordFold_simulate E model hOmega vectorFold scalarFold base simulate
  exact ((evaluationValues vectorResult scalarResult).mp related).2

end OAI.PartitionConsistency.InternalCoordinateEvaluation
