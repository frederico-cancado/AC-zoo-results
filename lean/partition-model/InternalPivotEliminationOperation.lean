import InternalPivotRowNormalization
import InternalPointwiseInverses

/-! A definable internal transition for repeated pivot elimination. -/

namespace OAI.PartitionConsistency.InternalPivotEliminationOperation

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalFields InternalGroupTable
open InternalScalarActionLaws InternalPointwiseInverses InternalPointwiseLaws InternalSetOperations InternalSubspaceCosets

variable {M : Type*} (E : M → M → Prop)

def PivotClear (scalars add zero action vectorAdd vector pivot row result : M) : Prop :=
  ∃ value negative term, E value scalars ∧ E negative scalars ∧ EdgeSpec E vector pivot value ∧
    StepValue E add value negative zero ∧ StepValue E add negative value zero ∧
    StepValue E action negative row term ∧ StepValue E vectorAdd vector term result

def pivotClear : Formula 9 :=
  .ex (.ex (.ex ((Formula.mem 9 0).conj ((Formula.mem 10 0).conj ((edge 5 6 9).conj
    ((stepValue 1 9 10 2).conj ((stepValue 1 10 9 2).conj
      ((stepValue 3 10 7 11).conj (stepValue 4 5 11 8)))))))))

theorem realize_pivotClear (scalars add zero action vectorAdd vector pivot row result : M) :
    Realize E ![scalars, add, zero, action, vectorAdd, vector, pivot, row, result] pivotClear ↔
      PivotClear E scalars add zero action vectorAdd vector pivot row result := by
  simp [pivotClear, PivotClear, Realize, realize_edge, realize_stepValue]

/-- Pivot clearing has a uniquely determined result for arbitrary vectors
and coordinates, regardless of whether the supplied row is normalized. -/
theorem existsUnique_pivotClear (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      vector pivot row : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (vectorIn : E vector vectors) (pivotIn : E pivot domain) (rowIn : E row vectors) :
    ∃! result, E result vectors ∧ PivotClear E scalars add zero action vectorAdd vector pivot row result := by
  have vectorMap := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (functions vector vectorIn)
  obtain ⟨value, valueEdge, valueUnique⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vectorMap.1).2 pivot pivotIn
  have valueIn := vectorMap.2 pivot value pivotIn valueEdge
  obtain ⟨negative, negativeIn, rightInv, leftInv⟩ := field.scalarLaws.addGroup.2.2.2.2.2 value valueIn
  obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model negative row
  have pairIn := ((realize_cartesian E ![actionProduct, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
    ⟨negative, row, negativeIn, rowIn, pairSpec⟩
  have actionInfo := (realize_mapsTo E ![action, actionProduct, vectors] 0 1 2).mp space.actionMap
  obtain ⟨term, termEdge, termUnique⟩ := ((realize_functionOn E ![action, actionProduct] 0 1).mp actionInfo.1).2 pair pairIn
  have termIn := actionInfo.2 pair term pairIn termEdge
  have scale : StepValue E action negative row term := ⟨pair, pairSpec, termEdge⟩
  have vectorCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨result, ⟨resultIn, sum⟩, sumUnique⟩ :=
    existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 vectorIn termIn
  refine ⟨result, ⟨resultIn, value, negative, term, valueIn, negativeIn, valueEdge, rightInv, leftInv, scale, sum⟩, ?_⟩
  rintro other ⟨otherIn, value', negative', term', valueIn', negativeIn', valueEdge', rightInv', leftInv', scale', sum'⟩
  have sameValue := (valueUnique value' valueEdge').trans (valueUnique value valueEdge).symm
  subst value'
  have sameNegative := scalar_inverse_unique E field.scalarLaws.addGroup valueIn negativeIn' negativeIn rightInv' leftInv
  subst negative'
  obtain ⟨pair', pairSpec', termEdge'⟩ := scale'
  have samePair := orderedPair_unique E model pairSpec' pairSpec
  subst pair'
  have sameTerm := (termUnique term' termEdge').trans (termUnique term termEdge).symm
  subst term'
  exact sumUnique other ⟨otherIn, sum'⟩

/-- Clearing with a normalized row stays in the subspace, makes the chosen
coordinate zero, and preserves every coordinate where that row is zero. -/
theorem pivotClear_normalized_properties (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors vectorAdd zeroVector action
      subspace vector pivot row result : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (pivotIn : E pivot domain) (vectorSub : E vector subspace) (rowSub : E row subspace)
    (rowOne : EdgeSpec E row pivot one)
    (clear : PivotClear E scalars add zero action vectorAdd vector pivot row result) :
    E result subspace ∧ EdgeSpec E result pivot zero ∧
      ∀ coordinate value, E coordinate domain → EdgeSpec E row coordinate zero →
        EdgeSpec E vector coordinate value → EdgeSpec E result coordinate value := by
  obtain ⟨value, negative, term, valueIn, negativeIn, vectorValue, sumZero, _, scale, sum⟩ := clear
  have vectorIn := sub.subset vector vectorSub
  have rowIn := sub.subset row rowSub
  have termSub := sub.scaleClosed negative row term negativeIn rowSub scale
  have termIn := sub.subset term termSub
  have resultSub := sub.addClosed vector term result vectorSub termSub sum
  have termValues := ((actionSpec.2 negative row term negativeIn rowIn).mp scale).2
  have resultValues := ((pointwise.2 vector term result vectorIn termIn).mp sum).2
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨reverse, ⟨_, negOne⟩, _⟩ :=
    existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap negativeIn field.scalarLaws.oneIn
  have equal := field.mulComm one negative negative reverse field.scalarLaws.oneIn negativeIn
    (field.scalarLaws.mulUnit negative negativeIn) negOne
  have negTimesOne : StepValue E mul negative one negative := equal.symm ▸ negOne
  have termPivot := (termValues pivot negative).mpr ⟨pivotIn, one, rowOne, negTimesOne⟩
  refine ⟨resultSub, (resultValues pivot zero).mpr ⟨pivotIn, value, negative, vectorValue, termPivot, sumZero⟩, ?_⟩
  intro coordinate a coordinateIn rowZero vectorA
  have termZero := (termValues coordinate zero).mpr
    ⟨coordinateIn, zero, rowZero, field.scalarLaws.zeroAbsorbs negative negativeIn⟩
  have vectorMap := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (actionSpec.1 vector vectorIn)
  have aIn := vectorMap.2 coordinate a coordinateIn vectorA
  exact (resultValues coordinate a).mpr ⟨coordinateIn, a, zero, vectorA, termZero,
    (field.scalarLaws.addGroup.2.2.2.2.1 a aIn).2⟩

private def clearPair : Formula 7 :=
  .ex (.ex (.ex (.ex ((orderedPair 5 7 8).conj ((orderedPair 8 9 10).conj
    (rename ![0, 1, 2, 3, 4, 7, 9, 10, 6] pivotClear))))))

private theorem realize_clearPair (scalars add zero action vectorAdd pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![scalars, add, zero, action, vectorAdd] pair) result) clearPair ↔
      ∃ vector letter pivot row, OrderedPairSpec E pair vector letter ∧ OrderedPairSpec E letter pivot row ∧
        PivotClear E scalars add zero action vectorAdd vector pivot row result := by
  have env (vector letter pivot row : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc ![scalars, add, zero, action, vectorAdd] pair) result) vector) letter) pivot) row) ∘
        ![0, 1, 2, 3, 4, 7, 9, 10, 6] = ![scalars, add, zero, action, vectorAdd, vector, pivot, row, result] := by
    funext i; fin_cases i <;> rfl
  simp only [clearPair, Realize, realize_rename, realize_orderedPair, env, realize_pivotClear]
  rfl

/-- One internal operation clears an arbitrary coordinate using an arbitrary
row. It is suitable as the transition of an internal finite-word fold. -/
theorem exists_pivotClearOperation (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ alphabet product operation,
      Realize E ![alphabet, domain, vectors] (cartesian 0 1 2) ∧
      Realize E ![product, vectors, alphabet] (cartesian 0 1 2) ∧
      Realize E ![operation, product, vectors] (mapsTo 0 1 2) ∧
      ∀ vector letter pivot row result, E vector vectors → E pivot domain → E row vectors →
        OrderedPairSpec E letter pivot row →
        (StepValue E operation vector letter result ↔
          PivotClear E scalars add zero action vectorAdd vector pivot row result) := by
  obtain ⟨alphabet, alphabetCart⟩ := exists_cartesian E model domain vectors
  obtain ⟨product, productCart⟩ := exists_cartesian E model vectors alphabet
  let params : Fin 5 → M := ![scalars, add, zero, action, vectorAdd]
  have total (pair : M) (pairIn : E pair product) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc params pair) result) clearPair := by
    obtain ⟨vector, letter, vectorIn, letterIn, pairSpec⟩ :=
      ((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp productCart pair).mp pairIn
    obtain ⟨pivot, row, pivotIn, rowIn, letterSpec⟩ :=
      ((realize_cartesian E ![alphabet, domain, vectors] 0 1 2).mp alphabetCart letter).mp letterIn
    obtain ⟨result, ⟨_, spec⟩, unique⟩ := existsUnique_pivotClear E model field space functions vectorIn pivotIn rowIn
    refine ⟨result, (realize_clearPair E scalars add zero action vectorAdd pair result).mpr
      ⟨vector, letter, pivot, row, pairSpec, letterSpec, spec⟩, ?_⟩
    intro other otherSpec
    obtain ⟨vector', letter', pivot', row', pairSpec', letterSpec', spec'⟩ :=
      (realize_clearPair E scalars add zero action vectorAdd pair other).mp otherSpec
    obtain ⟨eqVector, eqLetter⟩ := orderedPair_injective E pairSpec' pairSpec
    subst vector'
    subst letter'
    obtain ⟨eqPivot, eqRow⟩ := orderedPair_injective E letterSpec' letterSpec
    subst pivot'
    subst row'
    obtain ⟨value, negative, term, valueIn, negativeIn, valueEdge, rn, ln, scale, sum⟩ := spec'
    obtain ⟨actionPair, actionPairSpec, actionEdge⟩ := scale
    have actionPairIn := ((realize_cartesian E ![actionProduct, scalars, vectors] 0 1 2).mp space.productCart actionPair).mpr
      ⟨negative, row, negativeIn, rowIn, actionPairSpec⟩
    have termIn := ((realize_mapsTo E ![action, actionProduct, vectors] 0 1 2).mp space.actionMap).2 actionPair term actionPairIn actionEdge
    obtain ⟨sumPair, sumPairSpec, sumEdge⟩ := sum
    have addCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
      (realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mpr
        ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp space.additiveGroup.2.1)
    have sumPairIn := ((realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mp addCart sumPair).mpr
      ⟨vector, term, vectorIn, termIn, sumPairSpec⟩
    have otherIn := ((realize_mapsTo E ![vectorAdd, vectorSquare, vectors] 0 1 2).mp space.additiveGroup.2.2.1).2 sumPair other sumPairIn sumEdge
    exact unique other ⟨otherIn, value, negative, term, valueIn, negativeIn, valueEdge, rn, ln,
      ⟨actionPair, actionPairSpec, actionEdge⟩, ⟨sumPair, sumPairSpec, sumEdge⟩⟩
  obtain ⟨operation, on, edges⟩ := exists_functionGraph E model clearPair params product total
  have edgeSpec (pair result : M) : EdgeSpec E operation pair result ↔ E pair product ∧
      ∃ vector letter pivot row, OrderedPairSpec E pair vector letter ∧ OrderedPairSpec E letter pivot row ∧
        PivotClear E scalars add zero action vectorAdd vector pivot row result :=
    (realize_edge E ![operation, pair, result] 0 1 2).symm.trans
      ((edges pair result).trans (and_congr_right fun _ => realize_clearPair E scalars add zero action vectorAdd pair result))
  have operationMap : Realize E ![operation, product, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![operation, product, vectors] 0 1 2).mpr ⟨on, ?_⟩
    intro pair result pairIn edge
    obtain ⟨vector, letter, vectorIn, letterIn, pairSpec⟩ :=
      ((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp productCart pair).mp pairIn
    obtain ⟨pivot, row, pivotIn, rowIn, letterSpec⟩ :=
      ((realize_cartesian E ![alphabet, domain, vectors] 0 1 2).mp alphabetCart letter).mp letterIn
    obtain ⟨_, _, unique⟩ := total pair pairIn
    have resultFormula := ((edges pair result).mp ((realize_edge E ![operation, pair, result] 0 1 2).mpr edge)).2
    have same := unique result resultFormula
    obtain ⟨expected, ⟨expectedIn, expectedSpec⟩, _⟩ := existsUnique_pivotClear E model field space functions vectorIn pivotIn rowIn
    have expectedFormula := (realize_clearPair E scalars add zero action vectorAdd pair expected).mpr
      ⟨vector, letter, pivot, row, pairSpec, letterSpec, expectedSpec⟩
    exact ((unique expected expectedFormula).trans same.symm).symm ▸ expectedIn
  refine ⟨alphabet, product, operation, alphabetCart, productCart, operationMap, ?_⟩
  intro vector letter pivot row result vectorIn pivotIn rowIn letterSpec
  constructor
  · rintro ⟨pair, pairSpec, edge⟩
    obtain ⟨_, vector', letter', pivot', row', pairSpec', letterSpec', spec⟩ := (edgeSpec pair result).mp edge
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairSpec' pairSpec
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E letterSpec' letterSpec
    exact spec
  · intro spec
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model vector letter
    have letterIn := ((realize_cartesian E ![alphabet, domain, vectors] 0 1 2).mp alphabetCart letter).mpr
      ⟨pivot, row, pivotIn, rowIn, letterSpec⟩
    have pairIn := ((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp productCart pair).mpr
      ⟨vector, letter, vectorIn, letterIn, pairSpec⟩
    exact ⟨pair, pairSpec, (edgeSpec pair result).mpr ⟨pairIn, vector, letter, pivot, row, pairSpec, letterSpec, spec⟩⟩

#print axioms existsUnique_pivotClear
#print axioms pivotClear_normalized_properties
#print axioms exists_pivotClearOperation

end OAI.PartitionConsistency.InternalPivotEliminationOperation
