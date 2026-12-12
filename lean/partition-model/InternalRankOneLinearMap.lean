import InternalAdditiveFunctional
import InternalProjectionLinearity
import InternalBasisNonzero
import InternalLinearComplement
import InternalSubspaceCosets

/-! Rank-one maps from scalar functionals and fixed vectors. -/

namespace OAI.PartitionConsistency.InternalRankOneLinearMap

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalGroupTable InternalFunctionVectorSpace
open InternalAdditiveFunctional InternalProjectionLinearity InternalBasisNonzero InternalFields InternalLinearComplement InternalSubspaceCosets

variable {M : Type*} (E : M → M → Prop)

/-- A scalar linear functional and a fixed vector determine the internal
linear endomorphism `x ↦ functional(x) • vector`. -/
theorem exists_rankOneLinearMap (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action functional pivot : M}
    (scalarGroup : GroupTable E scalars scalarSquare scalarAdd scalarZero)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (functionalSpec : AdditiveFunctional E vectors scalars add scalarAdd functional)
    (functionalScale : ∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
      EdgeSpec E functional x a → EdgeSpec E functional y b → StepValue E scalarMul scalar a b)
    (pivotIn : E pivot vectors) :
    ∃ rankOne, LinearMapSpec E scalars vectors add action rankOne ∧
      ∀ x result, EdgeSpec E rankOne x result ↔ E x vectors ∧ ∃ coefficient,
        EdgeSpec E functional x coefficient ∧ StepValue E action coefficient pivot result := by
  let p : Formula 4 := stepValue 0 2 1 3
  have meaning (a result : M) : Realize E (Fin.snoc (Fin.snoc ![action, pivot] a) result) p ↔
      StepValue E action a pivot result := realize_stepValue E _ 0 2 1 3
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  have total (a : M) (ha : E a scalars) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![action, pivot] a) result) p := by
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model a pivot
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨a, pivot, ha, pivotIn, ordered⟩
    obtain ⟨result, edge, unique⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 pair pairIn
    refine ⟨result, (meaning a result).mpr ⟨pair, ordered, edge⟩, ?_⟩
    intro other otherSpec
    obtain ⟨otherPair, otherOrdered, otherEdge⟩ := (meaning a other).mp otherSpec
    have same := orderedPair_unique E model otherOrdered ordered
    subst otherPair
    exact unique other otherEdge
  obtain ⟨scalarAction, scalarOn, scalarEdges⟩ := exists_functionGraph E model p ![action, pivot] scalars total
  have scalarSpec (a result : M) : EdgeSpec E scalarAction a result ↔ E a scalars ∧ StepValue E action a pivot result :=
    (realize_edge E ![scalarAction, a, result] 0 1 2).symm.trans
      ((scalarEdges a result).trans (and_congr_right fun _ => meaning a result))
  have scalarMap : Realize E ![scalarAction, scalars, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![scalarAction, scalars, vectors] 0 1 2).mpr ⟨scalarOn, ?_⟩
    intro a result ha edge
    obtain ⟨_, pair, ordered, resultEdge⟩ := (scalarSpec a result).mp edge
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨a, pivot, ha, pivotIn, ordered⟩
    exact actionInfo.2 pair result pairIn resultEdge
  obtain ⟨rankOne, rankMap, rankEdges⟩ := exists_composition E model functionalSpec.1 scalarMap
  have fInfo := (realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp functionalSpec.1
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have spec (x result : M) : EdgeSpec E rankOne x result ↔ E x vectors ∧ ∃ coefficient,
      EdgeSpec E functional x coefficient ∧ StepValue E action coefficient pivot result := by
    rw [rankEdges x result]
    constructor
    · rintro ⟨hx, a, fa, edge⟩
      exact ⟨hx, a, fa, ((scalarSpec a result).mp edge).2⟩
    · rintro ⟨hx, a, fa, scale⟩
      exact ⟨hx, a, fa, (scalarSpec a result).mpr ⟨fInfo.2 x a hx fa, scale⟩⟩
  refine ⟨rankOne, ⟨rankMap, ?_, ?_⟩, spec⟩
  · intro x y z px py pz sum hx hy addXY ex ey ez sumStep
    obtain ⟨_, a, fa, scaleA⟩ := (spec x px).mp ex
    obtain ⟨_, b, fb, scaleB⟩ := (spec y py).mp ey
    obtain ⟨hz, c, fc, scaleC⟩ := (spec z pz).mp ez
    have aIn := fInfo.2 x a hx fa
    have bIn := fInfo.2 y b hy fb
    obtain ⟨ab, ⟨_, scalarSum⟩, _⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 aIn bIn
    have same := functionalSpec.2 x y z a b c ab hx hy addXY fa fb fc scalarSum
    subst c
    exact space.scalarDistrib a b ab pivot px py pz sum aIn bIn (fInfo.2 z ab hz fc) pivotIn
      scalarSum scaleA scaleB scaleC sumStep
  · intro scalar x z px pz scaled scalarIn xIn vectorScale ex ez scaledStep
    obtain ⟨_, a, fa, scaleA⟩ := (spec x px).mp ex
    obtain ⟨hz, b, fb, scaleB⟩ := (spec z pz).mp ez
    have aIn := fInfo.2 x a xIn fa
    have bIn := fInfo.2 z b hz fb
    have productStep := functionalScale scalar x z a b scalarIn xIn vectorScale fa fb
    exact space.actionAssoc scalar a b pivot px scaled pz scalarIn aIn bIn pivotIn
      productStep scaleA scaledStep scaleB |>.symm

/-- A rank-one map with a functional normalized at its pivot fixes the pivot. -/
theorem rankOne_fixes_normalized_pivot
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action functional pivot rankOne : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (functionalMap : Realize E ![functional, vectors, scalars] (mapsTo 0 1 2))
    (rankMap : Realize E ![rankOne, vectors, vectors] (mapsTo 0 1 2))
    (rankSpec : ∀ x result, EdgeSpec E rankOne x result ↔ E x vectors ∧ ∃ coefficient,
      EdgeSpec E functional x coefficient ∧ StepValue E action coefficient pivot result)
    (pivotIn : E pivot vectors) (normalized : EdgeSpec E functional pivot one) : EdgeSpec E rankOne pivot pivot := by
  obtain ⟨result, resultEdge, _⟩ := ((realize_functionOn E ![rankOne, vectors] 0 1).mp
    ((realize_mapsTo E ![rankOne, vectors, vectors] 0 1 2).mp rankMap).1).2 pivot pivotIn
  obtain ⟨_, coefficient, coeffEdge, step⟩ := (rankSpec pivot result).mp resultEdge
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![functional, vectors] 0 1).mp
    ((realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp functionalMap).1).2 pivot pivotIn
  have same := (unique coefficient coeffEdge).trans (unique one normalized).symm
  subst coefficient
  have resultEq := space.actionUnit pivot result pivotIn step
  exact resultEq ▸ resultEdge

/-- A rank-one map kills every vector in the functional's kernel. -/
theorem rankOne_kills_kernel (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action functional pivot rankOne x : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (functionalMap : Realize E ![functional, vectors, scalars] (mapsTo 0 1 2))
    (rankMap : Realize E ![rankOne, vectors, vectors] (mapsTo 0 1 2))
    (rankSpec : ∀ x result, EdgeSpec E rankOne x result ↔ E x vectors ∧ ∃ coefficient,
      EdgeSpec E functional x coefficient ∧ StepValue E action coefficient pivot result)
    (pivotIn : E pivot vectors) (xIn : E x vectors) (kernel : EdgeSpec E functional x scalarZero) :
    EdgeSpec E rankOne x zero := by
  obtain ⟨result, resultEdge, _⟩ := ((realize_functionOn E ![rankOne, vectors] 0 1).mp
    ((realize_mapsTo E ![rankOne, vectors, vectors] 0 1 2).mp rankMap).1).2 x xIn
  obtain ⟨_, coefficient, coeffEdge, step⟩ := (rankSpec x result).mp resultEdge
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![functional, vectors] 0 1).mp
    ((realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp functionalMap).1).2 x xIn
  have same := (unique coefficient coeffEdge).trans (unique scalarZero kernel).symm
  subst coefficient
  exact (zeroScalar_action E model field space pivotIn step) ▸ resultEdge

/-- A normalized functional yields a linear elimination map that kills the
pivot and fixes the entire kernel of the functional. -/
theorem exists_pivotElimination (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action functional pivot : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (functionalSpec : AdditiveFunctional E vectors scalars add scalarAdd functional)
    (functionalScale : ∀ scalar x y a b, E scalar scalars → E x vectors → StepValue E action scalar x y →
      EdgeSpec E functional x a → EdgeSpec E functional y b → StepValue E scalarMul scalar a b)
    (pivotIn : E pivot vectors) (normalized : EdgeSpec E functional pivot one) :
    ∃ elimination, LinearMapSpec E scalars vectors add action elimination ∧
      EdgeSpec E elimination pivot zero ∧
      (∀ x, E x vectors → EdgeSpec E functional x scalarZero → EdgeSpec E elimination x x) ∧
      (∀ x y, E x vectors → EdgeSpec E elimination x y → EdgeSpec E functional y scalarZero) ∧
      (∀ subspace, SubspaceClosure E scalars vectors add zero action subspace → E pivot subspace →
        ∀ x y, E x subspace → EdgeSpec E elimination x y → E y subspace) ∧
      ∀ x, E x vectors → EdgeSpec E elimination x zero → ∃ coefficient, E coefficient scalars ∧
        StepValue E action coefficient pivot x := by
  obtain ⟨rankOne, rankLinear, rankSpec⟩ :=
    exists_rankOneLinearMap E model field.scalarLaws.addGroup space functionalSpec functionalScale pivotIn
  obtain ⟨elimination, eliminationLinear, equation⟩ := exists_linearComplement E model space rankLinear
  have elimInfo := (realize_mapsTo E ![elimination, vectors, vectors] 0 1 2).mp eliminationLinear.1
  obtain ⟨pivotImage, pivotEdge, _⟩ := ((realize_functionOn E ![elimination, vectors] 0 1).mp elimInfo.1).2 pivot pivotIn
  have rankFixed := rankOne_fixes_normalized_pivot E space functionalSpec.1 rankLinear.1 rankSpec pivotIn normalized
  have pivotZero := (complement_swaps_zero_and_fixed E model space eliminationLinear.1 equation pivotIn pivotEdge).1 rankFixed
  refine ⟨elimination, eliminationLinear, pivotZero ▸ pivotEdge, ?_, ?_, ?_, ?_⟩
  · intro x xIn kernel
    obtain ⟨image, imageEdge, _⟩ := ((realize_functionOn E ![elimination, vectors] 0 1).mp elimInfo.1).2 x xIn
    have rankZero := rankOne_kills_kernel E model field space functionalSpec.1 rankLinear.1 rankSpec pivotIn xIn kernel
    have imageEq := (complement_swaps_zero_and_fixed E model space eliminationLinear.1 equation xIn imageEdge).2 rankZero
    exact imageEq ▸ imageEdge
  · intro x y xIn imageEdge
    have yIn := elimInfo.2 x y xIn imageEdge
    have rankInfo := (realize_mapsTo E ![rankOne, vectors, vectors] 0 1 2).mp rankLinear.1
    have fInfo := (realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp functionalSpec.1
    obtain ⟨rx, rankEdge, _⟩ := ((realize_functionOn E ![rankOne, vectors] 0 1).mp rankInfo.1).2 x xIn
    have rxIn := rankInfo.2 x rx xIn rankEdge
    obtain ⟨a, aEdge, _⟩ := ((realize_functionOn E ![functional, vectors] 0 1).mp fInfo.1).2 x xIn
    obtain ⟨b, bEdge, _⟩ := ((realize_functionOn E ![functional, vectors] 0 1).mp fInfo.1).2 rx rxIn
    obtain ⟨c, cEdge, _⟩ := ((realize_functionOn E ![functional, vectors] 0 1).mp fInfo.1).2 y yIn
    have aIn := fInfo.2 x a xIn aEdge
    have bIn := fInfo.2 rx b rxIn bEdge
    have cIn := fInfo.2 y c yIn cEdge
    obtain ⟨_, coefficient, coeffEdge, scale⟩ := (rankSpec x rx).mp rankEdge
    obtain ⟨_, _, fUnique⟩ := ((realize_functionOn E ![functional, vectors] 0 1).mp fInfo.1).2 x xIn
    have coeffEq := (fUnique coefficient coeffEdge).trans (fUnique a aEdge).symm
    subst coefficient
    have scalarStep := functionalScale a pivot rx one b aIn pivotIn scale normalized bEdge
    have eqB := field.mulComm a one b a aIn field.scalarLaws.oneIn scalarStep
      (field.scalarLaws.mulUnit a aIn)
    subst b
    have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
    obtain ⟨sum, ⟨_, sumStep⟩, _⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.addGroup.2.2.1 aIn cIn
    have eqSum := functionalSpec.2 rx y x a c a sum rxIn yIn (equation x rx y xIn rankEdge imageEdge)
      bEdge cEdge aEdge sumStep
    subst sum
    obtain ⟨inv, invIn, _, invA⟩ := field.scalarLaws.addGroup.2.2.2.2.2 a aIn
    have cZero := field.scalarLaws.addGroup.2.2.2.1 inv a c scalarZero a c scalarZero
      invIn aIn cIn invA sumStep (field.scalarLaws.addGroup.2.2.2.2.1 c cIn).1 invA
    exact cZero ▸ cEdge
  · intro subspace sub pivotSub x y xSub imageEdge
    have xIn := sub.subset x xSub
    have yIn := elimInfo.2 x y xIn imageEdge
    have rankInfo := (realize_mapsTo E ![rankOne, vectors, vectors] 0 1 2).mp rankLinear.1
    have fInfo := (realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp functionalSpec.1
    obtain ⟨rx, rankEdge, _⟩ := ((realize_functionOn E ![rankOne, vectors] 0 1).mp rankInfo.1).2 x xIn
    have rxIn := rankInfo.2 x rx xIn rankEdge
    obtain ⟨_, coefficient, coeffEdge, scale⟩ := (rankSpec x rx).mp rankEdge
    have coeffIn := fInfo.2 x coefficient xIn coeffEdge
    have rxSub := sub.scaleClosed coefficient pivot rx coeffIn pivotSub scale
    obtain ⟨inv, invSub, _, invRx⟩ := sub.inverseClosed rx rxSub
    have invIn := sub.subset inv invSub
    have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
      (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
        ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
    obtain ⟨out, ⟨_, outStep⟩, _⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 invIn xIn
    have same := space.additiveGroup.2.2.2.1 inv rx y zero x y out invIn rxIn yIn invRx
      (equation x rx y xIn rankEdge imageEdge) (space.additiveGroup.2.2.2.2.1 y yIn).1 outStep
    exact same.symm ▸ sub.addClosed inv x out invSub xSub outStep
  · intro x xIn kernelEdge
    have rankInfo := (realize_mapsTo E ![rankOne, vectors, vectors] 0 1 2).mp rankLinear.1
    have fInfo := (realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp functionalSpec.1
    obtain ⟨rx, rankEdge, _⟩ := ((realize_functionOn E ![rankOne, vectors] 0 1).mp rankInfo.1).2 x xIn
    have rxIn := rankInfo.2 x rx xIn rankEdge
    obtain ⟨_, coefficient, coeffEdge, scale⟩ := (rankSpec x rx).mp rankEdge
    have coefficientIn := fInfo.2 x coefficient xIn coeffEdge
    have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
      (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
        ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 rxIn space.additiveGroup.1
    have same := (unique rx ⟨rxIn, (space.additiveGroup.2.2.2.2.1 rx rxIn).2⟩).trans
      (unique x ⟨xIn, equation x rx zero xIn rankEdge kernelEdge⟩).symm
    exact ⟨coefficient, coefficientIn, same ▸ scale⟩

#print axioms exists_rankOneLinearMap
#print axioms rankOne_fixes_normalized_pivot
#print axioms rankOne_kills_kernel
#print axioms exists_pivotElimination

end OAI.PartitionConsistency.InternalRankOneLinearMap
