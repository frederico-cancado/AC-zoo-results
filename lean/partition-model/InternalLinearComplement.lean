import InternalCoefficientDifference
import InternalCommutativeMedial
import InternalLinearMapZero

/-! The complementary endomorphism of an internal linear map. -/

namespace OAI.PartitionConsistency.InternalLinearComplement

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionVectorSpace InternalFields
open InternalProjectionLinearity InternalCoefficientDifference InternalCommutativeMedial

variable {M : Type*} (E : M → M → Prop)

private theorem add_left_cancel (model : Models E ZF) {carrier square add zero a b c result : M}
    (group : GroupTable E carrier square add zero)
    (ha : E a carrier) (hb : E b carrier) (hc : E c carrier)
    (ab : StepValue E add a b result) (ac : StepValue E add a c result) : b = c := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  obtain ⟨inv, invIn, _, invA⟩ := group.2.2.2.2.2 a ha
  have resultIn : E result carrier := by
    obtain ⟨p, ordered, edge⟩ := ab
    have pIn := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart p).mpr ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![add, square, carrier] 0 1 2).mp group.2.2.1).2 p result pIn edge
  obtain ⟨out, ⟨_, invResult⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 invIn resultIn
  have first := group.2.2.2.1 inv a b zero result b out invIn ha hb invA ab
    (group.2.2.2.2.1 b hb).1 invResult
  have second := group.2.2.2.1 inv a c zero result c out invIn ha hc invA ac
    (group.2.2.2.2.1 c hc).1 invResult
  exact first.trans second.symm

/-- Given a linear endomorphism `T`, construct the linear map `I - T`;
the pointwise equation characterizes it without choosing inverses. -/
theorem exists_linearComplement (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action operator : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (linear : LinearMapSpec E scalars vectors add action operator) :
    ∃ complement, LinearMapSpec E scalars vectors add action complement ∧
      ∀ x tx cx, E x vectors → EdgeSpec E operator x tx → EdgeSpec E complement x cx → StepValue E add tx cx x := by
  let identity : Formula 2 := Formula.equal 0 1
  obtain ⟨idGraph, idOn, idEdges⟩ := exists_functionGraph E model identity Fin.elim0 vectors (by
    intro x _; exact ⟨x, rfl, fun y h => h.symm⟩)
  have idSpec (a b : M) : EdgeSpec E idGraph a b ↔ E a vectors ∧ a = b := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 a) b) identity ↔ a = b := by rfl
    exact (realize_edge E ![idGraph, a, b] 0 1 2).symm.trans
      ((idEdges a b).trans (and_congr_right fun _ => meaning))
  have idMap : Realize E ![idGraph, vectors, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![idGraph, vectors, vectors] 0 1 2).mpr
      ⟨idOn, fun x y _ edge => by obtain ⟨hx, eq⟩ := (idSpec x y).mp edge; exact eq ▸ hx⟩
  obtain ⟨complement, complementMap, equation⟩ :=
    exists_coefficientDifference E model space.additiveGroup space.addComm linear.1 idMap
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  have coInfo := (realize_mapsTo E ![complement, vectors, vectors] 0 1 2).mp complementMap
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  have output (f : M) (fIn : E f vectors) : ∃ a c, E a vectors ∧ E c vectors ∧
      EdgeSpec E operator f a ∧ EdgeSpec E complement f c ∧ StepValue E add a c f := by
    obtain ⟨a, ea, _⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 f fIn
    obtain ⟨c, ec, _⟩ := ((realize_functionOn E ![complement, vectors] 0 1).mp coInfo.1).2 f fIn
    exact ⟨a, c, opInfo.2 f a fIn ea, coInfo.2 f c fIn ec, ea, ec,
      equation f a f c fIn ea ((idSpec f f).mpr ⟨fIn, rfl⟩) ec⟩
  have opOut (x y : M) (hx : E x vectors) (edge : EdgeSpec E operator x y) : E y vectors := opInfo.2 x y hx edge
  have coOut (x y : M) (hx : E x vectors) (edge : EdgeSpec E complement x y) : E y vectors := coInfo.2 x y hx edge
  have actionOut (a x y : M) (ha : E a scalars) (hx : E x vectors) (step : StepValue E action a x y) : E y vectors := by
    obtain ⟨p, pp, edge⟩ := step
    have pIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart p).mpr ⟨a, x, ha, hx, pp⟩
    exact ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap).2 p y pIn edge
  have addOut (x y z : M) (hx : E x vectors) (hy : E y vectors) (step : StepValue E add x y z) : E z vectors := by
    obtain ⟨p, pp, edge⟩ := step
    have pIn := ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp cart p).mpr ⟨x, y, hx, hy, pp⟩
    exact ((realize_mapsTo E ![add, square, vectors] 0 1 2).mp space.additiveGroup.2.2.1).2 p z pIn edge
  have actionValue (a x : M) (ha : E a scalars) (hx : E x vectors) : ∃ y, E y vectors ∧ StepValue E action a x y := by
    obtain ⟨p, pp⟩ := orderedPair_exists E model a x
    have pIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart p).mpr ⟨a, x, ha, hx, pp⟩
    have info := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
    obtain ⟨y, edge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp info.1).2 p pIn
    exact ⟨y, info.2 p y pIn edge, p, pp, edge⟩
  refine ⟨complement, ⟨complementMap, ?_, ?_⟩, ?_⟩
  · intro x y z cx cy cz sum hx hy xy ecx ecy ecz csum
    have hz := addOut x y z hx hy xy
    have hcx := coOut x cx hx ecx
    have hcy := coOut y cy hy ecy
    have hcz := coOut z cz hz ecz
    have hsum := addOut cx cy sum hcx hcy csum
    obtain ⟨tx, tX, txIn, tXIn, etx, etX, eqX⟩ := output x hx
    obtain ⟨ty, tY, tyIn, tYIn, ety, etY, eqY⟩ := output y hy
    obtain ⟨tz, tZ, tzIn, tZIn, etz, etZ, eqZ⟩ := output z hz
    obtain ⟨_, _, ux⟩ := ((realize_functionOn E ![complement, vectors] 0 1).mp coInfo.1).2 x hx
    obtain ⟨_, _, uy⟩ := ((realize_functionOn E ![complement, vectors] 0 1).mp coInfo.1).2 y hy
    obtain ⟨_, _, uz⟩ := ((realize_functionOn E ![complement, vectors] 0 1).mp coInfo.1).2 z hz
    have ex := (ux tX etX).trans (ux cx ecx).symm
    have ey := (uy tY etY).trans (uy cy ecy).symm
    have ez := (uz tZ etZ).trans (uz cz ecz).symm
    subst tX; subst tY; subst tZ
    obtain ⟨ts, ⟨tsIn, tSum⟩, _⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 txIn tyIn
    have sameOp := linear.2.1 x y z tx ty tz ts hx hy xy etx ety etz tSum
    subst ts
    obtain ⟨both, ⟨_, bothStep⟩, _⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 tzIn hsum
    have medial := commutative_medial E model space.additiveGroup space.addComm txIn hcx tyIn hcy
      eqX eqY tSum csum xy bothStep
    subst both
    exact add_left_cancel E model space.additiveGroup tzIn hcz hsum eqZ bothStep
  · intro scalar x z cx cz scaled hs hx scale ecx ecz projectedScale
    have hz := actionOut scalar x z hs hx scale
    have hcx := coOut x cx hx ecx
    have hcz := coOut z cz hz ecz
    have hscaled := actionOut scalar cx scaled hs hcx projectedScale
    obtain ⟨tx, _, txIn, _, txEdge, _, _⟩ := output x hx
    obtain ⟨tz, _, tzIn, _, tzEdge, _, _⟩ := output z hz
    have eqX := equation x tx x cx hx txEdge ((idSpec x x).mpr ⟨hx, rfl⟩) ecx
    have eqZ := equation z tz z cz hz tzEdge ((idSpec z z).mpr ⟨hz, rfl⟩) ecz
    obtain ⟨scaledT, scaledTIn, scaleT⟩ := actionValue scalar tx hs txIn
    have same := linear.2.2 scalar x z tx tz scaledT hs hx scale txEdge tzEdge scaleT
    subst scaledT
    obtain ⟨sum, ⟨sumIn, sumStep⟩, _⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 tzIn hscaled
    have distrib := space.vectorDistrib scalar tx cx x tz scaled z sum hs txIn hcx eqX scaleT projectedScale scale sumStep
    subst sum
    exact add_left_cancel E model space.additiveGroup tzIn hcz hscaled eqZ sumStep
  · intro x tx cx hx et ec
    exact equation x tx x cx hx et ((idSpec x x).mpr ⟨hx, rfl⟩) ec

/-- The complement kills each fixed vector and fixes each killed vector. -/
theorem complement_swaps_zero_and_fixed (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action operator complement x cx : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (complementMap : Realize E ![complement, vectors, vectors] (mapsTo 0 1 2))
    (equation : ∀ x tx cx, E x vectors → EdgeSpec E operator x tx → EdgeSpec E complement x cx → StepValue E add tx cx x)
    (xIn : E x vectors) (complementEdge : EdgeSpec E complement x cx) :
    (EdgeSpec E operator x x → cx = zero) ∧ (EdgeSpec E operator x zero → cx = x) := by
  have cxIn := ((realize_mapsTo E ![complement, vectors, vectors] 0 1 2).mp complementMap).2 x cx xIn complementEdge
  constructor
  · intro fixed
    exact add_left_cancel E model space.additiveGroup xIn cxIn space.additiveGroup.1
      (equation x x cx xIn fixed complementEdge) (space.additiveGroup.2.2.2.2.1 x xIn).2
  · intro killed
    exact add_left_cancel E model space.additiveGroup space.additiveGroup.1 cxIn xIn
      (equation x zero cx xIn killed complementEdge) (space.additiveGroup.2.2.2.2.1 x xIn).1

#print axioms exists_linearComplement
#print axioms complement_swaps_zero_and_fixed

end OAI.PartitionConsistency.InternalLinearComplement
