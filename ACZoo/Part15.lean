module

public import ACZoo.Part02
public import ACZoo.Part05
public import ACZoo.Part06
public import ACZoo.Part07
public import ACZoo.Part08
public import ACZoo.Part09
public import ACZoo.Part10
public import ACZoo.Part13
public import ACZoo.Part14

@[expose] public section

/- InternalWeightedBlockAdditivity · Frederico Cançado, CC BY 4.0. -/
section

/-! Additivity of weighted block outputs under fold reordering invariance. -/

namespace OAI.PartitionConsistency.InternalWeightedBlockAdditivity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFields InternalFunctionVectorSpace
open InternalEnumerationReordering InternalFiniteIndexedFold InternalAlignedFoldAddition
open InternalWeightedBlockMap InternalWeightedBlockOutput InternalWeightedBlockHomogeneity
open InternalPointwiseLaws InternalPointwiseOperations InternalScalarActionLaws

variable {M : Type*} (E : M → M → Prop)

/-- At each block, the weighted fold of a pointwise sum is the sum of the
weighted folds, assuming reordering invariance. -/
theorem weightedOutput_add_coordinate (model : Models E ZF)
    {w domain indices blocks scalars square add mul zero one weights sourceA sourceB sourceC resultA resultB resultC i a b d : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (sourceAMap : Realize E ![sourceA, domain, scalars] (mapsTo 0 1 2))
    (sourceBMap : Realize E ![sourceB, domain, scalars] (mapsTo 0 1 2))
    (sourceCMap : Realize E ![sourceC, domain, scalars] (mapsTo 0 1 2))
    (sourceAdd : ∀ c x y z, E c domain → EdgeSpec E sourceA c x → EdgeSpec E sourceB c y →
      EdgeSpec E sourceC c z → StepValue E add x y z)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (outputA : WeightedOutput E w scalars add zero domain indices blocks weights mul sourceA resultA)
    (outputB : WeightedOutput E w scalars add zero domain indices blocks weights mul sourceB resultB)
    (outputC : WeightedOutput E w scalars add zero domain indices blocks weights mul sourceC resultC)
    (iIn : E i indices) (edgeA : EdgeSpec E resultA i a) (edgeB : EdgeSpec E resultB i b)
    (edgeC : EdgeSpec E resultC i d)
    (invariant : ∀ x y u v, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x u → WordFold E w scalars add scalars zero y v → u = v) :
    StepValue E add a b d := by
  obtain ⟨wa, specA, _, outA⟩ := outputA
  obtain ⟨wb, specB, _, outB⟩ := outputB
  obtain ⟨wc, specC, _, outC⟩ := outputC
  obtain ⟨blockA, valuesA, blockEdgeA, graphA, valuesEdgesA, foldA⟩ :=
    (realize_weightedBlockValue E ![w, scalars, add, zero, blocks, wa, i, a] 0 1 2 3 4 5 6 7).mp ((outA i a).mp edgeA).2
  obtain ⟨blockB, valuesB, blockEdgeB, graphB, valuesEdgesB, foldB⟩ :=
    (realize_weightedBlockValue E ![w, scalars, add, zero, blocks, wb, i, b] 0 1 2 3 4 5 6 7).mp ((outB i b).mp edgeB).2
  obtain ⟨blockC, valuesC, blockEdgeC, graphC, valuesEdgesC, foldC⟩ :=
    (realize_weightedBlockValue E ![w, scalars, add, zero, blocks, wc, i, d] 0 1 2 3 4 5 6 7).mp ((outC i d).mp edgeC).2
  obtain ⟨_, _, uniqueBlock⟩ := ((realize_functionOn E ![blocks, indices] 0 1).mp blocksGraph).2 i iIn
  have eqB := (uniqueBlock blockB blockEdgeB).trans (uniqueBlock blockA blockEdgeA).symm
  have eqC := (uniqueBlock blockC blockEdgeC).trans (uniqueBlock blockA blockEdgeA).symm
  subst blockB
  subst blockC
  have mapA : Realize E ![valuesA, blockA, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![valuesA, blockA, scalars] 0 1 2).mpr ⟨graphA, by
      intro c x _ edge
      exact weightedProduct_value_mem E field weightsMap sourceAMap specA ((valuesEdgesA c x).mp edge).2⟩
  have mapB : Realize E ![valuesB, blockA, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![valuesB, blockA, scalars] 0 1 2).mpr ⟨graphB, by
      intro c x _ edge
      exact weightedProduct_value_mem E field weightsMap sourceBMap specB ((valuesEdgesB c x).mp edge).2⟩
  have mapC : Realize E ![valuesC, blockA, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![valuesC, blockA, scalars] 0 1 2).mpr ⟨graphC, by
      intro c x _ edge
      exact weightedProduct_value_mem E field weightsMap sourceCMap specC ((valuesEdgesC c x).mp edge).2⟩
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  apply finiteIndexedFold_add_of_pointwise E model omegaSpec field.scalarLaws.addGroup field.scalarLaws.addComm
    mapB mapC ?_ foldA foldB foldC invariant
  intro c x y z hc ex ey ez
  obtain ⟨domainC, weightA, coefficientA, ewA, esA, stepA⟩ := (specA.2 c x).mp ((valuesEdgesA c x).mp ex).2
  obtain ⟨_, weightB, coefficientB, ewB, esB, stepB⟩ := (specB.2 c y).mp ((valuesEdgesB c y).mp ey).2
  obtain ⟨_, weightC, coefficientC, ewC, esC, stepC⟩ := (specC.2 c z).mp ((valuesEdgesC c z).mp ez).2
  have weightsInfo := (realize_mapsTo E ![weights, domain, scalars] 0 1 2).mp weightsMap
  obtain ⟨_, _, uniqueWeight⟩ := ((realize_functionOn E ![weights, domain] 0 1).mp weightsInfo.1).2 c domainC
  have eqWeightB := (uniqueWeight weightB ewB).trans (uniqueWeight weightA ewA).symm
  have eqWeightC := (uniqueWeight weightC ewC).trans (uniqueWeight weightA ewA).symm
  subst weightB
  subst weightC
  have weightIn := weightsInfo.2 c weightA domainC ewA
  have coefficientAIn := ((realize_mapsTo E ![sourceA, domain, scalars] 0 1 2).mp sourceAMap).2 c coefficientA domainC esA
  have coefficientBIn := ((realize_mapsTo E ![sourceB, domain, scalars] 0 1 2).mp sourceBMap).2 c coefficientB domainC esB
  have xIn := ((realize_mapsTo E ![valuesA, blockA, scalars] 0 1 2).mp mapA).2 c x hc ex
  have yIn := ((realize_mapsTo E ![valuesB, blockA, scalars] 0 1 2).mp mapB).2 c y hc ey
  obtain ⟨sum, ⟨_, sumStep⟩, _⟩ := existsUnique_stepValue E model cart field.scalarLaws.addGroup.2.2.1 xIn yIn
  have eq := field.scalarLaws.vectorDistrib weightA coefficientA coefficientB coefficientC x y z sum
    weightIn coefficientAIn coefficientBIn (sourceAdd c coefficientA coefficientB coefficientC domainC esA esB esC)
    stepA stepB stepC sumStep
  exact eq.symm ▸ sumStep

/-- Weighted block outputs preserve addition, conditional on finite-fold
reordering invariance. -/
theorem weightedOutput_preserves_add (model : Models E ZF)
    {w domain indices blocks scalars square add mul zero one weights inputs outputs inputAdd outputAdd
      sourceA sourceB sourceC resultA resultB resultC expected : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (inputSpec : PointwiseSpec E domain scalars inputs add inputAdd)
    (outputSpec : PointwiseSpec E indices scalars outputs add outputAdd)
    (hA : E sourceA inputs) (hB : E sourceB inputs) (hC : E sourceC inputs)
    (rA : E resultA outputs) (rB : E resultB outputs) (rC : E resultC outputs) (rExpected : E expected outputs)
    (sourceSum : StepValue E inputAdd sourceA sourceB sourceC)
    (outputSum : StepValue E outputAdd resultA resultB expected)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (outputA : WeightedOutput E w scalars add zero domain indices blocks weights mul sourceA resultA)
    (outputB : WeightedOutput E w scalars add zero domain indices blocks weights mul sourceB resultB)
    (outputC : WeightedOutput E w scalars add zero domain indices blocks weights mul sourceC resultC)
    (invariant : ∀ x y u v, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x u → WordFold E w scalars add scalars zero y v → u = v) :
    resultC = expected := by
  have sourceAMap := inputSpec.1 sourceA hA
  have sourceBMap := inputSpec.1 sourceB hB
  have sourceCMap := inputSpec.1 sourceC hC
  have rmA := (realize_mapsTo E ![resultA, indices, scalars] 0 1 2).mp (outputSpec.1 resultA rA)
  have rmB := (realize_mapsTo E ![resultB, indices, scalars] 0 1 2).mp (outputSpec.1 resultB rB)
  have lm := (realize_mapsTo E ![resultC, indices, scalars] 0 1 2).mp (outputSpec.1 resultC rC)
  have rm := (realize_mapsTo E ![expected, indices, scalars] 0 1 2).mp (outputSpec.1 expected rExpected)
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have sourcePointwise (c x y z : M) (hc : E c domain) (ex : EdgeSpec E sourceA c x)
      (ey : EdgeSpec E sourceB c y) (ez : EdgeSpec E sourceC c z) : StepValue E add x y z :=
    pointwise_value E inputSpec hA hB sourceSum hc ex ey ez
  apply graph_eq_of_edges E model lm.1 rm.1
  intro i value
  constructor <;> intro edge
  all_goals
    have hi : E i indices := by
      first
      | exact edge_mem_domain E lm.1 edge
      | exact edge_mem_domain E rm.1 edge
    obtain ⟨a, ea, _⟩ := ((realize_functionOn E ![resultA, indices] 0 1).mp rmA.1).2 i hi
    obtain ⟨b, eb, _⟩ := ((realize_functionOn E ![resultB, indices] 0 1).mp rmB.1).2 i hi
    obtain ⟨c, ec, _⟩ := ((realize_functionOn E ![resultC, indices] 0 1).mp lm.1).2 i hi
    obtain ⟨d, ed, _⟩ := ((realize_functionOn E ![expected, indices] 0 1).mp rm.1).2 i hi
    have weighted := weightedOutput_add_coordinate E model omegaSpec field weightsMap sourceAMap sourceBMap sourceCMap
      sourcePointwise blocksGraph outputA outputB outputC hi ea eb ec invariant
    have added := pointwise_value E outputSpec rA rB outputSum hi ea eb ed
    have aIn := rmA.2 i a hi ea
    have bIn := rmB.2 i b hi eb
    have cIn := lm.2 i c hi ec
    have dIn := rm.2 i d hi ed
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart field.scalarLaws.addGroup.2.2.1 aIn bIn
    have same := (unique c ⟨cIn, weighted⟩).trans (unique d ⟨dIn, added⟩).symm
    first
    | obtain ⟨_, _, single⟩ := ((realize_functionOn E ![resultC, indices] 0 1).mp lm.1).2 i hi
      have valueEq := (single value edge).trans (single c ec).symm
      exact valueEq.symm ▸ same.symm ▸ ed
    | obtain ⟨_, _, single⟩ := ((realize_functionOn E ![expected, indices] 0 1).mp rm.1).2 i hi
      have valueEq := (single value edge).trans (single d ed).symm
      exact valueEq.symm ▸ same ▸ ec

/-- A map between two internal vector carriers preserving addition and scalar
action. -/
def LinearBetween (scalars inputs outputs inputAdd outputAdd inputAction outputAction map : M) : Prop :=
  Realize E ![map, inputs, outputs] (mapsTo 0 1 2) ∧
  (∀ f g fg pf pg pfg sum, E f inputs → E g inputs →
    StepValue E inputAdd f g fg → EdgeSpec E map f pf → EdgeSpec E map g pg →
    EdgeSpec E map fg pfg → StepValue E outputAdd pf pg sum → pfg = sum) ∧
  ∀ scalar f sf pf ps scaled, E scalar scalars → E f inputs →
    StepValue E inputAction scalar f sf → EdgeSpec E map f pf → EdgeSpec E map sf ps →
    StepValue E outputAction scalar pf scaled → ps = scaled

def linearBetween {n : ℕ} (scalars inputs outputs inputAdd outputAdd inputAction outputAction map : Fin n) : Formula n :=
  let addBody : Formula 15 := (mem 8 1).imp ((mem 9 1).imp ((stepValue 3 8 9 10).imp
    ((edge 7 8 11).imp ((edge 7 9 12).imp ((edge 7 10 13).imp
      ((stepValue 4 11 12 14).imp (Formula.equal 13 14)))))))
  let scaleBody : Formula 14 := (mem 8 0).imp ((mem 9 1).imp ((stepValue 5 8 9 10).imp
    ((edge 7 9 11).imp ((edge 7 10 12).imp ((stepValue 6 8 11 13).imp (Formula.equal 12 13))))))
  let addLaw : Formula 8 := .all (.all (.all (.all (.all (.all (.all addBody))))))
  let scaleLaw : Formula 8 := .all (.all (.all (.all (.all (.all scaleBody)))))
  rename ![scalars, inputs, outputs, inputAdd, outputAdd, inputAction, outputAction, map]
    ((mapsTo 7 1 2).conj (addLaw.conj scaleLaw))

theorem realize_linearBetween {n : ℕ} (v : Fin n → M)
    (scalars inputs outputs inputAdd outputAdd inputAction outputAction map : Fin n) :
    Realize E v (linearBetween scalars inputs outputs inputAdd outputAdd inputAction outputAction map) ↔
      LinearBetween E (v scalars) (v inputs) (v outputs) (v inputAdd) (v outputAdd)
        (v inputAction) (v outputAction) (v map) := by
  simp [linearBetween, LinearBetween, Realize, realize_mapsTo, realize_stepValue, realize_edge,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- The constructed weighted block map is linear under the explicit
reordering-invariance hypothesis. -/
theorem weightedBlockMap_is_linear (model : Models E ZF)
    {w domain indices blocks scalars scalarSquare add mul zero one weights inputs outputs inputSquare outputSquare
      inputAdd outputAdd inputZero outputZero inputProduct outputProduct inputAction outputAction map : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars scalarSquare add mul zero one)
    (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (inputGroup : GroupTable E inputs inputSquare inputAdd inputZero)
    (outputGroup : GroupTable E outputs outputSquare outputAdd outputZero)
    (inputAddSpec : PointwiseSpec E domain scalars inputs add inputAdd)
    (outputAddSpec : PointwiseSpec E indices scalars outputs add outputAdd)
    (inputActionSpec : ActionSpec E domain scalars inputs mul inputAction)
    (outputActionSpec : ActionSpec E indices scalars outputs mul outputAction)
    (inputCart : Realize E ![inputProduct, scalars, inputs] (cartesian 0 1 2))
    (outputCart : Realize E ![outputProduct, scalars, outputs] (cartesian 0 1 2))
    (inputActionMap : Realize E ![inputAction, inputProduct, inputs] (mapsTo 0 1 2))
    (outputActionMap : Realize E ![outputAction, outputProduct, outputs] (mapsTo 0 1 2))
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (mapSpec : Realize E ![map, inputs, outputs] (mapsTo 0 1 2))
    (mapEdges : ∀ source result, EdgeSpec E map source result →
      WeightedOutput E w scalars add zero domain indices blocks weights mul source result)
    (invariant : ∀ x y u v, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x u → WordFold E w scalars add scalars zero y v → u = v) :
    LinearBetween E scalars inputs outputs inputAdd outputAdd inputAction outputAction map := by
  have outputMem (source result : M) (hs : E source inputs) (edge : EdgeSpec E map source result) : E result outputs :=
    ((realize_mapsTo E ![map, inputs, outputs] 0 1 2).mp mapSpec).2 source result hs edge
  have stepMem {left right product op result : M}
      (cart : Realize E ![product, left, right] (cartesian 0 1 2))
      (maps : Realize E ![op, product, right] (mapsTo 0 1 2))
      {x y : M} (hx : E x left) (hy : E y right) (step : StepValue E op x y result) : E result right := by
    obtain ⟨pair, spec, edge⟩ := step
    have inProduct := ((realize_cartesian E ![product, left, right] 0 1 2).mp cart pair).mpr ⟨x, y, hx, hy, spec⟩
    exact ((realize_mapsTo E ![op, product, right] 0 1 2).mp maps).2 pair result inProduct edge
  have inputAddCart : Realize E ![inputSquare, inputs, inputs] (cartesian 0 1 2) :=
    (realize_cartesian E ![inputSquare, inputs, inputs] 0 1 2).mpr
      ((realize_cartesian E ![inputSquare, inputs] 0 1 1).mp inputGroup.2.1)
  have outputAddCart : Realize E ![outputSquare, outputs, outputs] (cartesian 0 1 2) :=
    (realize_cartesian E ![outputSquare, outputs, outputs] 0 1 2).mpr
      ((realize_cartesian E ![outputSquare, outputs] 0 1 1).mp outputGroup.2.1)
  refine ⟨mapSpec, ?_, ?_⟩
  · intro f g fg pf pg pfg sum hf hg fgStep fEdge gEdge fgEdge sumStep
    have hfg := stepMem inputAddCart inputGroup.2.2.1 hf hg fgStep
    have hpf := outputMem f pf hf fEdge
    have hpg := outputMem g pg hg gEdge
    have hpfg := outputMem fg pfg hfg fgEdge
    have hsum := stepMem outputAddCart outputGroup.2.2.1 hpf hpg sumStep
    exact weightedOutput_preserves_add E model omegaSpec field weightsMap inputAddSpec outputAddSpec
      hf hg hfg hpf hpg hpfg hsum fgStep sumStep blocksGraph (mapEdges f pf fEdge)
      (mapEdges g pg gEdge) (mapEdges fg pfg fgEdge) invariant
  · intro scalar f sf pf ps scaled hScalar hf sfStep fEdge sfEdge scaledStep
    have hsf := stepMem inputCart inputActionMap hScalar hf sfStep
    have hpf := outputMem f pf hf fEdge
    have hps := outputMem sf ps hsf sfEdge
    have hscaled := stepMem outputCart outputActionMap hScalar hpf scaledStep
    exact weightedOutput_preserves_smul E model omegaSpec field hScalar weightsMap inputActionSpec outputActionSpec
      hf hsf hpf hps hscaled sfStep scaledStep blocksGraph (mapEdges f pf fEdge) (mapEdges sf ps sfEdge) invariant







end OAI.PartitionConsistency.InternalWeightedBlockAdditivity

end

/- InternalBasisCoordinateIsomorphism · Frederico Cançado, CC BY 4.0. -/
section

/-! The basis coefficient bijection is linear for pointwise finite-support operations. -/

namespace OAI.PartitionConsistency.InternalBasisCoordinateIsomorphism

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalFunctionVectorSpace InternalLinearBasis InternalBasisCoordinates
open InternalBasisCoordinateAddition InternalBasisCoordinateScaling InternalFiniteCoefficientRealization
open InternalPointwiseLaws InternalPointwiseOperations InternalScalarActionLaws InternalWeightedBlockAdditivity
open InternalWordFold

variable {M : Type*} (E : M → M → Prop)

private theorem step_unique (model : Models E ZF) {carrier square op a b x y : M}
    (cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2))
    (maps : Realize E ![op, square, carrier] (mapsTo 0 1 2))
    (ha : E a carrier) (hb : E b carrier)
    (hx : StepValue E op a b x) (hy : StepValue E op a b y) : x = y := by
  obtain ⟨p, pp, ep⟩ := hx
  obtain ⟨q, qp, eq⟩ := hy
  have same := orderedPair_unique E model qp pp
  subst q
  have pin := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart p).mpr ⟨a, b, ha, hb, pp⟩
  have on := ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp maps).1
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![op, square] 0 1).mp on).2 p pin
  exact (unique x ep).trans (unique y eq).symm

private theorem function_eq_of_values (model : Models E ZF) {domain f g : M}
    (fOn : Realize E ![f, domain] (functionOn 0 1)) (gOn : Realize E ![g, domain] (functionOn 0 1))
    (same : ∀ x a b, E x domain → EdgeSpec E f x a → EdgeSpec E g x b → a = b) : f = g := by
  apply graph_eq_of_edges E model fOn gOn
  intro x y
  constructor <;> intro edge
  · obtain ⟨pair, hp, p⟩ := edge
    obtain ⟨x', hx, z, q⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fOn).1 pair hp
    have xx := (orderedPair_injective E p q).1
    have xIn : E x domain := xx.symm ▸ hx
    obtain ⟨b, gb, _⟩ := ((realize_functionOn E ![g, domain] 0 1).mp gOn).2 x xIn
    have eq := same x y b xIn ⟨pair, hp, p⟩ gb
    exact eq.symm ▸ gb
  · obtain ⟨pair, hp, p⟩ := edge
    obtain ⟨x', hx, z, q⟩ := ((realize_functionOn E ![g, domain] 0 1).mp gOn).1 pair hp
    have xx := (orderedPair_injective E p q).1
    have xIn : E x domain := xx.symm ▸ hx
    obtain ⟨a, fa, _⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fOn).2 x xIn
    have eq := same x a y xIn fa ⟨pair, hp, p⟩
    exact eq ▸ fa

/-- The canonical basis-coefficient bijection is a linear map into any
pointwise finite-support presentation on the same basis. -/
theorem basisCoefficientMap_linear (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace finiteAdd finiteAction coefficientMap : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ f, E f finiteSpace ↔ Realize E ![f, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero f support)
    (finiteAddSpec : PointwiseSpec E basis scalars finiteSpace scalarAdd finiteAdd)
    (finiteActionSpec : ActionSpec E basis scalars finiteSpace scalarMul finiteAction)
    (coeffMaps : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g) :
    LinearBetween E scalars vectors finiteSpace add finiteAdd action finiteAction coefficientMap := by
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have coeffMap := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMaps
  have graphMap (v g : M) (edge : EdgeSpec E coefficientMap v g) :
      Realize E ![g, basis, scalars] (mapsTo 0 1 2) := by
    have vIn := ((coeffSpec v g).mp edge).1
    exact ((finiteSpec g).mp (coeffMap.2 v g vIn edge)).1
  have graphOn (v g : M) (edge : EdgeSpec E coefficientMap v g) : Realize E ![g, basis] (functionOn 0 1) :=
    ((realize_mapsTo E ![g, basis, scalars] 0 1 2).mp (graphMap v g edge)).1
  have values (v g x : M) (edge : EdgeSpec E coefficientMap v g) (hx : E x basis) :
      ∃ a, EdgeSpec E g x a ∧ E a scalars := by
    obtain ⟨a, ea, _⟩ := ((realize_functionOn E ![g, basis] 0 1).mp (graphOn v g edge)).2 x hx
    exact ⟨a, ea, ((realize_mapsTo E ![g, basis, scalars] 0 1 2).mp (graphMap v g edge)).2 x a hx ea⟩
  refine ⟨coeffMaps, ?_, ?_⟩
  · intro x y z gx gy gz sum hx hy vectorSum ex ey ez finiteSum
    have gxIn := coeffMap.2 x gx hx ex
    have gyIn := coeffMap.2 y gy hy ey
    have sumOn := ((finiteAddSpec.2 gx gy sum gxIn gyIn).mp finiteSum).1
    apply function_eq_of_values E model (graphOn z gz ez) sumOn
    intro b c d hb ec ed
    obtain ⟨a, ea, ha⟩ := values x gx b ex hb
    obtain ⟨a', ea', ha'⟩ := values y gy b ey hb
    have lhs := basisCoefficientGraph_add E model omegaSpec field space setup basisSpec
      ((coeffSpec x gx).mp ex).2 ((coeffSpec y gy).mp ey).2 ((coeffSpec z gz).mp ez).2 vectorSum hb ea ea' ec
    have rhs := pointwise_value E finiteAddSpec gxIn gyIn finiteSum hb ea ea' ed
    exact step_unique E model scalarCart field.scalarLaws.addGroup.2.2.1 ha ha' lhs rhs
  · intro scalar x sx gx gs scaled hs hx vectorScale ex es finiteScale
    have gxIn := coeffMap.2 x gx hx ex
    have scaledOn := ((finiteActionSpec.2 scalar gx scaled hs gxIn).mp finiteScale).1
    apply function_eq_of_values E model (graphOn sx gs es) scaledOn
    intro b c d hb ec ed
    obtain ⟨a, ea, ha⟩ := values x gx b ex hb
    have lhs := basisCoefficientGraph_scale E model omegaSpec field space setup basisSpec hs hb
      ((coeffSpec x gx).mp ex).2 ((coeffSpec sx gs).mp es).2 vectorScale ea ec
    have rhs := action_value E finiteActionSpec hs gxIn finiteScale hb ea ed
    exact step_unique E model scalarCart field.scalarLaws.mulMap hs ha lhs rhs

private theorem step_mem {left right product carrier op a b result : M}
    (cart : Realize E ![product, left, right] (cartesian 0 1 2))
    (maps : Realize E ![op, product, carrier] (mapsTo 0 1 2))
    (ha : E a left) (hb : E b right) (step : StepValue E op a b result) : E result carrier := by
  obtain ⟨p, pair, edge⟩ := step
  exact ((realize_mapsTo E ![op, product, carrier] 0 1 2).mp maps).2 p result
    (((realize_cartesian E ![product, left, right] 0 1 2).mp cart p).mpr ⟨a, b, ha, hb, pair⟩) edge

/-- The inverse of a bijective internal linear map is linear. -/
theorem linearInverse_of_bijection (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one x xSquare xAdd xZero xProduct xAction
      y yAdd yAction f : M}
    (xSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one x xSquare xAdd xZero xProduct xAction)
    (linear : LinearBetween E scalars x y xAdd yAdd xAction yAction f)
    (inject : Realize E ![f, x, y] (injection 0 1 2))
    (surject : Realize E ![f, x, y] (surjection 0 1 2)) :
    ∃ inverse, Realize E ![inverse, y, x] (injection 0 1 2) ∧
      Realize E ![inverse, y, x] (surjection 0 1 2) ∧
      LinearBetween E scalars y x yAdd xAdd yAction xAction inverse ∧
      ∀ a b, EdgeSpec E inverse a b ↔ E a y ∧ E b x ∧ EdgeSpec E f b a := by
  obtain ⟨inverse, invInj, invSurj, inverseSpec⟩ := exists_inverse_bijection E model inject surject
  have invMaps := ((realize_injection E ![inverse, y, x] 0 1 2).mp invInj).1
  have fInj := (realize_injection E ![f, x, y] 0 1 2).mp inject
  have fOn := ((realize_mapsTo E ![f, x, y] 0 1 2).mp fInj.1).1
  have xAddCart : Realize E ![xSquare, x, x] (cartesian 0 1 2) :=
    (realize_cartesian E ![xSquare, x, x] 0 1 2).mpr
      ((realize_cartesian E ![xSquare, x] 0 1 1).mp xSpace.additiveGroup.2.1)
  have invLinear : LinearBetween E scalars y x yAdd xAdd yAction xAction inverse := by
    refine ⟨invMaps, ?_, ?_⟩
    · intro a b ab ua ub uab sum ha hb step ea eb eab xSum
      have uaIn := ((inverseSpec a ua).mp ea).2.1
      have ubIn := ((inverseSpec b ub).mp eb).2.1
      have uabIn := ((inverseSpec ab uab).mp eab).2.1
      have sumIn := step_mem E xAddCart xSpace.additiveGroup.2.2.1 uaIn ubIn xSum
      obtain ⟨out, fSum, _⟩ := ((realize_functionOn E ![f, x] 0 1).mp fOn).2 sum sumIn
      have outEq := linear.2.1 ua ub sum a b out ab uaIn ubIn xSum
        ((inverseSpec a ua).mp ea).2.2 ((inverseSpec b ub).mp eb).2.2 fSum step
      have fSum' : EdgeSpec E f sum ab := outEq ▸ fSum
      exact fInj.2 uab sum ab uabIn sumIn ((inverseSpec ab uab).mp eab).2.2 fSum'
    · intro scalar a sa ua usa scaled hs ha step ea esa xScale
      have uaIn := ((inverseSpec a ua).mp ea).2.1
      have usaIn := ((inverseSpec sa usa).mp esa).2.1
      have scaledIn := step_mem E xSpace.productCart xSpace.actionMap hs uaIn xScale
      obtain ⟨out, fScaled, _⟩ := ((realize_functionOn E ![f, x] 0 1).mp fOn).2 scaled scaledIn
      have outEq := linear.2.2 scalar ua scaled a out sa hs uaIn xScale
        ((inverseSpec a ua).mp ea).2.2 fScaled step
      have fScaled' : EdgeSpec E f scaled sa := outEq ▸ fScaled
      exact fInj.2 usa scaled sa usaIn scaledIn ((inverseSpec sa usa).mp esa).2.2 fScaled'
  exact ⟨inverse, invInj, invSurj, invLinear, inverseSpec⟩

/-- An encoded basis gives an internal linear isomorphism from the vector
space to its pointwise finite-support coordinate space. -/
theorem exists_basisCoordinateLinearIsomorphism (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace finiteAdd finiteAction : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ f, E f finiteSpace ↔ Realize E ![f, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero f support)
    (finiteAddSpec : PointwiseSpec E basis scalars finiteSpace scalarAdd finiteAdd)
    (finiteActionSpec : ActionSpec E basis scalars finiteSpace scalarMul finiteAction) :
    ∃ coordinate inverse,
      Realize E ![coordinate, vectors, finiteSpace] (injection 0 1 2) ∧
      Realize E ![coordinate, vectors, finiteSpace] (surjection 0 1 2) ∧
      Realize E ![inverse, finiteSpace, vectors] (injection 0 1 2) ∧
      Realize E ![inverse, finiteSpace, vectors] (surjection 0 1 2) ∧
      LinearBetween E scalars vectors finiteSpace add finiteAdd action finiteAction coordinate ∧
      LinearBetween E scalars finiteSpace vectors finiteAdd add finiteAction action inverse ∧
      (∀ vector graph, EdgeSpec E coordinate vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      ∀ graph vector, EdgeSpec E inverse graph vector ↔ E graph finiteSpace ∧ E vector vectors ∧
        EdgeSpec E coordinate vector graph := by
  obtain ⟨otherSpace, coordinate, otherSpec, inject, surject, coeffSpec⟩ :=
    exists_basisCoefficientBijection E model omegaSpec field space setup basisSpec
  have same : otherSpace = finiteSpace := model_extensionality E model fun f => (otherSpec f).trans (finiteSpec f).symm
  subst otherSpace
  have map := ((realize_injection E ![coordinate, vectors, finiteSpace] 0 1 2).mp inject).1
  have linear := basisCoefficientMap_linear E model omegaSpec field space setup basisSpec finiteSpec
    finiteAddSpec finiteActionSpec map coeffSpec
  obtain ⟨inverse, inverseInj, inverseSurj, inverseLinear, inverseSpec⟩ :=
    linearInverse_of_bijection E model space linear inject surject
  exact ⟨coordinate, inverse, inject, surject, inverseInj, inverseSurj, linear, inverseLinear, coeffSpec, inverseSpec⟩

/-- Composition of linear maps between internal vector spaces is linear. -/
theorem linearBetween_compose (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one x xAdd xAction
      y ySquare yAdd yZero yProduct yAction z zAdd zAction f g : M}
    (middle : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one y ySquare yAdd yZero yProduct yAction)
    (first : LinearBetween E scalars x y xAdd yAdd xAction yAction f)
    (second : LinearBetween E scalars y z yAdd zAdd yAction zAction g) :
    ∃ composite, LinearBetween E scalars x z xAdd zAdd xAction zAction composite ∧
      ∀ a c, EdgeSpec E composite a c ↔ E a x ∧ ∃ b, EdgeSpec E f a b ∧ EdgeSpec E g b c := by
  obtain ⟨composite, maps, edges⟩ := exists_composition E model first.1 second.1
  have fm := (realize_mapsTo E ![f, x, y] 0 1 2).mp first.1
  have yCart : Realize E ![ySquare, y, y] (cartesian 0 1 2) :=
    (realize_cartesian E ![ySquare, y, y] 0 1 2).mpr
      ((realize_cartesian E ![ySquare, y] 0 1 1).mp middle.additiveGroup.2.1)
  refine ⟨composite, ⟨maps, ?_, ?_⟩, edges⟩
  · intro a b ab za zb zab zsum ha hb xSum ea eb eab zSum
    obtain ⟨_, ya, fa, ga⟩ := (edges a za).mp ea
    obtain ⟨_, yb, fb, gb⟩ := (edges b zb).mp eb
    obtain ⟨hab, yab, fab, gab⟩ := (edges ab zab).mp eab
    have yaIn := fm.2 a ya ha fa
    have ybIn := fm.2 b yb hb fb
    obtain ⟨ysum, ⟨_, ySum⟩, _⟩ := existsUnique_stepValue E model yCart middle.additiveGroup.2.2.1 yaIn ybIn
    have eqY := first.2.1 a b ab ya yb yab ysum ha hb xSum fa fb fab ySum
    subst yab
    exact second.2.1 ya yb ysum za zb zab zsum yaIn ybIn ySum ga gb gab zSum
  · intro scalar a sa za zsa zscaled hs ha xScale ea esa zScale
    obtain ⟨_, ya, fa, ga⟩ := (edges a za).mp ea
    obtain ⟨_, ysa, fsa, gsa⟩ := (edges sa zsa).mp esa
    have yaIn := fm.2 a ya ha fa
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model scalar ya
    have pairIn := ((realize_cartesian E ![yProduct, scalars, y] 0 1 2).mp middle.productCart pair).mpr
      ⟨scalar, ya, hs, yaIn, pairSpec⟩
    have actionOn := ((realize_mapsTo E ![yAction, yProduct, y] 0 1 2).mp middle.actionMap).1
    obtain ⟨yscaled, actionEdge, _⟩ := ((realize_functionOn E ![yAction, yProduct] 0 1).mp actionOn).2 pair pairIn
    have yScale : StepValue E yAction scalar ya yscaled := ⟨pair, pairSpec, actionEdge⟩
    have eqY := first.2.2 scalar a sa ya ysa yscaled hs ha xScale fa fsa yScale
    subst ysa
    exact second.2.2 scalar ya yscaled za zsa zscaled hs yaIn yScale ga gsa zScale






end OAI.PartitionConsistency.InternalBasisCoordinateIsomorphism

end

/- InternalSubspaceRetraction · Frederico Cançado, CC BY 4.0. -/
section

/-! An extension of the subspace identity yields a linear retraction. -/

namespace OAI.PartitionConsistency.InternalSubspaceRetraction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalSubspaceCosets
open InternalProjectionLinearity InternalWeightedBlockAdditivity InternalIdentityLinear InternalBasisCoordinateIsomorphism

variable {M : Type*} (E : M → M → Prop)

private theorem step_deterministic (model : Models E ZF) {op domain a b x y : M}
    (on : Realize E ![op, domain] (functionOn 0 1))
    (left : StepValue E op a b x) (right : StepValue E op a b y) : x = y := by
  obtain ⟨p, pair, ex⟩ := left
  obtain ⟨q, pair', ey⟩ := right
  have pq := orderedPair_unique E model pair' pair
  subst q
  have hp := edge_mem_domain E on ex
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![op, domain] 0 1).mp on).2 p hp
  exact (unique x ex).trans (unique y ey).symm

/-- If every linear map from the chosen subspace to its inherited vector
space extends to the ambient space, the subspace is a linear retract. -/
theorem subspace_retraction_of_extension (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction subspace
      subSquare subAdd subProduct subAction : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (sub : SubspaceClosure E scalars source sourceAdd sourceZero sourceAction subspace)
    (subSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      subspace subSquare subAdd sourceZero subProduct subAction)
    (addForward : ∀ x y z, StepValue E subAdd x y z → StepValue E sourceAdd x y z)
    (addBack : ∀ x y z, E x subspace → E y subspace → StepValue E sourceAdd x y z → StepValue E subAdd x y z)
    (actionForward : ∀ scalar x y, StepValue E subAction scalar x y → StepValue E sourceAction scalar x y)
    (actionBack : ∀ scalar x y, E scalar scalars → E x subspace → StepValue E sourceAction scalar x y → StepValue E subAction scalar x y)
    (extend : ∀ hom, LinearBetween E scalars subspace subspace sourceAdd subAdd sourceAction subAction hom →
      ∃ extension, LinearBetween E scalars source subspace sourceAdd subAdd sourceAction subAction extension ∧
        ∀ x y, E x subspace → EdgeSpec E hom x y → EdgeSpec E extension x y) :
    ∃ operator, LinearMapSpec E scalars source sourceAdd sourceAction operator ∧
      (∀ x y, E x source → EdgeSpec E operator x y → E y subspace) ∧
      ∀ x, E x subspace → EdgeSpec E operator x x := by
  obtain ⟨identity, identityLinear, identitySpec⟩ := exists_identityLinearMap E model subSpace
  have identityBetween : LinearBetween E scalars subspace subspace sourceAdd subAdd sourceAction subAction identity := by
    refine ⟨identityLinear.1, ?_, ?_⟩
    · intro x y z px py pz sum hx hy step ex ey ez targetStep
      exact identityLinear.2.1 x y z px py pz sum hx hy (addBack x y z hx hy step) ex ey ez targetStep
    · intro a x z px pz scaled ha hx step ex ez targetStep
      exact identityLinear.2.2 a x z px pz scaled ha hx (actionBack a x z ha hx step) ex ez targetStep
  obtain ⟨retraction, retractionLinear, retractionSpec⟩ := extend identity identityBetween
  have idInfo := (realize_mapsTo E ![identity, subspace, subspace] 0 1 2).mp identityLinear.1
  have inclusionMap : Realize E ![identity, subspace, source] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![identity, subspace, source] 0 1 2).mpr
      ⟨idInfo.1, fun x y hx edge => sub.subset y (idInfo.2 x y hx edge)⟩
  have inclusionLinear : LinearBetween E scalars subspace source subAdd sourceAdd subAction sourceAction identity := by
    refine ⟨inclusionMap, ?_, ?_⟩
    · intro x y z px py pz sum hx hy step ex ey ez targetStep
      have ex' := ((identitySpec x px).mp ex).2
      have ey' := ((identitySpec y py).mp ey).2
      have ez' := ((identitySpec z pz).mp ez).2
      subst px; subst py; subst pz
      exact step_deterministic E model
        ((realize_mapsTo E ![sourceAdd, sourceSquare, source] 0 1 2).mp space.additiveGroup.2.2.1).1
        (addForward x y z step) targetStep
    · intro a x z px pz scaled ha hx step ex ez targetStep
      have ex' := ((identitySpec x px).mp ex).2
      have ez' := ((identitySpec z pz).mp ez).2
      subst px; subst pz
      exact step_deterministic E model
        ((realize_mapsTo E ![sourceAction, sourceProduct, source] 0 1 2).mp space.actionMap).1
        (actionForward a x z step) targetStep
  obtain ⟨operator, operatorBetween, operatorSpec⟩ :=
    linearBetween_compose E model subSpace retractionLinear inclusionLinear
  have operatorLinear : LinearMapSpec E scalars source sourceAdd sourceAction operator := operatorBetween
  refine ⟨operator, operatorLinear, ?_, ?_⟩
  · intro x y _ edge
    obtain ⟨_, k, rEdge, idEdge⟩ := (operatorSpec x y).mp edge
    have rInfo := (realize_mapsTo E ![retraction, source, subspace] 0 1 2).mp retractionLinear.1
    have kIn := rInfo.2 x k ((operatorSpec x y).mp edge).1 rEdge
    exact ((identitySpec k y).mp idEdge).2 ▸ kIn
  · intro x hx
    have idEdge := (identitySpec x x).mpr ⟨hx, rfl⟩
    have rEdge := retractionSpec x x hx idEdge
    exact (operatorSpec x x).mpr ⟨sub.subset x hx, x, rEdge, idEdge⟩

end OAI.PartitionConsistency.InternalSubspaceRetraction

end

/- InternalSubspaceRetractTransport · Frederico Cançado, CC BY 4.0. -/
section

/-! Transport an extension property across a linear retract. -/

namespace OAI.PartitionConsistency.InternalSubspaceRetractTransport

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalSubspaceCosets InternalProjectionLinearity
open InternalWeightedBlockAdditivity InternalBasisCoordinateIsomorphism InternalSubspaceRetraction

variable {M : Type*} (E : M → M → Prop)

/-- If the inherited subspace is a linear retract of a space with the
relevant extension property, it is a linear retract of the ambient space. -/
theorem subspace_retraction_of_split_extension (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction subspace
      subSquare subAdd subProduct subAction
      larger largerSquare largerAdd largerZero largerProduct largerAction embed retract : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (sub : SubspaceClosure E scalars source sourceAdd sourceZero sourceAction subspace)
    (subSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      subspace subSquare subAdd sourceZero subProduct subAction)
    (addForward : ∀ x y z, StepValue E subAdd x y z → StepValue E sourceAdd x y z)
    (addBack : ∀ x y z, E x subspace → E y subspace → StepValue E sourceAdd x y z → StepValue E subAdd x y z)
    (actionForward : ∀ scalar x y, StepValue E subAction scalar x y → StepValue E sourceAction scalar x y)
    (actionBack : ∀ scalar x y, E scalar scalars → E x subspace → StepValue E sourceAction scalar x y → StepValue E subAction scalar x y)
    (largerSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      larger largerSquare largerAdd largerZero largerProduct largerAction)
    (embedLinear : LinearBetween E scalars subspace larger subAdd largerAdd subAction largerAction embed)
    (retractLinear : LinearBetween E scalars larger subspace largerAdd subAdd largerAction subAction retract)
    (retraction : ∀ x y z, E x subspace → EdgeSpec E embed x y → EdgeSpec E retract y z → z = x)
    (largerExtends : ∀ hom, LinearBetween E scalars subspace larger sourceAdd largerAdd sourceAction largerAction hom →
      ∃ extension, LinearBetween E scalars source larger sourceAdd largerAdd sourceAction largerAction extension ∧
        ∀ x y, E x subspace → EdgeSpec E hom x y → EdgeSpec E extension x y) :
    ∃ operator, LinearMapSpec E scalars source sourceAdd sourceAction operator ∧
      (∀ x y, E x source → EdgeSpec E operator x y → E y subspace) ∧
      ∀ x, E x subspace → EdgeSpec E operator x x := by
  apply subspace_retraction_of_extension E model space sub subSpace addForward addBack actionForward actionBack
  intro hom homLinear
  obtain ⟨intoLarger, intoLinear, intoSpec⟩ := linearBetween_compose E model subSpace homLinear embedLinear
  obtain ⟨extended, extendedLinear, agrees⟩ := largerExtends intoLarger intoLinear
  obtain ⟨result, resultLinear, resultSpec⟩ := linearBetween_compose E model largerSpace extendedLinear retractLinear
  refine ⟨result, resultLinear, ?_⟩
  intro x y hx edge
  have homInfo := (realize_mapsTo E ![hom, subspace, subspace] 0 1 2).mp homLinear.1
  have hy := homInfo.2 x y hx edge
  have embedInfo := (realize_mapsTo E ![embed, subspace, larger] 0 1 2).mp embedLinear.1
  obtain ⟨z, ez, _⟩ := ((realize_functionOn E ![embed, subspace] 0 1).mp embedInfo.1).2 y hy
  have hz := embedInfo.2 y z hy ez
  have original := (intoSpec x z).mpr ⟨hx, y, edge, ez⟩
  have extendedEdge := agrees x z hx original
  have retractInfo := (realize_mapsTo E ![retract, larger, subspace] 0 1 2).mp retractLinear.1
  obtain ⟨other, eo, _⟩ := ((realize_functionOn E ![retract, larger] 0 1).mp retractInfo.1).2 z hz
  have eq := retraction y z other hy ez eo
  subst other
  exact (resultSpec x y).mpr ⟨sub.subset x hx, z, extendedEdge, eo⟩

end OAI.PartitionConsistency.InternalSubspaceRetractTransport

end

/- InternalUniformCoordinateVectors · Frederico Cançado, CC BY 4.0. -/
section

/-! A uniform internal family of arbitrary single-coordinate vectors. -/

namespace OAI.PartitionConsistency.InternalUniformCoordinateVectors

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFunctionSpaces InternalFiniteRanges InternalPointwiseOperations InternalSetOperations
open InternalWordFold

variable {M : Type*} (E : M → M → Prop)

def coordinateValue : Formula 5 :=
  ((Formula.equal 3 0).conj (Formula.equal 4 2)).disj
    (((Formula.equal 3 0).neg).conj (Formula.equal 4 1))

private theorem realize_coordinateValue (index zero value x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![index, zero, value] x) y) coordinateValue ↔
      (x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero) := by
  simp only [coordinateValue, Realize]
  rfl

/-- Construct one single-coordinate function, allowing its value to be zero. -/
theorem exists_singleCoordinate (model : Models E ZF) {domain values zero value index : M}
    (zeroIn : E zero values) (valueIn : E value values) (_indexIn : E index domain) :
    ∃ vector, Realize E ![vector, domain, values] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
        ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero))) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero vector support := by
  classical
  have total (x : M) (_ : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![index, zero, value] x) y) coordinateValue := by
    by_cases eq : x = index
    · exact ⟨value, (realize_coordinateValue E index zero value x value).mpr (.inl ⟨eq, rfl⟩),
        fun y hy => ((realize_coordinateValue E index zero value x y).mp hy).elim And.right
          (fun h => (h.1 eq).elim)⟩
    · exact ⟨zero, (realize_coordinateValue E index zero value x zero).mpr (.inr ⟨eq, rfl⟩),
        fun y hy => ((realize_coordinateValue E index zero value x y).mp hy).elim
          (fun h => (eq h.1).elim) And.right⟩
  obtain ⟨vector, graph, edges⟩ := exists_functionGraph E model coordinateValue ![index, zero, value] domain total
  have vectorValues (x y : M) : EdgeSpec E vector x y ↔ E x domain ∧
      ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero)) :=
    (realize_edge E ![vector, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_coordinateValue E index zero value x y))
  have maps : Realize E ![vector, domain, values] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![vector, domain, values] 0 1 2).mpr ⟨graph, fun x y _ h => by
      rcases ((vectorValues x y).mp h).2 with h | h
      · exact h.2.symm ▸ valueIn
      · exact h.2.symm ▸ zeroIn⟩
  obtain ⟨empty, he⟩ := model emptySet IsZFAxiom.emptySet
  have emptySpec := (realize_empty E _ 0).mp he
  obtain ⟨singleton, singletonSpec⟩ := exists_adjoin E model empty index
  have finiteSingleton : Realize E ![singleton] finiteFormula :=
    adjoin_is_finite E model (empty_is_finite E model emptySpec) (emptySpec index) singletonSpec
  obtain ⟨support, supportSpec⟩ := InternalVectorSupports.exists_vectorSupport E model vector zero domain
  have finite : Realize E ![support] finiteFormula := by
    apply finite_of_subset E model finiteSingleton
    intro x hx
    obtain ⟨_, y, edge, nonzero⟩ := (supportSpec x).mp hx
    rcases ((vectorValues x y).mp edge).2 with ⟨eq, _⟩ | ⟨_, eq⟩
    · exact (singletonSpec x).mpr (.inr eq)
    · exact (nonzero eq).elim
  exact ⟨vector, maps, vectorValues, support, finite, supportSpec⟩

def coordinatePair : Formula 4 :=
  .ex (.ex ((orderedPair 2 4 5).conj ((functionOn 3 0).conj
    (.all (.all ((edge 3 6 7).iff ((Formula.mem 6 0).conj
      (rename ![4, 1, 5, 6, 7] coordinateValue))))))))

private theorem realize_coordinatePair (domain zero pair vector : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, zero] pair) vector) coordinatePair ↔
      ∃ index value, OrderedPairSpec E pair index value ∧ Realize E ![vector, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
          ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero)) := by
  simp [coordinatePair, coordinateValue, Realize, realize_orderedPair, realize_functionOn, realize_edge,
    Fin.snoc, Fin.castLT, Fin.castPred]
  constructor
  · rintro ⟨i, v, hp, hf, h⟩
    exact ⟨i, v, hp, hf, fun x y => ⟨(h x y).1, fun ⟨hx, hv⟩ => (h x y).2 hx hv⟩⟩
  · rintro ⟨i, v, hp, hf, h⟩
    exact ⟨i, v, hp, hf, fun x y => ⟨(h x y).mp, fun hx hv => (h x y).mpr ⟨hx, hv⟩⟩⟩

/-- One internal graph uniformly assigns the one-coordinate vector to every
index and value, including zero values. -/
theorem exists_uniformCoordinateVectors (model : Models E ZF)
    {domain values zero vectors : M}
    (zeroIn : E zero values)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, values] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) :
    ∃ product family,
      Realize E ![product, domain, values] (cartesian 0 1 2) ∧
      Realize E ![family, product, vectors] (mapsTo 0 1 2) ∧
      ∀ index value vector, E index domain → E value values →
        (StepValue E family index value vector ↔ Realize E ![vector, domain] (functionOn 0 1) ∧
          ∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
            ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero))) := by
  obtain ⟨product, productSpec⟩ := exists_cartesian E model domain values
  have total (pair : M) (hp : E pair product) :
      ∃! vector, Realize E (Fin.snoc (Fin.snoc ![domain, zero] pair) vector) coordinatePair := by
    obtain ⟨index, value, hi, hv, ordered⟩ :=
      ((realize_cartesian E ![product, domain, values] 0 1 2).mp productSpec pair).mp hp
    obtain ⟨vector, maps, edges, _, _, _⟩ := exists_singleCoordinate E model zeroIn hv hi
    have graph := ((realize_mapsTo E ![vector, domain, values] 0 1 2).mp maps).1
    refine ⟨vector, (realize_coordinatePair E domain zero pair vector).mpr ⟨index, value, ordered, graph, edges⟩, ?_⟩
    intro other otherSpec
    obtain ⟨index', value', ordered', otherGraph, otherEdges⟩ :=
      (realize_coordinatePair E domain zero pair other).mp otherSpec
    obtain ⟨eqI, eqV⟩ := orderedPair_injective E ordered' ordered
    subst index'
    subst value'
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherEdges x y).trans (edges x y).symm
  obtain ⟨family, familyGraph, familyEdges⟩ :=
    exists_functionGraph E model coordinatePair ![domain, zero] product total
  have spec (pair vector : M) : EdgeSpec E family pair vector ↔ E pair product ∧
      ∃ index value, OrderedPairSpec E pair index value ∧ Realize E ![vector, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
          ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero)) :=
    (realize_edge E ![family, pair, vector] 0 1 2).symm.trans
      ((familyEdges pair vector).trans (and_congr_right fun _ => realize_coordinatePair E domain zero pair vector))
  have familyMap : Realize E ![family, product, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![family, product, vectors] 0 1 2).mpr ⟨familyGraph, ?_⟩
    intro pair vector hp edge
    obtain ⟨index, value, hi, hv, ordered⟩ :=
      ((realize_cartesian E ![product, domain, values] 0 1 2).mp productSpec pair).mp hp
    obtain ⟨_, index', value', ordered', graph, edges⟩ := (spec pair vector).mp edge
    obtain ⟨eqI, eqV⟩ := orderedPair_injective E ordered' ordered
    subst index'
    subst value'
    obtain ⟨canonical, cm, ce, support, fs, ss⟩ := exists_singleCoordinate E model zeroIn hv hi
    have eq := graph_eq_of_edges E model graph
      ((realize_mapsTo E ![canonical, domain, values] 0 1 2).mp cm).1
      (fun x y => (edges x y).trans (ce x y).symm)
    subst vector
    exact (finite canonical).mpr ⟨cm, support, fs, ss⟩
  refine ⟨product, family, productSpec, familyMap, ?_⟩
  intro index value vector hi hv
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨_, index', value', ordered', graph, edges⟩ := (spec pair vector).mp edge
    obtain ⟨eqI, eqV⟩ := orderedPair_injective E ordered' ordered
    subst index'
    subst value'
    exact ⟨graph, edges⟩
  · rintro ⟨graph, edges⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model index value
    have hp := ((realize_cartesian E ![product, domain, values] 0 1 2).mp productSpec pair).mpr
      ⟨index, value, hi, hv, ordered⟩
    exact ⟨pair, ordered, (spec pair vector).mpr ⟨hp, index, value, ordered, graph, edges⟩⟩

end OAI.PartitionConsistency.InternalUniformCoordinateVectors

end

/- InternalHeterogeneousActions · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal scalar actions on finitely supported functions

A scalar operation acts coordinatewise. Replacement constructs the resulting
coefficient graph, and an absorbing zero keeps its support finite.
-/

namespace OAI.PartitionConsistency.InternalHeterogeneousActions

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalPointwiseOperations InternalFiniteRanges
open InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def scaleValue : Formula 5 :=
  .ex ((edge 0 3 5).conj (stepValue 2 1 5 4))

private theorem realize_scaleValue (f scalar op x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, scalar, op] x) y) scaleValue ↔
      ∃ a, EdgeSpec E f x a ∧ StepValue E op scalar a y := by
  simp only [scaleValue, Realize, realize_edge, realize_stepValue]
  rfl

def scalePair : Formula 4 :=
  .ex (.ex ((orderedPair 2 4 5).conj ((functionOn 3 0).conj
    (.all (.all ((edge 3 6 7).iff
      ((Formula.mem 6 0).conj (rename ![5, 4, 1, 6, 7] scaleValue))))))))

private theorem realize_scalePair (domain op pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, op] pair) result) scalePair ↔
      ∃ scalar f, OrderedPairSpec E pair scalar f ∧ Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ∃ a, EdgeSpec E f x a ∧ StepValue E op scalar a y := by
  simp [scalePair, scaleValue, Realize, realize_orderedPair, realize_functionOn, realize_edge,
    realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]
  constructor
  · rintro ⟨scalar, f, hp, hf, h⟩
    exact ⟨scalar, f, hp, hf, fun x y => ⟨(h x y).1, fun ⟨hx, a, ha, hb⟩ =>
      (h x y).2 hx a ha hb⟩⟩
  · rintro ⟨scalar, f, hp, hf, h⟩
    exact ⟨scalar, f, hp, hf, fun x y => ⟨(h x y).mp, fun hx a ha hb =>
      (h x y).mpr ⟨hx, a, ha, hb⟩⟩⟩

/-- A binary internal operation may have different input and output carriers. -/
theorem existsUnique_heterogeneousStepValue (model : Models E ZF)
    {product left right output op x a : M}
    (cart : Realize E ![product, left, right] (cartesian 0 1 2))
    (maps : Realize E ![op, product, output] (mapsTo 0 1 2))
    (hx : E x left) (ha : E a right) :
    ∃! result, E result output ∧ StepValue E op x a result := by
  obtain ⟨pair, specPair⟩ := orderedPair_exists E model x a
  have hPair : E pair product := ((realize_cartesian E ![product, left, right] 0 1 2).mp cart pair).mpr
    ⟨x, a, hx, ha, specPair⟩
  have opMap := (realize_mapsTo E ![op, product, output] 0 1 2).mp maps
  obtain ⟨result, hResult, resultUnique⟩ := ((realize_functionOn E ![op, product] 0 1).mp opMap.1).2 pair hPair
  refine ⟨result, ⟨opMap.2 pair result hPair hResult, pair, specPair, hResult⟩, ?_⟩
  intro other hOther
  obtain ⟨pair', specPair', edge⟩ := hOther.2
  have eq := orderedPair_unique E model specPair' specPair
  rw [eq] at edge
  exact resultUnique other edge

theorem exists_heterogeneousScaledFunction (model : Models E ZF)
    {domain scalarCarrier valueCarrier square op scalar f : M}
    (cart : Realize E ![square, scalarCarrier, valueCarrier] (cartesian 0 1 2))
    (operation : Realize E ![op, square, valueCarrier] (mapsTo 0 1 2))
    (scalarIn : E scalar scalarCarrier)
    (fm : Realize E ![f, domain, valueCarrier] (mapsTo 0 1 2)) :
    ∃ result, Realize E ![result, domain, valueCarrier] (mapsTo 0 1 2) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ∃ a, EdgeSpec E f x a ∧ StepValue E op scalar a y := by
  have fMap := (realize_mapsTo E ![f, domain, valueCarrier] 0 1 2).mp fm
  have fValues := ((realize_functionOn E ![f, domain] 0 1).mp fMap.1).2
  have opMap := (realize_mapsTo E ![op, square, valueCarrier] 0 1 2).mp operation
  have output (a y : M) (ha : E a valueCarrier) (h : StepValue E op scalar a y) : E y valueCarrier := by
    obtain ⟨pair, ordered, edge⟩ := h
    have hp := ((realize_cartesian E ![square, scalarCarrier, valueCarrier] 0 1 2).mp cart pair).mpr
      ⟨scalar, a, scalarIn, ha, ordered⟩
    exact opMap.2 pair y hp edge
  have total (x : M) (hx : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, scalar, op] x) y) scaleValue := by
    obtain ⟨a, fa, uniqueA⟩ := fValues x hx
    have ha := fMap.2 x a hx fa
    obtain ⟨y, ⟨_, step⟩, uniqueY⟩ := existsUnique_heterogeneousStepValue E model cart operation scalarIn ha
    refine ⟨y, (realize_scaleValue E f scalar op x y).mpr ⟨a, fa, step⟩, ?_⟩
    intro y' hy'
    obtain ⟨a', fa', step'⟩ := (realize_scaleValue E f scalar op x y').mp hy'
    have eq := uniqueA a' fa'
    subst a'
    exact uniqueY y' ⟨output a y' ha step', step'⟩
  obtain ⟨result, graph, edges⟩ := exists_functionGraph E model scaleValue ![f, scalar, op] domain total
  have valueSpec (x y : M) : EdgeSpec E result x y ↔ E x domain ∧
      ∃ a, EdgeSpec E f x a ∧ StepValue E op scalar a y :=
    (realize_edge E ![result, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_scaleValue E f scalar op x y))
  refine ⟨result, (realize_mapsTo E ![result, domain, valueCarrier] 0 1 2).mpr ⟨graph, ?_⟩, valueSpec⟩
  intro x y hx hy
  obtain ⟨_, a, fa, h⟩ := (valueSpec x y).mp hy
  exact output a y (fMap.2 x a hx fa) h


theorem heterogeneous_scaled_finiteSupport (model : Models E ZF)
    {domain scalarCarrier valueCarrier square op scalar zero f result support : M}
    (cart : Realize E ![square, scalarCarrier, valueCarrier] (cartesian 0 1 2))
    (operation : Realize E ![op, square, valueCarrier] (mapsTo 0 1 2))
    (scalarIn : E scalar scalarCarrier) (zeroIn : E zero valueCarrier)
    (absorbs : StepValue E op scalar zero zero)
    (rm : Realize E ![result, domain, valueCarrier] (mapsTo 0 1 2))
    (valueSpec : ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
      ∃ a, EdgeSpec E f x a ∧ StepValue E op scalar a y)
    (finite : Realize E ![support] finiteFormula) (supportSpec : SupportSpec E domain zero f support) :
    ∃ resultSupport, Realize E ![resultSupport] finiteFormula ∧
      SupportSpec E domain zero result resultSupport := by
  classical
  obtain ⟨r, hr⟩ := InternalVectorSupports.exists_vectorSupport E model result zero domain
  refine ⟨r, finite_of_subset E model finite ?_, hr⟩
  intro x hx
  obtain ⟨xd, y, ry, nonzero⟩ := (hr x).mp hx
  obtain ⟨_, a, fa, step⟩ := (valueSpec x y).mp ry
  have an : a ≠ zero := by
    intro eq
    subst a
    have yin := ((realize_mapsTo E ![result, domain, valueCarrier] 0 1 2).mp rm).2 x y xd ry
    obtain ⟨v, _, unique⟩ := existsUnique_heterogeneousStepValue E model cart operation scalarIn zeroIn
    exact nonzero ((unique y ⟨yin, step⟩).trans (unique zero ⟨zeroIn, absorbs⟩).symm)
  exact (supportSpec x).mpr ⟨xd, a, fa, an⟩


theorem exists_heterogeneousFiniteSupportAction (model : Models E ZF)
    {domain scalarCarrier valueCarrier zero scalarSquare scalarOp vectors : M}
    (zeroIn : E zero valueCarrier)
    (cart : Realize E ![scalarSquare, scalarCarrier, valueCarrier] (cartesian 0 1 2))
    (operation : Realize E ![scalarOp, scalarSquare, valueCarrier] (mapsTo 0 1 2))
    (absorbs : ∀ scalar, E scalar scalarCarrier → StepValue E scalarOp scalar zero zero)
    (finite : ∀ f, E f vectors ↔
      Realize E ![f, domain, valueCarrier] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) :
    ∃ product action,
      Realize E ![product, scalarCarrier, vectors] (cartesian 0 1 2) ∧
      Realize E ![action, product, vectors] (mapsTo 0 1 2) ∧
      ∀ scalar f result, E scalar scalarCarrier → E f vectors →
        (StepValue E action scalar f result ↔
          Realize E ![result, domain] (functionOn 0 1) ∧
          ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
            ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp scalar a y) := by
  obtain ⟨product, productSpec⟩ := exists_cartesian E model scalarCarrier vectors
  have total (pair : M) (hp : E pair product) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc ![domain, scalarOp] pair) result) scalePair := by
    obtain ⟨scalar, f, hs, hf, ordered⟩ :=
      ((realize_cartesian E ![product, scalarCarrier, vectors] 0 1 2).mp productSpec pair).mp hp
    obtain ⟨result, maps, edges⟩ := exists_heterogeneousScaledFunction E model cart operation hs ((finite f).mp hf).1
    have graph := ((realize_mapsTo E ![result, domain, valueCarrier] 0 1 2).mp maps).1
    refine ⟨result, (realize_scalePair E domain scalarOp pair result).mpr ⟨scalar, f, ordered, graph, edges⟩, ?_⟩
    intro other otherSpec
    obtain ⟨scalar', f', ordered', otherGraph, otherEdges⟩ :=
      (realize_scalePair E domain scalarOp pair other).mp otherSpec
    obtain ⟨eqS, eqF⟩ := orderedPair_injective E ordered' ordered
    subst scalar'
    subst f'
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherEdges x y).trans (edges x y).symm
  obtain ⟨action, actionGraph, actionEdges⟩ :=
    exists_functionGraph E model scalePair ![domain, scalarOp] product total
  have spec (pair result : M) : EdgeSpec E action pair result ↔ E pair product ∧
      ∃ scalar f, OrderedPairSpec E pair scalar f ∧ Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp scalar a y :=
    (realize_edge E ![action, pair, result] 0 1 2).symm.trans
      ((actionEdges pair result).trans (and_congr_right fun _ => realize_scalePair E domain scalarOp pair result))
  have actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![action, product, vectors] 0 1 2).mpr ⟨actionGraph, ?_⟩
    intro pair result hp edge
    obtain ⟨scalar, f, hs, hf, ordered⟩ :=
      ((realize_cartesian E ![product, scalarCarrier, vectors] 0 1 2).mp productSpec pair).mp hp
    obtain ⟨_, scalar', f', ordered', graph, valueSpec⟩ := (spec pair result).mp edge
    obtain ⟨eqS, eqF⟩ := orderedPair_injective E ordered' ordered
    subst scalar'
    subst f'
    obtain ⟨canonical, canonicalMap, canonicalValues⟩ :=
      exists_heterogeneousScaledFunction E model cart operation hs ((finite f).mp hf).1
    have eq := graph_eq_of_edges E model graph
      ((realize_mapsTo E ![canonical, domain, valueCarrier] 0 1 2).mp canonicalMap).1
      (fun x y => (valueSpec x y).trans (canonicalValues x y).symm)
    have resultMap : Realize E ![result, domain, valueCarrier] (mapsTo 0 1 2) := eq.symm ▸ canonicalMap
    obtain ⟨_, s, fs, ss⟩ := (finite f).mp hf
    exact (finite result).mpr ⟨resultMap,
      heterogeneous_scaled_finiteSupport E model cart operation hs zeroIn (absorbs scalar hs) resultMap valueSpec fs ss⟩
  refine ⟨product, action, productSpec, actionMap, ?_⟩
  intro scalar f result hs hf
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨_, scalar', f', ordered', graph, valueSpec⟩ := (spec pair result).mp edge
    obtain ⟨eqS, eqF⟩ := orderedPair_injective E ordered' ordered
    subst scalar'
    subst f'
    exact ⟨graph, valueSpec⟩
  · rintro ⟨graph, valueSpec⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar f
    have hp := ((realize_cartesian E ![product, scalarCarrier, vectors] 0 1 2).mp productSpec pair).mpr
      ⟨scalar, f, hs, hf, ordered⟩
    exact ⟨pair, ordered, (spec pair result).mpr ⟨hp, scalar, f, ordered, graph, valueSpec⟩⟩

end OAI.PartitionConsistency.InternalHeterogeneousActions

end

/- InternalCoordinateTranspose · Frederico Cançado, CC BY 4.0. -/
section

/-! Assemble evaluations on coordinate vectors into one internal product map. -/

namespace OAI.PartitionConsistency.InternalCoordinateTranspose

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalPointwiseOperations InternalHeterogeneousActions InternalWordFold

variable {M : Type*} (E : M → M → Prop)

def transposeValue : Formula 5 :=
  .ex ((stepValue 0 3 2 5).conj (edge 1 5 4))

private theorem realize_transposeValue (family functional value index result : M) :
    Realize E (Fin.snoc (Fin.snoc ![family, functional, value] index) result) transposeValue ↔
      ∃ vector, StepValue E family index value vector ∧ EdgeSpec E functional vector result := by
  simp only [transposeValue, Realize, realize_stepValue, realize_edge]
  rfl

def transposeGraph : Formula 5 :=
  (functionOn 4 0).conj (.all (.all ((edge 4 5 6).iff
    ((Formula.mem 5 0).conj (rename ![1, 2, 3, 5, 6] transposeValue)))))

private theorem realize_transposeGraph (domain family functional value result : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, family, functional] value) result) transposeGraph ↔
      Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ index scalar, EdgeSpec E result index scalar ↔ E index domain ∧
          ∃ vector, StepValue E family index value vector ∧ EdgeSpec E functional vector scalar := by
  simp [transposeGraph, transposeValue, Realize, realize_functionOn, realize_edge, realize_stepValue,
    Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]
  intro _ _
  constructor
  · intro h x y
    exact ⟨(h x y).1, fun ⟨hx, v, hv, he⟩ => (h x y).2 hx v hv he⟩
  · intro h x y
    exact ⟨(h x y).mp, fun hx v hv he => (h x y).mpr ⟨hx, v, hv, he⟩⟩

/-- Given an internal family of coordinate vectors and a scalar-valued
internal map on them, construct the single internal product-valued map
whose coordinates are their evaluations. -/
theorem exists_coordinateTranspose (model : Models E ZF)
    {domain values vectors scalars product family functional products : M}
    (cart : Realize E ![product, domain, values] (cartesian 0 1 2))
    (familyMap : Realize E ![family, product, vectors] (mapsTo 0 1 2))
    (functionalMap : Realize E ![functional, vectors, scalars] (mapsTo 0 1 2))
    (full : ∀ g, E g products ↔ Realize E ![g, domain, scalars] (mapsTo 0 1 2)) :
    ∃ transpose, Realize E ![transpose, values, products] (mapsTo 0 1 2) ∧
      ∀ value result, EdgeSpec E transpose value result ↔ E value values ∧
        Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ index scalar, EdgeSpec E result index scalar ↔ E index domain ∧
          ∃ vector, StepValue E family index value vector ∧ EdgeSpec E functional vector scalar := by
  have functionalInfo := (realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp functionalMap
  have coordinate (value : M) (hv : E value values) :
      ∃ result, Realize E ![result, domain, scalars] (mapsTo 0 1 2) ∧
        ∀ index scalar, EdgeSpec E result index scalar ↔ E index domain ∧
          ∃ vector, StepValue E family index value vector ∧ EdgeSpec E functional vector scalar := by
    have total (index : M) (hi : E index domain) :
        ∃! scalar, Realize E (Fin.snoc (Fin.snoc ![family, functional, value] index) scalar) transposeValue := by
      obtain ⟨vector, ⟨vectorIn, step⟩, uniqueVector⟩ :=
        existsUnique_heterogeneousStepValue E model cart familyMap hi hv
      obtain ⟨scalar, edge, uniqueScalar⟩ :=
        ((realize_functionOn E ![functional, vectors] 0 1).mp functionalInfo.1).2 vector vectorIn
      refine ⟨scalar, (realize_transposeValue E family functional value index scalar).mpr ⟨vector, step, edge⟩, ?_⟩
      intro other h
      obtain ⟨vector', step', edge'⟩ := (realize_transposeValue E family functional value index other).mp h
      obtain ⟨pair, ordered, pairEdge⟩ := step'
      have hp := ((realize_cartesian E ![product, domain, values] 0 1 2).mp cart pair).mpr
        ⟨index, value, hi, hv, ordered⟩
      have vector'In := ((realize_mapsTo E ![family, product, vectors] 0 1 2).mp familyMap).2 pair vector' hp pairEdge
      have eq := uniqueVector vector' ⟨vector'In, pair, ordered, pairEdge⟩
      subst vector'
      exact uniqueScalar other edge'
    obtain ⟨result, graph, edges⟩ := exists_functionGraph E model transposeValue ![family, functional, value] domain total
    have spec (index scalar : M) : EdgeSpec E result index scalar ↔ E index domain ∧
        ∃ vector, StepValue E family index value vector ∧ EdgeSpec E functional vector scalar :=
      (realize_edge E ![result, index, scalar] 0 1 2).symm.trans
        ((edges index scalar).trans (and_congr_right fun _ => realize_transposeValue E family functional value index scalar))
    refine ⟨result, (realize_mapsTo E ![result, domain, scalars] 0 1 2).mpr ⟨graph, ?_⟩, spec⟩
    intro index scalar hi edge
    obtain ⟨_, vector, step, output⟩ := (spec index scalar).mp edge
    obtain ⟨pair, ordered, pairEdge⟩ := step
    have hp := ((realize_cartesian E ![product, domain, values] 0 1 2).mp cart pair).mpr
      ⟨index, value, hi, hv, ordered⟩
    have vectorIn := ((realize_mapsTo E ![family, product, vectors] 0 1 2).mp familyMap).2 pair vector hp pairEdge
    exact functionalInfo.2 vector scalar vectorIn output
  have total (value : M) (hv : E value values) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc ![domain, family, functional] value) result) transposeGraph := by
    obtain ⟨result, maps, edges⟩ := coordinate value hv
    have graph := ((realize_mapsTo E ![result, domain, scalars] 0 1 2).mp maps).1
    refine ⟨result, (realize_transposeGraph E domain family functional value result).mpr ⟨graph, edges⟩, ?_⟩
    intro other otherSpec
    obtain ⟨otherGraph, otherEdges⟩ := (realize_transposeGraph E domain family functional value other).mp otherSpec
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherEdges x y).trans (edges x y).symm
  obtain ⟨transpose, transposeGraphOn, transposeEdges⟩ :=
    exists_functionGraph E model transposeGraph ![domain, family, functional] values total
  have spec (value result : M) : EdgeSpec E transpose value result ↔ E value values ∧
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ index scalar, EdgeSpec E result index scalar ↔ E index domain ∧
        ∃ vector, StepValue E family index value vector ∧ EdgeSpec E functional vector scalar :=
    (realize_edge E ![transpose, value, result] 0 1 2).symm.trans
      ((transposeEdges value result).trans (and_congr_right fun _ => realize_transposeGraph E domain family functional value result))
  refine ⟨transpose, (realize_mapsTo E ![transpose, values, products] 0 1 2).mpr ⟨transposeGraphOn, ?_⟩, spec⟩
  intro value result hv edge
  obtain ⟨_, graph, edges⟩ := (spec value result).mp edge
  obtain ⟨canonical, cm, ce⟩ := coordinate value hv
  have eq := graph_eq_of_edges E model graph
    ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp cm).1
    (fun x y => (edges x y).trans (ce x y).symm)
  have resultMap : Realize E ![result, domain, scalars] (mapsTo 0 1 2) := eq.symm ▸ cm
  exact (full result).mpr resultMap

end OAI.PartitionConsistency.InternalCoordinateTranspose

end

/- InternalScalarVectorCancellation · Frederico Cançado, CC BY 4.0. -/
section

/-! Cancellation of nonzero scalars in an internal vector space. -/

namespace OAI.PartitionConsistency.InternalScalarVectorCancellation

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFields InternalBasisNonzero

variable {M : Type*} (E : M → M → Prop)

private theorem action_value (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action scalar vector : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (hs : E scalar scalars) (hv : E vector vectors) :
    ∃ result, E result vectors ∧ StepValue E action scalar vector result := by
  obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar vector
  have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
    ⟨scalar, vector, hs, hv, ordered⟩
  have info := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  obtain ⟨result, edge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp info.1).2 pair pairIn
  exact ⟨result, info.2 pair result pairIn edge, pair, ordered, edge⟩

/-- Every scalar sends the vector zero to zero. -/
theorem scalar_action_zero (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action scalar result : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (scalarIn : E scalar scalars) (step : StepValue E action scalar zero result) : result = zero := by
  obtain ⟨v, _, zeroStep⟩ := action_value E model space field.scalarLaws.addGroup.1 space.additiveGroup.1
  have eq := zeroScalar_action E model field space space.additiveGroup.1 zeroStep
  subst v
  exact space.actionAssoc scalar scalarZero scalarZero zero zero result zero scalarIn
    field.scalarLaws.addGroup.1 field.scalarLaws.addGroup.1 space.additiveGroup.1
    (field.scalarLaws.zeroAbsorbs scalar scalarIn) zeroStep step zeroStep

/-- Multiplication by a nonzero scalar is injective at zero. -/
theorem nonzero_scalar_action_eq_zero (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action scalar vector : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (scalarIn : E scalar scalars) (scalarNe : scalar ≠ scalarZero) (vectorIn : E vector vectors)
    (step : StepValue E action scalar vector zero) : vector = zero := by
  obtain ⟨inverse, inverseIn, inverseRight⟩ := field.inverse scalar scalarIn scalarNe
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨productValue, ⟨_, inverseLeft⟩, _⟩ :=
    existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap inverseIn scalarIn
  have same := field.mulComm scalar inverse one productValue scalarIn inverseIn inverseRight inverseLeft
  subst productValue
  obtain ⟨atZero, _, inverseZero⟩ := action_value E model space inverseIn space.additiveGroup.1
  have zeroEq := scalar_action_zero E model field space inverseIn inverseZero
  subst atZero
  obtain ⟨unitValue, _, unitStep⟩ := action_value E model space field.scalarLaws.oneIn vectorIn
  have unitEq := space.actionUnit vector unitValue vectorIn unitStep
  have assoc := space.actionAssoc inverse scalar one vector zero zero unitValue inverseIn scalarIn
    field.scalarLaws.oneIn vectorIn inverseLeft step inverseZero unitStep
  exact unitEq.symm.trans assoc.symm




end OAI.PartitionConsistency.InternalScalarVectorCancellation

end

/- InternalHeterogeneousActionLaws · Frederico Cançado, CC BY 4.0. -/
section

/-! Pointwise module laws for functions whose values and scalars have different carriers. -/

namespace OAI.PartitionConsistency.InternalHeterogeneousActionLaws

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalPointwiseOperations InternalPointwiseLaws

variable {M : Type*} (E : M → M → Prop)

def HeterogeneousActionSpec (domain scalars values vectors scalarOp action : M) : Prop :=
  (∀ f, E f vectors → Realize E ![f, domain, values] (mapsTo 0 1 2)) ∧
  ∀ scalar f result, E scalar scalars → E f vectors →
    (StepValue E action scalar f result ↔ Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp scalar a y)

/-- Evaluating an internal scalar action agrees with the scalar operation at
that coordinate. -/
theorem action_value {domain scalars values vectors scalarOp action scalar f result x a b : M}
    (spec : HeterogeneousActionSpec E domain scalars values vectors scalarOp action)
    (hs : E scalar scalars) (hf : E f vectors) (step : StepValue E action scalar f result)
    (hx : E x domain) (fa : EdgeSpec E f x a) (rb : EdgeSpec E result x b) :
    StepValue E scalarOp scalar a b := by
  obtain ⟨_, edges⟩ := (spec.2 scalar f result hs hf).mp step
  obtain ⟨_, a', fa', step'⟩ := (edges x b).mp rb
  have fm := (realize_mapsTo E ![f, domain, values] 0 1 2).mp (spec.1 f hf)
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fm.1).2 x hx
  have eq := (unique a' fa').trans (unique a fa).symm
  exact eq ▸ step'

private theorem action_output_mem {scalars vectors product action scalar f r : M}
    (cart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (maps : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (hs : E scalar scalars) (hf : E f vectors) (step : StepValue E action scalar f r) : E r vectors := by
  obtain ⟨pair, ordered, edge⟩ := step
  have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp cart pair).mpr
    ⟨scalar, f, hs, hf, ordered⟩
  exact ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp maps).2 pair r hp edge

/-- Associativity of scalar multiplication lifts to scalar action on vectors. -/
theorem action_assoc (model : Models E ZF)
    {domain scalars values vectors scalarOp scalarMul action product a b ab f bf left right : M}
    (cart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (maps : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (spec : HeterogeneousActionSpec E domain scalars values vectors scalarOp action)
    (assoc : ∀ a b c ab bc l r, E a scalars → E b scalars → E c values →
      StepValue E scalarMul a b ab → StepValue E scalarOp b c bc →
      StepValue E scalarOp ab c l → StepValue E scalarOp a bc r → l = r)
    (ha : E a scalars) (hb : E b scalars) (hab : E ab scalars) (hf : E f vectors)
    (scalarStep : StepValue E scalarMul a b ab)
    (bfStep : StepValue E action b f bf) (leftStep : StepValue E action a bf left)
    (rightStep : StepValue E action ab f right) : left = right := by
  have hbf := action_output_mem E cart maps hb hf bfStep
  have hl := action_output_mem E cart maps ha hbf leftStep
  have hr := action_output_mem E cart maps hab hf rightStep
  have lm := (realize_mapsTo E ![left, domain, values] 0 1 2).mp (spec.1 left hl)
  have rm := (realize_mapsTo E ![right, domain, values] 0 1 2).mp (spec.1 right hr)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((spec.2 a bf left ha hbf).mp leftStep).2 x y |>.mp edge |>.1
      | exact ((spec.2 ab f right hab hf).mp rightStep).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v vectors) : ∃ c, EdgeSpec E v x c ∧ E c values := by
      have vm := (realize_mapsTo E ![v, domain, values] 0 1 2).mp (spec.1 v hv)
      obtain ⟨c, cv, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨c, cv, vm.2 x c hx cv⟩
    obtain ⟨c, fc, hc⟩ := get f hf
    obtain ⟨bc, bcval, _⟩ := get bf hbf
    obtain ⟨l, lv, _⟩ := get left hl
    obtain ⟨r, rv, _⟩ := get right hr
    have eq := assoc a b c ab bc r l ha hb hc scalarStep
      (action_value E spec hb hf bfStep hx fc bcval)
      (action_value E spec hab hf rightStep hx fc rv)
      (action_value E spec ha hbf leftStep hx bcval lv)
    first
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq ▸ rv
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq.symm ▸ lv

/-- A scalar left identity acts as the identity on all vectors. -/
theorem action_identity (model : Models E ZF)
    {domain scalars values vectors scalarSquare scalarOp action product one f result : M}
    (scalarCart : Realize E ![scalarSquare, scalars, values] (cartesian 0 1 2))
    (scalarMap : Realize E ![scalarOp, scalarSquare, values] (mapsTo 0 1 2))
    (cart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (maps : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (spec : HeterogeneousActionSpec E domain scalars values vectors scalarOp action)
    (oneIn : E one scalars)
    (unit : ∀ a, E a values → StepValue E scalarOp one a a)
    (hf : E f vectors) (step : StepValue E action one f result) : result = f := by
  have hr := action_output_mem E cart maps oneIn hf step
  have fm := (realize_mapsTo E ![f, domain, values] 0 1 2).mp (spec.1 f hf)
  have rm := (realize_mapsTo E ![result, domain, values] 0 1 2).mp (spec.1 result hr)
  apply graph_eq_of_edges E model rm.1 fm.1
  intro x y
  constructor
  · intro ry
    obtain ⟨hx, a, fa, scalarStep⟩ := ((spec.2 one f result oneIn hf).mp step).2 x y |>.mp ry
    have ha := fm.2 x a hx fa
    have hy := rm.2 x y hx ry
    obtain ⟨v, _, unique⟩ := InternalHeterogeneousActions.existsUnique_heterogeneousStepValue E model scalarCart scalarMap oneIn ha
    have eq : y = a := (unique y ⟨hy, scalarStep⟩).trans (unique a ⟨ha, unit a ha⟩).symm
    exact eq.symm ▸ fa
  · intro fy
    obtain ⟨pair, hp, ordered⟩ := fy
    have edge : EdgeSpec E f x y := ⟨pair, hp, ordered⟩
    obtain ⟨x', hx', y', ordered'⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fm.1).1 pair hp
    have eq := orderedPair_injective E ordered ordered'
    have hx : E x domain := eq.1.symm ▸ hx'
    exact (((spec.2 one f result oneIn hf).mp step).2 x y).mpr
      ⟨hx, y, edge, unit y (fm.2 x y hx edge)⟩

private theorem binary_output_mem {vectors square op f g r : M}
    (cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2))
    (maps : Realize E ![op, square, vectors] (mapsTo 0 1 2))
    (hf : E f vectors) (hg : E g vectors) (step : StepValue E op f g r) : E r vectors := by
  obtain ⟨pair, ordered, edge⟩ := step
  have hp := ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp cart pair).mpr
    ⟨f, g, hf, hg, ordered⟩
  exact ((realize_mapsTo E ![op, square, vectors] 0 1 2).mp maps).2 pair r hp edge

/-- Scalar multiplication distributes over vector addition when the scalar
operations satisfy the corresponding distributive law. -/
theorem action_distributes_vector_add (model : Models E ZF)
    {domain scalars values vectors mul add action addOp product addSquare
      a f g fg af ag left right : M}
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (addCart : Realize E ![addSquare, vectors, vectors] (cartesian 0 1 2))
    (addMap : Realize E ![addOp, addSquare, vectors] (mapsTo 0 1 2))
    (actionSpec : HeterogeneousActionSpec E domain scalars values vectors mul action)
    (addSpec : PointwiseSpec E domain values vectors add addOp)
    (distrib : ∀ a b c bc ab ac l r, E a scalars → E b values → E c values →
      StepValue E add b c bc → StepValue E mul a b ab → StepValue E mul a c ac →
      StepValue E mul a bc l → StepValue E add ab ac r → l = r)
    (ha : E a scalars) (hf : E f vectors) (hg : E g vectors)
    (hfg : StepValue E addOp f g fg) (haf : StepValue E action a f af)
    (hag : StepValue E action a g ag) (hl : StepValue E action a fg left)
    (hr : StepValue E addOp af ag right) : left = right := by
  have hfgM := binary_output_mem E addCart addMap hf hg hfg
  have hafM := action_output_mem E actionCart actionMap ha hf haf
  have hagM := action_output_mem E actionCart actionMap ha hg hag
  have hlM := action_output_mem E actionCart actionMap ha hfgM hl
  have hrM := binary_output_mem E addCart addMap hafM hagM hr
  have lm := (realize_mapsTo E ![left, domain, values] 0 1 2).mp (actionSpec.1 left hlM)
  have rm := (realize_mapsTo E ![right, domain, values] 0 1 2).mp (actionSpec.1 right hrM)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((actionSpec.2 a fg left ha hfgM).mp hl).2 x y |>.mp edge |>.1
      | exact ((addSpec.2 af ag right hafM hagM).mp hr).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v vectors) : ∃ c, EdgeSpec E v x c ∧ E c values := by
      have vm := (realize_mapsTo E ![v, domain, values] 0 1 2).mp (actionSpec.1 v hv)
      obtain ⟨c, cv, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨c, cv, vm.2 x c hx cv⟩
    obtain ⟨b, fb, hb⟩ := get f hf
    obtain ⟨c, gc, hc⟩ := get g hg
    obtain ⟨bc, fgbc, _⟩ := get fg hfgM
    obtain ⟨ab, afab, _⟩ := get af hafM
    obtain ⟨ac, agac, _⟩ := get ag hagM
    obtain ⟨l, lv, _⟩ := get left hlM
    obtain ⟨r, rv, _⟩ := get right hrM
    have eq := distrib a b c bc ab ac l r ha hb hc
      (pointwise_value E addSpec hf hg hfg hx fb gc fgbc)
      (action_value E actionSpec ha hf haf hx fb afab)
      (action_value E actionSpec ha hg hag hx gc agac)
      (action_value E actionSpec ha hfgM hl hx fgbc lv)
      (pointwise_value E addSpec hafM hagM hr hx afab agac rv)
    first
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq.symm ▸ rv
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq ▸ lv

/-- Scalar addition distributes through the action on a fixed vector. -/
theorem action_distributes_scalar_add (model : Models E ZF)
    {domain scalars values vectors mul add scalarAdd action addOp product addSquare
      a b ab f af bf left right : M}
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (addCart : Realize E ![addSquare, vectors, vectors] (cartesian 0 1 2))
    (addMap : Realize E ![addOp, addSquare, vectors] (mapsTo 0 1 2))
    (actionSpec : HeterogeneousActionSpec E domain scalars values vectors mul action)
    (addSpec : PointwiseSpec E domain values vectors add addOp)
    (distrib : ∀ a b c ab ac bc l r, E a scalars → E b scalars → E c values →
      StepValue E scalarAdd a b ab → StepValue E mul a c ac → StepValue E mul b c bc →
      StepValue E mul ab c l → StepValue E add ac bc r → l = r)
    (ha : E a scalars) (hb : E b scalars) (hab : E ab scalars) (hf : E f vectors)
    (habStep : StepValue E scalarAdd a b ab) (haf : StepValue E action a f af)
    (hbf : StepValue E action b f bf) (hl : StepValue E action ab f left)
    (hr : StepValue E addOp af bf right) : left = right := by
  have hafM := action_output_mem E actionCart actionMap ha hf haf
  have hbfM := action_output_mem E actionCart actionMap hb hf hbf
  have hlM := action_output_mem E actionCart actionMap hab hf hl
  have hrM := binary_output_mem E addCart addMap hafM hbfM hr
  have lm := (realize_mapsTo E ![left, domain, values] 0 1 2).mp (actionSpec.1 left hlM)
  have rm := (realize_mapsTo E ![right, domain, values] 0 1 2).mp (actionSpec.1 right hrM)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((actionSpec.2 ab f left hab hf).mp hl).2 x y |>.mp edge |>.1
      | exact ((addSpec.2 af bf right hafM hbfM).mp hr).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v vectors) : ∃ c, EdgeSpec E v x c ∧ E c values := by
      have vm := (realize_mapsTo E ![v, domain, values] 0 1 2).mp (actionSpec.1 v hv)
      obtain ⟨c, cv, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨c, cv, vm.2 x c hx cv⟩
    obtain ⟨c, fc, hc⟩ := get f hf
    obtain ⟨ac, afac, _⟩ := get af hafM
    obtain ⟨bc, bfbc, _⟩ := get bf hbfM
    obtain ⟨l, lv, _⟩ := get left hlM
    obtain ⟨r, rv, _⟩ := get right hrM
    have eq := distrib a b c ab ac bc l r ha hb hc habStep
      (action_value E actionSpec ha hf haf hx fc afac)
      (action_value E actionSpec hb hf hbf hx fc bfbc)
      (action_value E actionSpec hab hf hl hx fc lv)
      (pointwise_value E addSpec hafM hbfM hr hx afac bfbc rv)
    first
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq.symm ▸ rv
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq ▸ lv

end OAI.PartitionConsistency.InternalHeterogeneousActionLaws

end

/- InternalCoordinateLinearity · Frederico Cançado, CC BY 4.0. -/
section

/-! One-coordinate embeddings preserve addition and scalar multiplication. -/

namespace OAI.PartitionConsistency.InternalCoordinateLinearity

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFields
open InternalHeterogeneousActions InternalHeterogeneousActionLaws InternalPointwiseLaws
open InternalScalarVectorCancellation

variable {M : Type*} (E : M → M → Prop)

def CoordinateSpec (domain zero index value vector : M) : Prop :=
  Realize E ![vector, domain] (functionOn 0 1) ∧
  ∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
    ((x = index ∧ y = value) ∨ (x ≠ index ∧ y = zero))

/-- Pointwise addition of vectors at the same coordinate agrees with addition
of their entries. -/
theorem coordinate_add (model : Models E ZF)
    {domain base baseSquare baseAdd baseZero vectors addOp index u v w f g h : M}
    (baseGroup : InternalGroupTable.GroupTable E base baseSquare baseAdd baseZero)
    (spec : PointwiseSpec E domain base vectors baseAdd addOp)
    (hi : E index domain) (hu : E u base) (hv : E v base) (hw : E w base)
    (hf : E f vectors) (hg : E g vectors)
    (fSpec : CoordinateSpec E domain baseZero index u f)
    (gSpec : CoordinateSpec E domain baseZero index v g)
    (hSpec : CoordinateSpec E domain baseZero index w h)
    (baseStep : StepValue E baseAdd u v w) : StepValue E addOp f g h := by
  classical
  have cart : Realize E ![baseSquare, base, base] (cartesian 0 1 2) :=
    (realize_cartesian E ![baseSquare, base, base] 0 1 2).mpr
      ((realize_cartesian E ![baseSquare, base] 0 1 1).mp baseGroup.2.1)
  have resultMem (a b c : M) (ha : E a base) (hb : E b base)
      (step : StepValue E baseAdd a b c) : E c base := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![baseSquare, base, base] 0 1 2).mp cart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![baseAdd, baseSquare, base] 0 1 2).mp baseGroup.2.2.1).2 pair c hp edge
  apply (spec.2 f g h hf hg).mpr
  refine ⟨hSpec.1, ?_⟩
  intro x y
  by_cases eq : x = index
  · subst x
    have fu := (fSpec.2 index u).mpr ⟨hi, .inl ⟨rfl, rfl⟩⟩
    have gv := (gSpec.2 index v).mpr ⟨hi, .inl ⟨rfl, rfl⟩⟩
    constructor
    · intro hy
      have ey := ((hSpec.2 index y).mp hy).2.elim And.right (fun t => (t.1 rfl).elim)
      exact ⟨hi, u, v, fu, gv, ey.symm ▸ baseStep⟩
    · rintro ⟨_, a, b, fa, gb, step⟩
      have ea := ((fSpec.2 index a).mp fa).2.elim And.right (fun t => (t.1 rfl).elim)
      have eb := ((gSpec.2 index b).mp gb).2.elim And.right (fun t => (t.1 rfl).elim)
      subst a
      subst b
      obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart baseGroup.2.2.1 hu hv
      have ey := (unique y ⟨resultMem u v y hu hv step, step⟩).trans (unique w ⟨hw, baseStep⟩).symm
      exact (hSpec.2 index y).mpr ⟨hi, .inl ⟨rfl, ey⟩⟩
  · constructor
    · intro hy
      have hx := ((hSpec.2 x y).mp hy).1
      have ey := ((hSpec.2 x y).mp hy).2.elim (fun t => (eq t.1).elim) And.right
      have fz := (fSpec.2 x baseZero).mpr ⟨hx, .inr ⟨eq, rfl⟩⟩
      have gz := (gSpec.2 x baseZero).mpr ⟨hx, .inr ⟨eq, rfl⟩⟩
      exact ⟨hx, baseZero, baseZero, fz, gz, ey.symm ▸ (baseGroup.2.2.2.2.1 baseZero baseGroup.1).1⟩
    · rintro ⟨hx, a, b, fa, gb, step⟩
      have ea := ((fSpec.2 x a).mp fa).2.elim (fun t => (eq t.1).elim) And.right
      have eb := ((gSpec.2 x b).mp gb).2.elim (fun t => (eq t.1).elim) And.right
      subst a
      subst b
      obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart baseGroup.2.2.1 baseGroup.1 baseGroup.1
      have ey := (unique y ⟨resultMem baseZero baseZero y baseGroup.1 baseGroup.1 step, step⟩).trans
        (unique baseZero ⟨baseGroup.1, (baseGroup.2.2.2.2.1 baseZero baseGroup.1).1⟩).symm
      exact (hSpec.2 x y).mpr ⟨hx, .inr ⟨eq, ey⟩⟩

/-- Pointwise scalar action on a one-coordinate vector agrees with scalar
action on its entry. -/
theorem coordinate_scale (model : Models E ZF)
    {domain scalars scalarSquare scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction vectors action index scalar u v f g : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (baseSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction)
    (spec : HeterogeneousActionSpec E domain scalars base vectors baseAction action)
    (hi : E index domain) (hs : E scalar scalars) (hu : E u base) (hv : E v base) (hf : E f vectors)
    (fSpec : CoordinateSpec E domain baseZero index u f)
    (gSpec : CoordinateSpec E domain baseZero index v g)
    (baseStep : StepValue E baseAction scalar u v) : StepValue E action scalar f g := by
  classical
  have outMem (a b : M) (ha : E a base) (step : StepValue E baseAction scalar a b) : E b base := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![baseProduct, scalars, base] 0 1 2).mp baseSpace.productCart pair).mpr
      ⟨scalar, a, hs, ha, ordered⟩
    exact ((realize_mapsTo E ![baseAction, baseProduct, base] 0 1 2).mp baseSpace.actionMap).2 pair b hp edge
  obtain ⟨zeroResult, ⟨_, zeroStep⟩, _⟩ := existsUnique_heterogeneousStepValue E model
    baseSpace.productCart baseSpace.actionMap hs baseSpace.additiveGroup.1
  have zeroEq := scalar_action_zero E model field baseSpace hs zeroStep
  subst zeroResult
  apply (spec.2 scalar f g hs hf).mpr
  refine ⟨gSpec.1, ?_⟩
  intro x y
  by_cases eq : x = index
  · subst x
    have fu := (fSpec.2 index u).mpr ⟨hi, .inl ⟨rfl, rfl⟩⟩
    constructor
    · intro gy
      have ey := ((gSpec.2 index y).mp gy).2.elim And.right (fun t => (t.1 rfl).elim)
      exact ⟨hi, u, fu, ey.symm ▸ baseStep⟩
    · rintro ⟨_, a, fa, step⟩
      have ea := ((fSpec.2 index a).mp fa).2.elim And.right (fun t => (t.1 rfl).elim)
      subst a
      obtain ⟨_, _, unique⟩ := existsUnique_heterogeneousStepValue E model baseSpace.productCart baseSpace.actionMap hs hu
      have ey := (unique y ⟨outMem u y hu step, step⟩).trans (unique v ⟨hv, baseStep⟩).symm
      exact (gSpec.2 index y).mpr ⟨hi, .inl ⟨rfl, ey⟩⟩
  · constructor
    · intro gy
      have hx := ((gSpec.2 x y).mp gy).1
      have ey := ((gSpec.2 x y).mp gy).2.elim (fun t => (eq t.1).elim) And.right
      have fz := (fSpec.2 x baseZero).mpr ⟨hx, .inr ⟨eq, rfl⟩⟩
      exact ⟨hx, baseZero, fz, ey.symm ▸ zeroStep⟩
    · rintro ⟨hx, a, fa, step⟩
      have ea := ((fSpec.2 x a).mp fa).2.elim (fun t => (eq t.1).elim) And.right
      subst a
      obtain ⟨_, _, unique⟩ := existsUnique_heterogeneousStepValue E model
        baseSpace.productCart baseSpace.actionMap hs baseSpace.additiveGroup.1
      have ey := (unique y ⟨outMem baseZero y baseSpace.additiveGroup.1 step, step⟩).trans
        (unique baseZero ⟨baseSpace.additiveGroup.1, zeroStep⟩).symm
      exact (gSpec.2 x y).mpr ⟨hx, .inr ⟨eq, ey⟩⟩

end OAI.PartitionConsistency.InternalCoordinateLinearity

end

/- InternalCoordinateTransposeLinear · Frederico Cançado, CC BY 4.0. -/
section

/-! The coordinate transpose of an internal scalar functional is linear. -/

namespace OAI.PartitionConsistency.InternalCoordinateTransposeLinear

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionSpaces InternalFunctionVectorSpace InternalFields
open InternalHeterogeneousActions InternalHeterogeneousActionLaws InternalPointwiseLaws InternalPointwiseOperations
open InternalScalarActionLaws InternalAdditiveFunctional InternalWeightedBlockAdditivity InternalCoordinateLinearity

variable {M : Type*} (E : M → M → Prop)

/-- Transposing a scalar linear functional along the uniform coordinate
family yields an internal linear map into the full function product. -/
theorem coordinateTranspose_linear (model : Models E ZF)
    {domain scalars scalarSquare scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction
      vectors vectorAdd vectorAction
      coordinateProduct family functional
      products productSquare productAdd productZero productProduct productAction transpose : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (baseSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction)
    (vectorAddSpec : PointwiseSpec E domain base vectors baseAdd vectorAdd)
    (vectorActionSpec : HeterogeneousActionSpec E domain scalars base vectors baseAction vectorAction)
    (coordinateCart : Realize E ![coordinateProduct, domain, base] (cartesian 0 1 2))
    (coordinateMap : Realize E ![family, coordinateProduct, vectors] (mapsTo 0 1 2))
    (coordinateSpec : ∀ index value vector, E index domain → E value base →
      StepValue E family index value vector → CoordinateSpec E domain baseZero index value vector)
    (functionalLinear : AdditiveFunctional E vectors scalars vectorAdd scalarAdd functional)
    (functionalScale : ∀ scalar f g a b, E scalar scalars → E f vectors → StepValue E vectorAction scalar f g →
      EdgeSpec E functional f a → EdgeSpec E functional g b → StepValue E scalarMul scalar a b)
    (productSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      products productSquare productAdd productZero productProduct productAction)
    (productAddSpec : PointwiseSpec E domain scalars products scalarAdd productAdd)
    (productActionSpec : ActionSpec E domain scalars products scalarMul productAction)
    (transposeMap : Realize E ![transpose, base, products] (mapsTo 0 1 2))
    (transposeSpec : ∀ value result, EdgeSpec E transpose value result ↔ E value base ∧
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ index scalar, EdgeSpec E result index scalar ↔ E index domain ∧
        ∃ vector, StepValue E family index value vector ∧ EdgeSpec E functional vector scalar) :
    LinearBetween E scalars base products baseAdd productAdd baseAction productAction transpose := by
  have transposeInfo := (realize_mapsTo E ![transpose, base, products] 0 1 2).mp transposeMap
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have coordinateIn (i v f : M) (hi : E i domain) (hv : E v base)
      (step : StepValue E family i v f) : E f vectors := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![coordinateProduct, domain, base] 0 1 2).mp coordinateCart pair).mpr
      ⟨i, v, hi, hv, ordered⟩
    exact ((realize_mapsTo E ![family, coordinateProduct, vectors] 0 1 2).mp coordinateMap).2 pair f hp edge
  have baseAddMem (a b c : M) (ha : E a base) (hb : E b base) (step : StepValue E baseAdd a b c) : E c base := by
    obtain ⟨pair, ordered, edge⟩ := step
    have cart : Realize E ![baseSquare, base, base] (cartesian 0 1 2) :=
      (realize_cartesian E ![baseSquare, base, base] 0 1 2).mpr
        ((realize_cartesian E ![baseSquare, base] 0 1 1).mp baseSpace.additiveGroup.2.1)
    have hp := ((realize_cartesian E ![baseSquare, base, base] 0 1 2).mp cart pair).mpr ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![baseAdd, baseSquare, base] 0 1 2).mp baseSpace.additiveGroup.2.2.1).2 pair c hp edge
  have baseActionMem (a b c : M) (ha : E a scalars) (hb : E b base) (step : StepValue E baseAction a b c) : E c base := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![baseProduct, scalars, base] 0 1 2).mp baseSpace.productCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![baseAction, baseProduct, base] 0 1 2).mp baseSpace.actionMap).2 pair c hp edge
  have productAddMem (a b c : M) (ha : E a products) (hb : E b products) (step : StepValue E productAdd a b c) : E c products := by
    obtain ⟨pair, ordered, edge⟩ := step
    have cart : Realize E ![productSquare, products, products] (cartesian 0 1 2) :=
      (realize_cartesian E ![productSquare, products, products] 0 1 2).mpr
        ((realize_cartesian E ![productSquare, products] 0 1 1).mp productSpace.additiveGroup.2.1)
    have hp := ((realize_cartesian E ![productSquare, products, products] 0 1 2).mp cart pair).mpr ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![productAdd, productSquare, products] 0 1 2).mp productSpace.additiveGroup.2.2.1).2 pair c hp edge
  have productActionMem (a b c : M) (ha : E a scalars) (hb : E b products) (step : StepValue E productAction a b c) : E c products := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![productProduct, scalars, products] 0 1 2).mp productSpace.productCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![productAction, productProduct, products] 0 1 2).mp productSpace.actionMap).2 pair c hp edge
  refine ⟨transposeMap, ?_, ?_⟩
  · intro u v uv pu pv puv sum hu hv baseStep huEdge hvEdge huvEdge productStep
    have huv := baseAddMem u v uv hu hv baseStep
    have hpu := transposeInfo.2 u pu hu huEdge
    have hpv := transposeInfo.2 v pv hv hvEdge
    have hpuv := transposeInfo.2 uv puv huv huvEdge
    have hsum := productAddMem pu pv sum hpu hpv productStep
    have pm := (realize_mapsTo E ![puv, domain, scalars] 0 1 2).mp (productAddSpec.1 puv hpuv)
    have sm := (realize_mapsTo E ![sum, domain, scalars] 0 1 2).mp (productAddSpec.1 sum hsum)
    apply graph_eq_of_edges E model pm.1 sm.1
    intro i y
    constructor <;> intro edge
    all_goals
      have hi : E i domain := by
        first | exact edge_mem_domain E pm.1 edge | exact edge_mem_domain E sm.1 edge
      have get (p : M) (hp : E p products) : ∃ a, EdgeSpec E p i a := by
        have pmap := (realize_mapsTo E ![p, domain, scalars] 0 1 2).mp (productAddSpec.1 p hp)
        obtain ⟨a, pa, _⟩ := ((realize_functionOn E ![p, domain] 0 1).mp pmap.1).2 i hi
        exact ⟨a, pa⟩
      obtain ⟨a, pa⟩ := get pu hpu
      obtain ⟨b, pb⟩ := get pv hpv
      obtain ⟨c, pc⟩ := get puv hpuv
      obtain ⟨r, pr⟩ := get sum hsum
      obtain ⟨_, va, ca, fa⟩ := ((transposeSpec u pu).mp huEdge).2.2 i a |>.mp pa
      obtain ⟨_, vb, cb, fb⟩ := ((transposeSpec v pv).mp hvEdge).2.2 i b |>.mp pb
      obtain ⟨_, vc, cc, fc⟩ := ((transposeSpec uv puv).mp huvEdge).2.2 i c |>.mp pc
      have hca := coordinateIn i u va hi hu ca
      have hcb := coordinateIn i v vb hi hv cb
      have step := coordinate_add E model baseSpace.additiveGroup vectorAddSpec hi hu hv huv hca hcb
        (coordinateSpec i u va hi hu ca) (coordinateSpec i v vb hi hv cb)
        (coordinateSpec i uv vc hi huv cc) baseStep
      have scalarStep := pointwise_value E productAddSpec hpu hpv productStep hi pa pb pr
      have eq := functionalLinear.2 va vb vc a b c r hca hcb step fa fb fc scalarStep
      first
      | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![puv, domain] 0 1).mp pm.1).2 i hi
        have ey := (unique y edge).trans (unique c pc).symm
        exact ey.symm ▸ eq ▸ pr
      | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![sum, domain] 0 1).mp sm.1).2 i hi
        have ey := (unique y edge).trans (unique r pr).symm
        exact ey.symm ▸ eq.symm ▸ pc
  · intro scalar u su pu ps scaled hs hu baseStep huEdge hsEdge productStep
    have hsu := baseActionMem scalar u su hs hu baseStep
    have hpu := transposeInfo.2 u pu hu huEdge
    have hps := transposeInfo.2 su ps hsu hsEdge
    have hscaled := productActionMem scalar pu scaled hs hpu productStep
    have pm := (realize_mapsTo E ![ps, domain, scalars] 0 1 2).mp (productAddSpec.1 ps hps)
    have sm := (realize_mapsTo E ![scaled, domain, scalars] 0 1 2).mp (productAddSpec.1 scaled hscaled)
    apply graph_eq_of_edges E model pm.1 sm.1
    intro i y
    constructor <;> intro edge
    all_goals
      have hi : E i domain := by
        first | exact edge_mem_domain E pm.1 edge | exact edge_mem_domain E sm.1 edge
      have get (p : M) (hp : E p products) : ∃ a, EdgeSpec E p i a ∧ E a scalars := by
        have pmap := (realize_mapsTo E ![p, domain, scalars] 0 1 2).mp (productAddSpec.1 p hp)
        obtain ⟨a, pa, _⟩ := ((realize_functionOn E ![p, domain] 0 1).mp pmap.1).2 i hi
        exact ⟨a, pa, pmap.2 i a hi pa⟩
      obtain ⟨a, pa, ha⟩ := get pu hpu
      obtain ⟨b, pb, hb⟩ := get ps hps
      obtain ⟨r, pr, hr⟩ := get scaled hscaled
      obtain ⟨_, va, ca, fa⟩ := ((transposeSpec u pu).mp huEdge).2.2 i a |>.mp pa
      obtain ⟨_, vb, cb, fb⟩ := ((transposeSpec su ps).mp hsEdge).2.2 i b |>.mp pb
      have hva := coordinateIn i u va hi hu ca
      have step := coordinate_scale E model field baseSpace vectorActionSpec hi hs hu hsu hva
        (coordinateSpec i u va hi hu ca) (coordinateSpec i su vb hi hsu cb) baseStep
      have s1 := functionalScale scalar va vb a b hs hva step fa fb
      have s2 := InternalScalarActionLaws.action_value E productActionSpec hs hpu productStep hi pa pr
      obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap hs ha
      have eq := (unique b ⟨hb, s1⟩).trans (unique r ⟨hr, s2⟩).symm
      first
      | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![ps, domain] 0 1).mp pm.1).2 i hi
        have ey := (unique y edge).trans (unique b pb).symm
        exact ey.symm ▸ eq ▸ pr
      | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![scaled, domain] 0 1).mp sm.1).2 i hi
        have ey := (unique y edge).trans (unique r pr).symm
        exact ey.symm ▸ eq.symm ▸ pb

end OAI.PartitionConsistency.InternalCoordinateTransposeLinear

end

/- InternalVectorValuedDirectSum · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal vector-valued direct sums

Construct the finite-support function space over an arbitrary internal vector
space, with operations defined pointwise in the model of ZF.
-/

namespace OAI.PartitionConsistency.InternalVectorValuedDirectSum

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalGroupTable InternalPointwiseLaws
open InternalPointwiseInverses InternalFunctionVectorSpace InternalFields
open InternalHeterogeneousActions InternalHeterogeneousActionLaws InternalScalarVectorCancellation

variable {M : Type*} (E : M → M → Prop)

/-- The model contains the direct sum of copies of any internal vector space.
The resulting pointwise tables and their evaluation laws are returned together. -/
theorem exists_vectorValuedDirectSum (model : Models E ZF)
    {domain scalars scalarSquare scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction) :
    ∃ vectors square addOp z product action,
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
        vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, base] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support) ∧
      (∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = baseZero) ∧
      PointwiseSpec E domain base vectors baseAdd addOp ∧
      HeterogeneousActionSpec E domain scalars base vectors baseAction action := by
  obtain ⟨vectors, square, addOp, z, addGroup, finite, zeroValues, addSpec⟩ :=
    exists_finiteSupportGroup E model space.additiveGroup
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp addGroup.2.1)
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have scalarResult (op a b r : M)
      (opMap : Realize E ![op, scalarSquare, scalars] (mapsTo 0 1 2))
      (ha : E a scalars) (hb : E b scalars) (step : StepValue E op a b r) : E r scalars := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mp scalarCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, scalarSquare, scalars] 0 1 2).mp opMap).2 pair r hp edge
  have baseUnit (v : M) (hv : E v base) : StepValue E baseAction one v v := by
    obtain ⟨r, ⟨_, step⟩, _⟩ := existsUnique_heterogeneousStepValue E model
      space.productCart space.actionMap field.scalarLaws.oneIn hv
    have eq := space.actionUnit v r hv step
    exact eq ▸ step
  have absorbs (scalar : M) (hs : E scalar scalars) :
      StepValue E baseAction scalar baseZero baseZero := by
    obtain ⟨result, ⟨_, step⟩, _⟩ := existsUnique_heterogeneousStepValue E model
      space.productCart space.actionMap hs space.additiveGroup.1
    have eq := scalar_action_zero E model field space hs step
    exact eq ▸ step
  obtain ⟨product, action, cart, maps, actionValues⟩ :=
    exists_heterogeneousFiniteSupportAction E model space.additiveGroup.1
      space.productCart space.actionMap absorbs finite
  have actionSpec : HeterogeneousActionSpec E domain scalars base vectors baseAction action :=
    ⟨fun f hf => ((finite f).mp hf).1, actionValues⟩
  refine ⟨vectors, square, addOp, z, product, action, ?_, finite, zeroValues, addSpec, actionSpec⟩
  refine ⟨addGroup, ?_, cart, maps, ?_, ?_, ?_, ?_⟩
  · exact fun f g l r hf hg hl hr =>
      pointwise_comm E model addCart addGroup.2.2.1 addSpec space.addComm hf hg hl hr
  · exact fun a b ab f bf l r ha hb hab hf hs hbf hl hr =>
      action_assoc E model cart maps actionSpec
        (fun a b c ab bc l r ha hb hc hs hbc hl hr =>
          (space.actionAssoc a b ab c bc r l ha hb
            (scalarResult scalarMul a b ab field.scalarLaws.mulMap ha hb hs) hc hs hbc hr hl).symm)
        ha hb hab hf hs hbf hl hr
  · exact fun f r hf hr =>
      action_identity E model space.productCart space.actionMap cart maps actionSpec
        field.scalarLaws.oneIn baseUnit hf hr
  · exact fun a f g fg af ag l r ha hf hg hfg haf hag hl hr =>
      action_distributes_vector_add E model cart maps addCart addGroup.2.2.1
        actionSpec addSpec space.vectorDistrib ha hf hg hfg haf hag hl hr
  · exact fun a b ab f af bf l r ha hb hab hf hs haf hbf hl hr =>
      action_distributes_scalar_add E model cart maps addCart addGroup.2.2.1
        actionSpec addSpec
        (fun a b c ab ac bc l r ha hb hc hs hac hbc hl hr =>
          space.scalarDistrib a b ab c ac bc l r ha hb
            (scalarResult scalarAdd a b ab field.scalarLaws.addGroup.2.2.1 ha hb hs)
            hc hs hac hbc hl hr)
        ha hb hab hf hs haf hbf hl hr

end OAI.PartitionConsistency.InternalVectorValuedDirectSum

end

/- InternalDirectSumSubspace · Frederico Cançado, CC BY 4.0. -/
section

/-! Internal finitely supported functions into a subspace form a subspace. -/

namespace OAI.PartitionConsistency.InternalDirectSumSubspace

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalGroupTable InternalPointwiseLaws
open InternalPointwiseInverses InternalFunctionVectorSpace InternalSubspaceCosets
open InternalHeterogeneousActionLaws

variable {M : Type*} (E : M → M → Prop)

/-- Construct the direct sum over an internal subspace, retaining the full
pointwise characterization and the subspace closure operations. -/
theorem exists_directSumSubspace (model : Models E ZF)
    {domain scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction subspace
      vectors square addOp z product action : M}
    (baseSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction)
    (sub : SubspaceClosure E scalars base baseAdd baseZero baseAction subspace)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      vectors square addOp z product action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, base] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support)
    (zeroValues : ∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = baseZero)
    (addSpec : PointwiseSpec E domain base vectors baseAdd addOp)
    (actionSpec : HeterogeneousActionSpec E domain scalars base vectors baseAction action) :
    ∃ directSubspace,
      SubspaceClosure E scalars vectors addOp z action directSubspace ∧
      ∀ f, E f directSubspace ↔ Realize E ![f, domain, subspace] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support := by
  obtain ⟨directSubspace, ds⟩ := exists_finitelySupportedSpace E model domain subspace baseZero
  have subsetMap (f : M) (fm : Realize E ![f, domain, subspace] (mapsTo 0 1 2)) :
      Realize E ![f, domain, base] (mapsTo 0 1 2) := by
    have info := (realize_mapsTo E ![f, domain, subspace] 0 1 2).mp fm
    exact (realize_mapsTo E ![f, domain, base] 0 1 2).mpr
      ⟨info.1, fun x y hx edge => sub.subset y (info.2 x y hx edge)⟩
  have subset (f : M) (hf : E f directSubspace) : E f vectors := by
    obtain ⟨fm, support⟩ := (ds f).mp hf
    exact (finite f).mpr ⟨subsetMap f fm, support⟩
  have mem_of_values (f : M) (hf : E f vectors)
      (values : ∀ x y, E x domain → EdgeSpec E f x y → E y subspace) : E f directSubspace := by
    obtain ⟨fm, support⟩ := (finite f).mp hf
    exact (ds f).mpr ⟨(realize_mapsTo E ![f, domain, subspace] 0 1 2).mpr
      ⟨((realize_mapsTo E ![f, domain, base] 0 1 2).mp fm).1, values⟩, support⟩
  have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  have addOutput (f g result : M) (hf : E f vectors) (hg : E g vectors)
      (step : StepValue E addOp f g result) : E result vectors := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp addCart pair).mpr
      ⟨f, g, hf, hg, ordered⟩
    exact ((realize_mapsTo E ![addOp, square, vectors] 0 1 2).mp space.additiveGroup.2.2.1).2 pair result hp edge
  have actionOutput (a f result : M) (ha : E a scalars) (hf : E f vectors)
      (step : StepValue E action a f result) : E result vectors := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨a, f, ha, hf, ordered⟩
    exact ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap).2 pair result hp edge
  refine ⟨directSubspace, ?_, ds⟩
  refine ⟨subset, ?_, ?_, ?_, ?_⟩
  · apply mem_of_values z space.additiveGroup.1
    intro x y hx edge
    have eq := ((zeroValues x y).mp edge).2
    exact eq.symm ▸ sub.zeroIn
  · intro f g result hf hg step
    have fv := subset f hf
    have gv := subset g hg
    apply mem_of_values result (addOutput f g result fv gv step)
    intro x y hx edge
    obtain ⟨_, a, b, fa, gb, baseStep⟩ := ((addSpec.2 f g result fv gv).mp step).2 x y |>.mp edge
    have fm := (realize_mapsTo E ![f, domain, subspace] 0 1 2).mp ((ds f).mp hf).1
    have gm := (realize_mapsTo E ![g, domain, subspace] 0 1 2).mp ((ds g).mp hg).1
    exact sub.addClosed a b y (fm.2 x a hx fa) (gm.2 x b hx gb) baseStep
  · intro f hf
    obtain ⟨fm, support, fs, ss⟩ := (ds f).mp hf
    obtain ⟨inv, im, iv, isupport, ifinite, ispec⟩ :=
      exists_pointwiseInverse E model baseSpace.additiveGroup (subsetMap f fm) fs ss
    have invV : E inv vectors := (finite inv).mpr ⟨im, isupport, ifinite, ispec⟩
    have invSub : E inv directSubspace := by
      apply mem_of_values inv invV
      intro x y hx edge
      obtain ⟨_, hy, a, fa, ay, _⟩ := (iv x y).mp edge
      have fm' := (realize_mapsTo E ![f, domain, subspace] 0 1 2).mp fm
      have haSub := fm'.2 x a hx fa
      obtain ⟨b, hbSub, _, ba⟩ := sub.inverseClosed a haSub
      have eq := scalar_inverse_unique E baseSpace.additiveGroup (sub.subset a haSub)
        hy (sub.subset b hbSub) ay ba
      exact eq.symm ▸ hbSub
    have equations := pointwise_inverse_equations E model baseSpace.additiveGroup addSpec
      space.additiveGroup.1 (subset f hf) invV zeroValues iv
    exact ⟨inv, invSub, equations⟩
  · intro a f result ha hf step
    have fv := subset f hf
    apply mem_of_values result (actionOutput a f result ha fv step)
    intro x y hx edge
    obtain ⟨_, b, fb, baseStep⟩ := ((actionSpec.2 a f result ha fv).mp step).2 x y |>.mp edge
    have fm := (realize_mapsTo E ![f, domain, subspace] 0 1 2).mp ((ds f).mp hf).1
    exact sub.scaleClosed a b y ha (fm.2 x b hx fb) baseStep

end OAI.PartitionConsistency.InternalDirectSumSubspace

end

/- InternalDiagonalCoefficientGraph · Frederico Cançado, CC BY 4.0. -/
section

/-! The diagonal scalar graph of a map into an internal function product. -/

namespace OAI.PartitionConsistency.InternalDiagonalCoefficientGraph

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalFiniteRanges

variable {M : Type*} (E : M → M → Prop)

def diagonalValue : Formula 4 :=
  .ex (.ex ((edge 0 2 4).conj ((edge 1 4 5).conj (edge 5 2 3))))

theorem realize_diagonalValue (f hom x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, hom] x) y) diagonalValue ↔
      ∃ a g, EdgeSpec E f x a ∧ EdgeSpec E hom a g ∧ EdgeSpec E g x y := by
  simp only [diagonalValue, Realize, realize_edge]
  rfl

/-- Evaluate the image under `hom` of the value of `f` at each index, then
read that image at the same index. If `hom` sends zero to the zero function,
this diagonal graph has finite support without choosing a family of maps. -/
theorem exists_finiteDiagonalGraph (model : Models E ZF)
    {domain values baseZero scalars scalarZero products hom f support : M}
    (homMap : Realize E ![hom, values, products] (mapsTo 0 1 2))
    (productMaps : ∀ g, E g products → Realize E ![g, domain, scalars] (mapsTo 0 1 2))
    (zeroImage : ∀ g x y, EdgeSpec E hom baseZero g → E x domain → EdgeSpec E g x y → y = scalarZero)
    (fm : Realize E ![f, domain, values] (mapsTo 0 1 2))
    (finite : Realize E ![support] finiteFormula)
    (supportSpec : SupportSpec E domain baseZero f support) :
    ∃ diagonal, Realize E ![diagonal, domain, scalars] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E diagonal x y ↔ E x domain ∧
        ∃ a g, EdgeSpec E f x a ∧ EdgeSpec E hom a g ∧ EdgeSpec E g x y) ∧
      ∃ diagonalSupport, Realize E ![diagonalSupport] finiteFormula ∧
        SupportSpec E domain scalarZero diagonal diagonalSupport := by
  have fInfo := (realize_mapsTo E ![f, domain, values] 0 1 2).mp fm
  have homInfo := (realize_mapsTo E ![hom, values, products] 0 1 2).mp homMap
  have total (x : M) (hx : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, hom] x) y) diagonalValue := by
    obtain ⟨a, fa, uniqueA⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fInfo.1).2 x hx
    have ha := fInfo.2 x a hx fa
    obtain ⟨g, ag, uniqueG⟩ := ((realize_functionOn E ![hom, values] 0 1).mp homInfo.1).2 a ha
    have hg := homInfo.2 a g ha ag
    have gInfo := (realize_mapsTo E ![g, domain, scalars] 0 1 2).mp (productMaps g hg)
    obtain ⟨y, gy, uniqueY⟩ := ((realize_functionOn E ![g, domain] 0 1).mp gInfo.1).2 x hx
    refine ⟨y, (realize_diagonalValue E f hom x y).mpr ⟨a, g, fa, ag, gy⟩, ?_⟩
    intro y' hy'
    obtain ⟨a', g', fa', ag', gy'⟩ := (realize_diagonalValue E f hom x y').mp hy'
    have ea := uniqueA a' fa'
    subst a'
    have eg := uniqueG g' ag'
    subst g'
    exact uniqueY y' gy'
  obtain ⟨diagonal, graph, edges⟩ := exists_functionGraph E model diagonalValue ![f, hom] domain total
  have spec (x y : M) : EdgeSpec E diagonal x y ↔ E x domain ∧
      ∃ a g, EdgeSpec E f x a ∧ EdgeSpec E hom a g ∧ EdgeSpec E g x y :=
    (realize_edge E ![diagonal, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_diagonalValue E f hom x y))
  have maps : Realize E ![diagonal, domain, scalars] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![diagonal, domain, scalars] 0 1 2).mpr ⟨graph, ?_⟩
    intro x y hx dy
    obtain ⟨_, a, g, fa, ag, gy⟩ := (spec x y).mp dy
    have ha := fInfo.2 x a hx fa
    have hg := homInfo.2 a g ha ag
    exact ((realize_mapsTo E ![g, domain, scalars] 0 1 2).mp (productMaps g hg)).2 x y hx gy
  obtain ⟨diagonalSupport, dspec⟩ := InternalVectorSupports.exists_vectorSupport E model diagonal scalarZero domain
  have finiteD : Realize E ![diagonalSupport] finiteFormula := by
    apply finite_of_subset E model finite
    intro x hx
    obtain ⟨xd, y, dy, nonzero⟩ := (dspec x).mp hx
    obtain ⟨_, a, g, fa, ag, gy⟩ := (spec x y).mp dy
    have an : a ≠ baseZero := by
      intro eq
      subst a
      exact nonzero (zeroImage g x y ag xd gy)
    exact (supportSpec x).mpr ⟨xd, a, fa, an⟩
  exact ⟨diagonal, maps, spec, diagonalSupport, finiteD, dspec⟩

end OAI.PartitionConsistency.InternalDiagonalCoefficientGraph

end

/- InternalDiagonalSumMap · Frederico Cançado, CC BY 4.0. -/
section

/-! A uniform internal map summing the diagonal coefficients. -/

namespace OAI.PartitionConsistency.InternalDiagonalSumMap

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalPointwiseOperations InternalWordFold InternalWordInduction InternalFunctionSpaces InternalGroupTable InternalFiniteCoefficientSum InternalDiagonalCoefficientGraph

variable {M : Type*} (E : M → M → Prop)

def DiagonalGraph (domain f hom graph : M) : Prop :=
  Realize E ![graph, domain] (functionOn 0 1) ∧
    ∀ x y, EdgeSpec E graph x y ↔ E x domain ∧
      ∃ a g, EdgeSpec E f x a ∧ EdgeSpec E hom a g ∧ EdgeSpec E g x y

def diagonalGraph : Formula 4 :=
  (functionOn 3 0).conj (.all (.all ((edge 3 4 5).iff
    ((Formula.mem 4 0).conj (rename ![1, 2, 4, 5] diagonalValue)))))

private theorem realize_diagonalGraph (domain f hom graph : M) :
    Realize E ![domain, f, hom, graph] diagonalGraph ↔ DiagonalGraph E domain f hom graph := by
  simp [diagonalGraph, DiagonalGraph, diagonalValue, Realize, realize_functionOn, realize_edge,
    Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]
  intro _ _
  constructor
  · intro h x y
    exact ⟨(h x y).1, fun ⟨hx, a, g, fa, ag, gy⟩ => (h x y).2 hx a g fa ag gy⟩
  · intro h x y
    exact ⟨(h x y).mp, fun hx a g fa ag gy => (h x y).mpr ⟨hx, a, g, fa, ag, gy⟩⟩

def diagonalSum : Formula 8 :=
  .ex ((rename ![0, 1, 2, 8] diagonalGraph).conj
    (rename ![3, 4, 5, 6, 0, 8, 7] coefficientSum))

private theorem realize_diagonalSum (domain f hom w scalars add zero result : M) :
    Realize E ![domain, f, hom, w, scalars, add, zero, result] diagonalSum ↔
      ∃ graph, DiagonalGraph E domain f hom graph ∧
        CoefficientSum E w scalars add zero domain graph result := by
  have envGraph (graph : M) : Fin.snoc ![domain, f, hom, w, scalars, add, zero, result] graph ∘
      ![0, 1, 2, 8] = ![domain, f, hom, graph] := by
    funext i; fin_cases i <;> rfl
  have envSum (graph : M) : Fin.snoc ![domain, f, hom, w, scalars, add, zero, result] graph ∘
      ![3, 4, 5, 6, 0, 8, 7] = ![w, scalars, add, zero, domain, graph, result] := by
    funext i; fin_cases i <;> rfl
  simp only [diagonalSum, Realize, realize_rename, envGraph, envSum,
    realize_diagonalGraph, realize_coefficientSum]

private theorem coefficientSum_output {w scalars add zero domain graph result : M}
    (sum : CoefficientSum E w scalars add zero domain graph result) : E result scalars := by
  obtain ⟨_, _, n, enumeration, letters, code, _, _, _, _, _, _, fold⟩ := sum
  obtain ⟨length, word, trace, ⟨n', f', k, _, _, _, run⟩, _, edge⟩ := fold
  have info := (realize_mapsTo E ![trace, k, scalars] 0 1 2).mp run.2.1
  exact info.2 length result (edge_mem_domain E info.1 edge) edge

/-- Summing each internally defined diagonal produces a single internal graph.
The zero-image hypothesis ensures the sums are finite. -/
theorem exists_diagonalSumMap (model : Models E ZF)
    {domain values baseZero scalars scalarSquare add scalarZero products hom inputs w : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars scalarSquare add scalarZero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (homMap : Realize E ![hom, values, products] (mapsTo 0 1 2))
    (productMaps : ∀ g, E g products → Realize E ![g, domain, scalars] (mapsTo 0 1 2))
    (zeroImage : ∀ g x y, EdgeSpec E hom baseZero g → E x domain → EdgeSpec E g x y → y = scalarZero)
    (inputsSpec : ∀ f, E f inputs → Realize E ![f, domain, values] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support) :
    ∃ sumMap, Realize E ![sumMap, inputs, scalars] (mapsTo 0 1 2) ∧
      ∀ f result, EdgeSpec E sumMap f result ↔ E f inputs ∧
        ∃ graph, DiagonalGraph E domain f hom graph ∧
          CoefficientSum E w scalars add scalarZero domain graph result := by
  let φ : Formula 8 := rename ![0, 6, 1, 2, 3, 4, 5, 7] diagonalSum
  let params : Fin 6 → M := ![domain, hom, w, scalars, add, scalarZero]
  have meaning (f result : M) :
      Realize E (Fin.snoc (Fin.snoc params f) result) φ ↔
        ∃ graph, DiagonalGraph E domain f hom graph ∧
          CoefficientSum E w scalars add scalarZero domain graph result := by
    have env : (Fin.snoc (Fin.snoc params f) result) ∘ ![0, 6, 1, 2, 3, 4, 5, 7] =
        ![domain, f, hom, w, scalars, add, scalarZero, result] := by
      funext i; fin_cases i <;> rfl
    simpa only [φ, realize_rename, env] using
      (realize_diagonalSum E domain f hom w scalars add scalarZero result)
  have graphUnique (f graph other : M) (a : DiagonalGraph E domain f hom graph)
      (b : DiagonalGraph E domain f hom other) : other = graph :=
    graph_eq_of_edges E model b.1 a.1 fun x y => (b.2 x y).trans (a.2 x y).symm
  have total (f : M) (hf : E f inputs) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc params f) result) φ := by
    obtain ⟨fm, support, fs, ss⟩ := inputsSpec f hf
    obtain ⟨graph, gm, ge, dSupport, df, ds⟩ :=
      exists_finiteDiagonalGraph E model homMap productMaps zeroImage fm fs ss
    have dg : DiagonalGraph E domain f hom graph :=
      ⟨((realize_mapsTo E ![graph, domain, scalars] 0 1 2).mp gm).1, ge⟩
    obtain ⟨result, ⟨_, sum⟩, unique⟩ :=
      existsUnique_coefficientSum E model omegaSpec group comm gm df ds
    refine ⟨result, (meaning f result).mpr ⟨graph, dg, sum⟩, ?_⟩
    intro other ho
    obtain ⟨g, gspec, otherSum⟩ := (meaning f other).mp ho
    have eq := graphUnique f graph g dg gspec
    subst g
    have otherIn : E other scalars := coefficientSum_output E otherSum
    exact unique other ⟨otherIn, otherSum⟩
  obtain ⟨sumMap, graph, edges⟩ := exists_functionGraph E model φ params inputs total
  have spec (f result : M) : EdgeSpec E sumMap f result ↔ E f inputs ∧
      ∃ g, DiagonalGraph E domain f hom g ∧ CoefficientSum E w scalars add scalarZero domain g result :=
    (realize_edge E ![sumMap, f, result] 0 1 2).symm.trans
      ((edges f result).trans (and_congr_right fun _ => meaning f result))
  refine ⟨sumMap, (realize_mapsTo E ![sumMap, inputs, scalars] 0 1 2).mpr ⟨graph, ?_⟩, spec⟩
  intro f result hf edge
  obtain ⟨_, g, gspec, sum⟩ := (spec f result).mp edge
  obtain ⟨fm, support, fs, ss⟩ := inputsSpec f hf
  obtain ⟨canonical, cm, ce, cs, cf, css⟩ :=
    exists_finiteDiagonalGraph E model homMap productMaps zeroImage fm fs ss
  have eq := graphUnique f canonical g
    ⟨((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp cm).1, ce⟩ gspec
  subst g
  exact coefficientSum_output E sum

end OAI.PartitionConsistency.InternalDiagonalSumMap

end

/- InternalMappedGroupFold · Frederico Cançado, CC BY 4.0. -/
section

/-! Reordering folds whose letters map into a commutative group. -/

namespace OAI.PartitionConsistency.InternalMappedGroupFold

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalWordConcatenationRange InternalWordPadding InternalWordInjectivity InternalWordConcatenation InternalWordMonoid InternalGroupEvaluationProduct InternalGroupTable InternalAlignedWordFolds InternalEnumerationReordering InternalTranspositionInduction

variable {M : Type*} (E : M → M → Prop)

/-- A word fold using a letter-value map agrees with the group fold of its
pointwise images. -/
theorem mappedFold_eq_groupFold (model : Models E ZF)
    {w alphabet values carrier square op zero action n word mapped code mappedCode x y : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v result)
    (pair : OrderedPairSpec E code n word) (mappedPair : OrderedPairSpec E mappedCode n mapped)
    (aligned : ∀ i letter value, E i n → EdgeSpec E word i letter → EdgeSpec E mapped i value →
      EdgeSpec E values letter value)
    (fold : WordFold E w alphabet action carrier zero code x)
    (mappedFold : WordFold E w carrier op carrier zero mappedCode y) : x = y := by
  let identity : Formula 2 := Formula.equal 0 1
  obtain ⟨idGraph, _, idEdges⟩ := exists_functionGraph E model identity Fin.elim0 carrier (by
    intro x _
    exact ⟨x, rfl, fun y h => h.symm⟩)
  have idSpec (a b : M) : EdgeSpec E idGraph a b ↔ E a carrier ∧ a = b := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 a) b) identity ↔ a = b := by rfl
    exact (realize_edge E ![idGraph, a, b] 0 1 2).symm.trans
      ((idEdges a b).trans (and_congr_right fun _ => meaning))
  have related := wordFold_simulate_aligned E model omegaSpec pair mappedPair fold mappedFold
    (EdgeSpec E values) aligned ((idSpec zero zero).mpr ⟨group.1, rfl⟩) (by
      intro a b letter value a' b' ha hb hl hv image hab stepA stepB
      have eq := ((idSpec a b).mp hab).2
      subst b
      obtain ⟨_, _, value', image', addition⟩ := (actionStep a letter a').mp stepA
      -- Both letter images agree because the mapped fold fixes the same value.
      -- The operation result is then uniquely determined by its graph.
      have valueEq : value' = value := by
        have valuesInfo := (realize_mapsTo E ![values, alphabet, carrier] 0 1 2).mp valuesMap
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![values, alphabet] 0 1).mp valuesInfo.1).2 letter hl
        exact (unique value' image').trans (unique value image).symm
      subst value'
      obtain ⟨p, pp, ep⟩ := addition
      obtain ⟨q, qq, eq⟩ := stepB
      have samePair := orderedPair_unique E model qq pp
      subst q
      have opInfo := (realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1
      have pIn := edge_mem_domain E opInfo.1 ep
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![op, square] 0 1).mp opInfo.1).2 p pIn
      have resultEq := (unique a' ep).trans (unique b' eq).symm
      have a'In := opInfo.2 p a' pIn ep
      exact (idSpec a' b').mpr ⟨a'In, resultEq⟩)
  exact ((idSpec x y).mp related).2

/-- Evaluating mapped letters gives the same fold as evaluating their images. -/
theorem exists_mappedWordFold (model : Models E ZF)
    {w alphabet values carrier square op zero action n word code value : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (group : GroupTable E carrier square op zero)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v result)
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (fold : WordFold E w alphabet action carrier zero code value) :
    ∃ mapped mappedCode, Realize E ![mapped, n, carrier] (mapsTo 0 1 2) ∧
      OrderedPairSpec E mappedCode n mapped ∧
      (∀ i result, EdgeSpec E mapped i result ↔ E i n ∧
        ∃ letter, EdgeSpec E word i letter ∧ EdgeSpec E values letter result) ∧
      WordFold E w carrier op carrier zero mappedCode value := by
  obtain ⟨mapped, mappedMap, mappedEdges⟩ := exists_composition E model wordMap valuesMap
  obtain ⟨mappedCode, mappedPair⟩ := orderedPair_exists E model n mapped
  have codeSpec : Realize E ![w, carrier, mappedCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, mappedCode] 0 1 2).mpr ⟨n, hn, mapped, mappedMap, mappedPair⟩
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  obtain ⟨out, ⟨_, outFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeSpec
  have outFold' := (realize_wordFold E ![w, carrier, op, carrier, zero, mappedCode, out] 0 1 2 3 4 5 6).mp outFold
  have wordInfo := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
  have aligned (i letter result : M) (hi : E i n) (el : EdgeSpec E word i letter)
      (er : EdgeSpec E mapped i result) : EdgeSpec E values letter result := by
    obtain ⟨_, other, eo, mapEdge⟩ := (mappedEdges i result).mp er
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordInfo.1).2 i hi
    have eq := (unique other eo).trans (unique letter el).symm
    exact eq ▸ mapEdge
  have same := mappedFold_eq_groupFold E model omegaSpec group valuesMap actionStep
    pair mappedPair aligned fold outFold'
  exact ⟨mapped, mappedCode, mappedMap, mappedPair, mappedEdges, same.symm ▸ outFold'⟩

/-- Reordering letters preserves the fold of their values in a commutative group. -/
theorem mappedFold_reordering_invariant (model : Models E ZF)
    {w alphabet values carrier square op zero action left right x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v result)
    (reorder : WordReordering E w alphabet left right)
    (leftFold : WordFold E w alphabet action carrier zero left x)
    (rightFold : WordFold E w alphabet action carrier zero right y) : x = y := by
  obtain ⟨n, m, f, g, reindex, hn, hm, pairL, pairR, fMap, gMap, reInj, reSurj, matchTags⟩ := reorder
  obtain ⟨fMapped, leftMapped, fMappedMap, leftMappedPair, fEdges, fa⟩ :=
    exists_mappedWordFold E model omegaSpec hn group valuesMap actionStep fMap pairL leftFold
  obtain ⟨gMapped, rightMapped, gMappedMap, rightMappedPair, gEdges, gb⟩ :=
    exists_mappedWordFold E model omegaSpec hm group valuesMap actionStep gMap pairR rightFold
  have reMap := (realize_mapsTo E ![reindex, n, m] 0 1 2).mp
    ((realize_injection E ![reindex, n, m] 0 1 2).mp reInj).1
  have mappedReorder : WordReordering E w carrier leftMapped rightMapped := by
    refine ⟨n, m, fMapped, gMapped, reindex, hn, hm, leftMappedPair, rightMappedPair,
      fMappedMap, gMappedMap, reInj, reSurj, ?_⟩
    intro i j value re fv
    have hi := edge_mem_domain E reMap.1 re
    have hj := reMap.2 i j hi re
    obtain ⟨_, letter, fl, lv⟩ := (fEdges i value).mp fv
    exact (gEdges j value).mpr ⟨hj, letter, matchTags i j letter re fl, lv⟩
  exact wordFold_reordering_invariant E model omegaSpec group comm
    leftMapped rightMapped x y mappedReorder fa gb

/-- A word whose letter values are all the group identity folds to the identity. -/
theorem mappedFold_all_zero (model : Models E ZF)
    {w alphabet values carrier square op zero action n word code result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (group : GroupTable E carrier square op zero)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v result)
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (allZero : ∀ i letter value, EdgeSpec E word i letter → EdgeSpec E values letter value → value = zero)
    (fold : WordFold E w alphabet action carrier zero code result) : result = zero := by
  obtain ⟨mapped, mappedCode, mappedMap, mappedPair, edges, mappedFold⟩ :=
    exists_mappedWordFold E model omegaSpec hn group valuesMap actionStep wordMap pair fold
  have codeSpec : Realize E ![w, carrier, mappedCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, mappedCode] 0 1 2).mpr ⟨n, hn, mapped, mappedMap, mappedPair⟩
  have zeroSpec : Realize E (Fin.snoc ![zero] mappedCode) zeroWord :=
    (realize_zeroWord E zero mappedCode).mpr ⟨n, mapped, mappedPair, by
      intro i value edge
      obtain ⟨_, letter, le, ve⟩ := (edges i value).mp edge
      exact allZero i letter value le ve⟩
  have zeroFold := wordFold_zeroLetters E model omegaSpec group codeSpec zeroSpec
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  obtain ⟨_, _, unique⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeSpec
  exact (unique result ⟨wordFold_mem E mappedFold, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr mappedFold⟩).trans
    (unique zero ⟨group.1, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr zeroFold⟩).symm

/-- Appending letters whose values are the identity preserves the fold. -/
theorem mappedFold_zero_suffix (model : Models E ZF)
    {w alphabet words values carrier square op zero product action left right result x v y n word : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op zero)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (cart : Realize E ![product, carrier, alphabet] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v result)
    (leftMem : E left words) (rightMem : E right words)
    (hn : E n w) (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E right n word)
    (allZero : ∀ i letter value, EdgeSpec E word i letter → EdgeSpec E values letter value → value = zero)
    (leftFold : WordFold E w alphabet action carrier zero left x)
    (rightFold : WordFold E w alphabet action carrier zero right v)
    (concat : WordConcatenation E w alphabet words left right result)
    (resultFold : WordFold E w alphabet action carrier zero result y) : x = y := by
  have vz := mappedFold_all_zero E model omegaSpec hn group valuesMap actionStep wordMap pair allZero rightFold
  subst v
  have step := wordFold_group_concat E model omegaSpec wordsSpec group valuesMap cart actionMap actionStep
    leftMem rightMem leftFold concat rightFold resultFold
  have identity := (group.2.2.2.2.1 x (wordFold_mem E leftFold)).2
  obtain ⟨p, pp, ep⟩ := identity
  obtain ⟨q, qq, eq⟩ := step
  have pq := orderedPair_unique E model qq pp
  subst q
  have opOn := ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1).1
  have hp := edge_mem_domain E opOn ep
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![op, square] 0 1).mp opOn).2 p hp
  exact (unique x ep).trans (unique y eq).symm

/-- An injective word can be padded with distinct identity-valued letters. -/
theorem mappedFold_padding_invariant (model : Models E ZF)
    {w alphabet values carrier square op zero product action original padded x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (cart : Realize E ![product, carrier, alphabet] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v result)
    (originalInj : WordInjective E w alphabet original) (paddedInj : WordInjective E w alphabet padded)
    (retained : ∀ letter, WordOccurs E original letter → WordOccurs E padded letter)
    (addedZero : ∀ letter value, WordOccurs E padded letter → ¬ WordOccurs E original letter →
      EdgeSpec E values letter value → value = zero)
    (originalFold : WordFold E w alphabet action carrier zero original x)
    (paddedFold : WordFold E w alphabet action carrier zero padded y) : x = y := by
  classical
  obtain ⟨suffix, n, f, suffixInj, suffixPair, fInj, suffixRange⟩ :=
    exists_wordDifference E model omegaSpec paddedInj
  obtain ⟨words, wordSet⟩ := exists_wordCodes E model w alphabet
  have wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2) :=
    (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mpr wordSet
  have originalCode : Realize E ![w, alphabet, original] (wordCode 0 1 2) := by
    obtain ⟨n, word, hn, inj, pair⟩ := originalInj
    exact (realize_wordCode E ![w, alphabet, original] 0 1 2).mpr
      ⟨n, hn, word, ((realize_injection E ![word, n, alphabet] 0 1 2).mp inj).1, pair⟩
  have suffixCode : Realize E ![w, alphabet, suffix] (wordCode 0 1 2) := by
    obtain ⟨n, word, hn, inj, pair⟩ := suffixInj
    exact (realize_wordCode E ![w, alphabet, suffix] 0 1 2).mpr
      ⟨n, hn, word, ((realize_injection E ![word, n, alphabet] 0 1 2).mp inj).1, pair⟩
  have originalMem := (wordSet original).mpr originalCode
  have suffixMem := (wordSet suffix).mpr suffixCode
  obtain ⟨intermediate, ⟨intermediateMem, concat⟩, _⟩ := existsUnique_wordConcatenation E model omegaSpec wordsSpec originalMem suffixMem
  have concat' := (realize_wordConcatenation E ![w, alphabet, words, original, suffix, intermediate] 0 1 2 3 4 5).mp concat
  have disjoint (letter : M) (left : WordOccurs E original letter) (right : WordOccurs E suffix letter) : False :=
    ((suffixRange letter).mp right).2 left
  have targetRange (letter : M) : WordOccurs E padded letter ↔
      WordOccurs E original letter ∨ WordOccurs E suffix letter := by
    constructor
    · intro occurs
      by_cases old : WordOccurs E original letter
      · exact .inl old
      · exact .inr ((suffixRange letter).mpr ⟨occurs, old⟩)
    · rintro (old | extra)
      · exact retained letter old
      · exact ((suffixRange letter).mp extra).1
  have reorder := wordConcatenation_reordering_of_range E model omegaSpec originalInj suffixInj paddedInj
    disjoint concat' targetRange
  have fMap := ((realize_injection E ![f, n, alphabet] 0 1 2).mp fInj).1
  have suffixOn := ((realize_mapsTo E ![f, n, alphabet] 0 1 2).mp fMap).1
  have hn : E n w := by
    obtain ⟨m, g, hm, _, pair⟩ := suffixInj
    have eq := orderedPair_injective E pair suffixPair
    exact eq.1 ▸ hm
  have zeroTerms (i letter value : M) (edge : EdgeSpec E f i letter) (ve : EdgeSpec E values letter value) : value = zero := by
    have hi := edge_mem_domain E suffixOn edge
    have occurs : WordOccurs E suffix letter := ⟨n, f, i, suffixPair, hi, edge⟩
    exact addedZero letter value ((suffixRange letter).mp occurs).1 ((suffixRange letter).mp occurs).2 ve
  obtain ⟨v, ⟨_, vFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart actionMap group.1 suffixCode
  obtain ⟨z, ⟨_, zFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart actionMap group.1 ((wordSet intermediate).mp intermediateMem)
  have vf := (realize_wordFold E ![w, alphabet, action, carrier, zero, suffix, v] 0 1 2 3 4 5 6).mp vFold
  have zf := (realize_wordFold E ![w, alphabet, action, carrier, zero, intermediate, z] 0 1 2 3 4 5 6).mp zFold
  have first := mappedFold_zero_suffix E model omegaSpec wordsSpec group valuesMap cart actionMap actionStep
    originalMem suffixMem hn fMap suffixPair zeroTerms originalFold vf concat' zf
  exact first.trans (mappedFold_reordering_invariant E model omegaSpec group comm valuesMap actionStep reorder zf paddedFold)








end OAI.PartitionConsistency.InternalMappedGroupFold

end

/- InternalFiniteIndexedPadding · Frederico Cançado, CC BY 4.0. -/
section

/-! Zero extension of internally finite indexed sums. -/

namespace OAI.PartitionConsistency.InternalFiniteIndexedPadding

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalWordInduction InternalGroupTable InternalFiniteSets
open InternalWordInjectivity InternalWordConcatenationRange InternalGroupWordEvaluation
open InternalFiniteIndexedFold InternalMappedGroupFold

variable {M : Type*} (E : M → M → Prop)

/-- Enumerating indices and folding their assigned values can be represented
by a fold of the index labels themselves. -/
theorem indexedFold_as_labelFold (model : Models E ZF)
    {w carrier square op zero indexSet alphabet values product action result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E carrier square op zero)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (cart : Realize E ![product, carrier, alphabet] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v result)
    (subset : ∀ i, E i indexSet → E i alphabet)
    (fold : FiniteIndexedFold E w carrier op zero indexSet values result) :
    ∃ code, WordInjective E w alphabet code ∧
      (∀ i, WordOccurs E code i ↔ E i indexSet) ∧
      WordFold E w alphabet action carrier zero code result := by
  obtain ⟨n, en, letters, valueCode, hn, enInj, enSurj, lettersMap, edges, valuePair, valueFold⟩ := fold
  have info := (realize_injection E ![en, n, indexSet] 0 1 2).mp enInj
  have map := (realize_mapsTo E ![en, n, indexSet] 0 1 2).mp info.1
  have enAlphabet : Realize E ![en, n, alphabet] (injection 0 1 2) :=
    (realize_injection E ![en, n, alphabet] 0 1 2).mpr
      ⟨(realize_mapsTo E ![en, n, alphabet] 0 1 2).mpr
        ⟨map.1, fun i a hi edge => subset a (map.2 i a hi edge)⟩, info.2⟩
  obtain ⟨code, pair⟩ := orderedPair_exists E model n en
  have codeSpec : Realize E ![w, alphabet, code] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr
      ⟨n, hn, en, ((realize_injection E ![en, n, alphabet] 0 1 2).mp enAlphabet).1, pair⟩
  obtain ⟨out, ⟨_, outFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart actionMap group.1 codeSpec
  have outFold' := (realize_wordFold E ![w, alphabet, action, carrier, zero, code, out] 0 1 2 3 4 5 6).mp outFold
  have aligned (i letter value : M) (hi : E i n) (el : EdgeSpec E en i letter)
      (ev : EdgeSpec E letters i value) : EdgeSpec E values letter value := by
    obtain ⟨_, other, eo, valueEdge⟩ := (edges i value).mp ev
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![en, n] 0 1).mp map.1).2 i hi
    have eq := (unique other eo).trans (unique letter el).symm
    exact eq ▸ valueEdge
  have same := mappedFold_eq_groupFold E model omegaSpec group valuesMap actionStep pair valuePair aligned outFold' valueFold
  refine ⟨code, ⟨n, en, hn, enAlphabet, pair⟩, ?_, same ▸ outFold'⟩
  intro i
  constructor
  · rintro ⟨m, f, j, otherPair, hj, edge⟩
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E otherPair pair
    exact map.2 j i hj edge
  · intro hi
    obtain ⟨j, hj, edge⟩ := ((realize_surjection E ![en, n, indexSet] 0 1 2).mp enSurj).2 i hi
    exact ⟨n, en, j, pair, hj, edge⟩

/-- Extending an internally finite index set by zero-valued indices leaves
its commutative group fold unchanged. -/
theorem finiteIndexedFold_zero_extension (model : Models E ZF)
    {w carrier square op zero small large values x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (valuesMap : Realize E ![values, large, carrier] (mapsTo 0 1 2))
    (subset : ∀ i, E i small → E i large)
    (addedZero : ∀ i value, E i large → ¬ E i small → EdgeSpec E values i value → value = zero)
    (smallFold : FiniteIndexedFold E w carrier op zero small values x)
    (largeFold : FiniteIndexedFold E w carrier op zero large values y) : x = y := by
  obtain ⟨product, action, cart, actionMap, actionStep⟩ := exists_groupLetterAction E model group valuesMap
  obtain ⟨left, leftInj, leftRange, leftFold⟩ := indexedFold_as_labelFold E model omegaSpec group valuesMap cart actionMap actionStep subset smallFold
  obtain ⟨right, rightInj, rightRange, rightFold⟩ := indexedFold_as_labelFold E model omegaSpec group valuesMap cart actionMap actionStep (fun _ h => h) largeFold
  apply mappedFold_padding_invariant E model omegaSpec group comm valuesMap cart actionMap actionStep leftInj rightInj
  · intro i hi
    exact (rightRange i).mpr (subset i ((leftRange i).mp hi))
  · intro i value hi notLeft edge
    exact addedZero i value ((rightRange i).mp hi) (fun h => notLeft ((leftRange i).mpr h)) edge
  · exact leftFold
  · exact rightFold




end OAI.PartitionConsistency.InternalFiniteIndexedPadding

end

/- InternalCoefficientSumExtension · Frederico Cançado, CC BY 4.0. -/
section

/-! Expressing a coefficient sum over a larger finite set. -/

namespace OAI.PartitionConsistency.InternalCoefficientSumExtension

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteSets InternalFiniteIndexedFold
open InternalFiniteIndexedPadding InternalFiniteCoefficientSum

variable {M : Type*} (E : M → M → Prop)

/-- A finite support sum can be taken over any finite set containing
that support and contained in the domain of the coefficient graph. -/
theorem coefficientSum_over_finite_superset (model : Models E ZF)
    {w carrier square op zero domain graph support large value : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (graphMap : Realize E ![graph, domain, carrier] (mapsTo 0 1 2))
    (supportSpec : SupportSpec E domain zero graph support)
    (finite : Realize E ![large] finiteFormula)
    (subDomain : ∀ i, E i large → E i domain)
    (subSupport : ∀ i, E i support → E i large)
    (fold : FiniteIndexedFold E w carrier op zero support graph value) :
    FiniteIndexedFold E w carrier op zero large graph value := by
  classical
  have graphInfo := (realize_mapsTo E ![graph, domain, carrier] 0 1 2).mp graphMap
  obtain ⟨restricted, restrictedOn, restriction⟩ := exists_graphRestriction E model graphInfo.1 subDomain
  have restrictedMap : Realize E ![restricted, large, carrier] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, large, carrier] 0 1 2).mpr
      ⟨restrictedOn, fun i a hi edge => graphInfo.2 i a (subDomain i hi) ((restriction i a).mp edge).2⟩
  obtain ⟨other, _, otherFold⟩ := exists_finiteIndexedFold E model omegaSpec group finite restrictedMap
  obtain ⟨n, en, letters, code, hn, inj, surj, lettersMap, edges, pair, wordFold⟩ := otherFold
  have enInfo := (realize_mapsTo E ![en, n, large] 0 1 2).mp
    ((realize_injection E ![en, n, large] 0 1 2).mp inj).1
  have graphEdges (i a : M) : EdgeSpec E letters i a ↔ E i n ∧
      ∃ x, EdgeSpec E en i x ∧ EdgeSpec E graph x a := by
    rw [edges i a]
    constructor
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, ((restriction x a).mp ev).2⟩
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, (restriction x a).mpr ⟨enInfo.2 i x hi ex, ev⟩⟩
  have largeFold : FiniteIndexedFold E w carrier op zero large graph other :=
    ⟨n, en, letters, code, hn, inj, surj, lettersMap, graphEdges, pair, wordFold⟩
  obtain ⟨m, em, smallLetters, smallCode, hm, smallInj, smallSurj, smallMap, smallEdges, smallPair, smallWordFold⟩ := fold
  have emInfo := (realize_mapsTo E ![em, m, support] 0 1 2).mp
    ((realize_injection E ![em, m, support] 0 1 2).mp smallInj).1
  have restrictedEdges (i a : M) : EdgeSpec E smallLetters i a ↔ E i m ∧
      ∃ x, EdgeSpec E em i x ∧ EdgeSpec E restricted x a := by
    rw [smallEdges i a]
    constructor
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, (restriction x a).mpr ⟨subSupport x (emInfo.2 i x hi ex), ev⟩⟩
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, ((restriction x a).mp ev).2⟩
  have smallRestricted : FiniteIndexedFold E w carrier op zero support restricted value :=
    ⟨m, em, smallLetters, smallCode, hm, smallInj, smallSurj, smallMap, restrictedEdges, smallPair, smallWordFold⟩
  have zeroExtra (i a : M) (hi : E i large) (notSupport : ¬ E i support)
      (edge : EdgeSpec E restricted i a) : a = zero := by
    by_contra ne
    exact notSupport ((supportSpec i).mpr ⟨subDomain i hi, a, ((restriction i a).mp edge).2, ne⟩)
  have same := finiteIndexedFold_zero_extension E model omegaSpec group comm restrictedMap subSupport zeroExtra smallRestricted
    ⟨n, en, letters, code, hn, inj, surj, lettersMap, edges, pair, wordFold⟩
  exact same.symm ▸ largeFold



end OAI.PartitionConsistency.InternalCoefficientSumExtension

end
