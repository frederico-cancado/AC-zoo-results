import InternalWeightedBlockHomogeneity
import InternalAlignedFoldAddition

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

#print axioms weightedBlockMap_is_linear

#print axioms weightedOutput_preserves_add

#print axioms weightedOutput_add_coordinate

end OAI.PartitionConsistency.InternalWeightedBlockAdditivity
