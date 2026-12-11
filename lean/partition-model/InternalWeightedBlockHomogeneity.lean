import InternalFiniteFoldScaling
import InternalWeightedBlockMap
import InternalScalarActionLaws

/-! Homogeneity of weighted block coefficients, conditional on reordering
invariance. -/

namespace OAI.PartitionConsistency.InternalWeightedBlockHomogeneity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFields InternalFunctionVectorSpace
open InternalEnumerationReordering InternalFiniteIndexedFold InternalFiniteFoldScaling
open InternalWeightedBlockMap InternalWeightedBlockOutput InternalScalarActionLaws InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- In a commutative scalar multiplication table, scaling the source before
or after multiplying by its weight gives the same result. -/
theorem weightedScale_commutes (model : Models E ZF)
    {scalars square add mul zero one scalar weight coefficient scaledCoefficient weighted weightedScaled : M}
    (field : FieldTable E scalars square add mul zero one)
    (scalarIn : E scalar scalars) (weightIn : E weight scalars) (coefficientIn : E coefficient scalars)
    (weightedIn : E weighted scalars)
    (sourceScale : StepValue E mul scalar coefficient scaledCoefficient)
    (weightedStep : StepValue E mul weight coefficient weighted)
    (scaledWeightedStep : StepValue E mul weight scaledCoefficient weightedScaled) :
    StepValue E mul scalar weighted weightedScaled := by
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨sw, ⟨swIn, stepSW⟩, _⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap scalarIn weightIn
  obtain ⟨ws, ⟨_, stepWS⟩, _⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap weightIn scalarIn
  have eq := field.mulComm scalar weight sw ws scalarIn weightIn stepSW stepWS
  subst ws
  obtain ⟨middle, ⟨_, middleStep⟩, _⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap swIn coefficientIn
  obtain ⟨out, ⟨_, outStep⟩, _⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap scalarIn weightedIn
  have left := field.scalarLaws.mulAssoc scalar weight coefficient sw weighted middle out
    scalarIn weightIn coefficientIn stepSW weightedStep middleStep outStep
  have right := field.scalarLaws.mulAssoc weight scalar coefficient sw scaledCoefficient middle weightedScaled
    weightIn scalarIn coefficientIn stepWS sourceScale middleStep scaledWeightedStep
  have same := right.symm.trans left
  exact same.symm ▸ outStep

/-- Values of a weighted product graph lie in the scalar carrier. -/
theorem weightedProduct_value_mem
    {domain scalars square add mul zero one weights source weighted c a : M}
    (field : FieldTable E scalars square add mul zero one)
    (weightMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (sourceMap : Realize E ![source, domain, scalars] (mapsTo 0 1 2))
    (product : WeightedProduct E domain weights source mul weighted)
    (edge : EdgeSpec E weighted c a) : E a scalars := by
  obtain ⟨hc, weight, coefficient, ew, es, step⟩ := (product.2 c a).mp edge
  have weightIn := ((realize_mapsTo E ![weights, domain, scalars] 0 1 2).mp weightMap).2 c weight hc ew
  have coefficientIn := ((realize_mapsTo E ![source, domain, scalars] 0 1 2).mp sourceMap).2 c coefficient hc es
  obtain ⟨pair, pairSpec, pairEdge⟩ := step
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have pairIn := ((realize_cartesian E ![square, scalars, scalars] 0 1 2).mp cart pair).mpr
    ⟨weight, coefficient, weightIn, coefficientIn, pairSpec⟩
  exact ((realize_mapsTo E ![mul, square, scalars] 0 1 2).mp field.scalarLaws.mulMap).2 pair a pairIn pairEdge

/-- For corresponding output coordinates, scaling the source scales the
weighted block result, conditional on finite-fold reordering invariance. -/
theorem weightedOutput_scale_coordinate (model : Models E ZF)
    {w domain indices blocks scalars square add mul zero one weights source scaledSource result scaledResult scalar i a b : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (scalarIn : E scalar scalars) (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (sourceMap : Realize E ![source, domain, scalars] (mapsTo 0 1 2))
    (scaledSourceMap : Realize E ![scaledSource, domain, scalars] (mapsTo 0 1 2))
    (sourceScale : ∀ c x y, E c domain → EdgeSpec E source c x → EdgeSpec E scaledSource c y →
      StepValue E mul scalar x y)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (output : WeightedOutput E w scalars add zero domain indices blocks weights mul source result)
    (scaledOutput : WeightedOutput E w scalars add zero domain indices blocks weights mul scaledSource scaledResult)
    (iIn : E i indices) (edgeA : EdgeSpec E result i a) (edgeB : EdgeSpec E scaledResult i b)
    (invariant : ∀ x y u v, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x u → WordFold E w scalars add scalars zero y v → u = v) :
    StepValue E mul scalar a b := by
  obtain ⟨weighted, weightedSpec, _, resultEdges⟩ := output
  obtain ⟨weighted', weightedSpec', _, scaledResultEdges⟩ := scaledOutput
  obtain ⟨block, values, blockEdge, valuesGraph, valuesEdges, fold⟩ :=
    (realize_weightedBlockValue E ![w, scalars, add, zero, blocks, weighted, i, a] 0 1 2 3 4 5 6 7).mp
      ((resultEdges i a).mp edgeA).2
  obtain ⟨block', values', blockEdge', valuesGraph', valuesEdges', scaledFold⟩ :=
    (realize_weightedBlockValue E ![w, scalars, add, zero, blocks, weighted', i, b] 0 1 2 3 4 5 6 7).mp
      ((scaledResultEdges i b).mp edgeB).2
  obtain ⟨_, _, uniqueBlock⟩ := ((realize_functionOn E ![blocks, indices] 0 1).mp blocksGraph).2 i iIn
  have eqBlock := (uniqueBlock block' blockEdge').trans (uniqueBlock block blockEdge).symm
  subst block'
  have vm : Realize E ![values, block, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![values, block, scalars] 0 1 2).mpr ⟨valuesGraph, by
      intro c x _ edge
      exact weightedProduct_value_mem E field weightsMap sourceMap weightedSpec ((valuesEdges c x).mp edge).2⟩
  have vm' : Realize E ![values', block, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![values', block, scalars] 0 1 2).mpr ⟨valuesGraph', by
      intro c x _ edge
      exact weightedProduct_value_mem E field weightsMap scaledSourceMap weightedSpec' ((valuesEdges' c x).mp edge).2⟩
  apply finiteIndexedFold_scale_of_pointwise E model omegaSpec field.scalarLaws scalarIn vm vm' ?_ fold scaledFold invariant
  intro c x y hc ex ey
  obtain ⟨domainC, weight, coefficient, ew, es, original⟩ := (weightedSpec.2 c x).mp ((valuesEdges c x).mp ex).2
  obtain ⟨_, weight', coefficient', ew', es', scaled⟩ := (weightedSpec'.2 c y).mp ((valuesEdges' c y).mp ey).2
  have weightInfo := (realize_mapsTo E ![weights, domain, scalars] 0 1 2).mp weightsMap
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![weights, domain] 0 1).mp weightInfo.1).2 c domainC
  have sameWeight := (unique weight' ew').trans (unique weight ew).symm
  subst weight'
  have weightIn := weightInfo.2 c weight domainC ew
  have coefficientIn := ((realize_mapsTo E ![source, domain, scalars] 0 1 2).mp sourceMap).2 c coefficient domainC es
  have xIn := ((realize_mapsTo E ![values, block, scalars] 0 1 2).mp vm).2 c x hc ex
  exact weightedScale_commutes E model field scalarIn weightIn coefficientIn xIn
    (sourceScale c coefficient coefficient' domainC es es') original scaled

/-- The weighted block output commutes with scalar action, conditional on
fold invariance under word reordering. -/
theorem weightedOutput_preserves_smul (model : Models E ZF)
    {w domain indices blocks scalars square add mul zero one weights inputs outputs inputAction outputAction
      source scaledSource result scaledResult expected scalar : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (scalarIn : E scalar scalars) (weightsMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (inputSpec : ActionSpec E domain scalars inputs mul inputAction)
    (outputSpec : ActionSpec E indices scalars outputs mul outputAction)
    (sourceIn : E source inputs) (scaledSourceIn : E scaledSource inputs)
    (resultIn : E result outputs) (scaledResultIn : E scaledResult outputs) (expectedIn : E expected outputs)
    (sourceScale : StepValue E inputAction scalar source scaledSource)
    (outputScale : StepValue E outputAction scalar result expected)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (output : WeightedOutput E w scalars add zero domain indices blocks weights mul source result)
    (scaledOutput : WeightedOutput E w scalars add zero domain indices blocks weights mul scaledSource scaledResult)
    (invariant : ∀ x y u v, WordReordering E w scalars x y →
      WordFold E w scalars add scalars zero x u → WordFold E w scalars add scalars zero y v → u = v) :
    scaledResult = expected := by
  have sourceMap := inputSpec.1 source sourceIn
  have scaledSourceMap := inputSpec.1 scaledSource scaledSourceIn
  have lm := (realize_mapsTo E ![scaledResult, indices, scalars] 0 1 2).mp (outputSpec.1 scaledResult scaledResultIn)
  have rm := (realize_mapsTo E ![expected, indices, scalars] 0 1 2).mp (outputSpec.1 expected expectedIn)
  have original := (realize_mapsTo E ![result, indices, scalars] 0 1 2).mp (outputSpec.1 result resultIn)
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have sourcePointwise (c x y : M) (hc : E c domain) (ex : EdgeSpec E source c x)
      (ey : EdgeSpec E scaledSource c y) : StepValue E mul scalar x y :=
    action_value E inputSpec scalarIn sourceIn sourceScale hc ex ey
  apply graph_eq_of_edges E model lm.1 rm.1
  intro i value
  constructor <;> intro edge
  all_goals
    have hi : E i indices := by
      first
      | exact edge_mem_domain E lm.1 edge
      | exact edge_mem_domain E rm.1 edge
    obtain ⟨a, ea, _⟩ := ((realize_functionOn E ![result, indices] 0 1).mp original.1).2 i hi
    obtain ⟨b, eb, _⟩ := ((realize_functionOn E ![scaledResult, indices] 0 1).mp lm.1).2 i hi
    obtain ⟨c, ec, _⟩ := ((realize_functionOn E ![expected, indices] 0 1).mp rm.1).2 i hi
    have weighted := weightedOutput_scale_coordinate E model omegaSpec field scalarIn weightsMap sourceMap scaledSourceMap
      sourcePointwise blocksGraph output scaledOutput hi ea eb invariant
    have scaled := action_value E outputSpec scalarIn resultIn outputScale hi ea ec
    have aIn := original.2 i a hi ea
    have bIn := lm.2 i b hi eb
    have cIn := rm.2 i c hi ec
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap scalarIn aIn
    have same := (unique b ⟨bIn, weighted⟩).trans (unique c ⟨cIn, scaled⟩).symm
    first
    | obtain ⟨_, _, single⟩ := ((realize_functionOn E ![scaledResult, indices] 0 1).mp lm.1).2 i hi
      have valueEq := (single value edge).trans (single b eb).symm
      exact valueEq.symm ▸ same.symm ▸ ec
    | obtain ⟨_, _, single⟩ := ((realize_functionOn E ![expected, indices] 0 1).mp rm.1).2 i hi
      have valueEq := (single value edge).trans (single c ec).symm
      exact valueEq.symm ▸ same ▸ eb

#print axioms weightedOutput_preserves_smul

#print axioms weightedOutput_scale_coordinate

#print axioms weightedScale_commutes

end OAI.PartitionConsistency.InternalWeightedBlockHomogeneity
