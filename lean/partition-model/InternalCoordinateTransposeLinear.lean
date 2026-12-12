import InternalCoordinateLinearity
import InternalWeightedBlockAdditivity
import InternalAdditiveFunctional
import InternalScalarActionLaws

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
