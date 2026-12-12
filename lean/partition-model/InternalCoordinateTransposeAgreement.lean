import InternalCoordinateTransposeLinear
import InternalDiagonalSingleValue

/-! Agreement of the coordinate transpose with the original map. -/

namespace OAI.PartitionConsistency.InternalCoordinateTransposeAgreement

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionSpaces InternalFunctionVectorSpace InternalFields
open InternalPointwiseOperations InternalSubspaceCosets InternalWeightedBlockAdditivity InternalCoordinateLinearity
open InternalFiniteCoefficientSum InternalDiagonalSumMap InternalDiagonalSingleValue InternalDiagonalFunctionalComplete

variable {M : Type*} (E : M → M → Prop)

/-- If a scalar map extends the diagonal-sum functional, its coordinate
transpose agrees with the original product-valued map on the subspace. -/
theorem coordinateTranspose_agrees (model : Models E ZF)
    {w domain scalars scalarSquare scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction values
      vectors coordinateProduct family functional inputs sumMap
      products productSquare productAdd productZero productProduct productAction hom transpose : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (baseSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction)
    (sub : SubspaceClosure E scalars base baseAdd baseZero baseAction values)
    (productSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      products productSquare productAdd productZero productProduct productAction)
    (productFull : ∀ f, E f products ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (productZeroSpec : ∀ x y, EdgeSpec E productZero x y ↔ E x domain ∧ y = scalarZero)
    (homLinear : LinearBetween E scalars values products baseAdd productAdd baseAction productAction hom)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, base] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support)
    (inputsFull : ∀ f, E f inputs ↔ Realize E ![f, domain, values] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support)
    (coordinateCart : Realize E ![coordinateProduct, domain, base] (cartesian 0 1 2))
    (coordinateMap : Realize E ![family, coordinateProduct, vectors] (mapsTo 0 1 2))
    (coordinateSpec : ∀ index value vector, E index domain → E value base →
      StepValue E family index value vector → CoordinateSpec E domain baseZero index value vector)
    (sumMapSpec : ∀ f result, EdgeSpec E sumMap f result ↔ E f inputs ∧
      ∃ graph, DiagonalGraph E domain f hom graph ∧
        CoefficientSum E w scalars scalarAdd scalarZero domain graph result)
    (functionalMap : Realize E ![functional, vectors, scalars] (mapsTo 0 1 2))
    (agrees : ∀ f a, E f inputs → EdgeSpec E sumMap f a → EdgeSpec E functional f a)
    (transposeMap : Realize E ![transpose, base, products] (mapsTo 0 1 2))
    (transposeSpec : ∀ value result, EdgeSpec E transpose value result ↔ E value base ∧
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ index scalar, EdgeSpec E result index scalar ↔ E index domain ∧
        ∃ vector, StepValue E family index value vector ∧ EdgeSpec E functional vector scalar) :
    ∀ value image, E value values → EdgeSpec E hom value image → EdgeSpec E transpose value image := by
  have homInfo := (realize_mapsTo E ![hom, values, products] 0 1 2).mp homLinear.1
  have transInfo := (realize_mapsTo E ![transpose, base, products] 0 1 2).mp transposeMap
  have functionalInfo := (realize_mapsTo E ![functional, vectors, scalars] 0 1 2).mp functionalMap
  have zeroEdge := linearBetween_subspace_zero E model field baseSpace sub productSpace homLinear
  have zeroImage (g x y : M) (edge : EdgeSpec E hom baseZero g) (_hx : E x domain)
      (gy : EdgeSpec E g x y) : y = scalarZero := by
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![hom, values] 0 1).mp homInfo.1).2 baseZero sub.zeroIn
    have eq := (unique g edge).trans (unique productZero zeroEdge).symm
    subst g
    exact ((productZeroSpec x y).mp gy).2
  have coordIn (i v f : M) (hi : E i domain) (hv : E v values)
      (step : StepValue E family i v f) : E f inputs ∧ E f vectors ∧ CoordinateSpec E domain baseZero i v f := by
    have hvBase := sub.subset v hv
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![coordinateProduct, domain, base] 0 1 2).mp coordinateCart pair).mpr
      ⟨i, v, hi, hvBase, ordered⟩
    have fIn := ((realize_mapsTo E ![family, coordinateProduct, vectors] 0 1 2).mp coordinateMap).2 pair f hp edge
    have spec := coordinateSpec i v f hi hvBase ⟨pair, ordered, edge⟩
    obtain ⟨_, support⟩ := (finite f).mp fIn
    have maps : Realize E ![f, domain, values] (mapsTo 0 1 2) := by
      refine (realize_mapsTo E ![f, domain, values] 0 1 2).mpr ⟨spec.1, ?_⟩
      intro x y _ xy
      rcases ((spec.2 x y).mp xy).2 with ⟨_, eq⟩ | ⟨_, eq⟩
      · exact eq.symm ▸ hv
      · exact eq.symm ▸ sub.zeroIn
    exact ⟨(inputsFull f).mpr ⟨maps, support⟩, fIn, spec⟩
  intro value image hv imageEdge
  have hvBase := sub.subset value hv
  obtain ⟨candidate, candidateEdge, _⟩ :=
    ((realize_functionOn E ![transpose, base] 0 1).mp transInfo.1).2 value hvBase
  have imageIn := homInfo.2 value image hv imageEdge
  have candidateIn := transInfo.2 value candidate hvBase candidateEdge
  have im := (realize_mapsTo E ![image, domain, scalars] 0 1 2).mp ((productFull image).mp imageIn)
  have cm := (realize_mapsTo E ![candidate, domain, scalars] 0 1 2).mp ((productFull candidate).mp candidateIn)
  have eq : candidate = image := by
    apply graph_eq_of_edges E model cm.1 im.1
    intro i y
    constructor <;> intro edge
    all_goals
      have hi : E i domain := by
        first | exact edge_mem_domain E cm.1 edge | exact edge_mem_domain E im.1 edge
      obtain ⟨a, ca, _⟩ := ((realize_functionOn E ![candidate, domain] 0 1).mp cm.1).2 i hi
      obtain ⟨b, ib, _⟩ := ((realize_functionOn E ![image, domain] 0 1).mp im.1).2 i hi
      obtain ⟨_, coord, coordStep, functionalEdge⟩ := ((transposeSpec value candidate).mp candidateEdge).2.2 i a |>.mp ca
      obtain ⟨coordInput, coordVector, coordValues⟩ := coordIn i value coord hi hv coordStep
      have sumEdge := diagonalSumMap_singleValue E model omegaSpec field.scalarLaws.addGroup
        field.scalarLaws.addComm homLinear.1 (fun g hg => (productFull g).mp hg) zeroImage
        (fun f hf => (inputsFull f).mp hf) sumMapSpec hi coordInput coordValues.2 imageEdge ib
      have functionalB := agrees coord b coordInput sumEdge
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![functional, vectors] 0 1).mp functionalInfo.1).2 coord coordVector
      have same := (unique a functionalEdge).trans (unique b functionalB).symm
      first
      | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![candidate, domain] 0 1).mp cm.1).2 i hi
        have ey := (unique y edge).trans (unique a ca).symm
        exact ey.symm ▸ same ▸ ib
      | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![image, domain] 0 1).mp im.1).2 i hi
        have ey := (unique y edge).trans (unique b ib).symm
        exact ey.symm ▸ same.symm ▸ ca
  exact eq ▸ candidateEdge

end OAI.PartitionConsistency.InternalCoordinateTransposeAgreement
