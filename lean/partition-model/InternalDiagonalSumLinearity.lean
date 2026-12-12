import InternalDiagonalSumMap
import InternalCoefficientSumLinearity
import InternalWeightedBlockAdditivity
import InternalDirectSumSubspace

/-! Linearity of the internal diagonal-sum map. -/

namespace OAI.PartitionConsistency.InternalDiagonalSumLinearity

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFunctionVectorSpace InternalFields
open InternalPointwiseLaws InternalPointwiseOperations InternalScalarActionLaws InternalHeterogeneousActionLaws
open InternalSubspaceCosets InternalWeightedBlockAdditivity InternalAdditiveFunctional
open InternalHeterogeneousActions InternalDiagonalCoefficientGraph InternalDiagonalSumMap
open InternalFiniteCoefficientSum InternalCoefficientSumLinearity

variable {M : Type*} (E : M → M → Prop)

/-- A diagonal sum of a product-valued linear map is a scalar linear
functional on the internal direct sum of its domain. -/
theorem diagonalSumMap_linear (model : Models E ZF)
    {w domain scalars scalarSquare scalarAdd scalarMul scalarZero one
      base baseAdd baseZero baseAction values
      products productSquare productAdd productZero productProduct productAction hom
      vectors addOp vectorZero action inputs sumMap : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (productSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      products productSquare productAdd productZero productProduct productAction)
    (productAddSpec : PointwiseSpec E domain scalars products scalarAdd productAdd)
    (productActionSpec : ActionSpec E domain scalars products scalarMul productAction)
    (homLinear : LinearBetween E scalars values products baseAdd productAdd baseAction productAction hom)
    (zeroImage : ∀ g x y, EdgeSpec E hom baseZero g → E x domain → EdgeSpec E g x y → y = scalarZero)
    (inputsSub : SubspaceClosure E scalars vectors addOp vectorZero action inputs)
    (inputsSpec : ∀ f, E f inputs → Realize E ![f, domain, values] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support)
    (inputAddSpec : PointwiseSpec E domain base vectors baseAdd addOp)
    (inputActionSpec : HeterogeneousActionSpec E domain scalars base vectors baseAction action)
    (sumMapMap : Realize E ![sumMap, inputs, scalars] (mapsTo 0 1 2))
    (sumMapSpec : ∀ f result, EdgeSpec E sumMap f result ↔ E f inputs ∧
      ∃ graph, DiagonalGraph E domain f hom graph ∧
        CoefficientSum E w scalars scalarAdd scalarZero domain graph result) :
    AdditiveFunctional E inputs scalars addOp scalarAdd sumMap ∧
      ∀ scalar f sf a b, E scalar scalars → E f inputs → StepValue E action scalar f sf →
        EdgeSpec E sumMap f a → EdgeSpec E sumMap sf b → StepValue E scalarMul scalar a b := by
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have productCart : Realize E ![productSquare, products, products] (cartesian 0 1 2) :=
    (realize_cartesian E ![productSquare, products, products] 0 1 2).mpr
      ((realize_cartesian E ![productSquare, products] 0 1 1).mp productSpace.additiveGroup.2.1)
  have productMaps (g : M) (hg : E g products) : Realize E ![g, domain, scalars] (mapsTo 0 1 2) :=
    productAddSpec.1 g hg
  have homInfo := (realize_mapsTo E ![hom, values, products] 0 1 2).mp homLinear.1
  have diagonalData (f result : M) (edge : EdgeSpec E sumMap f result) :
      ∃ graph, Realize E ![graph, domain, scalars] (mapsTo 0 1 2) ∧
        (∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero graph support) ∧
        DiagonalGraph E domain f hom graph ∧ CoefficientSum E w scalars scalarAdd scalarZero domain graph result := by
    obtain ⟨hf, graph, gs, sum⟩ := (sumMapSpec f result).mp edge
    obtain ⟨fm, support, fs, ss⟩ := inputsSpec f hf
    obtain ⟨canonical, cm, ce, cs, cf, css⟩ :=
      exists_finiteDiagonalGraph E model homLinear.1 productMaps zeroImage fm fs ss
    have eq : graph = canonical := graph_eq_of_edges E model gs.1
      ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp cm).1
      (fun x y => (gs.2 x y).trans (ce x y).symm)
    subst graph
    exact ⟨canonical, cm, ⟨cs, cf, css⟩, gs, sum⟩
  have coordAdd (f g fg df dg dfg : M) (hf : E f inputs) (hg : E g inputs)
      (step : StepValue E addOp f g fg)
      (dF : DiagonalGraph E domain f hom df) (dG : DiagonalGraph E domain g hom dg)
      (dFG : DiagonalGraph E domain fg hom dfg) :
      ∀ x a b c, E x domain → EdgeSpec E df x a → EdgeSpec E dg x b → EdgeSpec E dfg x c →
        StepValue E scalarAdd a b c := by
    intro x a b c hx da db dc
    obtain ⟨_, u, pu, fu, hu, pua⟩ := (dF.2 x a).mp da
    obtain ⟨_, v, pv, gv, hv, pvb⟩ := (dG.2 x b).mp db
    obtain ⟨_, t, pt, fgt, ht, ptc⟩ := (dFG.2 x c).mp dc
    have hfg := inputsSub.addClosed f g fg hf hg step
    have fm := (realize_mapsTo E ![f, domain, values] 0 1 2).mp ((inputsSpec f hf).1)
    have gm := (realize_mapsTo E ![g, domain, values] 0 1 2).mp ((inputsSpec g hg).1)
    have fgm := (realize_mapsTo E ![fg, domain, values] 0 1 2).mp ((inputsSpec fg hfg).1)
    have uIn := fm.2 x u hx fu
    have vIn := gm.2 x v hx gv
    have tIn := fgm.2 x t hx fgt
    have baseStep := pointwise_value E inputAddSpec (inputsSub.subset f hf) (inputsSub.subset g hg)
      step hx fu gv fgt
    have puIn := homInfo.2 u pu uIn hu
    have pvIn := homInfo.2 v pv vIn hv
    have ptIn := homInfo.2 t pt tIn ht
    obtain ⟨p, ⟨pIn, pStep⟩, _⟩ := existsUnique_stepValue E model productCart
      productSpace.additiveGroup.2.2.1 puIn pvIn
    have eq := homLinear.2.1 u v t pu pv pt p uIn vIn baseStep hu hv ht pStep
    subst pt
    exact pointwise_value E productAddSpec puIn pvIn pStep hx pua pvb ptc
  have coordScale (scalar f sf df ds : M) (ha : E scalar scalars) (hf : E f inputs)
      (step : StepValue E action scalar f sf)
      (dF : DiagonalGraph E domain f hom df) (dS : DiagonalGraph E domain sf hom ds) :
      ∀ x a b, E x domain → EdgeSpec E df x a → EdgeSpec E ds x b → StepValue E scalarMul scalar a b := by
    intro x a b hx da db
    obtain ⟨_, u, pu, fu, hu, pua⟩ := (dF.2 x a).mp da
    obtain ⟨_, t, pt, sft, ht, ptb⟩ := (dS.2 x b).mp db
    have hsf := inputsSub.scaleClosed scalar f sf ha hf step
    have fm := (realize_mapsTo E ![f, domain, values] 0 1 2).mp ((inputsSpec f hf).1)
    have sm := (realize_mapsTo E ![sf, domain, values] 0 1 2).mp ((inputsSpec sf hsf).1)
    have uIn := fm.2 x u hx fu
    have tIn := sm.2 x t hx sft
    have baseStep := InternalHeterogeneousActionLaws.action_value E inputActionSpec ha
      (inputsSub.subset f hf) step hx fu sft
    have puIn := homInfo.2 u pu uIn hu
    obtain ⟨p, ⟨pIn, pStep⟩, _⟩ := existsUnique_heterogeneousStepValue E model
      productSpace.productCart productSpace.actionMap ha puIn
    have eq := homLinear.2.2 scalar u t pu pt p ha uIn baseStep hu ht pStep
    subst pt
    exact InternalScalarActionLaws.action_value E productActionSpec ha puIn pStep hx pua ptb
  constructor
  · refine ⟨sumMapMap, ?_⟩
    intro f g fg a b c sum hf hg step fa gb fgc sumStep
    obtain ⟨df, dfm, dff, dF, sf⟩ := diagonalData f a fa
    obtain ⟨dg, dgm, dgf, dG, sg⟩ := diagonalData g b gb
    obtain ⟨dfg, dfgm, dfgf, dFG, sfg⟩ := diagonalData fg c fgc
    have result := coefficientSum_add E model omegaSpec field.scalarLaws.addGroup
      field.scalarLaws.addComm dfm dgm dfgm (coordAdd f g fg df dg dfg hf hg step dF dG dFG)
      sf sg sfg dff dgf dfgf
    have sm := (realize_mapsTo E ![sumMap, inputs, scalars] 0 1 2).mp sumMapMap
    have aIn := sm.2 f a hf fa
    have bIn := sm.2 g b hg gb
    obtain ⟨r, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.addGroup.2.2.1 aIn bIn
    have cIn := sm.2 fg c (inputsSub.addClosed f g fg hf hg step) fgc
    have sumIn : E sum scalars := by
      obtain ⟨pair, ordered, e⟩ := sumStep
      have hp := ((realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mp scalarCart pair).mpr
        ⟨a, b, aIn, bIn, ordered⟩
      exact ((realize_mapsTo E ![scalarAdd, scalarSquare, scalars] 0 1 2).mp field.scalarLaws.addGroup.2.2.1).2 pair sum hp e
    exact (unique c ⟨cIn, result⟩).trans (unique sum ⟨sumIn, sumStep⟩).symm
  · intro scalar f sf a b ha hf step fa sb
    obtain ⟨df, dfm, dff, dF, sumF⟩ := diagonalData f a fa
    obtain ⟨ds, dsm, dsf, dS, sumS⟩ := diagonalData sf b sb
    exact coefficientSum_scale E model omegaSpec field.scalarLaws ha dfm dsm
      (coordScale scalar f sf df ds ha hf step dF dS) sumF sumS dff dsf

/-- Construct the internal scalar linear functional given by the finite diagonal sum. -/
theorem exists_diagonalSumFunctional (model : Models E ZF)
    {w domain scalars scalarSquare scalarAdd scalarMul scalarZero one
      base baseAdd baseZero baseAction values
      products productSquare productAdd productZero productProduct productAction hom
      vectors addOp vectorZero action inputs : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (productSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      products productSquare productAdd productZero productProduct productAction)
    (productAddSpec : PointwiseSpec E domain scalars products scalarAdd productAdd)
    (productActionSpec : ActionSpec E domain scalars products scalarMul productAction)
    (homLinear : LinearBetween E scalars values products baseAdd productAdd baseAction productAction hom)
    (zeroImage : ∀ g x y, EdgeSpec E hom baseZero g → E x domain → EdgeSpec E g x y → y = scalarZero)
    (inputsSub : SubspaceClosure E scalars vectors addOp vectorZero action inputs)
    (inputsSpec : ∀ f, E f inputs → Realize E ![f, domain, values] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support)
    (inputAddSpec : PointwiseSpec E domain base vectors baseAdd addOp)
    (inputActionSpec : HeterogeneousActionSpec E domain scalars base vectors baseAction action)
    : ∃ sumMap, AdditiveFunctional E inputs scalars addOp scalarAdd sumMap ∧
      (∀ scalar f sf a b, E scalar scalars → E f inputs → StepValue E action scalar f sf →
        EdgeSpec E sumMap f a → EdgeSpec E sumMap sf b → StepValue E scalarMul scalar a b) ∧
      (∀ f result, EdgeSpec E sumMap f result ↔ E f inputs ∧
        ∃ graph, DiagonalGraph E domain f hom graph ∧
          CoefficientSum E w scalars scalarAdd scalarZero domain graph result) := by
  obtain ⟨sumMap, maps, spec⟩ := exists_diagonalSumMap E model omegaSpec
    field.scalarLaws.addGroup field.scalarLaws.addComm homLinear.1 productAddSpec.1 zeroImage inputsSpec
  obtain ⟨additive, linear⟩ := diagonalSumMap_linear E model omegaSpec field productSpace
    productAddSpec productActionSpec homLinear zeroImage inputsSub inputsSpec inputAddSpec inputActionSpec maps spec
  exact ⟨sumMap, additive, linear, spec⟩

end OAI.PartitionConsistency.InternalDiagonalSumLinearity
