module

public import ACZoo.Part02
public import ACZoo.Part03
public import ACZoo.Part05
public import ACZoo.Part06
public import ACZoo.Part07
public import ACZoo.Part08
public import ACZoo.Part09
public import ACZoo.Part10
public import ACZoo.Part11
public import ACZoo.Part14
public import ACZoo.Part15

@[expose] public section

/- InternalCoefficientSumLinearity · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite sums respect pointwise operations. -/

namespace OAI.PartitionConsistency.InternalCoefficientSumLinearity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteSets InternalFiniteUnions
open InternalFiniteIndexedFold InternalFiniteCoefficientSum InternalCoefficientSumExtension
open InternalAlignedFoldAddition InternalFiniteFoldScaling InternalTranspositionInduction
open InternalFunctionVectorSpace

variable {M : Type*} (E : M → M → Prop)

/-- Restricting a graph to the index set does not change an indexed fold. -/
theorem indexedFold_restrict (model : Models E ZF)
    {w carrier op zero domain graph indexSet value : M}
    (graphMap : Realize E ![graph, domain, carrier] (mapsTo 0 1 2))
    (sub : ∀ i, E i indexSet → E i domain)
    (fold : FiniteIndexedFold E w carrier op zero indexSet graph value) :
    ∃ restricted, Realize E ![restricted, indexSet, carrier] (mapsTo 0 1 2) ∧
      (∀ i a, EdgeSpec E restricted i a ↔ E i indexSet ∧ EdgeSpec E graph i a) ∧
      FiniteIndexedFold E w carrier op zero indexSet restricted value := by
  have graphInfo := (realize_mapsTo E ![graph, domain, carrier] 0 1 2).mp graphMap
  obtain ⟨restricted, on, edges⟩ := exists_graphRestriction E model graphInfo.1 sub
  have restrictedMap : Realize E ![restricted, indexSet, carrier] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, indexSet, carrier] 0 1 2).mpr
      ⟨on, fun i a hi edge => graphInfo.2 i a (sub i hi) ((edges i a).mp edge).2⟩
  obtain ⟨n, en, letters, code, hn, inj, surj, lettersMap, lettersEdges, pair, wordFold⟩ := fold
  have enInfo := (realize_mapsTo E ![en, n, indexSet] 0 1 2).mp
    ((realize_injection E ![en, n, indexSet] 0 1 2).mp inj).1
  have newEdges (i a : M) : EdgeSpec E letters i a ↔ E i n ∧
      ∃ x, EdgeSpec E en i x ∧ EdgeSpec E restricted x a := by
    rw [lettersEdges i a]
    constructor
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, (edges x a).mpr ⟨enInfo.2 i x hi ex, ev⟩⟩
    · rintro ⟨hi, x, ex, ev⟩
      exact ⟨hi, x, ex, ((edges x a).mp ev).2⟩
  exact ⟨restricted, restrictedMap, edges, n, en, letters, code, hn, inj, surj, lettersMap, newEdges, pair, wordFold⟩

/-- Coefficient sums preserve pointwise addition when evaluated over a
common finite set containing the three supports. -/
theorem coefficientSum_add_on_finite_superset (model : Models E ZF)
    {w carrier square op zero domain ga gb gc sa sb sc large : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (mapA : Realize E ![ga, domain, carrier] (mapsTo 0 1 2))
    (mapB : Realize E ![gb, domain, carrier] (mapsTo 0 1 2))
    (mapC : Realize E ![gc, domain, carrier] (mapsTo 0 1 2))
    (pointwise : ∀ i a b c, E i domain → EdgeSpec E ga i a → EdgeSpec E gb i b → EdgeSpec E gc i c → StepValue E op a b c)
    (sumA : CoefficientSum E w carrier op zero domain ga sa)
    (sumB : CoefficientSum E w carrier op zero domain gb sb)
    (sumC : CoefficientSum E w carrier op zero domain gc sc)
    (finite : Realize E ![large] finiteFormula) (subDomain : ∀ i, E i large → E i domain)
    (contains : ∀ support, SupportSpec E domain zero ga support ∨ SupportSpec E domain zero gb support ∨
      SupportSpec E domain zero gc support → ∀ i, E i support → E i large) :
    StepValue E op sa sb sc := by
  obtain ⟨supportA, specA, foldA⟩ := sumA
  obtain ⟨supportB, specB, foldB⟩ := sumB
  obtain ⟨supportC, specC, foldC⟩ := sumC
  have fa := coefficientSum_over_finite_superset E model omegaSpec group comm mapA specA finite subDomain
    (contains supportA (.inl specA)) foldA
  have fb := coefficientSum_over_finite_superset E model omegaSpec group comm mapB specB finite subDomain
    (contains supportB (.inr (.inl specB))) foldB
  have fc := coefficientSum_over_finite_superset E model omegaSpec group comm mapC specC finite subDomain
    (contains supportC (.inr (.inr specC))) foldC
  obtain ⟨ra, raMap, raEdges, rfa⟩ := indexedFold_restrict E model mapA subDomain fa
  obtain ⟨rb, rbMap, rbEdges, rfb⟩ := indexedFold_restrict E model mapB subDomain fb
  obtain ⟨rc, rcMap, rcEdges, rfc⟩ := indexedFold_restrict E model mapC subDomain fc
  apply finiteIndexedFold_add_of_pointwise E model omegaSpec group comm rbMap rcMap ?_ rfa rfb rfc
    (wordFold_reordering_invariant E model omegaSpec group comm)
  intro i a b c hi ea eb ec
  exact pointwise i a b c (subDomain i hi) ((raEdges i a).mp ea).2 ((rbEdges i b).mp eb).2 ((rcEdges i c).mp ec).2

/-- Coefficient sums preserve pointwise scalar multiplication over a
common finite set containing both supports. -/
theorem coefficientSum_scale_on_finite_superset (model : Models E ZF)
    {w scalars square add mul zero one domain ga gb sa sb scalar large : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (laws : ScalarLaws E scalars square add mul zero one) (scalarIn : E scalar scalars)
    (mapA : Realize E ![ga, domain, scalars] (mapsTo 0 1 2))
    (mapB : Realize E ![gb, domain, scalars] (mapsTo 0 1 2))
    (pointwise : ∀ i a b, E i domain → EdgeSpec E ga i a → EdgeSpec E gb i b → StepValue E mul scalar a b)
    (sumA : CoefficientSum E w scalars add zero domain ga sa)
    (sumB : CoefficientSum E w scalars add zero domain gb sb)
    (finite : Realize E ![large] finiteFormula) (subDomain : ∀ i, E i large → E i domain)
    (contains : ∀ support, SupportSpec E domain zero ga support ∨ SupportSpec E domain zero gb support →
      ∀ i, E i support → E i large) : StepValue E mul scalar sa sb := by
  obtain ⟨supportA, specA, foldA⟩ := sumA
  obtain ⟨supportB, specB, foldB⟩ := sumB
  have fa := coefficientSum_over_finite_superset E model omegaSpec laws.addGroup laws.addComm mapA specA finite subDomain
    (contains supportA (.inl specA)) foldA
  have fb := coefficientSum_over_finite_superset E model omegaSpec laws.addGroup laws.addComm mapB specB finite subDomain
    (contains supportB (.inr specB)) foldB
  obtain ⟨ra, raMap, raEdges, rfa⟩ := indexedFold_restrict E model mapA subDomain fa
  obtain ⟨rb, rbMap, rbEdges, rfb⟩ := indexedFold_restrict E model mapB subDomain fb
  apply finiteIndexedFold_scale_of_pointwise E model omegaSpec laws scalarIn raMap rbMap ?_ rfa rfb
    (wordFold_reordering_invariant E model omegaSpec laws.addGroup laws.addComm)
  intro i a b hi ea eb
  exact pointwise i a b (subDomain i hi) ((raEdges i a).mp ea).2 ((rbEdges i b).mp eb).2

/-- Pointwise addition of finitely supported graphs adds their sums. -/
theorem coefficientSum_add (model : Models E ZF)
    {w carrier square op zero domain ga gb gc sa sb sc : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (mapA : Realize E ![ga, domain, carrier] (mapsTo 0 1 2))
    (mapB : Realize E ![gb, domain, carrier] (mapsTo 0 1 2))
    (mapC : Realize E ![gc, domain, carrier] (mapsTo 0 1 2))
    (pointwise : ∀ i a b c, E i domain → EdgeSpec E ga i a → EdgeSpec E gb i b → EdgeSpec E gc i c → StepValue E op a b c)
    (sumA : CoefficientSum E w carrier op zero domain ga sa)
    (sumB : CoefficientSum E w carrier op zero domain gb sb)
    (sumC : CoefficientSum E w carrier op zero domain gc sc)
    (finiteA : ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero ga support)
    (finiteB : ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero gb support)
    (finiteC : ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero gc support) :
    StepValue E op sa sb sc := by
  obtain ⟨a, af, aspec⟩ := finiteA
  obtain ⟨b, bf, bspec⟩ := finiteB
  obtain ⟨c, cf, cspec⟩ := finiteC
  obtain ⟨ab, abSpec⟩ := exists_binaryUnion E model a b
  obtain ⟨large, largeSpec⟩ := exists_binaryUnion E model ab c
  have finite := finite_union E model (finite_union E model af bf abSpec) cf largeSpec
  have sub (i : M) (hi : E i large) : E i domain := by
    rcases (largeSpec i).mp hi with hab | hc
    · rcases (abSpec i).mp hab with ha | hb
      · exact ((aspec i).mp ha).1
      · exact ((bspec i).mp hb).1
    · exact ((cspec i).mp hc).1
  have contains (support : M)
      (h : SupportSpec E domain zero ga support ∨ SupportSpec E domain zero gb support ∨ SupportSpec E domain zero gc support)
      (i : M) (hi : E i support) : E i large := by
    rcases h with ha | hb | hc
    · exact (largeSpec i).mpr (.inl ((abSpec i).mpr (.inl ((aspec i).mpr ((ha i).mp hi)))))
    · exact (largeSpec i).mpr (.inl ((abSpec i).mpr (.inr ((bspec i).mpr ((hb i).mp hi)))))
    · exact (largeSpec i).mpr (.inr ((cspec i).mpr ((hc i).mp hi)))
  exact coefficientSum_add_on_finite_superset E model omegaSpec group comm mapA mapB mapC pointwise sumA sumB sumC finite sub contains

/-- Pointwise scalar multiplication of finitely supported graphs scales
their sums. -/
theorem coefficientSum_scale (model : Models E ZF)
    {w scalars square add mul zero one domain ga gb sa sb scalar : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (laws : ScalarLaws E scalars square add mul zero one) (scalarIn : E scalar scalars)
    (mapA : Realize E ![ga, domain, scalars] (mapsTo 0 1 2))
    (mapB : Realize E ![gb, domain, scalars] (mapsTo 0 1 2))
    (pointwise : ∀ i a b, E i domain → EdgeSpec E ga i a → EdgeSpec E gb i b → StepValue E mul scalar a b)
    (sumA : CoefficientSum E w scalars add zero domain ga sa)
    (sumB : CoefficientSum E w scalars add zero domain gb sb)
    (finiteA : ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero ga support)
    (finiteB : ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero gb support) :
    StepValue E mul scalar sa sb := by
  obtain ⟨a, af, aspec⟩ := finiteA
  obtain ⟨b, bf, bspec⟩ := finiteB
  obtain ⟨large, largeSpec⟩ := exists_binaryUnion E model a b
  have finite := finite_union E model af bf largeSpec
  have sub (i : M) (hi : E i large) : E i domain := by
    rcases (largeSpec i).mp hi with ha | hb
    · exact ((aspec i).mp ha).1
    · exact ((bspec i).mp hb).1
  have contains (support : M) (h : SupportSpec E domain zero ga support ∨ SupportSpec E domain zero gb support)
      (i : M) (hi : E i support) : E i large := by
    rcases h with ha | hb
    · exact (largeSpec i).mpr (.inl ((aspec i).mpr ((ha i).mp hi)))
    · exact (largeSpec i).mpr (.inr ((bspec i).mpr ((hb i).mp hi)))
  exact coefficientSum_scale_on_finite_superset E model omegaSpec laws scalarIn mapA mapB pointwise sumA sumB finite sub contains







end OAI.PartitionConsistency.InternalCoefficientSumLinearity

end

/- InternalDiagonalSumLinearity · Frederico Cançado, CC BY 4.0. -/
section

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

end

/- InternalDiagonalFunctionalComplete · Frederico Cançado, CC BY 4.0. -/
section

/-! The diagonal functional with zero preservation derived from linearity. -/

namespace OAI.PartitionConsistency.InternalDiagonalFunctionalComplete

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFields InternalBasisNonzero
open InternalHeterogeneousActions InternalPointwiseLaws InternalScalarActionLaws
open InternalHeterogeneousActionLaws InternalSubspaceCosets InternalWeightedBlockAdditivity
open InternalAdditiveFunctional InternalFunctionSpaces InternalFiniteCoefficientSum
open InternalDiagonalSumMap InternalDiagonalSumLinearity

variable {M : Type*} (E : M → M → Prop)

/-- A linear map from an internal subspace to another internal vector space
sends the ambient zero vector to the target zero. -/
theorem linearBetween_subspace_zero (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction values
      target targetSquare targetAdd targetZero targetProduct targetAction hom : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (baseSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction)
    (sub : SubspaceClosure E scalars base baseAdd baseZero baseAction values)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (linear : LinearBetween E scalars values target baseAdd targetAdd baseAction targetAction hom) :
    EdgeSpec E hom baseZero targetZero := by
  have info := (realize_mapsTo E ![hom, values, target] 0 1 2).mp linear.1
  obtain ⟨image, imageEdge, _⟩ := ((realize_functionOn E ![hom, values] 0 1).mp info.1).2 baseZero sub.zeroIn
  have imageIn := info.2 baseZero image sub.zeroIn imageEdge
  obtain ⟨a, ⟨_, baseStep⟩, _⟩ := existsUnique_heterogeneousStepValue E model
    baseSpace.productCart baseSpace.actionMap field.scalarLaws.addGroup.1 baseSpace.additiveGroup.1
  obtain ⟨b, ⟨_, targetStep⟩, _⟩ := existsUnique_heterogeneousStepValue E model
    targetSpace.productCart targetSpace.actionMap field.scalarLaws.addGroup.1 imageIn
  have ea := zeroScalar_action E model field baseSpace baseSpace.additiveGroup.1 baseStep
  have eb := zeroScalar_action E model field targetSpace imageIn targetStep
  subst a
  subst b
  have same := linear.2.2 scalarZero baseZero baseZero image image targetZero
    field.scalarLaws.addGroup.1 sub.zeroIn baseStep imageEdge imageEdge targetStep
  exact same ▸ imageEdge

/-- Construct the diagonal scalar functional with the zero-image condition
proved from the product-valued map's linearity. -/
theorem exists_diagonalSumFunctional_of_linear (model : Models E ZF)
    {w domain scalars scalarSquare scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction values
      products productSquare productAdd productZero productProduct productAction hom
      vectors addOp vectorZero action inputs : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (baseSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction)
    (sub : SubspaceClosure E scalars base baseAdd baseZero baseAction values)
    (productSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      products productSquare productAdd productZero productProduct productAction)
    (productAddSpec : PointwiseSpec E domain scalars products scalarAdd productAdd)
    (productActionSpec : ActionSpec E domain scalars products scalarMul productAction)
    (productZeroSpec : ∀ x y, EdgeSpec E productZero x y ↔ E x domain ∧ y = scalarZero)
    (homLinear : LinearBetween E scalars values products baseAdd productAdd baseAction productAction hom)
    (inputsSub : SubspaceClosure E scalars vectors addOp vectorZero action inputs)
    (inputsSpec : ∀ f, E f inputs → Realize E ![f, domain, values] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support)
    (inputAddSpec : PointwiseSpec E domain base vectors baseAdd addOp)
    (inputActionSpec : HeterogeneousActionSpec E domain scalars base vectors baseAction action) :
    ∃ sumMap, AdditiveFunctional E inputs scalars addOp scalarAdd sumMap ∧
      (∀ scalar f sf a b, E scalar scalars → E f inputs → StepValue E action scalar f sf →
        EdgeSpec E sumMap f a → EdgeSpec E sumMap sf b → StepValue E scalarMul scalar a b) ∧
      (∀ f result, EdgeSpec E sumMap f result ↔ E f inputs ∧
        ∃ graph, DiagonalGraph E domain f hom graph ∧
          CoefficientSum E w scalars scalarAdd scalarZero domain graph result) := by
  have zeroEdge := linearBetween_subspace_zero E model field baseSpace sub productSpace homLinear
  have zeroImage (g x y : M) (edge : EdgeSpec E hom baseZero g) (hx : E x domain)
      (gy : EdgeSpec E g x y) : y = scalarZero := by
    have info := (realize_mapsTo E ![hom, values, products] 0 1 2).mp homLinear.1
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![hom, values] 0 1).mp info.1).2 baseZero sub.zeroIn
    have eq := (unique g edge).trans (unique productZero zeroEdge).symm
    subst g
    exact ((productZeroSpec x y).mp gy).2
  exact exists_diagonalSumFunctional E model omegaSpec field productSpace productAddSpec productActionSpec
    homLinear zeroImage inputsSub inputsSpec inputAddSpec inputActionSpec

end OAI.PartitionConsistency.InternalDiagonalFunctionalComplete

end

/- InternalSingletonCoefficientSum · Frederico Cançado, CC BY 4.0. -/
section

/-! The finite sum of a one-hot coefficient graph is one. -/

namespace OAI.PartitionConsistency.InternalSingletonCoefficientSum

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFields InternalFunctionSpaces InternalFiniteIndexedFold
open InternalFiniteCoefficientSum InternalOneHotFold InternalPrefixTracker

variable {M : Type*} (E : M → M → Prop)

/-- A coefficient graph equal to one at a selected index and zero elsewhere
has coefficient sum one. -/
theorem oneHot_coefficientSum (model : Models E ZF)
    {w scalars square add mul zero one domain graph support selected : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars square add mul zero one)
    (selectedIn : E selected domain)
    (graphMap : Realize E ![graph, domain, scalars] (mapsTo 0 1 2))
    (graphValues : ∀ x a, EdgeSpec E graph x a ↔ E x domain ∧
      ((x = selected ∧ a = one) ∨ (x ≠ selected ∧ a = zero)))
    (finite : Realize E ![support] finiteFormula) (supportSpec : SupportSpec E domain zero graph support) :
    CoefficientSum E w scalars add zero domain graph one := by
  have oneNe : one ≠ zero := Ne.symm field.distinct
  have selectedSupport : E selected support := (supportSpec selected).mpr
    ⟨selectedIn, one, (graphValues selected one).mpr ⟨selectedIn, .inl ⟨rfl, rfl⟩⟩, oneNe⟩
  obtain ⟨result, ⟨_, sum⟩, _⟩ := existsUnique_coefficientSum E model omegaSpec
    field.scalarLaws.addGroup field.scalarLaws.addComm graphMap finite supportSpec
  obtain ⟨actualSupport, actualSpec, n, enumeration, letters, code, hn, inj, surj, lettersMap, letterEdges, pair, fold⟩ := sum
  have supportEq : actualSupport = support := model_extensionality E model fun x => (actualSpec x).trans (supportSpec x).symm
  subst actualSupport
  have enInfo := (realize_mapsTo E ![enumeration, n, support] 0 1 2).mp
    ((realize_injection E ![enumeration, n, support] 0 1 2).mp inj).1
  have letterValue (i tag value : M) (hi : E i n) (tagEdge : EdgeSpec E enumeration i tag)
      (valueEdge : EdgeSpec E letters i value) :
      (tag = selected → value = one) ∧ (tag ≠ selected → value = zero) := by
    obtain ⟨_, tag', tagEdge', graphEdge⟩ := (letterEdges i value).mp valueEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![enumeration, n] 0 1).mp enInfo.1).2 i hi
    have eq := (unique tag' tagEdge').trans (unique tag tagEdge).symm
    subst tag'
    rcases ((graphValues tag value).mp graphEdge).2 with ⟨tagEq, valueEq⟩ | ⟨tagNe, valueEq⟩
    · exact ⟨fun _ => valueEq, fun h => (h tagEq).elim⟩
    · exact ⟨fun h => (tagNe h).elim, fun _ => valueEq⟩
  have onto := (realize_surjection E ![enumeration, n, support] 0 1 2).mp surj
  obtain ⟨i, hi, tag⟩ := onto.2 selected selectedSupport
  have resultEq := (oneHotFold_value E model omegaSpec hn field.scalarLaws.addGroup field.scalarLaws.oneIn
    inj lettersMap pair letterValue fold).1 ⟨i, hi, tag⟩
  subst result
  exact ⟨support, supportSpec, n, enumeration, letters, code, hn, inj, surj, lettersMap, letterEdges, pair, fold⟩



end OAI.PartitionConsistency.InternalSingletonCoefficientSum

end

/- InternalSingleValueSum · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite sums of coefficient graphs supported at a single coordinate. -/

namespace OAI.PartitionConsistency.InternalSingleValueSum

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteIndexedFold
open InternalFiniteCoefficientSum InternalOneHotFold InternalPrefixTracker

variable {M : Type*} (E : M → M → Prop)

/-- A graph with value `value` at one index and zero elsewhere sums to
`value`, including the case where `value` itself is zero. -/
theorem singleValue_coefficientSum (model : Models E ZF)
    {w scalars square add zero value domain graph support selected : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (valueIn : E value scalars) (selectedIn : E selected domain)
    (graphMap : Realize E ![graph, domain, scalars] (mapsTo 0 1 2))
    (graphValues : ∀ x a, EdgeSpec E graph x a ↔ E x domain ∧
      ((x = selected ∧ a = value) ∨ (x ≠ selected ∧ a = zero)))
    (finite : Realize E ![support] finiteFormula) (supportSpec : SupportSpec E domain zero graph support) :
    CoefficientSum E w scalars add zero domain graph value := by
  classical
  obtain ⟨result, ⟨_, sum⟩, _⟩ := existsUnique_coefficientSum E model omegaSpec group comm graphMap finite supportSpec
  obtain ⟨actualSupport, actualSpec, n, enumeration, letters, code, hn, inj, surj, lettersMap, letterEdges, pair, fold⟩ := sum
  have supportEq : actualSupport = support := model_extensionality E model fun x => (actualSpec x).trans (supportSpec x).symm
  subst actualSupport
  have enInfo := (realize_mapsTo E ![enumeration, n, support] 0 1 2).mp
    ((realize_injection E ![enumeration, n, support] 0 1 2).mp inj).1
  have letterValue (i tag a : M) (hi : E i n) (tagEdge : EdgeSpec E enumeration i tag)
      (valueEdge : EdgeSpec E letters i a) :
      (tag = selected → a = value) ∧ (tag ≠ selected → a = zero) := by
    obtain ⟨_, tag', tagEdge', graphEdge⟩ := (letterEdges i a).mp valueEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![enumeration, n] 0 1).mp enInfo.1).2 i hi
    have eq := (unique tag' tagEdge').trans (unique tag tagEdge).symm
    subst tag'
    rcases ((graphValues tag a).mp graphEdge).2 with ⟨tagEq, valueEq⟩ | ⟨tagNe, valueEq⟩
    · exact ⟨fun _ => valueEq, fun h => (h tagEq).elim⟩
    · exact ⟨fun h => (tagNe h).elim, fun _ => valueEq⟩
  have foldValue := oneHotFold_value E model omegaSpec hn group valueIn inj lettersMap pair letterValue fold
  have resultEq : result = value := by
    by_cases hs : E selected support
    · have onto := (realize_surjection E ![enumeration, n, support] 0 1 2).mp surj
      obtain ⟨i, hi, tag⟩ := onto.2 selected hs
      exact foldValue.1 ⟨i, hi, tag⟩
    · have valueEq : value = zero := by
        by_contra ne
        exact hs ((supportSpec selected).mpr
          ⟨selectedIn, value, (graphValues selected value).mpr ⟨selectedIn, .inl ⟨rfl, rfl⟩⟩, ne⟩)
      have absent : ¬ HasTag E enumeration selected n := by
        rintro ⟨i, hi, edge⟩
        exact hs (enInfo.2 i selected hi edge)
      exact (foldValue.2 absent).trans valueEq.symm
  subst result
  exact ⟨support, supportSpec, n, enumeration, letters, code, hn, inj, surj, lettersMap, letterEdges, pair, fold⟩

end OAI.PartitionConsistency.InternalSingleValueSum

end

/- InternalDiagonalSingleValue · Frederico Cançado, CC BY 4.0. -/
section

/-! Evaluation of the diagonal-sum map on one-coordinate vectors. -/

namespace OAI.PartitionConsistency.InternalDiagonalSingleValue

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteCoefficientSum
open InternalDiagonalCoefficientGraph InternalDiagonalSumMap InternalSingleValueSum

variable {M : Type*} (E : M → M → Prop)

/-- The diagonal sum of a vector supported at one coordinate equals the
corresponding coordinate of the original product-valued map. -/
theorem diagonalSumMap_singleValue (model : Models E ZF)
    {w domain values baseZero scalars scalarSquare scalarAdd scalarZero products hom inputs sumMap
      selected vector v image value : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars scalarSquare scalarAdd scalarZero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E scalarAdd a b ab → StepValue E scalarAdd b a ba → ab = ba)
    (homMap : Realize E ![hom, values, products] (mapsTo 0 1 2))
    (productMaps : ∀ g, E g products → Realize E ![g, domain, scalars] (mapsTo 0 1 2))
    (zeroImage : ∀ g x y, EdgeSpec E hom baseZero g → E x domain → EdgeSpec E g x y → y = scalarZero)
    (inputsSpec : ∀ f, E f inputs → Realize E ![f, domain, values] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support)
    (sumMapSpec : ∀ f result, EdgeSpec E sumMap f result ↔ E f inputs ∧
      ∃ graph, DiagonalGraph E domain f hom graph ∧
        CoefficientSum E w scalars scalarAdd scalarZero domain graph result)
    (selectedIn : E selected domain) (vectorIn : E vector inputs)
    (vectorValues : ∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
      ((x = selected ∧ y = v) ∨ (x ≠ selected ∧ y = baseZero)))
    (imageEdge : EdgeSpec E hom v image) (valueEdge : EdgeSpec E image selected value) :
    EdgeSpec E sumMap vector value := by
  have input := inputsSpec vector vectorIn
  obtain ⟨support, fs, ss⟩ := input.2
  obtain ⟨diagonal, dm, de, dsupport, df, ds⟩ :=
    exists_finiteDiagonalGraph E model homMap productMaps zeroImage input.1 fs ss
  have vectorInfo := (realize_mapsTo E ![vector, domain, values] 0 1 2).mp input.1
  have vIn := vectorInfo.2 selected v selectedIn
    ((vectorValues selected v).mpr ⟨selectedIn, .inl ⟨rfl, rfl⟩⟩)
  have homInfo := (realize_mapsTo E ![hom, values, products] 0 1 2).mp homMap
  have imageIn := homInfo.2 v image vIn imageEdge
  have imageInfo := (realize_mapsTo E ![image, domain, scalars] 0 1 2).mp (productMaps image imageIn)
  have valueIn := imageInfo.2 selected value selectedIn valueEdge
  have classify (x y : M) (edge : EdgeSpec E diagonal x y) :
      E x domain ∧ ((x = selected ∧ y = value) ∨ (x ≠ selected ∧ y = scalarZero)) := by
    obtain ⟨hx, a, g, fa, hg, gy⟩ := (de x y).mp edge
    rcases ((vectorValues x a).mp fa).2 with ⟨xs, av⟩ | ⟨xs, az⟩
    · subst x
      subst a
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![hom, values] 0 1).mp homInfo.1).2 v vIn
      have eq := (unique g hg).trans (unique image imageEdge).symm
      subst g
      obtain ⟨_, _, uniqueValue⟩ := ((realize_functionOn E ![image, domain] 0 1).mp imageInfo.1).2 selected selectedIn
      exact ⟨hx, .inl ⟨rfl, (uniqueValue y gy).trans (uniqueValue value valueEdge).symm⟩⟩
    · subst a
      exact ⟨hx, .inr ⟨xs, zeroImage g x y hg hx gy⟩⟩
  have diagonalValues (x y : M) : EdgeSpec E diagonal x y ↔ E x domain ∧
      ((x = selected ∧ y = value) ∨ (x ≠ selected ∧ y = scalarZero)) := by
    constructor
    · exact classify x y
    · rintro ⟨hx, desired⟩
      have info := (realize_mapsTo E ![diagonal, domain, scalars] 0 1 2).mp dm
      obtain ⟨other, edge, _⟩ := ((realize_functionOn E ![diagonal, domain] 0 1).mp info.1).2 x hx
      rcases (classify x other edge).2 with ⟨eq, eo⟩ | ⟨ne, eo⟩
      · rcases desired with ⟨_, ey⟩ | ⟨n, _⟩
        · exact (ey.trans eo.symm) ▸ edge
        · exact (n eq).elim
      · rcases desired with ⟨e, _⟩ | ⟨_, ey⟩
        · exact (ne e).elim
        · exact (ey.trans eo.symm) ▸ edge
  have sum := singleValue_coefficientSum E model omegaSpec group comm valueIn selectedIn dm diagonalValues df ds
  exact (sumMapSpec vector value).mpr ⟨vectorIn, diagonal,
    ⟨((realize_mapsTo E ![diagonal, domain, scalars] 0 1 2).mp dm).1, de⟩, sum⟩

end OAI.PartitionConsistency.InternalDiagonalSingleValue

end

/- InternalCoordinateTransposeAgreement · Frederico Cançado, CC BY 4.0. -/
section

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

end

/- InternalProductMapExtension · Frederico Cançado, CC BY 4.0. -/
section

/-! Product-valued linear maps extend from subspaces under the basis hypothesis. -/

namespace OAI.PartitionConsistency.InternalProductMapExtension

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFields InternalFixedFieldBasis
open InternalPointwiseLaws InternalScalarActionLaws InternalHeterogeneousActionLaws InternalSubspaceCosets
open InternalWeightedBlockAdditivity InternalVectorValuedDirectSum InternalDirectSumSubspace
open InternalDiagonalFunctionalComplete InternalNormalizeFunctional InternalUniformCoordinateVectors
open InternalCoordinateTranspose InternalCoordinateLinearity InternalCoordinateTransposeLinear InternalCoordinateTransposeAgreement

variable {M : Type*} (E : M → M → Prop)

/-- If every internal vector space over the given field has a basis, every
internal linear map from an internal subspace into a full function product
extends to the ambient vector space. -/
theorem bases_extend_linearMap_to_product (model : Models E ZF)
    {w domain scalars scalarSquare scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction values
      products productSquare productAdd productZero productProduct productAction hom : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (baseSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      base baseSquare baseAdd baseZero baseProduct baseAction)
    (sub : SubspaceClosure E scalars base baseAdd baseZero baseAction values)
    (productSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      products productSquare productAdd productZero productProduct productAction)
    (productFull : ∀ f, E f products ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (productAddSpec : PointwiseSpec E domain scalars products scalarAdd productAdd)
    (productActionSpec : ActionSpec E domain scalars products scalarMul productAction)
    (productZeroSpec : ∀ x y, EdgeSpec E productZero x y ↔ E x domain ∧ y = scalarZero)
    (homLinear : LinearBetween E scalars values products baseAdd productAdd baseAction productAction hom) :
    ∃ extension, LinearBetween E scalars base products baseAdd productAdd baseAction productAction extension ∧
      ∀ x y, E x values → EdgeSpec E hom x y → EdgeSpec E extension x y := by
  obtain ⟨vectors, square, addOp, z, product, action, directSpace, finite, zeroValues, addSpec, actionSpec⟩ :=
    exists_vectorValuedDirectSum E model field baseSpace
  obtain ⟨inputs, inputSub, inputFull⟩ :=
    exists_directSumSubspace E model baseSpace sub directSpace finite zeroValues addSpec actionSpec
  obtain ⟨sumMap, sumLinear, sumScale, sumSpec⟩ :=
    exists_diagonalSumFunctional_of_linear E model omegaSpec field baseSpace sub productSpace
      productAddSpec productActionSpec productZeroSpec homLinear inputSub
      (fun f hf => (inputFull f).mp hf) addSpec actionSpec
  obtain ⟨functional, functionalLinear, functionalScale, agrees⟩ :=
    scalarFunctional_extension_of_bases E model field bases directSpace inputSub sumLinear sumScale
  obtain ⟨coordinateProduct, family, coordinateCart, coordinateMap, familySpec⟩ :=
    exists_uniformCoordinateVectors E model baseSpace.additiveGroup.1 finite
  have coordinateSpec (i v f : M) (hi : E i domain) (hv : E v base)
      (step : StepValue E family i v f) : CoordinateSpec E domain baseZero i v f :=
    (familySpec i v f hi hv).mp step
  obtain ⟨extension, extensionMap, extensionSpec⟩ :=
    exists_coordinateTranspose E model coordinateCart coordinateMap functionalLinear.1 productFull
  have extensionLinear := coordinateTranspose_linear E model field baseSpace addSpec actionSpec
    coordinateCart coordinateMap coordinateSpec functionalLinear functionalScale productSpace
    productAddSpec productActionSpec extensionMap extensionSpec
  have agreement := coordinateTranspose_agrees E model omegaSpec field baseSpace sub productSpace productFull
    productZeroSpec homLinear finite inputFull coordinateCart coordinateMap coordinateSpec sumSpec
    functionalLinear.1 agrees extensionMap extensionSpec
  exact ⟨extension, extensionLinear, agreement⟩

end OAI.PartitionConsistency.InternalProductMapExtension

end

/- InternalUniformOrdinalRecursion · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniform assembly of ordinal recursions with a varying internal parameter. -/

namespace OAI.PartitionConsistency.InternalUniformOrdinalRecursion

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOrdinalRecursion InternalWordInduction InternalWordOperations

variable {M : Type*} (E : M → M → Prop)

/-- A graph is the run at the parameter assigned to an index by a fixed map. -/
def parameterRun {n : ℕ} (step : Formula (n + 4)) : Formula (n + 4) :=
  let parameterMap : Fin (n + 5) := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let bound : Fin (n + 5) := (Fin.last (n + 1)).castSucc.castSucc.castSucc
  let index : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let graph : Fin (n + 5) := (Fin.last (n + 3)).castSucc
  let parameter : Fin (n + 5) := Fin.last (n + 4)
  let args : Fin (n + 3) → Fin (n + 5) :=
    Fin.snoc (Fin.snoc (Fin.snoc
      (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc) parameter) bound) graph
  .ex ((edge parameterMap index parameter).conj (rename args (run step)))

theorem realize_parameterRun {n : ℕ} (step : Formula (n + 4)) (params : Fin n → M)
    (parameterMap bound index graph : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params parameterMap) bound) index) graph) (parameterRun step) ↔
      ∃ parameter, EdgeSpec E parameterMap index parameter ∧ Run E step (Fin.snoc params parameter) graph bound := by
  have env (parameter : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params parameterMap) bound) index) graph) parameter) ∘
        Fin.snoc (Fin.snoc (Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 4))) ((Fin.last (n + 1)).castSucc.castSucc.castSucc)) ((Fin.last (n + 3)).castSucc) =
      Fin.snoc (Fin.snoc (Fin.snoc params parameter) bound) graph := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [Function.comp_apply]
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [Function.comp_apply]
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simp [Function.comp_apply]
        · simp [Function.comp_apply]
  simp [parameterRun, Realize, realize_edge, realize_rename, env, realize_run]

/-- Runs of a uniquely valued step on the same ordinal are equal as graphs. -/
theorem run_unique {n : ℕ} (model : Models E ZF) (step : Formula (n + 3)) (params : Fin n → M)
    (total : ∀ i h, ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step)
    {bound first second : M} (ordinalBound : Realize E ![bound] (ordinal 0))
    (firstRun : Run E step params first bound) (secondRun : Run E step params second bound) : first = second := by
  have secondValues := ((realize_functionOn E ![second, bound] 0 1).mp secondRun.1).2
  have firstValues := ((realize_functionOn E ![first, bound] 0 1).mp firstRun.1).2
  apply functionGraph_ext E model firstRun.1 secondRun.1
  intro i value
  constructor
  · intro edge
    have hi := edge_mem_domain E firstRun.1 edge
    obtain ⟨other, otherEdge, _⟩ := secondValues i hi
    have equal := runs_agree E model step params total ordinalBound ordinalBound firstRun secondRun i value other hi hi edge otherEdge
    exact equal.symm ▸ otherEdge
  · intro edge
    have hi := edge_mem_domain E secondRun.1 edge
    obtain ⟨other, otherEdge, _⟩ := firstValues i hi
    have equal := runs_agree E model step params total ordinalBound ordinalBound firstRun secondRun i other value hi hi otherEdge edge
    exact equal ▸ otherEdge

/-- Replacement assembles all uniquely determined runs into one internal
function, using an internal map to supply their varying parameters. -/
theorem exists_uniformOrdinalRecursions {n : ℕ} (model : Models E ZF)
    (step : Formula (n + 4)) (params : Fin n → M) {indices parameterMap bound : M}
    (parameterOn : Realize E ![parameterMap, indices] (functionOn 0 1))
    (ordinalBound : Realize E ![bound] (ordinal 0))
    (total : ∀ index parameter, E index indices → EdgeSpec E parameterMap index parameter →
      ∀ i h, ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params parameter) i) h) y) step) :
    ∃ family, Realize E ![family, indices] (functionOn 0 1) ∧
      ∀ index graph, EdgeSpec E family index graph ↔ E index indices ∧
        ∃ parameter, EdgeSpec E parameterMap index parameter ∧ Run E step (Fin.snoc params parameter) graph bound := by
  let familyParams : Fin (n + 2) → M := Fin.snoc (Fin.snoc params parameterMap) bound
  have env (index graph : M) : (Fin.snoc (Fin.snoc familyParams index) graph : Fin (n + 4) → M) =
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params parameterMap) bound) index) graph : Fin (n + 4) → M) := by
    dsimp only [familyParams]
  have paramValues := ((realize_functionOn E ![parameterMap, indices] 0 1).mp parameterOn).2
  have existsOne (index : M) (hi : E index indices) :
      ∃! graph, Realize E (Fin.snoc (Fin.snoc familyParams index) graph) (parameterRun step) := by
    obtain ⟨parameter, parameterEdge, parameterUnique⟩ := paramValues index hi
    obtain ⟨graph, graphRun⟩ := exists_ordinalRecursion E model step (Fin.snoc params parameter)
      (total index parameter hi parameterEdge) ordinalBound
    refine ⟨graph, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc familyParams index) graph) (parameterRun step)
      rw [env]
      exact (realize_parameterRun E step params parameterMap bound index graph).mpr ⟨parameter, parameterEdge, graphRun⟩
    · intro other otherFormula
      change Realize E (Fin.snoc (Fin.snoc familyParams index) other) (parameterRun step) at otherFormula
      rw [env] at otherFormula
      obtain ⟨p, pEdge, otherRun⟩ := (realize_parameterRun E step params parameterMap bound index other).mp otherFormula
      have same := (parameterUnique p pEdge).trans (parameterUnique parameter parameterEdge).symm
      subst p
      exact run_unique E model step (Fin.snoc params parameter) (total index parameter hi parameterEdge)
        ordinalBound otherRun graphRun
  obtain ⟨family, on, edges⟩ := exists_functionGraph E model (parameterRun step) familyParams indices existsOne
  refine ⟨family, on, fun index graph => ?_⟩
  have h := (realize_edge E ![family, index, graph] 0 1 2).symm.trans (edges index graph)
  rw [env] at h
  exact h.trans (and_congr_right fun _ => realize_parameterRun E step params parameterMap bound index graph)




end OAI.PartitionConsistency.InternalUniformOrdinalRecursion

end

/- InternalCharacterSlice · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Independent character slices of the product coordinates

For a fixed character `a` and an internal slot set `Θ`, Replacement builds
the injection `ν ↦ e_(a,ν)`. Its image is a subset of the coordinate-unit
family and therefore inherits finite-list linear independence.
-/

namespace OAI.PartitionConsistency.InternalCharacterSlice

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalIndependentSubsets InternalWordFold InternalLinearBasis
open InternalFields InternalPointwiseLaws InternalScalarActionLaws InternalCoordinateIndependence
open InternalCoordinateFamily InternalCoordinateTags InternalProjectionLinearity

variable {M : Type*} (E : M → M → Prop)

def sliceValue : Formula 4 := .ex ((orderedPair 4 0 2).conj (edge 1 4 3))

private theorem realize_sliceValue (character units slot unit : M) :
    Realize E (Fin.snoc (Fin.snoc ![character, units] slot) unit) sliceValue ↔
      ∃ coordinate, OrderedPairSpec E coordinate character slot ∧ EdgeSpec E units coordinate unit := by
  simp only [sliceValue, Realize, realize_orderedPair, realize_edge]
  rfl

/-- For a fixed character, collect its coordinate-unit functions into an
internal injection indexed by the slot set. -/
theorem exists_characterSlice (model : Models E ZF)
    {characters slots domain vectors units character : M}
    (product : Realize E ![domain, characters, slots] (cartesian 0 1 2))
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (characterIn : E character characters) :
    ∃ slice image,
      Realize E ![slice, slots, vectors] (injection 0 1 2) ∧
      (∀ slot unit, EdgeSpec E slice slot unit ↔ E slot slots ∧
        ∃ coordinate, OrderedPairSpec E coordinate character slot ∧ EdgeSpec E units coordinate unit) ∧
      (∀ unit, E unit image ↔ ∃ slot, E slot slots ∧ EdgeSpec E slice slot unit) := by
  have unitSpec := (realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj
  have unitMap := (realize_mapsTo E ![units, domain, vectors] 0 1 2).mp unitSpec.1
  have unitValues := ((realize_functionOn E ![units, domain] 0 1).mp unitMap.1).2
  have pairIn (slot coordinate : M) (hs : E slot slots) (pair : OrderedPairSpec E coordinate character slot) :
      E coordinate domain := ((realize_cartesian E ![domain, characters, slots] 0 1 2).mp product coordinate).mpr
    ⟨character, slot, characterIn, hs, pair⟩
  have total (slot : M) (hs : E slot slots) :
      ∃! unit, Realize E (Fin.snoc (Fin.snoc ![character, units] slot) unit) sliceValue := by
    obtain ⟨coordinate, pair⟩ := orderedPair_exists E model character slot
    obtain ⟨unit, edge, unique⟩ := unitValues coordinate (pairIn slot coordinate hs pair)
    refine ⟨unit, (realize_sliceValue E character units slot unit).mpr ⟨coordinate, pair, edge⟩, ?_⟩
    intro other h
    obtain ⟨coordinate', pair', edge'⟩ := (realize_sliceValue E character units slot other).mp h
    have eq := orderedPair_unique E model pair' pair
    exact unique other (eq ▸ edge')
  obtain ⟨slice, graph, edges⟩ := exists_functionGraph E model sliceValue ![character, units] slots total
  have spec (slot unit : M) : EdgeSpec E slice slot unit ↔ E slot slots ∧
      ∃ coordinate, OrderedPairSpec E coordinate character slot ∧ EdgeSpec E units coordinate unit :=
    (realize_edge E ![slice, slot, unit] 0 1 2).symm.trans
      ((edges slot unit).trans (and_congr_right fun _ => realize_sliceValue E character units slot unit))
  have maps : Realize E ![slice, slots, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![slice, slots, vectors] 0 1 2).mpr ⟨graph, ?_⟩
    intro slot unit hs edge
    obtain ⟨_, coordinate, pair, unitEdge⟩ := (spec slot unit).mp edge
    exact unitMap.2 coordinate unit (pairIn slot coordinate hs pair) unitEdge
  have inj : Realize E ![slice, slots, vectors] (injection 0 1 2) := by
    refine (realize_injection E ![slice, slots, vectors] 0 1 2).mpr ⟨maps, ?_⟩
    intro a b unit ha hb haUnit hbUnit
    obtain ⟨_, ca, pa, ua⟩ := (spec a unit).mp haUnit
    obtain ⟨_, cb, pb, ub⟩ := (spec b unit).mp hbUnit
    have coordEq := unitSpec.2 ca cb unit (pairIn a ca ha pa) (pairIn b cb hb pb) ua ub
    subst cb
    exact (orderedPair_injective E pa pb).2
  obtain ⟨image, imageSpec⟩ := exists_image E model graph (fun _ h => h)
  exact ⟨slice, image, inj, spec, imageSpec⟩

/-- Every character slice is independent whenever the complete unit image is
independent. -/
theorem characterSlice_independent
    {w scalars vectors scalarZero vectorZero alphabet eval domain characters slots units character slice image unitImage : M}
    (independent : Independent E w scalars vectors unitImage scalarZero vectorZero alphabet eval)
    (unitImageSpec : ∀ unit, E unit unitImage ↔ ∃ coordinate, E coordinate domain ∧ EdgeSpec E units coordinate unit)
    (sliceSpec : ∀ slot unit, EdgeSpec E slice slot unit ↔ E slot slots ∧
      ∃ coordinate, OrderedPairSpec E coordinate character slot ∧ EdgeSpec E units coordinate unit)
    (imageSpec : ∀ unit, E unit image ↔ ∃ slot, E slot slots ∧ EdgeSpec E slice slot unit)
    (product : Realize E ![domain, characters, slots] (cartesian 0 1 2))
    (characterIn : E character characters) : Independent E w scalars vectors image scalarZero vectorZero alphabet eval := by
  apply independent_subset E independent
  intro unit hu
  obtain ⟨slot, hs, edge⟩ := (imageSpec unit).mp hu
  obtain ⟨_, coordinate, pair, unitEdge⟩ := (sliceSpec slot unit).mp edge
  have coordIn := ((realize_cartesian E ![domain, characters, slots] 0 1 2).mp product coordinate).mpr
    ⟨character, slot, characterIn, hs, pair⟩
  exact (unitImageSpec unit).mpr ⟨coordinate, coordIn, unitEdge⟩

/-- Each character has an internally indexed independent family of nonzero
common eigenvectors of the bit projections. -/
theorem exists_characterEigenfamily (model : Models E ZF)
    {w domain characters slots indices scalars scalarSquare add mul zero one vectors vectorAdd
      action actionProduct alphabet vectorProduct vectorEval zeroVector units subsets family character : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (product : Realize E ![domain, characters, slots] (cartesian 0 1 2))
    (characterIn : E character characters)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addSpec : PointwiseSpec E domain scalars vectors add vectorAdd)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroIn : E zeroVector vectors) (zeroGraph : Realize E ![zeroVector, domain] (functionOn 0 1))
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2))
    (unitValues : ∀ coordinate unit, EdgeSpec E units coordinate unit ↔ E coordinate domain ∧
      Realize E ![unit, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E unit x y ↔ E x domain ∧
        ((x = coordinate ∧ y = one) ∨ (x ≠ coordinate ∧ y = zero)))
    (subsetValues : ∀ index selected, EdgeSpec E subsets index selected ↔ E index indices ∧
      ∀ coordinate, E coordinate selected ↔ E coordinate domain ∧
        ∃ character slot, OrderedPairSpec E coordinate character slot ∧ E index character)
    (familyValues : ∀ index projection, EdgeSpec E family index projection ↔ E index indices ∧
      ∃ selected, EdgeSpec E subsets index selected ∧
        Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
        MaskSpec E domain zero selected vectors projection) :
    ∃ slice image,
      Realize E ![slice, slots, vectors] (injection 0 1 2) ∧
      Independent E w scalars vectors image zero zeroVector alphabet vectorEval ∧
      (∀ unit, E unit image ↔ ∃ slot, E slot slots ∧ EdgeSpec E slice slot unit) ∧
      ∀ slot unit index projection, EdgeSpec E slice slot unit → EdgeSpec E family index projection →
        ∃ result oneResult zeroResult, EdgeSpec E projection unit result ∧
          StepValue E action one unit oneResult ∧ StepValue E action zero unit zeroResult ∧
          unit ≠ zeroVector ∧ (E index character → result = oneResult) ∧
          (¬ E index character → result = zeroResult) := by
  obtain ⟨unitImage, _, imageSpec, _, _⟩ := exists_injectionImageInverse E model unitInj
  have independent : Independent E w scalars vectors unitImage zero zeroVector alphabet vectorEval := by
    refine ⟨?_, ?_⟩
    · intro unit h
      obtain ⟨coordinate, hc, edge⟩ := (imageSpec unit).mp h
      have maps := ((realize_injection E ![units, domain, vectors] 0 1 2).mp unitInj).1
      exact ((realize_mapsTo E ![units, domain, vectors] 0 1 2).mp maps).2 coordinate unit hc edge
    · intro code coefficients comb fold
      exact coordinate_units_independent E model hOmega field (fun f hf => (full f).mp hf) actionCart actionMap addSpec actionSpec setup
        zeroIn zeroValues unitInj (fun coordinate unit edge => ((unitValues coordinate unit).mp edge).2.2)
        imageSpec comb fold
  obtain ⟨slice, image, sliceInj, sliceSpec, sliceImage⟩ :=
    exists_characterSlice E model product unitInj characterIn
  have sliceIndependent := characterSlice_independent E independent imageSpec sliceSpec sliceImage product characterIn
  refine ⟨slice, image, sliceInj, sliceIndependent, sliceImage, ?_⟩
  intro slot unit index projection unitEdge projectionEdge
  obtain ⟨_, coordinate, coordinatePair, coordinateUnit⟩ := (sliceSpec slot unit).mp unitEdge
  exact coordinateFamily_eigenvector E model field actionCart actionMap actionSpec zeroIn zeroGraph zeroValues
    unitInj unitValues subsetValues familyValues projectionEdge coordinatePair coordinateUnit

/-- Under the encoded fixed-field basis hypothesis, every character has an
independent slot-indexed family of nonzero common eigenvectors on the same
internally constructed product with a basis. -/
theorem exists_productCharacterEigenfamilies (model : Models E ZF)
    {characters slots domain indices scalars scalarSquare add mul zero one : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (bases : InternalFixedFieldBasis.BasesForField E scalars scalarSquare add mul zero one)
    (coordinateProduct : Realize E ![domain, characters, slots] (cartesian 0 1 2)) :
    ∃ vectors square addOp z product action alphabet foldOp w basis family zeroVector,
      InternalFunctionVectorSpace.VectorSpaceTable E scalars add mul zero one vectors square addOp z product action ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
      InternalLinearBasis.BasisSpec E w scalars vectors basis zero z alphabet foldOp ∧ zeroVector = z ∧
      Realize E ![family, indices] (functionOn 0 1) ∧
      (∀ index projection, EdgeSpec E family index projection →
        LinearMapSpec E scalars vectors addOp action projection) ∧
      ∀ character, E character characters → ∃ slice image,
        Realize E ![slice, slots, vectors] (injection 0 1 2) ∧
        Independent E w scalars vectors image zero zeroVector alphabet foldOp ∧
        (∀ unit, E unit image ↔ ∃ slot, E slot slots ∧ EdgeSpec E slice slot unit) ∧
        ∀ slot unit index projection, EdgeSpec E slice slot unit → EdgeSpec E family index projection →
          ∃ result oneResult zeroResult, EdgeSpec E projection unit result ∧
            StepValue E action one unit oneResult ∧ StepValue E action zero unit zeroResult ∧
            unit ≠ zeroVector ∧ (E index character → result = oneResult) ∧
            (¬ E index character → result = zeroResult) := by
  obtain ⟨vectors, square, addOp, z, product, action, alphabet, foldProduct, foldOp, w, basis, subsets, family,
    zeroVector, units, space, full, addSpec, actionSpec, omegaW, setup, hb, familyGraph, subsetValues,
    familyValues, linear, zeroIn, sameZero, zeroValues, unitInj, unitValues⟩ :=
      exists_characterProductWithUnits E model (domain := domain) (indices := indices) field bases
  have zeroGraph := ((realize_mapsTo E ![zeroVector, domain, scalars] 0 1 2).mp ((full zeroVector).mp zeroIn)).1
  refine ⟨vectors, square, addOp, z, product, action, alphabet, foldOp, w, basis, family, zeroVector,
    space, full, hb, sameZero, familyGraph, linear, ?_⟩
  intro character characterIn
  exact exists_characterEigenfamily E model omegaW field coordinateProduct characterIn full space.productCart
    space.actionMap addSpec actionSpec setup zeroIn zeroGraph zeroValues unitInj unitValues subsetValues familyValues

end OAI.PartitionConsistency.InternalCharacterSlice

end

/- InternalUniformCharacterSlices · Frederico Cançado, CC BY 4.0. -/
section

/-! A uniform graph of character-indexed coordinate-unit slices. -/

namespace OAI.PartitionConsistency.InternalUniformCharacterSlices

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalCharacterSlice InternalWordOperations

variable {M : Type*} (E : M → M → Prop)

/-- The graph assigning to each slot the unit at a fixed character. -/
def characterSliceValue : Formula 4 := (functionOn 3 1).conj (.all (.all
  ((edge 3 4 5).iff ((Formula.mem 4 1).conj (.ex ((orderedPair 6 2 4).conj (edge 0 6 5)))))))

theorem realize_characterSliceValue (units slots character slice : M) :
    Realize E ![units, slots, character, slice] characterSliceValue ↔
      Realize E ![slice, slots] (functionOn 0 1) ∧
      ∀ slot unit, EdgeSpec E slice slot unit ↔ E slot slots ∧
        ∃ coordinate, OrderedPairSpec E coordinate character slot ∧ EdgeSpec E units coordinate unit := by
  simp [characterSliceValue, Realize, realize_functionOn, realize_edge, realize_orderedPair, iff_def]

/-- One internal function supplies all the character slices; no choice of a
slice for each character is assumed. -/
theorem exists_uniformCharacterSlices (model : Models E ZF)
    {characters slots domain vectors units : M}
    (product : Realize E ![domain, characters, slots] (cartesian 0 1 2))
    (unitInj : Realize E ![units, domain, vectors] (injection 0 1 2)) :
    ∃ slices, Realize E ![slices, characters] (functionOn 0 1) ∧
      ∀ character slice, EdgeSpec E slices character slice ↔ E character characters ∧
        Realize E ![units, slots, character, slice] characterSliceValue := by
  have env (character slice : M) : Fin.snoc (Fin.snoc ![units, slots] character) slice =
      ![units, slots, character, slice] := by
    funext i; fin_cases i <;> rfl
  have total (character : M) (characterIn : E character characters) : ∃! slice,
      Realize E (Fin.snoc (Fin.snoc ![units, slots] character) slice) characterSliceValue := by
    obtain ⟨slice, image, sliceInj, sliceSpec, _⟩ := exists_characterSlice E model product unitInj characterIn
    have sliceOn := ((realize_mapsTo E ![slice, slots, vectors] 0 1 2).mp
      ((realize_injection E ![slice, slots, vectors] 0 1 2).mp sliceInj).1).1
    refine ⟨slice, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![units, slots] character) slice) characterSliceValue
      rw [env]
      exact (realize_characterSliceValue E units slots character slice).mpr ⟨sliceOn, sliceSpec⟩
    · intro other h
      change Realize E (Fin.snoc (Fin.snoc ![units, slots] character) other) characterSliceValue at h
      rw [env] at h
      obtain ⟨otherOn, otherSpec⟩ := (realize_characterSliceValue E units slots character other).mp h
      exact functionGraph_ext E model otherOn sliceOn fun slot unit => (otherSpec slot unit).trans (sliceSpec slot unit).symm
  obtain ⟨slices, on, edges⟩ := exists_functionGraph E model characterSliceValue ![units, slots] characters total
  exact ⟨slices, on, fun character slice => (realize_edge E ![slices, character, slice] 0 1 2).symm.trans
    ((edges character slice).trans (and_congr_right fun _ => (env character slice) ▸ Iff.rfl))⟩



end OAI.PartitionConsistency.InternalUniformCharacterSlices

end

/- InternalSupportBlockLabels · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniform finite labels for supports meeting earlier disjoint blocks. -/

namespace OAI.PartitionConsistency.InternalSupportBlockLabels

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteOwnerSets InternalOwnerHartogs

variable {M : Type*} (E : M → M → Prop)

/-- A label consists exactly of the indices whose blocks meet a support. -/
def supportBlockLabelValue : Formula 5 :=
  .ex ((edge 2 3 5).conj (.all ((Formula.mem 6 4).iff ((Formula.mem 6 1).conj
    (.ex (.ex ((edge 0 6 7).conj ((Formula.mem 8 7).conj (Formula.mem 8 5)))))))))

theorem realize_supportBlockLabelValue (blocks previous supports item label : M) :
    Realize E (Fin.snoc (Fin.snoc ![blocks, previous, supports] item) label) supportBlockLabelValue ↔
      ∃ support, EdgeSpec E supports item support ∧ ∀ i, E i label ↔ E i previous ∧
        ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ E c support := by
  simp [supportBlockLabelValue, Realize, realize_edge, iff_def]

/-- Replacement assembles all finite support labels into one function. The
supports may be empty; pairwise disjointness makes each label finite. -/
theorem exists_supportBlockLabels (model : Models E ZF)
    {items previous supports blocks : M}
    (supportGraph : Realize E ![supports, items] (functionOn 0 1))
    (supportFinite : ∀ item support, EdgeSpec E supports item support → Realize E ![support] finiteFormula)
    (disjoint : ∀ i j bi bj c, E i previous → E j previous →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j) :
    ∃ finiteSets labels, (∀ label, E label finiteSets ↔
      (∀ i, E i label → E i previous) ∧ Realize E ![label] finiteFormula) ∧
      Realize E ![labels, items, finiteSets] (mapsTo 0 1 2) ∧
      ∀ item label, EdgeSpec E labels item label ↔ E item items ∧
        ∃ support, EdgeSpec E supports item support ∧ ∀ i, E i label ↔ E i previous ∧
          ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ E c support := by
  obtain ⟨finiteSets, finiteSpec⟩ := exists_finiteSubsetSet E model previous
  have supportValues := ((realize_functionOn E ![supports, items] 0 1).mp supportGraph).2
  have total (item : M) (hi : E item items) : ∃! label,
      Realize E (Fin.snoc (Fin.snoc ![blocks, previous, supports] item) label) supportBlockLabelValue := by
    obtain ⟨support, supportEdge, uniqueSupport⟩ := supportValues item hi
    obtain ⟨label, _, labelSpec⟩ := finite_indices_meeting_finite_set E model (supportFinite item support supportEdge) disjoint
    refine ⟨label, (realize_supportBlockLabelValue E blocks previous supports item label).mpr
      ⟨support, supportEdge, labelSpec⟩, ?_⟩
    intro other h
    obtain ⟨otherSupport, otherEdge, otherSpec⟩ :=
      (realize_supportBlockLabelValue E blocks previous supports item other).mp h
    have same := (uniqueSupport otherSupport otherEdge).trans (uniqueSupport support supportEdge).symm
    subst otherSupport
    exact model_extensionality E model fun i => (otherSpec i).trans (labelSpec i).symm
  obtain ⟨labels, on, edges⟩ := exists_functionGraph E model supportBlockLabelValue ![blocks, previous, supports] items total
  have spec (item label : M) : EdgeSpec E labels item label ↔ E item items ∧
      ∃ support, EdgeSpec E supports item support ∧ ∀ i, E i label ↔ E i previous ∧
        ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ E c support := by
    simpa using (realize_edge E ![labels, item, label] 0 1 2).symm.trans
      ((edges item label).trans (and_congr_right fun _ => realize_supportBlockLabelValue E blocks previous supports item label))
  refine ⟨finiteSets, labels, finiteSpec, (realize_mapsTo E ![labels, items, finiteSets] 0 1 2).mpr ⟨on, ?_⟩, spec⟩
  intro item label hi edge
  obtain ⟨_, support, supportEdge, labelSpec⟩ := (spec item label).mp edge
  obtain ⟨met, metFinite, metSpec⟩ := finite_indices_meeting_finite_set E model (supportFinite item support supportEdge) disjoint
  have equal : met = label := model_extensionality E model fun i => (metSpec i).trans (labelSpec i).symm
  refine (finiteSpec label).mpr ⟨fun i h => ((labelSpec i).mp h).1, ?_⟩
  exact equal ▸ metFinite



end OAI.PartitionConsistency.InternalSupportBlockLabels

end

/- InternalSupportLabelRanks · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite-fiber labels inject their ordinal domain into labels times omega. -/

namespace OAI.PartitionConsistency.InternalSupportLabelRanks

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOrdinalOrder InternalOrdinalBounds InternalFiberPrefixes InternalFiberOrdinalRanks
open InternalFiniteFiberRanks InternalFiniteOrdinalTypes

variable {M : Type*} (E : M → M → Prop)

/-- Rank each ordinal index inside its finite label fiber. This works for an
arbitrary ordinal and does not assume it is a Hartogs ordinal. -/
theorem exists_finiteFiberInjection (model : Models E ZF)
    {theta labels labelSet w target : M}
    (hw : Realize E ![w] (omega 0))
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (labelMap : Realize E ![labels, theta, labelSet] (mapsTo 0 1 2))
    (product : Realize E ![target, labelSet, w] (cartesian 0 1 2))
    (finiteFibers : ∀ a, E a labelSet → ∃ fiber, Realize E ![fiber] finiteFormula ∧
      ∀ j, E j fiber ↔ E j theta ∧ EdgeSpec E labels j a) :
    ∃ f, Realize E ![f, theta, target] (injection 0 1 2) := by
  have map := (realize_mapsTo E ![labels, theta, labelSet] 0 1 2).mp labelMap
  obtain ⟨prefixes, relation, ranks, prefixGraph, rankGraph, prefixSpec, rel, rankSpec⟩ :=
    exists_fiberOrdinalRanks E model ordinalTheta
  have total (i : M) (hi : E i theta) :
      ∃! rank, Realize E (Fin.snoc (Fin.snoc ![prefixes, relation] i) rank) fiberOrderRank := by
    obtain ⟨rank, edge, unique⟩ := ((realize_functionOn E ![ranks, theta] 0 1).mp rankGraph).2 i hi
    refine ⟨rank, (realize_fiberOrderRank E prefixes relation i rank).mpr ((rankSpec i rank).mp edge).2, ?_⟩
    intro other ho
    exact unique other ((rankSpec i other).mpr ⟨hi, (realize_fiberOrderRank E prefixes relation i other).mp ho⟩)
  have bounded (i rank : M) (hi : E i theta)
      (hr : Realize E (Fin.snoc (Fin.snoc ![prefixes, relation] i) rank) fiberOrderRank) : E rank w := by
    obtain ⟨initialSet, g, edge, presentation⟩ := (realize_fiberOrderRank E prefixes relation i rank).mp hr
    obtain ⟨a, la, _⟩ := ((realize_functionOn E ![labels, theta] 0 1).mp map.1).2 i hi
    obtain ⟨fiber, finite, fiberSpec⟩ := finiteFibers a (map.2 i a hi la)
    have prefixFinite := prefix_finite_of_finiteFiber E model prefixSpec map.1 edge la finite fiberSpec ordinalTheta
    exact finiteOrderType_mem_omega E model hw prefixFinite presentation
  have strict (i j a ki kj : M) (hi : E i theta) (hj : E j theta) (before : E i j)
      (li : EdgeSpec E labels i a) (lj : EdgeSpec E labels j a)
      (kiRank : Realize E (Fin.snoc (Fin.snoc ![prefixes, relation] i) ki) fiberOrderRank)
      (kjRank : Realize E (Fin.snoc (Fin.snoc ![prefixes, relation] j) kj) fiberOrderRank) : E ki kj := by
    exact fiberOrdinalRank_strict E model ordinalTheta map.1 prefixSpec rel rankSpec before li lj
      ((rankSpec i ki).mpr ⟨hi, (realize_fiberOrderRank E prefixes relation i ki).mp kiRank⟩)
      ((rankSpec j kj).mpr ⟨hj, (realize_fiberOrderRank E prefixes relation j kj).mp kjRank⟩)
  obtain ⟨f, inj, _⟩ := exists_fiberRankInjection E model fiberOrderRank ![prefixes, relation]
    ordinalTheta labelMap product total bounded strict
  exact ⟨f, inj⟩


/-- If the ordinal cannot inject into the label-rank product, at least one
label fiber fails to be finite in the exact internal sense. -/
theorem no_finiteFibers_of_no_injection (model : Models E ZF)
    {theta labels labelSet w target : M}
    (hw : Realize E ![w] (omega 0))
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (labelMap : Realize E ![labels, theta, labelSet] (mapsTo 0 1 2))
    (product : Realize E ![target, labelSet, w] (cartesian 0 1 2))
    (obstruction : ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) :
    ¬ ∀ a, E a labelSet → ∃ fiber, Realize E ![fiber] finiteFormula ∧
      ∀ j, E j fiber ↔ E j theta ∧ EdgeSpec E labels j a := by
  intro finiteFibers
  exact obstruction (exists_finiteFiberInjection E model hw ordinalTheta labelMap product finiteFibers)




end OAI.PartitionConsistency.InternalSupportLabelRanks

end

/- InternalProjectedLabelFibers · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite label fibers of independent projected vectors. -/

namespace OAI.PartitionConsistency.InternalProjectedLabelFibers

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteFamilyUnion InternalFiniteIndependentSpan InternalBasisSpanSupport
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalIndependentSubsets InternalLinearSpan InternalSupportLabelRanks InternalVectorSupports

variable {M : Type*} (E : M → M → Prop)

/-- Compose an indexed vector family with its basis coefficient map and
construct the finite support graph uniformly on the index set. -/
theorem exists_indexedBasisSupports (model : Models E ZF)
    {scalars scalarZero vectors basis finiteSpace coefficientMap theta projected : M}
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (projectedMap : Realize E ![projected, theta, vectors] (mapsTo 0 1 2)) :
    ∃ supports, Realize E ![supports, theta] (functionOn 0 1) ∧
      (∀ i support, EdgeSpec E supports i support → Realize E ![support] finiteFormula) ∧
      ∀ i v support, EdgeSpec E projected i v → EdgeSpec E supports i support →
        ∃ graph, EdgeSpec E coefficientMap v graph ∧ SupportSpec E basis scalarZero graph support ∧
          Realize E ![support] finiteFormula := by
  obtain ⟨graphs, graphsMap, graphEdges⟩ := exists_composition E model projectedMap coeffMap
  have graphsOn := ((realize_mapsTo E ![graphs, theta, finiteSpace] 0 1 2).mp graphsMap).1
  obtain ⟨supports, supportsOn, supportsSpec⟩ :=
    exists_vectorSupportGraph E model (domain := basis) (zero := scalarZero) graphsOn
  have projOn := ((realize_mapsTo E ![projected, theta, vectors] 0 1 2).mp projectedMap).1
  have graphValues := (realize_mapsTo E ![graphs, theta, finiteSpace] 0 1 2).mp graphsMap
  have data (i v support : M) (pv : EdgeSpec E projected i v) (is : EdgeSpec E supports i support) :
      ∃ graph, EdgeSpec E coefficientMap v graph ∧ SupportSpec E basis scalarZero graph support ∧
        Realize E ![support] finiteFormula := by
    obtain ⟨iTheta, graph, ig, supportSpec⟩ := (supportsSpec i support).mp is
    obtain ⟨_, other, po, og⟩ := (graphEdges i graph).mp ig
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![projected, theta] 0 1).mp projOn).2 i iTheta
    have same := (unique other po).trans (unique v pv).symm
    subst other
    have graphIn := graphValues.2 i graph iTheta ig
    obtain ⟨_, canonical, finite, canonicalSpec⟩ := (finiteSpec graph).mp graphIn
    have equal : support = canonical := model_extensionality E model fun b => (supportSpec b).trans (canonicalSpec b).symm
    exact ⟨graph, og, supportSpec, equal.symm ▸ finite⟩
  refine ⟨supports, supportsOn, ?_, data⟩
  intro i support is
  have iTheta := ((supportsSpec i support).mp is).1
  obtain ⟨v, pv, _⟩ := ((realize_functionOn E ![projected, theta] 0 1).mp projOn).2 i iTheta
  obtain ⟨_, _, _, finite⟩ := data i v support pv is
  exact finite



def fiberMember : Formula 3 := edge 0 2 1

/-- Each label fiber of an independent indexed family is finite when each
support is covered by finite disjoint blocks and the label records the blocks
meeting that support. The family can consist of basis-coordinate projections. -/
theorem projected_labelFiber_finite (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap theta previous blocks supports labels
      finiteSets projected family label : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (supportsOn : Realize E ![supports, theta] (functionOn 0 1))
    (labelSpec : ∀ i a, EdgeSpec E labels i a ↔ E i theta ∧
      ∃ support, EdgeSpec E supports i support ∧ ∀ j, E j a ↔ E j previous ∧
        ∃ block c, EdgeSpec E blocks j block ∧ E c block ∧ E c support)
    (finiteSetSpec : ∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula)
    (labelIn : E label finiteSets)
    (projectedInj : Realize E ![projected, theta, vectors] (injection 0 1 2))
    (familySpec : ∀ v, E v family ↔ ∃ i, E i theta ∧ EdgeSpec E projected i v)
    (independent : Independent E w scalars vectors family scalarZero zero alphabet eval)
    (supportData : ∀ i v support, EdgeSpec E projected i v → EdgeSpec E supports i support →
      ∃ graph, EdgeSpec E coefficientMap v graph ∧ SupportSpec E basis scalarZero graph support ∧
        Realize E ![support] finiteFormula)
    (supportCovered : ∀ i support c, E i theta → EdgeSpec E supports i support → E c support →
      ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E c block) :
    ∃ fiber, Realize E ![fiber] finiteFormula ∧
      ∀ i, E i fiber ↔ E i theta ∧ EdgeSpec E labels i label := by
  have labelData := (finiteSetSpec label).mp labelIn
  obtain ⟨restrictedBlocks, restrictedOn, restrictedSpec⟩ := exists_graphRestriction E model blocksOn labelData.1
  obtain ⟨blockRange, rangeSpec⟩ := exists_image E model restrictedOn (fun _ h => h)
  obtain ⟨selected, unionSpec⟩ := exists_union E model blockRange
  have selectedSpec (b : M) : E b selected ↔ ∃ j block, E j label ∧ EdgeSpec E blocks j block ∧ E b block := by
    rw [unionSpec b]
    constructor
    · rintro ⟨block, hb, member⟩
      obtain ⟨j, hj, edge⟩ := (rangeSpec block).mp hb
      exact ⟨j, block, hj, ((restrictedSpec j block).mp edge).2, member⟩
    · rintro ⟨j, block, hj, edge, member⟩
      exact ⟨block, (rangeSpec block).mpr ⟨j, hj, (restrictedSpec j block).mpr ⟨hj, edge⟩⟩, member⟩
  have selectedFinite : Realize E ![selected] finiteFormula := by
    apply finite_union_of_finite_family E model labelData.2 restrictedOn
    · intro i block hi edge
      exact blockFinite i block (labelData.1 i hi) ((restrictedSpec i block).mp edge).2
    · intro b
      rw [selectedSpec b]
      constructor
      · rintro ⟨i, block, hi, edge, hb⟩
        exact ⟨i, block, hi, (restrictedSpec i block).mpr ⟨hi, edge⟩, hb⟩
      · rintro ⟨i, block, hi, edge, hb⟩
        exact ⟨i, block, hi, ((restrictedSpec i block).mp edge).2, hb⟩
  have selectedSub (b : M) (hb : E b selected) : E b basis := by
    obtain ⟨j, block, hj, edge, member⟩ := (selectedSpec b).mp hb
    exact blockSub j block b (labelData.1 j hj) edge member
  obtain ⟨fiber, fiberRaw⟩ := (realize_separation E fiberMember).mp
    (model _ (IsZFAxiom.separation fiberMember)) ![labels, label] theta
  have fiberSpec (i : M) : E i fiber ↔ E i theta ∧ EdgeSpec E labels i label := by
    simpa [fiberMember, realize_edge] using fiberRaw i
  have fiberSub (i : M) (hi : E i fiber) : E i theta := ((fiberSpec i).mp hi).1
  have projInfo := (realize_injection E ![projected, theta, vectors] 0 1 2).mp projectedInj
  have projMap := (realize_mapsTo E ![projected, theta, vectors] 0 1 2).mp projInfo.1
  obtain ⟨restricted, restrictedGraph, restrictedEdges⟩ := exists_graphRestriction E model projMap.1 fiberSub
  obtain ⟨image, imageSpec⟩ := exists_image E model restrictedGraph (fun _ h => h)
  have imageSub (v : M) (hv : E v image) : E v family := by
    obtain ⟨i, hi, edge⟩ := (imageSpec v).mp hv
    exact (familySpec v).mpr ⟨i, fiberSub i hi, ((restrictedEdges i v).mp edge).2⟩
  have restrictedMap : Realize E ![restricted, fiber, image] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, fiber, image] 0 1 2).mpr
      ⟨restrictedGraph, fun i v hi edge => (imageSpec v).mpr ⟨i, hi, edge⟩⟩
  have restrictedInj : Realize E ![restricted, fiber, image] (injection 0 1 2) := by
    refine (realize_injection E ![restricted, fiber, image] 0 1 2).mpr ⟨restrictedMap, ?_⟩
    intro i j v hi hj ei ej
    exact projInfo.2 i j v (fiberSub i hi) (fiberSub j hj) ((restrictedEdges i v).mp ei).2 ((restrictedEdges j v).mp ej).2
  have imageSpan (v : M) (hv : E v image) : Spanned E w scalars vectors selected zero alphabet eval v := by
    obtain ⟨i, hi, redge⟩ := (imageSpec v).mp hv
    have iTheta := fiberSub i hi
    have edge := ((restrictedEdges i v).mp redge).2
    obtain ⟨support, supportEdge, _⟩ := ((realize_functionOn E ![supports, theta] 0 1).mp supportsOn).2 i iTheta
    obtain ⟨graph, graphEdge, supportSpec, supportFinite⟩ := supportData i v support edge supportEdge
    have graphInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
    have graphIn := graphInfo.2 v graph ((coeffSpec v graph).mp graphEdge).1 graphEdge
    have graphMap := ((finiteSpec graph).mp graphIn).1
    have labelEdge := ((fiberSpec i).mp hi).2
    obtain ⟨_, labelSupport, labelSupportEdge, meets⟩ := (labelSpec i label).mp labelEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![supports, theta] 0 1).mp supportsOn).2 i iTheta
    have same := (unique labelSupport labelSupportEdge).trans (unique support supportEdge).symm
    subst labelSupport
    have supportSub (b : M) (hb : E b support) : E b selected := by
      obtain ⟨j, block, hj, blockEdge, inBlock⟩ := supportCovered i support b iTheta supportEdge hb
      have inLabel := (meets j).mpr ⟨hj, block, b, blockEdge, inBlock, hb⟩
      exact (selectedSpec b).mpr ⟨j, block, inLabel, blockEdge, inBlock⟩
    exact basisSupported_spanned E model omegaSpec field space setup basisSpec.1
      ((coeffSpec v graph).mp graphEdge).2 graphMap supportFinite supportSpec supportSub
  have imageIndependent := independent_subset E independent imageSub
  have finite := indexed_independent_in_finite_basisSpan_finite E model omegaSpec field space setup basisSpec finiteSpec
    coeffMap coeffSpec selectedFinite selectedSub imageIndependent imageSpan restrictedInj
  exact ⟨fiber, finite, fiberSpec⟩

theorem independent_projectedFamily_injects_into_labels (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap theta previous blocks supports labels
      finiteSets projected family target : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (supportsOn : Realize E ![supports, theta] (functionOn 0 1))
    (labelSpec : ∀ i a, EdgeSpec E labels i a ↔ E i theta ∧
      ∃ support, EdgeSpec E supports i support ∧ ∀ j, E j a ↔ E j previous ∧
        ∃ block c, EdgeSpec E blocks j block ∧ E c block ∧ E c support)
    (finiteSetSpec : ∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula)
    (projectedInj : Realize E ![projected, theta, vectors] (injection 0 1 2))
    (familySpec : ∀ v, E v family ↔ ∃ i, E i theta ∧ EdgeSpec E projected i v)
    (independent : Independent E w scalars vectors family scalarZero zero alphabet eval)
    (supportData : ∀ i v support, EdgeSpec E projected i v → EdgeSpec E supports i support →
      ∃ graph, EdgeSpec E coefficientMap v graph ∧ SupportSpec E basis scalarZero graph support ∧
        Realize E ![support] finiteFormula)
    (supportCovered : ∀ i support c, E i theta → EdgeSpec E supports i support → E c support →
      ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E c block)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (labelMap : Realize E ![labels, theta, finiteSets] (mapsTo 0 1 2))
    (productSpec : Realize E ![target, finiteSets, w] (cartesian 0 1 2)) :
    ∃ f, Realize E ![f, theta, target] (injection 0 1 2) := by
  apply exists_finiteFiberInjection E model omegaSpec ordinalTheta labelMap productSpec
  intro label labelIn
  exact projected_labelFiber_finite E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    blocksOn blockFinite blockSub supportsOn labelSpec finiteSetSpec labelIn projectedInj familySpec independent
    supportData supportCovered



theorem independent_projectedFamily_has_labelRankInjection (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap theta previous blocks projected family : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (projectedInj : Realize E ![projected, theta, vectors] (injection 0 1 2))
    (familySpec : ∀ v, E v family ↔ ∃ i, E i theta ∧ EdgeSpec E projected i v)
    (independent : Independent E w scalars vectors family scalarZero zero alphabet eval)
    (disjoint : ∀ i j bi bj c, E i previous → E j previous →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (covered : ∀ i v graph support b, E i theta → EdgeSpec E projected i v →
      EdgeSpec E coefficientMap v graph → SupportSpec E basis scalarZero graph support → E b support →
      ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block)
    (ordinalTheta : Realize E ![theta] (ordinal 0)) :
    ∃ finiteSets labels target f,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) ∧
      Realize E ![labels, theta, finiteSets] (mapsTo 0 1 2) ∧
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) ∧
      Realize E ![f, theta, target] (injection 0 1 2) := by
  have projectedMap := ((realize_injection E ![projected, theta, vectors] 0 1 2).mp projectedInj).1
  obtain ⟨supports, supportsOn, supportsFinite, supportData⟩ :=
    exists_indexedBasisSupports E model finiteSpec coeffMap projectedMap
  obtain ⟨finiteSets, labels, finiteSetSpec, labelMap, labelSpec⟩ :=
    InternalSupportBlockLabels.exists_supportBlockLabels E model supportsOn supportsFinite disjoint
  obtain ⟨target, productSpec⟩ := exists_cartesian E model finiteSets w
  have supportCovered (i support c : M) (hi : E i theta) (edge : EdgeSpec E supports i support)
      (hc : E c support) : ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E c block := by
    obtain ⟨v, pv, _⟩ := ((realize_functionOn E ![projected, theta] 0 1).mp
      ((realize_mapsTo E ![projected, theta, vectors] 0 1 2).mp projectedMap).1).2 i hi
    obtain ⟨graph, vg, spec, _⟩ := supportData i v support pv edge
    exact covered i v graph support c hi pv vg spec hc
  obtain ⟨f, inj⟩ := independent_projectedFamily_injects_into_labels E model omegaSpec field space setup
    basisSpec finiteSpec coeffMap coeffSpec blocksOn blockFinite blockSub supportsOn labelSpec finiteSetSpec
    projectedInj familySpec independent supportData supportCovered ordinalTheta labelMap productSpec
  exact ⟨finiteSets, labels, target, f, finiteSetSpec, labelMap, productSpec, inj⟩



theorem no_indexed_independence_of_labelRank_obstruction (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap theta previous blocks projected family : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (blocksOn : Realize E ![blocks, previous] (functionOn 0 1))
    (blockFinite : ∀ i block, E i previous → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockSub : ∀ i block b, E i previous → EdgeSpec E blocks i block → E b block → E b basis)
    (familySpec : ∀ v, E v family ↔ ∃ i, E i theta ∧ EdgeSpec E projected i v)
    (disjoint : ∀ i j bi bj c, E i previous → E j previous →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (covered : ∀ i v graph support b, E i theta → EdgeSpec E projected i v →
      EdgeSpec E coefficientMap v graph → SupportSpec E basis scalarZero graph support → E b support →
      ∃ j block, E j previous ∧ EdgeSpec E blocks j block ∧ E b block)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (obstruction : ∀ finiteSets target,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![target, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, target] (injection 0 1 2)) :
    ¬ (Realize E ![projected, theta, vectors] (injection 0 1 2) ∧
      Independent E w scalars vectors family scalarZero zero alphabet eval) := by
  rintro ⟨projectedInj, independent⟩
  obtain ⟨finiteSets, _, target, f, finiteSetSpec, _, productSpec, inj⟩ :=
    independent_projectedFamily_has_labelRankInjection E model omegaSpec field space setup basisSpec finiteSpec
      coeffMap coeffSpec blocksOn blockFinite blockSub projectedInj familySpec independent disjoint covered ordinalTheta
  exact obstruction finiteSets target finiteSetSpec productSpec ⟨f, inj⟩





end OAI.PartitionConsistency.InternalProjectedLabelFibers

end

/- InternalFiniteSupportMask · Frederico Cançado, CC BY 4.0. -/
section

/-! Coordinate masks preserve internally finite support. -/

namespace OAI.PartitionConsistency.InternalFiniteSupportMask

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalFunctionSpaces InternalVectorSupports InternalFiniteRanges InternalProductProjections

variable {M : Type*} (E : M → M → Prop)

/-- Restricting coordinates defines an internal self-map of the finite-support
function space. -/
theorem exists_finiteSupportMask (model : Models E ZF)
    {domain scalars zero selected finiteSpace : M}
    (zeroIn : E zero scalars)
    (finiteSpec : ∀ f, E f finiteSpace ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) :
    ∃ mask, Realize E ![mask, finiteSpace, finiteSpace] (mapsTo 0 1 2) ∧
      ∀ f result, EdgeSpec E mask f result ↔ E f finiteSpace ∧
        Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)) := by
  obtain ⟨fullSpace, fullSpec⟩ := exists_functionSpace E model domain scalars
  obtain ⟨fullMask, fullMaskMap, fullMaskEdges⟩ := exists_projectionGraph E model (selected := selected) zeroIn fullSpec
  have sub (f : M) (hf : E f finiteSpace) : E f fullSpace := (fullSpec f).mpr ((finiteSpec f).mp hf).1
  have fullMaskInfo := (realize_mapsTo E ![fullMask, fullSpace, fullSpace] 0 1 2).mp fullMaskMap
  obtain ⟨mask, maskOn, maskRestriction⟩ := exists_graphRestriction E model fullMaskInfo.1 sub
  have maskEdges (f result : M) : EdgeSpec E mask f result ↔ E f finiteSpace ∧
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)) := by
    rw [maskRestriction f result]
    change (E f finiteSpace ∧ EdgeSpec E fullMask f result) ↔ _
    rw [fullMaskEdges f result]
    constructor
    · rintro ⟨hf, _, resultOn, values⟩
      exact ⟨hf, resultOn, values⟩
    · rintro ⟨hf, resultOn, values⟩
      exact ⟨hf, sub f hf, resultOn, values⟩
  have maskMap : Realize E ![mask, finiteSpace, finiteSpace] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![mask, finiteSpace, finiteSpace] 0 1 2).mpr ⟨maskOn, ?_⟩
    intro f result hf edge
    obtain ⟨_, _, values⟩ := (maskEdges f result).mp edge
    have resultFull : E result fullSpace := fullMaskInfo.2 f result (sub f hf) ((maskRestriction f result).mp edge).2
    have resultMap := (fullSpec result).mp resultFull
    obtain ⟨support, supportFinite, supportSpec⟩ := ((finiteSpec f).mp hf).2
    obtain ⟨resultSupport, resultSupportSpec⟩ := exists_vectorSupport E model result zero domain
    have finiteResult := finite_of_subset E model supportFinite (by
      intro x hx
      obtain ⟨xIn, value, resultEdge, nonzero⟩ := (resultSupportSpec x).mp hx
      rcases ((values x value).mp resultEdge).2 with ⟨_, originalEdge⟩ | ⟨_, eq⟩
      · exact (supportSpec x).mpr ⟨xIn, value, originalEdge, nonzero⟩
      · exact (nonzero eq).elim)
    exact (finiteSpec result).mpr ⟨resultMap, resultSupport, finiteResult, resultSupportSpec⟩
  exact ⟨mask, maskMap, maskEdges⟩



end OAI.PartitionConsistency.InternalFiniteSupportMask

end

/- InternalBasisCoordinateMask · Frederico Cançado, CC BY 4.0. -/
section

/-! Transport a coordinate mask through an internal basis bijection. -/

namespace OAI.PartitionConsistency.InternalBasisCoordinateMask

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalFiniteCoefficientRealization InternalFiniteSupportMask

variable {M : Type*} (E : M → M → Prop)

/-- Every internal subset of a basis determines a coordinate mask on the
original vector space, specified by its action on coefficient graphs. -/
theorem exists_basisCoordinateMask (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval selected : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval) :
    ∃ finiteSpace coefficientMap mask projection,
      (∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) ∧
      Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2) ∧
      Realize E ![coefficientMap, vectors, finiteSpace] (surjection 0 1 2) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      Realize E ![mask, finiteSpace, finiteSpace] (mapsTo 0 1 2) ∧
      (∀ original masked, EdgeSpec E mask original masked ↔ E original finiteSpace ∧
        Realize E ![masked, basis] (functionOn 0 1) ∧
        ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
          ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero))) ∧
      Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
      ∀ vector result, EdgeSpec E projection vector result ↔ E vector vectors ∧
        ∃ original masked, EdgeSpec E coefficientMap vector original ∧ EdgeSpec E mask original masked ∧
          EdgeSpec E coefficientMap result masked := by
  obtain ⟨finiteSpace, coefficientMap, finiteSpec, inj, surj, coeffSpec⟩ :=
    exists_basisCoefficientBijection E model omegaSpec field space setup basisSpec
  obtain ⟨mask, maskMap, maskEdges⟩ := exists_finiteSupportMask E model
    (selected := selected) field.scalarLaws.addGroup.1 finiteSpec
  obtain ⟨inverse, inverseInj, _, inverseEdges⟩ := exists_inverse_bijection E model inj surj
  have coeffMap := ((realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp inj).1
  have inverseMap := ((realize_injection E ![inverse, finiteSpace, vectors] 0 1 2).mp inverseInj).1
  obtain ⟨first, firstMap, firstEdges⟩ := exists_composition E model coeffMap maskMap
  obtain ⟨projection, projectionMap, projectionEdges⟩ := exists_composition E model firstMap inverseMap
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have maskInfo := (realize_mapsTo E ![mask, finiteSpace, finiteSpace] 0 1 2).mp maskMap
  have projectionSpec (vector result : M) : EdgeSpec E projection vector result ↔ E vector vectors ∧
      ∃ original masked, EdgeSpec E coefficientMap vector original ∧ EdgeSpec E mask original masked ∧
        EdgeSpec E coefficientMap result masked := by
    rw [projectionEdges vector result]
    constructor
    · rintro ⟨hv, masked, firstEdge, inverseEdge⟩
      obtain ⟨_, original, coeffEdge, maskEdge⟩ := (firstEdges vector masked).mp firstEdge
      exact ⟨hv, original, masked, coeffEdge, maskEdge, ((inverseEdges masked result).mp inverseEdge).2.2⟩
    · rintro ⟨hv, original, masked, coeffEdge, maskEdge, resultEdge⟩
      have originalIn := coeffInfo.2 vector original hv coeffEdge
      have maskedIn := maskInfo.2 original masked originalIn maskEdge
      have resultIn := ((coeffSpec result masked).mp resultEdge).1
      exact ⟨hv, masked, (firstEdges vector masked).mpr ⟨hv, original, coeffEdge, maskEdge⟩,
        (inverseEdges masked result).mpr ⟨maskedIn, resultIn, resultEdge⟩⟩
  exact ⟨finiteSpace, coefficientMap, mask, projection, finiteSpec, inj, surj, coeffSpec, maskMap, maskEdges,
    projectionMap, projectionSpec⟩



end OAI.PartitionConsistency.InternalBasisCoordinateMask

end

/- InternalBasisMaskCoordinates · Frederico Cançado, CC BY 4.0. -/
section

/-! Coordinate behavior of the transported basis mask. -/

namespace OAI.PartitionConsistency.InternalBasisMaskCoordinates

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalBasisCoordinateMask

variable {M : Type*} (E : M → M → Prop)

/-- The coefficient graph after a transported mask is the pointwise mask
of the original coefficient graph. -/
theorem basisMask_coordinates {w scalars scalarZero vectors zero basis alphabet eval finiteSpace coefficientMap mask projection selected
    vector result original masked : M}
    (coeffOn : Realize E ![coefficientMap, vectors] (functionOn 0 1))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (maskEdges : ∀ f g, EdgeSpec E mask f g ↔ E f finiteSpace ∧
      Realize E ![g, basis] (functionOn 0 1) ∧
      ∀ b a, EdgeSpec E g b a ↔ E b basis ∧
        ((E b selected ∧ EdgeSpec E f b a) ∨ (¬ E b selected ∧ a = scalarZero)))
    (projectionEdges : ∀ v r, EdgeSpec E projection v r ↔ E v vectors ∧
      ∃ f g, EdgeSpec E coefficientMap v f ∧ EdgeSpec E mask f g ∧ EdgeSpec E coefficientMap r g)
    (projectionEdge : EdgeSpec E projection vector result)
    (originalEdge : EdgeSpec E coefficientMap vector original)
    (maskedEdge : EdgeSpec E coefficientMap result masked) :
    ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
      ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero)) := by
  obtain ⟨vectorIn, f, g, ef, maskEdge, eg⟩ := (projectionEdges vector result).mp projectionEdge
  obtain ⟨_, _, vectorUnique⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffOn).2 vector vectorIn
  have fEq := (vectorUnique f ef).trans (vectorUnique original originalEdge).symm
  subst f
  have resultIn := ((coeffSpec result masked).mp maskedEdge).1
  obtain ⟨_, _, resultUnique⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffOn).2 result resultIn
  have gEq := (resultUnique g eg).trans (resultUnique masked maskedEdge).symm
  subst g
  exact ((maskEdges original masked).mp maskEdge).2.2

/-- Construct a basis mask with its coordinate law stated directly. -/
theorem exists_basisMaskWithCoordinates (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval selected : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval) :
    ∃ finiteSpace coefficientMap projection,
      (∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) ∧
      Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
      ∀ vector result original masked, EdgeSpec E projection vector result →
        EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap result masked →
        ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
          ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero)) := by
  obtain ⟨finiteSpace, coefficientMap, mask, projection, finiteSpec, inj, _, coeffSpec, _, maskEdges, projectionMap, projectionEdges⟩ :=
    exists_basisCoordinateMask E model omegaSpec field space setup basisSpec (selected := selected)
  have coeffOn := ((realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp
    ((realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp inj).1).1
  exact ⟨finiteSpace, coefficientMap, projection, finiteSpec, inj, coeffSpec, projectionMap,
    fun vector result original masked pe oe me => basisMask_coordinates E coeffOn coeffSpec maskEdges projectionEdges pe oe me⟩




end OAI.PartitionConsistency.InternalBasisMaskCoordinates

end

/- InternalBasisMaskIdempotent · Frederico Cançado, CC BY 4.0. -/
section

/-! The transported basis-coordinate mask is idempotent. -/

namespace OAI.PartitionConsistency.InternalBasisMaskIdempotent

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalPointwiseOperations InternalCoefficientGraphInjective InternalBasisMaskCoordinates

variable {M : Type*} (E : M → M → Prop)

/-- Applying the same basis mask twice gives the same vector. -/
theorem basisMask_idempotent (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval selected finiteSpace coefficientMap projection vector first second : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (projectionMap : Realize E ![projection, vectors, vectors] (mapsTo 0 1 2))
    (coordinateLaw : ∀ vector result original masked, EdgeSpec E projection vector result →
      EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap result masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero)))
    (vectorIn : E vector vectors) (firstEdge : EdgeSpec E projection vector first)
    (secondEdge : EdgeSpec E projection first second) : second = first := by
  classical
  have projectionInfo := (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionMap
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have firstIn := projectionInfo.2 vector first vectorIn firstEdge
  have secondIn := projectionInfo.2 first second firstIn secondEdge
  obtain ⟨original, originalEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 vector vectorIn
  obtain ⟨firstGraph, firstGraphEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 first firstIn
  obtain ⟨secondGraph, secondGraphEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 second secondIn
  have firstGraphIn := coeffInfo.2 first firstGraph firstIn firstGraphEdge
  have secondGraphIn := coeffInfo.2 second secondGraph secondIn secondGraphEdge
  have firstOn := ((realize_mapsTo E ![firstGraph, basis, scalars] 0 1 2).mp ((finiteSpec firstGraph).mp firstGraphIn).1).1
  have secondOn := ((realize_mapsTo E ![secondGraph, basis, scalars] 0 1 2).mp ((finiteSpec secondGraph).mp secondGraphIn).1).1
  have firstLaw := coordinateLaw vector first original firstGraph firstEdge originalEdge firstGraphEdge
  have secondLaw := coordinateLaw first second firstGraph secondGraph secondEdge firstGraphEdge secondGraphEdge
  have sameGraph : secondGraph = firstGraph := graph_eq_of_edges E model secondOn firstOn (by
    intro b a
    by_cases selectedB : E b selected
    · constructor
      · intro edge
        obtain ⟨_, h | ⟨notSelected, _⟩⟩ := (secondLaw b a).mp edge
        · exact h.2
        · exact (notSelected selectedB).elim
      · intro edge
        have bIn := edge_mem_domain E firstOn edge
        exact (secondLaw b a).mpr ⟨bIn, .inl ⟨selectedB, edge⟩⟩
    · have firstMeaning : EdgeSpec E firstGraph b a ↔ E b basis ∧ a = scalarZero := by
        rw [firstLaw b a]
        constructor
        · rintro ⟨hb, ⟨sel, _⟩ | ⟨_, eq⟩⟩
          · exact (selectedB sel).elim
          · exact ⟨hb, eq⟩
        · rintro ⟨hb, eq⟩
          exact ⟨hb, .inr ⟨selectedB, eq⟩⟩
      have secondMeaning : EdgeSpec E secondGraph b a ↔ E b basis ∧ a = scalarZero := by
        rw [secondLaw b a]
        constructor
        · rintro ⟨hb, ⟨sel, _⟩ | ⟨_, eq⟩⟩
          · exact (selectedB sel).elim
          · exact ⟨hb, eq⟩
        · rintro ⟨hb, eq⟩
          exact ⟨hb, .inr ⟨selectedB, eq⟩⟩
      exact secondMeaning.trans firstMeaning.symm)
  have firstSpec := ((coeffSpec first firstGraph).mp firstGraphEdge).2
  have secondSpec := ((coeffSpec second secondGraph).mp secondGraphEdge).2
  exact vectorCoefficientGraph_same_implies_equal E model omegaSpec field space setup basisSpec.1
    (sameGraph ▸ secondSpec) firstSpec



end OAI.PartitionConsistency.InternalBasisMaskIdempotent

end

/- InternalBasisMaskLinearHelpers · Frederico Cançado, CC BY 4.0. -/
section

/-! Coordinate comparison lemmas for basis-mask linearity. -/

namespace OAI.PartitionConsistency.InternalBasisMaskLinearHelpers

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalPointwiseOperations InternalCoefficientGraphInjective

variable {M : Type*} (E : M → M → Prop)

/-- Matching values at every basis coordinate make two represented vectors equal. -/
theorem vectors_eq_of_coordinate_values (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval x y gx gy : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSub : ∀ b, E b basis → E b vectors)
    (specX : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval x gx)
    (specY : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval y gy)
    (mapX : Realize E ![gx, basis, scalars] (mapsTo 0 1 2))
    (mapY : Realize E ![gy, basis, scalars] (mapsTo 0 1 2))
    (same : ∀ b a c, E b basis → EdgeSpec E gx b a → EdgeSpec E gy b c → a = c) : x = y := by
  have infoX := (realize_mapsTo E ![gx, basis, scalars] 0 1 2).mp mapX
  have infoY := (realize_mapsTo E ![gy, basis, scalars] 0 1 2).mp mapY
  have eq : gx = gy := graph_eq_of_edges E model infoX.1 infoY.1 (by
    intro b a
    constructor
    · intro ea
      have hb := edge_mem_domain E infoX.1 ea
      obtain ⟨c, ec, _⟩ := ((realize_functionOn E ![gy, basis] 0 1).mp infoY.1).2 b hb
      exact (same b a c hb ea ec).symm ▸ ec
    · intro ea
      have hb := edge_mem_domain E infoY.1 ea
      obtain ⟨c, ec, _⟩ := ((realize_functionOn E ![gx, basis] 0 1).mp infoX.1).2 b hb
      exact same b c a hb ec ea ▸ ec)
  exact vectorCoefficientGraph_same_implies_equal E model omegaSpec field space setup basisSub specX (eq.symm ▸ specY)

/-- A masked coefficient agrees with the original on selected coordinates
and vanishes on the others. -/
theorem mask_coordinate_value {basis scalars zero selected original masked b a c : M}
    (originalMap : Realize E ![original, basis, scalars] (mapsTo 0 1 2))
    (law : ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
      ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = zero)))
    (bIn : E b basis) (originalEdge : EdgeSpec E original b a) (maskedEdge : EdgeSpec E masked b c) :
    (E b selected → c = a) ∧ (¬ E b selected → c = zero) := by
  have originalOn := ((realize_mapsTo E ![original, basis, scalars] 0 1 2).mp originalMap).1
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![original, basis] 0 1).mp originalOn).2 b bIn
  constructor
  · intro selectedB
    rcases ((law b c).mp maskedEdge).2 with ⟨_, edge⟩ | ⟨notSelected, _⟩
    · exact (unique c edge).trans (unique a originalEdge).symm
    · exact (notSelected selectedB).elim
  · intro notSelected
    rcases ((law b c).mp maskedEdge).2 with ⟨selectedB, _⟩ | ⟨_, eq⟩
    · exact (notSelected selectedB).elim
    · exact eq




end OAI.PartitionConsistency.InternalBasisMaskLinearHelpers

end

/- InternalBasisMaskAdditivity · Frederico Cançado, CC BY 4.0. -/
section

/-! Additivity of the transported basis-coordinate mask. -/

namespace OAI.PartitionConsistency.InternalBasisMaskAdditivity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalBasisCoordinateAddition InternalBasisMaskLinearHelpers

variable {M : Type*} (E : M → M → Prop)

/-- A self-map with the basis-mask coordinate law preserves vector addition. -/
theorem basisMask_preserves_add (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval selected finiteSpace coefficientMap projection x y z px py pz sum : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (projectionMap : Realize E ![projection, vectors, vectors] (mapsTo 0 1 2))
    (coordinateLaw : ∀ vector result original masked, EdgeSpec E projection vector result →
      EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap result masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero)))
    (xIn : E x vectors) (yIn : E y vectors) (sumStep : StepValue E add x y z)
    (pxEdge : EdgeSpec E projection x px) (pyEdge : EdgeSpec E projection y py)
    (pzEdge : EdgeSpec E projection z pz) (projectedSum : StepValue E add px py sum) : pz = sum := by
  classical
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have projectionInfo := (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionMap
  have zIn := edge_mem_domain E projectionInfo.1 pzEdge
  have pxIn := projectionInfo.2 x px xIn pxEdge
  have pyIn := projectionInfo.2 y py yIn pyEdge
  have pzIn := projectionInfo.2 z pz zIn pzEdge
  have vectorCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  have sumIn : E sum vectors := by
    obtain ⟨pair, ordered, edge⟩ := projectedSum
    have pairIn := ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp vectorCart pair).mpr
      ⟨px, py, pxIn, pyIn, ordered⟩
    exact ((realize_mapsTo E ![add, square, vectors] 0 1 2).mp space.additiveGroup.2.2.1).2 pair sum pairIn edge
  have graphData (v : M) (hv : E v vectors) : ∃ graph, EdgeSpec E coefficientMap v graph ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v graph ∧
      Realize E ![graph, basis, scalars] (mapsTo 0 1 2) := by
    obtain ⟨graph, edge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 v hv
    exact ⟨graph, edge, ((coeffSpec v graph).mp edge).2, ((finiteSpec graph).mp (coeffInfo.2 v graph hv edge)).1⟩
  obtain ⟨gx, gxEdge, gxSpec, gxMap⟩ := graphData x xIn
  obtain ⟨gy, gyEdge, gySpec, gyMap⟩ := graphData y yIn
  obtain ⟨gz, gzEdge, gzSpec, gzMap⟩ := graphData z zIn
  obtain ⟨gpx, gpxEdge, gpxSpec, gpxMap⟩ := graphData px pxIn
  obtain ⟨gpy, gpyEdge, gpySpec, gpyMap⟩ := graphData py pyIn
  obtain ⟨gpz, gpzEdge, gpzSpec, gpzMap⟩ := graphData pz pzIn
  obtain ⟨gs, gsEdge, gsSpec, gsMap⟩ := graphData sum sumIn
  have lawX := coordinateLaw x px gx gpx pxEdge gxEdge gpxEdge
  have lawY := coordinateLaw y py gy gpy pyEdge gyEdge gpyEdge
  have lawZ := coordinateLaw z pz gz gpz pzEdge gzEdge gpzEdge
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  apply vectors_eq_of_coordinate_values E model omegaSpec field space setup basisSpec.1 gpzSpec gsSpec gpzMap gsMap
  intro b pzValue sumValue hb epz es
  have get (graph : M) (map : Realize E ![graph, basis, scalars] (mapsTo 0 1 2)) :
      ∃ value, E value scalars ∧ EdgeSpec E graph b value := by
    have info := (realize_mapsTo E ![graph, basis, scalars] 0 1 2).mp map
    obtain ⟨value, edge, _⟩ := ((realize_functionOn E ![graph, basis] 0 1).mp info.1).2 b hb
    exact ⟨value, info.2 b value hb edge, edge⟩
  obtain ⟨a, aIn, ea⟩ := get gx gxMap
  obtain ⟨c, cIn, ec⟩ := get gy gyMap
  obtain ⟨d, dIn, ed⟩ := get gz gzMap
  obtain ⟨pa, paIn, epa⟩ := get gpx gpxMap
  obtain ⟨pc, pcIn, epc⟩ := get gpy gpyMap
  have pzInScalar := ((realize_mapsTo E ![gpz, basis, scalars] 0 1 2).mp gpzMap).2 b pzValue hb epz
  have sumInScalar := ((realize_mapsTo E ![gs, basis, scalars] 0 1 2).mp gsMap).2 b sumValue hb es
  have originalAdd := basisCoefficientGraph_add E model omegaSpec field space setup basisSpec gxSpec gySpec gzSpec sumStep hb ea ec ed
  have maskedAdd := basisCoefficientGraph_add E model omegaSpec field space setup basisSpec gpxSpec gpySpec gsSpec projectedSum hb epa epc es
  have mx := mask_coordinate_value E gxMap lawX hb ea epa
  have my := mask_coordinate_value E gyMap lawY hb ec epc
  have mz := mask_coordinate_value E gzMap lawZ hb ed epz
  by_cases selectedB : E b selected
  · have epa' := mx.1 selectedB
    have epc' := my.1 selectedB
    have epz' := mz.1 selectedB
    subst pa
    subst pc
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.addGroup.2.2.1 aIn cIn
    have ds := (unique d ⟨dIn, originalAdd⟩).trans (unique sumValue ⟨sumInScalar, maskedAdd⟩).symm
    exact epz'.trans ds
  · have epa' := mx.2 selectedB
    have epc' := my.2 selectedB
    have epz' := mz.2 selectedB
    subst pa
    subst pc
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.addGroup.2.2.1
      field.scalarLaws.addGroup.1 field.scalarLaws.addGroup.1
    have sumZero := (unique sumValue ⟨sumInScalar, maskedAdd⟩).trans
      (unique scalarZero ⟨field.scalarLaws.addGroup.1, (field.scalarLaws.addGroup.2.2.2.2.1 scalarZero field.scalarLaws.addGroup.1).1⟩).symm
    exact epz'.trans sumZero.symm



end OAI.PartitionConsistency.InternalBasisMaskAdditivity

end

/- InternalBasisMaskScaling · Frederico Cançado, CC BY 4.0. -/
section

/-! Scalar compatibility of the transported basis-coordinate mask. -/

namespace OAI.PartitionConsistency.InternalBasisMaskScaling

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalBasisCoordinateScaling InternalBasisMaskLinearHelpers

variable {M : Type*} (E : M → M → Prop)

/-- A self-map with the basis-mask coordinate law preserves scalar multiplication. -/
theorem basisMask_preserves_scalar (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval selected finiteSpace coefficientMap projection scalar x z px pz scaled : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (projectionMap : Realize E ![projection, vectors, vectors] (mapsTo 0 1 2))
    (coordinateLaw : ∀ vector result original masked, EdgeSpec E projection vector result →
      EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap result masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero)))
    (scalarIn : E scalar scalars) (xIn : E x vectors) (scale : StepValue E action scalar x z)
    (pxEdge : EdgeSpec E projection x px) (pzEdge : EdgeSpec E projection z pz)
    (projectedScale : StepValue E action scalar px scaled) : pz = scaled := by
  classical
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have projectionInfo := (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionMap
  have zIn := edge_mem_domain E projectionInfo.1 pzEdge
  have pxIn := projectionInfo.2 x px xIn pxEdge
  have pzIn := projectionInfo.2 z pz zIn pzEdge
  have scaledIn : E scaled vectors := by
    obtain ⟨pair, ordered, edge⟩ := projectedScale
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨scalar, px, scalarIn, pxIn, ordered⟩
    exact ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap).2 pair scaled pairIn edge
  have graphData (v : M) (hv : E v vectors) : ∃ graph, EdgeSpec E coefficientMap v graph ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v graph ∧
      Realize E ![graph, basis, scalars] (mapsTo 0 1 2) := by
    obtain ⟨graph, edge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 v hv
    exact ⟨graph, edge, ((coeffSpec v graph).mp edge).2, ((finiteSpec graph).mp (coeffInfo.2 v graph hv edge)).1⟩
  obtain ⟨gx, gxEdge, gxSpec, gxMap⟩ := graphData x xIn
  obtain ⟨gz, gzEdge, gzSpec, gzMap⟩ := graphData z zIn
  obtain ⟨gpx, gpxEdge, gpxSpec, gpxMap⟩ := graphData px pxIn
  obtain ⟨gpz, gpzEdge, gpzSpec, gpzMap⟩ := graphData pz pzIn
  obtain ⟨gs, gsEdge, gsSpec, gsMap⟩ := graphData scaled scaledIn
  have lawX := coordinateLaw x px gx gpx pxEdge gxEdge gpxEdge
  have lawZ := coordinateLaw z pz gz gpz pzEdge gzEdge gpzEdge
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  apply vectors_eq_of_coordinate_values E model omegaSpec field space setup basisSpec.1 gpzSpec gsSpec gpzMap gsMap
  intro b pzValue scaledValue hb epz es
  have get (graph : M) (map : Realize E ![graph, basis, scalars] (mapsTo 0 1 2)) :
      ∃ value, E value scalars ∧ EdgeSpec E graph b value := by
    have info := (realize_mapsTo E ![graph, basis, scalars] 0 1 2).mp map
    obtain ⟨value, edge, _⟩ := ((realize_functionOn E ![graph, basis] 0 1).mp info.1).2 b hb
    exact ⟨value, info.2 b value hb edge, edge⟩
  obtain ⟨a, aIn, ea⟩ := get gx gxMap
  obtain ⟨d, dIn, ed⟩ := get gz gzMap
  obtain ⟨pa, paIn, epa⟩ := get gpx gpxMap
  have scaledInScalar := ((realize_mapsTo E ![gs, basis, scalars] 0 1 2).mp gsMap).2 b scaledValue hb es
  have originalScale := basisCoefficientGraph_scale E model omegaSpec field space setup basisSpec scalarIn hb gxSpec gzSpec scale ea ed
  have maskedScale := basisCoefficientGraph_scale E model omegaSpec field space setup basisSpec scalarIn hb gpxSpec gsSpec projectedScale epa es
  have mx := mask_coordinate_value E gxMap lawX hb ea epa
  have mz := mask_coordinate_value E gzMap lawZ hb ed epz
  by_cases selectedB : E b selected
  · have epa' := mx.1 selectedB
    have epz' := mz.1 selectedB
    subst pa
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap scalarIn aIn
    have ds := (unique d ⟨dIn, originalScale⟩).trans (unique scaledValue ⟨scaledInScalar, maskedScale⟩).symm
    exact epz'.trans ds
  · have epa' := mx.2 selectedB
    have epz' := mz.2 selectedB
    subst pa
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap scalarIn field.scalarLaws.addGroup.1
    have scaledZero := (unique scaledValue ⟨scaledInScalar, maskedScale⟩).trans
      (unique scalarZero ⟨field.scalarLaws.addGroup.1, field.scalarLaws.zeroAbsorbs scalar scalarIn⟩).symm
    exact epz'.trans scaledZero.symm



end OAI.PartitionConsistency.InternalBasisMaskScaling

end

/- InternalBasisLinearProjection · Frederico Cançado, CC BY 4.0. -/
section

/-! Linear projections determined by subsets of an internal basis. -/

namespace OAI.PartitionConsistency.InternalBasisLinearProjection

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalProjectionLinearity InternalBasisMaskCoordinates InternalBasisMaskIdempotent
open InternalBasisMaskAdditivity InternalBasisMaskScaling

variable {M : Type*} (E : M → M → Prop)

/-- Any internal subset of an internal basis determines an idempotent linear
projection with the expected coordinate action. -/
theorem exists_basisLinearProjection (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval selected : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval) :
    ∃ finiteSpace coefficientMap projection,
      (∀ graph, E graph finiteSpace ↔ Realize E ![graph, basis, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero graph support) ∧
      Realize E ![coefficientMap, vectors, finiteSpace] (injection 0 1 2) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      LinearMapSpec E scalars vectors add action projection ∧
      (∀ vector result original masked, EdgeSpec E projection vector result →
        EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap result masked →
        ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
          ((E b selected ∧ EdgeSpec E original b a) ∨ (¬ E b selected ∧ a = scalarZero))) ∧
      ∀ vector first second, E vector vectors → EdgeSpec E projection vector first →
        EdgeSpec E projection first second → second = first := by
  obtain ⟨finiteSpace, coefficientMap, projection, finiteSpec, inj, coeffSpec, projectionMap, coordinateLaw⟩ :=
    exists_basisMaskWithCoordinates E model omegaSpec field space setup basisSpec (selected := selected)
  have coeffMap := ((realize_injection E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp inj).1
  have linear : LinearMapSpec E scalars vectors add action projection := by
    refine ⟨projectionMap, ?_, ?_⟩
    · intro x y z px py pz sum hx hy vectorSum ex ey ez projectedSum
      exact basisMask_preserves_add E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
        projectionMap coordinateLaw hx hy vectorSum ex ey ez projectedSum
    · intro scalar x z px pz scaled hs hx scale ex ez projectedScale
      exact basisMask_preserves_scalar E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
        projectionMap coordinateLaw hs hx scale ex ez projectedScale
  refine ⟨finiteSpace, coefficientMap, projection, finiteSpec, inj, coeffSpec, linear, coordinateLaw, ?_⟩
  intro vector first second hv firstEdge secondEdge
  exact basisMask_idempotent E model omegaSpec field space setup basisSpec finiteSpec coeffMap coeffSpec
    projectionMap coordinateLaw hv firstEdge secondEdge



end OAI.PartitionConsistency.InternalBasisLinearProjection

end

/- InternalLinearSpanAnnihilation · Frederico Cançado, CC BY 4.0. -/
section

/-! Linear maps that kill generators kill their internal finite span. -/

namespace OAI.PartitionConsistency.InternalLinearSpanAnnihilation

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalLinearBasis InternalProjectionLinearity
open InternalFields InternalLinearMapLetters InternalMappedGroupFold InternalScalarVectorCancellation InternalLinearSpan

variable {M : Type*} (E : M → M → Prop)

/-- If a linear endomorphism sends every generator to zero, it sends every
vector in their internal finite span to zero. -/
theorem linearMap_kills_span (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator vector image : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (kills : ∀ b, E b generating → EdgeSpec E operator b zero)
    (spanned : Spanned E w scalars vectors generating zero alphabet eval vector)
    (imageEdge : EdgeSpec E operator vector image) : image = zero := by
  obtain ⟨code, coefficients, combination, fold⟩ := spanned
  obtain ⟨n, tags, word, hn, coefficientMap, tagsInj, wordMap, pair, terms⟩ := combination
  obtain ⟨mapped, mappedCode, mappedMap, mappedPair, aligned, mappedFold⟩ :=
    exists_mappedCombinationFold E model omegaSpec hn field space setup linear wordMap pair fold imageEdge
  have productEq : alphabet = product := model_extensionality E model fun p =>
    ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp setup.1 p).trans
      (((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart p).symm)
  subst product
  have actionStep (state letter result : M) : StepValue E eval state letter result ↔
      E state vectors ∧ E letter alphabet ∧ ∃ value, EdgeSpec E action letter value ∧ StepValue E add state value result := by
    rw [setup.2.2.2 state letter result]
    constructor
    · rintro ⟨hs, hl, scalar, v, scaled, letterPair, ⟨p, pPair, pEdge⟩, sum⟩
      have same := orderedPair_unique E model pPair letterPair
      exact ⟨hs, hl, scaled, same ▸ pEdge, sum⟩
    · rintro ⟨hs, hl, scaled, actionEdge, sum⟩
      obtain ⟨scalar, v, scalarIn, vIn, letterPair⟩ :=
        ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp setup.1 letter).mp hl
      exact ⟨hs, hl, scalar, v, scaled, letterPair, ⟨letter, letterPair, actionEdge⟩, sum⟩
  have valuesMap : Realize E ![action, alphabet, vectors] (mapsTo 0 1 2) := space.actionMap
  apply mappedFold_all_zero E model omegaSpec hn space.additiveGroup valuesMap actionStep mappedMap mappedPair
  · intro i letter value mappedEdge actionEdge
    have iIn := edge_mem_domain E ((realize_mapsTo E ![mapped, n, alphabet] 0 1 2).mp mappedMap).1 mappedEdge
    obtain ⟨oldLetter, oldEdge, _⟩ := ((realize_functionOn E ![word, n] 0 1).mp
      ((realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap).1).2 i iIn
    obtain ⟨scalar, b, mappedVector, oldPair, newPair, bImage⟩ := aligned i oldLetter letter iIn oldEdge mappedEdge
    obtain ⟨scalar', b', term, coeffEdge, tagEdge, termEdge, termPair⟩ := terms i iIn
    obtain ⟨_, _, oldUnique⟩ := ((realize_functionOn E ![word, n] 0 1).mp
      ((realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap).1).2 i iIn
    have sameLetter := (oldUnique term termEdge).trans (oldUnique oldLetter oldEdge).symm
    subst term
    obtain ⟨sameScalar, sameB⟩ := orderedPair_injective E termPair oldPair
    subst scalar'
    subst b'
    have tagMap := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
      ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
    have bIn := tagMap.2 i b iIn tagEdge
    have opOn := ((realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1).1
    have bVector := edge_mem_domain E opOn bImage
    obtain ⟨_, _, opUnique⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opOn).2 b bVector
    have sameZero := (opUnique mappedVector bImage).trans (opUnique zero (kills b bIn)).symm
    have letterZero : OrderedPairSpec E letter scalar zero := sameZero ▸ newPair
    have letterIn := ((realize_mapsTo E ![mapped, n, alphabet] 0 1 2).mp mappedMap).2 i letter iIn mappedEdge
    obtain ⟨s, v, sIn, vIn, canonical⟩ := ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp setup.1 letter).mp letterIn
    obtain ⟨sameS, sameV⟩ := orderedPair_injective E canonical letterZero
    subst s
    subst v
    exact scalar_action_zero E model field space sIn ⟨letter, letterZero, actionEdge⟩
  · exact mappedFold

/-- A linear map has equal values on a vector and its projection when their
difference is spanned by generators killed by the map. -/
theorem linearMap_agrees_on_spanned_difference (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval operator original projected remainder originalImage projectedImage : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (kills : ∀ b, E b generating → EdgeSpec E operator b zero)
    (projectedIn : E projected vectors) (remainderIn : E remainder vectors)
    (sum : StepValue E add projected remainder original)
    (remainderSpan : Spanned E w scalars vectors generating zero alphabet eval remainder)
    (originalEdge : EdgeSpec E operator original originalImage)
    (projectedEdge : EdgeSpec E operator projected projectedImage) : originalImage = projectedImage := by
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  obtain ⟨remainderImage, remainderEdge, _⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2
    remainder remainderIn
  have zeroImage := linearMap_kills_span E model omegaSpec field space setup linear kills remainderSpan remainderEdge
  subst remainderImage
  have projectedImageIn := opInfo.2 projected projectedImage projectedIn projectedEdge
  have sumImage := (space.additiveGroup.2.2.2.2.1 projectedImage projectedImageIn).2
  exact linear.2.1 projected remainder original projectedImage zero originalImage projectedImage
    projectedIn remainderIn sum projectedEdge remainderEdge originalEdge sumImage




end OAI.PartitionConsistency.InternalLinearSpanAnnihilation

end

/- InternalProjectedEigenCompression · Frederico Cançado, CC BY 4.0. -/
section

/-! Transferring joint eigenvalues through a coordinate projection. -/

namespace OAI.PartitionConsistency.InternalProjectedEigenCompression

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalBasisCoefficientGraph InternalCombinationCodeUnique InternalBasisMaskLinearHelpers
open InternalProjectionLinearity InternalCompressedCharacters

variable {M : Type*} (E : M → M → Prop)

/-- Every coefficient of a represented zero vector is zero. -/
theorem zeroVector_coefficient_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval graph b a : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (graphSpec : VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval zero graph)
    (edge : EdgeSpec E graph b a) : a = scalarZero := by
  obtain ⟨code, graphCombination, fold⟩ := graphSpec
  obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩ := graphCombination
  have combination : Combination E w scalars basis alphabet code coefficients :=
    ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩
  have tagsMap := ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  exact (basis_fold_zero_iff_coefficientAssignment_zero E model omegaSpec field space setup basisSpec
    combination fold coeffMap tagsMap assignment).mp rfl b a edge

/-- A coordinate mask remains nonzero when it retains a nonzero coefficient. -/
theorem maskedVector_nonzero_of_coefficient (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval coefficientMap d projected projectedGraph originalGraph b a : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (projectedEdge : EdgeSpec E coefficientMap projected projectedGraph)
    (maskLaw : ∀ b a, EdgeSpec E projectedGraph b a ↔ E b basis ∧
      ((E b d ∧ EdgeSpec E originalGraph b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (bIn : E b basis) (bSelected : E b d) (originalCoeff : EdgeSpec E originalGraph b a)
    (nonzeroCoeff : a ≠ scalarZero) : projected ≠ zero := by
  intro zeroEq
  have projectedCoeff := (maskLaw b a).mpr ⟨bIn, .inl ⟨bSelected, originalCoeff⟩⟩
  subst projected
  exact nonzeroCoeff (zeroVector_coefficient_zero E model omegaSpec field space setup basisSpec
    ((coeffSpec zero projectedGraph).mp projectedEdge).2 projectedCoeff)



/-- A basis-coordinate mask kills any vector whose finite support is
disjoint from the selected coordinates. -/
theorem mask_kills_of_disjoint_support (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval finiteSpace coefficientMap projection d vector vectorGraph support output : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (projectionLinear : LinearMapSpec E scalars vectors add action projection)
    (projectionLaw : ∀ v result original masked, EdgeSpec E projection v result →
      EdgeSpec E coefficientMap v original → EdgeSpec E coefficientMap result masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b d ∧ EdgeSpec E original b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (vectorIn : E vector vectors) (vectorEdge : EdgeSpec E coefficientMap vector vectorGraph)
    (supportSpec : SupportSpec E basis scalarZero vectorGraph support)
    (disjoint : ∀ b, E b support → ¬ E b d)
    (projectionEdge : EdgeSpec E projection vector output) : output = zero := by
  have pInfo := (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp projectionLinear.1
  have outputIn := pInfo.2 vector output vectorIn projectionEdge
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have coeffValues := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2
  obtain ⟨outputGraph, outputEdge, _⟩ := coeffValues output outputIn
  obtain ⟨zeroGraph, zeroEdge, _⟩ := coeffValues zero space.additiveGroup.1
  have outputMap := ((finiteSpec outputGraph).mp (coeffInfo.2 output outputGraph outputIn outputEdge)).1
  have zeroMap := ((finiteSpec zeroGraph).mp (coeffInfo.2 zero zeroGraph space.additiveGroup.1 zeroEdge)).1
  have law := projectionLaw vector output vectorGraph outputGraph projectionEdge vectorEdge outputEdge
  apply vectors_eq_of_coordinate_values E model omegaSpec field space setup basisSpec.1
    ((coeffSpec output outputGraph).mp outputEdge).2 ((coeffSpec zero zeroGraph).mp zeroEdge).2 outputMap zeroMap
  intro b a c bIn outCoeff zeroCoeff
  have zeroC := zeroVector_coefficient_zero E model omegaSpec field space setup basisSpec
    ((coeffSpec zero zeroGraph).mp zeroEdge).2 zeroCoeff
  have zeroA : a = scalarZero := by
    rcases ((law b a).mp outCoeff).2 with ⟨selected, originalCoeff⟩ | ⟨_, equal⟩
    · by_contra ne
      have inSupport := (supportSpec b).mpr ⟨bIn, a, originalCoeff, ne⟩
      exact disjoint b inSupport selected
    · exact equal
  exact zeroA.trans zeroC.symm



/-- Equal masked outputs have equal coordinates on the selected basis set. -/
theorem selectedCoefficients_eq_of_projection_equality
    {scalars scalarZero vectors add action basis finiteSpace coefficientMap
      projection d x y result graphX graphY b a c : M}
    (linear : LinearMapSpec E scalars vectors add action projection)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (maskLaw : ∀ vector output original masked, EdgeSpec E projection vector output →
      EdgeSpec E coefficientMap vector original → EdgeSpec E coefficientMap output masked →
      ∀ b a, EdgeSpec E masked b a ↔ E b basis ∧
        ((E b d ∧ EdgeSpec E original b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (xIn : E x vectors) (xGraph : EdgeSpec E coefficientMap x graphX)
    (yGraph : EdgeSpec E coefficientMap y graphY)
    (projectX : EdgeSpec E projection x result) (projectY : EdgeSpec E projection y result)
    (bIn : E b basis) (bSelected : E b d) (xValue : EdgeSpec E graphX b a) (yValue : EdgeSpec E graphY b c) : a = c := by
  have pInfo := (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mp linear.1
  have resultIn := pInfo.2 x result xIn projectX
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  obtain ⟨masked, maskedEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2 result resultIn
  have maskedIn := coeffInfo.2 result masked resultIn maskedEdge
  have maskedMap := ((finiteSpec masked).mp maskedIn).1
  have edgeA := (maskLaw x result graphX masked projectX xGraph maskedEdge b a).mpr
    ⟨bIn, .inl ⟨bSelected, xValue⟩⟩
  have edgeC := (maskLaw y result graphY masked projectY yGraph maskedEdge b c).mpr
    ⟨bIn, .inl ⟨bSelected, yValue⟩⟩
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![masked, basis] 0 1).mp
    ((realize_mapsTo E ![masked, basis, scalars] 0 1 2).mp maskedMap).1).2 b bIn
  exact (unique a edgeA).trans (unique c edgeC).symm



/-- A nonzero coordinate mask of a joint eigenvector witnesses the compressed
character whenever the projected and original operator outputs agree on the
selected coordinates. -/
theorem compressedCharacter_of_projectedEigenvector (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family finiteSpace coefficientMap d character
      original originalGraph projected projectedGraph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (finiteSpec : ∀ g, E g finiteSpace ↔ Realize E ![g, basis, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero g support)
    (coeffMap : Realize E ![coefficientMap, vectors, finiteSpace] (mapsTo 0 1 2))
    (coeffSpec : ∀ v g, EdgeSpec E coefficientMap v g ↔ E v vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval v g)
    (familyLinear : ∀ i op, E i indices → EdgeSpec E family i op → LinearMapSpec E scalars vectors add action op)
    (originalIn : E original vectors) (originalEdge : EdgeSpec E coefficientMap original originalGraph)
    (projectedIn : E projected vectors) (projectedNonzero : projected ≠ zero)
    (projectedEdge : EdgeSpec E coefficientMap projected projectedGraph)
    (maskLaw : ∀ b a, EdgeSpec E projectedGraph b a ↔ E b basis ∧
      ((E b d ∧ EdgeSpec E originalGraph b a) ∨ (¬ E b d ∧ a = scalarZero)))
    (eigen : ∀ i op output, E i indices → EdgeSpec E family i op → EdgeSpec E op original output →
      (E i character → output = original) ∧ (¬ E i character → output = zero))
    (transfer : ∀ i op maskedOut refOut maskedOutGraph refOutGraph b a c,
      E i indices → EdgeSpec E family i op → EdgeSpec E op projected maskedOut → EdgeSpec E op original refOut →
      EdgeSpec E coefficientMap maskedOut maskedOutGraph → EdgeSpec E coefficientMap refOut refOutGraph →
      E b d → EdgeSpec E maskedOutGraph b a → EdgeSpec E refOutGraph b c → a = c) :
    CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  have coeffInfo := (realize_mapsTo E ![coefficientMap, vectors, finiteSpace] 0 1 2).mp coeffMap
  have coeffValues := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffInfo.1).2
  have originalGraphIn := coeffInfo.2 original originalGraph originalIn originalEdge
  have originalMap := ((finiteSpec originalGraph).mp originalGraphIn).1
  have projectedGraphIn := coeffInfo.2 projected projectedGraph projectedIn projectedEdge
  have projectedMap := ((finiteSpec projectedGraph).mp projectedGraphIn).1
  refine ⟨projected, projectedGraph, projectedIn, projectedNonzero, projectedEdge, ?_, ?_⟩
  · intro b a bIn edge ne
    rcases ((maskLaw b a).mp edge).2 with ⟨inD, _⟩ | ⟨_, eq⟩
    · exact inD
    · exact (ne eq).elim
  · intro i op maskedOut maskedOutGraph b a t hi opEdge maskedOutEdge maskedGraphEdge bInD projectedCoeff maskedCoeff
    have bIn : E b basis := edge_mem_domain E ((realize_mapsTo E ![projectedGraph, basis, scalars] 0 1 2).mp projectedMap).1 projectedCoeff
    obtain ⟨originalCoeff, originalCoeffEdge, _⟩ :=
      ((realize_functionOn E ![originalGraph, basis] 0 1).mp
        ((realize_mapsTo E ![originalGraph, basis, scalars] 0 1 2).mp originalMap).1).2 b bIn
    have maskedEq := (mask_coordinate_value E originalMap maskLaw bIn originalCoeffEdge projectedCoeff).1 bInD
    have opMap := (realize_mapsTo E ![op, vectors, vectors] 0 1 2).mp (familyLinear i op hi opEdge).1
    obtain ⟨refOut, refOutEdge, _⟩ := ((realize_functionOn E ![op, vectors] 0 1).mp opMap.1).2 original originalIn
    have refOutIn := opMap.2 original refOut originalIn refOutEdge
    obtain ⟨refGraph, refGraphEdge, _⟩ := coeffValues refOut refOutIn
    have refGraphIn := coeffInfo.2 refOut refGraph refOutIn refGraphEdge
    have refMap := ((finiteSpec refGraph).mp refGraphIn).1
    obtain ⟨refCoeff, refCoeffEdge, _⟩ := ((realize_functionOn E ![refGraph, basis] 0 1).mp
      ((realize_mapsTo E ![refGraph, basis, scalars] 0 1 2).mp refMap).1).2 b bIn
    have transferred := transfer i op maskedOut refOut maskedOutGraph refGraph b t refCoeff hi opEdge maskedOutEdge
      refOutEdge maskedGraphEdge refGraphEdge bInD maskedCoeff refCoeffEdge
    constructor
    · intro bit
      have refEq := (eigen i op refOut hi opEdge refOutEdge).1 bit
      subst refOut
      obtain ⟨_, _, unique⟩ := coeffValues original originalIn
      have graphEq := (unique refGraph refGraphEdge).trans (unique originalGraph originalEdge).symm
      subst refGraph
      obtain ⟨_, _, uniqueCoeff⟩ := ((realize_functionOn E ![originalGraph, basis] 0 1).mp
        ((realize_mapsTo E ![originalGraph, basis, scalars] 0 1 2).mp originalMap).1).2 b bIn
      have refEqCoeff := (uniqueCoeff refCoeff refCoeffEdge).trans (uniqueCoeff originalCoeff originalCoeffEdge).symm
      exact transferred.trans (refEqCoeff.trans maskedEq.symm)
    · intro bit
      have refEq := (eigen i op refOut hi opEdge refOutEdge).2 bit
      subst refOut
      exact transferred.trans (zeroVector_coefficient_zero E model omegaSpec field space setup basisSpec
        ((coeffSpec zero refGraph).mp refGraphEdge).2 refCoeffEdge)




end OAI.PartitionConsistency.InternalProjectedEigenCompression

end
