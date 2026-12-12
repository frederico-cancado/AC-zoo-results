import InternalRetractMapExtension
import InternalConstructedBlockSplittingWithSpecs
import InternalPointwiseTableUniqueness
import InternalFiniteSingletonMap
import InternalProductAssociativity
import InternalCodedSections

/-! Finite-support spaces on ordinal-powerset-coded sets have extension. -/

namespace OAI.PartitionConsistency.InternalCodedFiniteSpaceInjective

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFields InternalFixedFieldBasis
open InternalPointwiseLaws InternalScalarActionLaws InternalSubspaceCosets InternalWeightedBlockAdditivity
open InternalBasisCoordinateIsomorphism InternalRetractMapExtension InternalConstructedBlockSplittingWithSpecs
open InternalPointwiseTableUniqueness InternalFiniteSingletonMap InternalOwnerHartogs InternalProductAssociativity
open InternalCodedSections InternalPowerSets

variable {M : Type*} (E : M → M → Prop)

/-- Under encoded fixed-field bases, the finite-support space on any set
injecting into an ordinal powerset has the linear extension property. -/
theorem bases_codedFiniteSpace_has_extension_property (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one basis : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (coding : CodedByOrdinalPowerset E basis) :
    ∃ small smallSquare smallAdd smallZero smallProduct smallAction,
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
        small smallSquare smallAdd smallZero smallProduct smallAction ∧
      (∀ f, E f small ↔ Realize E ![f, basis, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E basis scalarZero f support) ∧
      PointwiseSpec E basis scalars small scalarAdd smallAdd ∧
      ActionSpec E basis scalars small scalarMul smallAction ∧
      ∀ base baseSquare baseAdd baseZero baseProduct baseAction values hom,
        VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
          base baseSquare baseAdd baseZero baseProduct baseAction →
        SubspaceClosure E scalars base baseAdd baseZero baseAction values →
        LinearBetween E scalars values small baseAdd smallAdd baseAction smallAction hom →
        ∃ extension, LinearBetween E scalars base small baseAdd smallAdd baseAction smallAction extension ∧
          ∀ x y, E x values → EdgeSpec E hom x y → EdgeSpec E extension x y := by
  obtain ⟨ordinal, power, code, ordinalSpec, powerSpec, codeInj⟩ := coding
  have powerSub (c : M) (hc : E c power) : ∀ i, E i c → E i ordinal := (powerSpec c).mp hc
  obtain ⟨injectiveSpace, injectiveSquare, injectiveAdd, injectiveZero, injectiveProduct, injectiveAction,
    injectiveLaws, injectiveFinite, injectiveAddSpec, injectiveActionSpec, extensionProperty⟩ :=
    bases_characterSpace_has_extension_property E model field bases ordinalSpec powerSub
  obtain ⟨finiteSets, finiteSetsSpec⟩ := exists_finiteSubsetSet E model power
  obtain ⟨singletons, singletonMap, singletonEdges⟩ := exists_finiteSingletonMap E model finiteSetsSpec
  have singletonOn := ((realize_mapsTo E ![singletons, power, finiteSets] 0 1 2).mp singletonMap).1
  have singletonProps (x set : M) (hx : E x power) (edge : EdgeSpec E singletons x set) :
      Realize E ![set] finiteFormula ∧ (∃ c, E c set) ∧ ∀ c, E c set → E c power := by
    have setIn := ((realize_mapsTo E ![singletons, power, finiteSets] 0 1 2).mp singletonMap).2 x set hx edge
    have spec := (singletonEdges x set).mp edge
    exact ⟨((finiteSetsSpec set).mp setIn).2, ⟨x, (spec.2 x).mpr rfl⟩,
      ((finiteSetsSpec set).mp setIn).1⟩
  have singletonDisjoint (x y xs ys c : M) (hx : E x power) (hy : E y power)
      (ex : EdgeSpec E singletons x xs) (ey : EdgeSpec E singletons y ys)
      (cx : E c xs) (cy : E c ys) : x = y := by
    have ex' := ((singletonEdges x xs).mp ex).2 c |>.mp cx
    have ey' := ((singletonEdges y ys).mp ey).2 c |>.mp cy
    exact ex'.symm.trans ey'
  obtain ⟨blocks, blocksOn, blockProps, blockDisjoint⟩ :=
    allocation_pullback E model codeInj singletonOn singletonProps singletonDisjoint
  obtain ⟨big, bigSquare, bigAdd, bigZero, bigProduct, bigAction,
    small, smallSquare, smallAdd, smallZero, smallProduct, smallAction, expand, retract,
    bigSpace, smallSpace, bigFinite, smallFinite, bigAddSpec, bigActionSpec, smallAddSpec, smallActionSpec,
    expandLinear, retractLinear, retraction⟩ :=
    exists_constructedBlockSplitting_withSpecs E model omegaSpec field bases blocksOn
      (fun i b hi hb => (blockProps i b hi hb).1) (fun i b hi hb => (blockProps i b hi hb).2.1)
      (fun i b c hi hb hc => (blockProps i b hi hb).2.2 c hc) blockDisjoint
  have carrierEq : big = injectiveSpace := model_extensionality E model fun f =>
    (bigFinite f).trans (injectiveFinite f).symm
  subst big
  have bigCart : Realize E ![bigSquare, injectiveSpace, injectiveSpace] (cartesian 0 1 2) :=
    (realize_cartesian E ![bigSquare, injectiveSpace, injectiveSpace] 0 1 2).mpr
      ((realize_cartesian E ![bigSquare, injectiveSpace] 0 1 1).mp bigSpace.additiveGroup.2.1)
  have injCart : Realize E ![injectiveSquare, injectiveSpace, injectiveSpace] (cartesian 0 1 2) :=
    (realize_cartesian E ![injectiveSquare, injectiveSpace, injectiveSpace] 0 1 2).mpr
      ((realize_cartesian E ![injectiveSquare, injectiveSpace] 0 1 1).mp injectiveLaws.additiveGroup.2.1)
  have addEq : bigAdd = injectiveAdd := pointwiseOperation_unique E model bigCart injCart
    bigSpace.additiveGroup.2.2.1 injectiveLaws.additiveGroup.2.2.1 bigAddSpec injectiveAddSpec
  subst bigAdd
  have actionEq : bigAction = injectiveAction := pointwiseAction_unique E model bigSpace.productCart
    injectiveLaws.productCart bigSpace.actionMap injectiveLaws.actionMap bigActionSpec injectiveActionSpec
  subst bigAction
  refine ⟨small, smallSquare, smallAdd, smallZero, smallProduct, smallAction,
    smallSpace, smallFinite, smallAddSpec, smallActionSpec, ?_⟩
  intro base baseSquare baseAdd baseZero baseProduct baseAction values hom baseSpace sub homLinear
  obtain ⟨composite, compositeLinear, compositeSpec⟩ := linearBetween_compose E model smallSpace homLinear expandLinear
  obtain ⟨extended, extendedLinear, agrees⟩ := extensionProperty base baseSquare baseAdd baseZero baseProduct baseAction
    values composite baseSpace sub compositeLinear
  obtain ⟨result, resultLinear, resultSpec⟩ := linearBetween_compose E model injectiveLaws extendedLinear retractLinear
  refine ⟨result, resultLinear, ?_⟩
  intro x y hx edge
  have homInfo := (realize_mapsTo E ![hom, values, small] 0 1 2).mp homLinear.1
  have hy := homInfo.2 x y hx edge
  have expandInfo := (realize_mapsTo E ![expand, small, injectiveSpace] 0 1 2).mp expandLinear.1
  obtain ⟨z, ez, _⟩ := ((realize_functionOn E ![expand, small] 0 1).mp expandInfo.1).2 y hy
  have hz := expandInfo.2 y z hy ez
  have initial := (compositeSpec x z).mpr ⟨hx, y, edge, ez⟩
  have extEdge := agrees x z hx initial
  have retractInfo := (realize_mapsTo E ![retract, injectiveSpace, small] 0 1 2).mp retractLinear.1
  obtain ⟨other, eo, _⟩ := ((realize_functionOn E ![retract, injectiveSpace] 0 1).mp retractInfo.1).2 z hz
  have eq := retraction y z other hy ez eo
  subst other
  exact (resultSpec x y).mpr ⟨sub.subset x hx, z, extEdge, eo⟩

end OAI.PartitionConsistency.InternalCodedFiniteSpaceInjective
