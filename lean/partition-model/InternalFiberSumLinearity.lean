import InternalFiberSumMap
import InternalCoefficientSumLinearity
import InternalWeightedBlockAdditivity
import InternalScalarActionLaws
import InternalLinearMapKernel

/-! The internal fiber-sum map is linear. -/

namespace OAI.PartitionConsistency.InternalFiberSumLinearity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionSpaces InternalFunctionVectorSpace InternalFields
open InternalPointwiseLaws InternalPointwiseOperations InternalScalarActionLaws InternalWeightedBlockAdditivity
open InternalFiniteCoefficientSum InternalCoefficientSumLinearity InternalFiberCoefficientSum InternalFiberSumGraph

variable {M : Type*} (E : M → M → Prop)

/-- The internally constructed map summing coefficients over fibers preserves
addition and scalar multiplication. -/
theorem fiberSumMap_linear (model : Models E ZF)
    {w domain codomain projection scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction pushforward : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (sourceAddSpec : PointwiseSpec E domain scalars source scalarAdd sourceAdd)
    (sourceActionSpec : ActionSpec E domain scalars source scalarMul sourceAction)
    (targetAddSpec : PointwiseSpec E codomain scalars target scalarAdd targetAdd)
    (targetActionSpec : ActionSpec E codomain scalars target scalarMul targetAction)
    (pushMap : Realize E ![pushforward, source, target] (mapsTo 0 1 2))
    (pushSpec : ∀ vector result, EdgeSpec E pushforward vector result ↔ E vector source ∧
      Realize E ![result, codomain] (functionOn 0 1) ∧
      ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection scalarZero vector index masked ∧
          CoefficientSum E w scalars scalarAdd scalarZero domain masked value) :
    LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction pushforward := by
  have pushInfo := (realize_mapsTo E ![pushforward, source, target] 0 1 2).mp pushMap
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceSpace.additiveGroup.2.1)
  have targetCart : Realize E ![targetSquare, target, target] (cartesian 0 1 2) :=
    (realize_cartesian E ![targetSquare, target, target] 0 1 2).mpr
      ((realize_cartesian E ![targetSquare, target] 0 1 1).mp targetSpace.additiveGroup.2.1)
  have binaryMem (carrier square op a b c : M)
      (cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2))
      (maps : Realize E ![op, square, carrier] (mapsTo 0 1 2))
      (ha : E a carrier) (hb : E b carrier) (step : StepValue E op a b c) : E c carrier := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart pair).mpr ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp maps).2 pair c hp edge
  have actionMem (carrier product op a b c : M)
      (cart : Realize E ![product, scalars, carrier] (cartesian 0 1 2))
      (maps : Realize E ![op, product, carrier] (mapsTo 0 1 2))
      (ha : E a scalars) (hb : E b carrier) (step : StepValue E op a b c) : E c carrier := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![product, scalars, carrier] 0 1 2).mp cart pair).mpr ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, product, carrier] 0 1 2).mp maps).2 pair c hp edge
  have maskData (f index masked : M) (hf : E f source)
      (mask : FiberMaskSpec E domain projection scalarZero f index masked) :
      Realize E ![masked, domain, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero masked support := by
    obtain ⟨canonical, _, canonicalIn, _, edges, _⟩ :=
      exists_fiberCoefficientSum E model omegaSpec field.scalarLaws.addGroup field.scalarLaws.addComm sourceSpec hf (index := index)
    have data := (sourceSpec canonical).mp canonicalIn
    have eq := graph_eq_of_edges E model mask.1
      ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp data.1).1
      (fun x y => (mask.2 x y).trans (edges x y).symm)
    exact eq.symm ▸ data
  have maskAdd (f g fg mf mg mfg index : M) (hf : E f source) (hg : E g source)
      (step : StepValue E sourceAdd f g fg)
      (af : FiberMaskSpec E domain projection scalarZero f index mf)
      (ag : FiberMaskSpec E domain projection scalarZero g index mg)
      (ac : FiberMaskSpec E domain projection scalarZero fg index mfg) :
      ∀ x a b c, E x domain → EdgeSpec E mf x a → EdgeSpec E mg x b → EdgeSpec E mfg x c →
        StepValue E scalarAdd a b c := by
    intro x a b c hx ea eb ec
    classical
    by_cases hp : EdgeSpec E projection x index
    · have fa := (((af.2 x a).mp ea).2.resolve_right (fun h => h.1 hp)).2
      have gb := (((ag.2 x b).mp eb).2.resolve_right (fun h => h.1 hp)).2
      have fc := (((ac.2 x c).mp ec).2.resolve_right (fun h => h.1 hp)).2
      exact pointwise_value E sourceAddSpec hf hg step hx fa gb fc
    · have ea0 := (((af.2 x a).mp ea).2.resolve_left (fun h => hp h.1)).2
      have eb0 := (((ag.2 x b).mp eb).2.resolve_left (fun h => hp h.1)).2
      have ec0 := (((ac.2 x c).mp ec).2.resolve_left (fun h => hp h.1)).2
      subst a; subst b; subst c
      exact (field.scalarLaws.addGroup.2.2.2.2.1 scalarZero field.scalarLaws.addGroup.1).1
  have maskScale (scalar f sf mf ms index : M) (hs : E scalar scalars) (hf : E f source)
      (step : StepValue E sourceAction scalar f sf)
      (af : FiberMaskSpec E domain projection scalarZero f index mf)
      (asf : FiberMaskSpec E domain projection scalarZero sf index ms) :
      ∀ x a b, E x domain → EdgeSpec E mf x a → EdgeSpec E ms x b → StepValue E scalarMul scalar a b := by
    intro x a b hx ea eb
    classical
    by_cases hp : EdgeSpec E projection x index
    · have fa := (((af.2 x a).mp ea).2.resolve_right (fun h => h.1 hp)).2
      have sb := (((asf.2 x b).mp eb).2.resolve_right (fun h => h.1 hp)).2
      exact InternalScalarActionLaws.action_value E sourceActionSpec hs hf step hx fa sb
    · have ea0 := (((af.2 x a).mp ea).2.resolve_left (fun h => hp h.1)).2
      have eb0 := (((asf.2 x b).mp eb).2.resolve_left (fun h => hp h.1)).2
      subst a; subst b
      exact field.scalarLaws.zeroAbsorbs scalar hs
  refine ⟨pushMap, ?_, ?_⟩
  · intro f g fg pf pg pfg sum hf hg sourceStep ef eg efg targetStep
    have hfg := binaryMem source sourceSquare sourceAdd f g fg sourceCart sourceSpace.additiveGroup.2.2.1 hf hg sourceStep
    have hpf := pushInfo.2 f pf hf ef
    have hpg := pushInfo.2 g pg hg eg
    have hpfg := pushInfo.2 fg pfg hfg efg
    have hsum := binaryMem target targetSquare targetAdd pf pg sum targetCart targetSpace.additiveGroup.2.2.1 hpf hpg targetStep
    have pm := (realize_mapsTo E ![pfg, codomain, scalars] 0 1 2).mp (targetAddSpec.1 pfg hpfg)
    have sm := (realize_mapsTo E ![sum, codomain, scalars] 0 1 2).mp (targetAddSpec.1 sum hsum)
    apply graph_eq_of_edges E model pm.1 sm.1
    intro i y
    constructor <;> intro edge
    all_goals
      have hi : E i codomain := by
        first | exact edge_mem_domain E pm.1 edge | exact edge_mem_domain E sm.1 edge
      have get (p : M) (hp : E p target) : ∃ a, EdgeSpec E p i a := by
        have maps := (realize_mapsTo E ![p, codomain, scalars] 0 1 2).mp (targetAddSpec.1 p hp)
        obtain ⟨a, pa, _⟩ := ((realize_functionOn E ![p, codomain] 0 1).mp maps.1).2 i hi
        exact ⟨a, pa⟩
      obtain ⟨a, pa⟩ := get pf hpf
      obtain ⟨b, pb⟩ := get pg hpg
      obtain ⟨c, pc⟩ := get pfg hpfg
      obtain ⟨r, pr⟩ := get sum hsum
      obtain ⟨_, mf, fm, fs⟩ := ((pushSpec f pf).mp ef).2.2 i a |>.mp pa
      obtain ⟨_, mg, gm, gs⟩ := ((pushSpec g pg).mp eg).2.2 i b |>.mp pb
      obtain ⟨_, mc, cm, cs⟩ := ((pushSpec fg pfg).mp efg).2.2 i c |>.mp pc
      obtain ⟨fmap, ffin⟩ := maskData f i mf hf fm
      obtain ⟨gmap, gfin⟩ := maskData g i mg hg gm
      obtain ⟨cmap, cfin⟩ := maskData fg i mc hfg cm
      have sumStep := coefficientSum_add E model omegaSpec field.scalarLaws.addGroup field.scalarLaws.addComm
        fmap gmap cmap (maskAdd f g fg mf mg mc i hf hg sourceStep fm gm cm) fs gs cs ffin gfin cfin
      have actual := pointwise_value E targetAddSpec hpf hpg targetStep hi pa pb pr
      have scalarInfo := (realize_mapsTo E ![pf, codomain, scalars] 0 1 2).mp (targetAddSpec.1 pf hpf)
      have scalarInfoB := (realize_mapsTo E ![pg, codomain, scalars] 0 1 2).mp (targetAddSpec.1 pg hpg)
      have ha := scalarInfo.2 i a hi pa
      have hb := scalarInfoB.2 i b hi pb
      obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.addGroup.2.2.1 ha hb
      have eq := (unique c ⟨pm.2 i c hi pc, sumStep⟩).trans (unique r ⟨sm.2 i r hi pr, actual⟩).symm
      first
      | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![pfg, codomain] 0 1).mp pm.1).2 i hi
        have ey := (unique y edge).trans (unique c pc).symm
        exact ey.symm ▸ eq ▸ pr
      | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![sum, codomain] 0 1).mp sm.1).2 i hi
        have ey := (unique y edge).trans (unique r pr).symm
        exact ey.symm ▸ eq.symm ▸ pc
  · intro scalar f sf pf ps scaled hs hf sourceStep ef es targetStep
    have hsf := actionMem source sourceProduct sourceAction scalar f sf sourceSpace.productCart sourceSpace.actionMap hs hf sourceStep
    have hpf := pushInfo.2 f pf hf ef
    have hps := pushInfo.2 sf ps hsf es
    have hscaled := actionMem target targetProduct targetAction scalar pf scaled targetSpace.productCart targetSpace.actionMap hs hpf targetStep
    have pm := (realize_mapsTo E ![ps, codomain, scalars] 0 1 2).mp (targetAddSpec.1 ps hps)
    have sm := (realize_mapsTo E ![scaled, codomain, scalars] 0 1 2).mp (targetAddSpec.1 scaled hscaled)
    apply graph_eq_of_edges E model pm.1 sm.1
    intro i y
    constructor <;> intro edge
    all_goals
      have hi : E i codomain := by
        first | exact edge_mem_domain E pm.1 edge | exact edge_mem_domain E sm.1 edge
      have get (p : M) (hp : E p target) : ∃ a, EdgeSpec E p i a ∧ E a scalars := by
        have maps := (realize_mapsTo E ![p, codomain, scalars] 0 1 2).mp (targetAddSpec.1 p hp)
        obtain ⟨a, pa, _⟩ := ((realize_functionOn E ![p, codomain] 0 1).mp maps.1).2 i hi
        exact ⟨a, pa, maps.2 i a hi pa⟩
      obtain ⟨a, pa, ha⟩ := get pf hpf
      obtain ⟨b, pb, hb⟩ := get ps hps
      obtain ⟨r, pr, hr⟩ := get scaled hscaled
      obtain ⟨_, mf, fm, fs⟩ := ((pushSpec f pf).mp ef).2.2 i a |>.mp pa
      obtain ⟨_, ms, msm, ss⟩ := ((pushSpec sf ps).mp es).2.2 i b |>.mp pb
      obtain ⟨fmap, ffin⟩ := maskData f i mf hf fm
      obtain ⟨smap, sfin⟩ := maskData sf i ms hsf msm
      have sumStep := coefficientSum_scale E model omegaSpec field.scalarLaws hs fmap smap
        (maskScale scalar f sf mf ms i hs hf sourceStep fm msm) fs ss ffin sfin
      have actual := InternalScalarActionLaws.action_value E targetActionSpec hs hpf targetStep hi pa pr
      obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap hs ha
      have eq := (unique b ⟨hb, sumStep⟩).trans (unique r ⟨hr, actual⟩).symm
      first
      | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![ps, codomain] 0 1).mp pm.1).2 i hi
        have ey := (unique y edge).trans (unique b pb).symm
        exact ey.symm ▸ eq ▸ pr
      | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![scaled, codomain] 0 1).mp sm.1).2 i hi
        have ey := (unique y edge).trans (unique r pr).symm
        exact ey.symm ▸ eq.symm ▸ pb

/-- Construct the internal linear map induced by a function on indices. -/
theorem exists_fiberSumLinearMap (model : Models E ZF)
    {w domain codomain projection scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain scalarZero f support)
    (projectionOn : Realize E ![projection, domain] (functionOn 0 1))
    (sourceAddSpec : PointwiseSpec E domain scalars source scalarAdd sourceAdd)
    (sourceActionSpec : ActionSpec E domain scalars source scalarMul sourceAction)
    (targetAddSpec : PointwiseSpec E codomain scalars target scalarAdd targetAdd)
    (targetActionSpec : ActionSpec E codomain scalars target scalarMul targetAction)
    : ∃ pushforward, LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction pushforward ∧
      (∀ vector result, EdgeSpec E pushforward vector result ↔ E vector source ∧
        Realize E ![result, codomain] (functionOn 0 1) ∧
        ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
          ∃ masked, FiberMaskSpec E domain projection scalarZero vector index masked ∧
            CoefficientSum E w scalars scalarAdd scalarZero domain masked value) := by
  obtain ⟨pushforward, maps, spec⟩ := InternalFiberSumMap.exists_fiberSumMap E model omegaSpec
    field.scalarLaws.addGroup field.scalarLaws.addComm projectionOn sourceSpec targetSpec
  exact ⟨pushforward, fiberSumMap_linear E model omegaSpec field sourceSpace targetSpace sourceSpec
    sourceAddSpec sourceActionSpec targetAddSpec targetActionSpec maps spec, spec⟩

/-- Construct the fiber-sum map and its augmentation kernel. -/
theorem exists_fiberSumLinearMap_with_kernel (model : Models E ZF)
    {w domain codomain projection scalars scalarSquare scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetZero targetProduct targetAction : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (sourceSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (targetSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one
      target targetSquare targetAdd targetZero targetProduct targetAction)
    (sourceSpec : ∀ f, E f source ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (targetSpec : ∀ f, E f target ↔ Realize E ![f, codomain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E codomain scalarZero f support)
    (projectionOn : Realize E ![projection, domain] (functionOn 0 1))
    (sourceAddSpec : PointwiseSpec E domain scalars source scalarAdd sourceAdd)
    (sourceActionSpec : ActionSpec E domain scalars source scalarMul sourceAction)
    (targetAddSpec : PointwiseSpec E codomain scalars target scalarAdd targetAdd)
    (targetActionSpec : ActionSpec E codomain scalars target scalarMul targetAction)
    : ∃ pushforward kernel,
      LinearBetween E scalars source target sourceAdd targetAdd sourceAction targetAction pushforward ∧
      (∀ vector result, EdgeSpec E pushforward vector result ↔ E vector source ∧
        Realize E ![result, codomain] (functionOn 0 1) ∧
        ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
          ∃ masked, FiberMaskSpec E domain projection scalarZero vector index masked ∧
            CoefficientSum E w scalars scalarAdd scalarZero domain masked value) ∧
      (∀ f, E f kernel ↔ E f source ∧ EdgeSpec E pushforward f targetZero) ∧
      InternalSubspaceCosets.SubspaceClosure E scalars source sourceAdd sourceZero sourceAction kernel := by
  obtain ⟨pushforward, linear, spec⟩ := exists_fiberSumLinearMap E model omegaSpec field sourceSpace targetSpace
    sourceSpec targetSpec projectionOn sourceAddSpec sourceActionSpec targetAddSpec targetActionSpec
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceSpace.additiveGroup.2.1)
  have whole : InternalSubspaceCosets.SubspaceClosure E scalars source sourceAdd sourceZero sourceAction source := by
    refine ⟨fun _ hx => hx, sourceSpace.additiveGroup.1, ?_, sourceSpace.additiveGroup.2.2.2.2.2, ?_⟩
    · intro x y z hx hy step
      obtain ⟨pair, ordered, edge⟩ := step
      have hp := ((realize_cartesian E ![sourceSquare, source, source] 0 1 2).mp sourceCart pair).mpr
        ⟨x, y, hx, hy, ordered⟩
      exact ((realize_mapsTo E ![sourceAdd, sourceSquare, source] 0 1 2).mp sourceSpace.additiveGroup.2.2.1).2 pair z hp edge
    · intro a x y ha hx step
      obtain ⟨pair, ordered, edge⟩ := step
      have hp := ((realize_cartesian E ![sourceProduct, scalars, source] 0 1 2).mp sourceSpace.productCart pair).mpr
        ⟨a, x, ha, hx, ordered⟩
      exact ((realize_mapsTo E ![sourceAction, sourceProduct, source] 0 1 2).mp sourceSpace.actionMap).2 pair y hp edge
  obtain ⟨kernel, kernelSpec, kernelSub⟩ :=
    InternalLinearMapKernel.exists_linearMapKernel E model field sourceSpace whole targetSpace linear
  exact ⟨pushforward, kernel, linear, spec, kernelSpec, kernelSub⟩

end OAI.PartitionConsistency.InternalFiberSumLinearity
