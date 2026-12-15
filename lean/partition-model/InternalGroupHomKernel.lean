import InternalFreeUniversalProperty
import InternalSubspaceVectorSpace

/-!
# Internal kernels of families of group homomorphisms

The common kernel of a set of homomorphisms is an internal subgroup, with
its multiplication inherited from the ambient group. The construction applies
in arbitrary models of ZF.
-/

namespace OAI.PartitionConsistency.InternalGroupHomKernel

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalSubspaceVectorSpace
  InternalFreeUniversalProperty

variable {M : Type*} (E : M → M → Prop)

def commonKernelFormula : Formula 4 :=
  .all ((Formula.mem 4 1).imp (edge 4 3 2))

theorem realize_commonKernelFormula (source family unit x : M) :
    Realize E (Fin.snoc ![source, family, unit] x) commonKernelFormula ↔
      ∀ hom, E hom family → EdgeSpec E hom x unit := by
  simp [commonKernelFormula, Realize, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred]

/-- A family of internal group homomorphisms has a common kernel set. -/
theorem exists_commonKernel (model : Models E ZF) (source family unit : M) :
    ∃ kernel, ∀ x, E x kernel ↔ E x source ∧
      ∀ hom, E hom family → EdgeSpec E hom x unit := by
  obtain ⟨kernel, spec⟩ := (realize_separation E commonKernelFormula).mp
    (model _ (IsZFAxiom.separation commonKernelFormula)) ![source, family, unit] source
  exact ⟨kernel, fun x => (spec x).trans (and_congr_right fun _ =>
    realize_commonKernelFormula E source family unit x)⟩

/-- The common kernel carries the inherited group table in every model of ZF. -/
theorem commonKernel_has_group (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne target targetSquare targetOp targetOne family : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homFamily : ∀ hom, E hom family →
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom) :
    ∃ kernel kernelSquare kernelOp,
      (∀ x, E x kernel ↔ E x source ∧ ∀ hom, E hom family → EdgeSpec E hom x targetOne) ∧
      GroupTable E kernel kernelSquare kernelOp sourceOne ∧
      (∀ a b c, StepValue E kernelOp a b c → StepValue E sourceOp a b c) ∧
      ∀ a b c, E a kernel → E b kernel → StepValue E sourceOp a b c → StepValue E kernelOp a b c := by
  obtain ⟨kernel, kernelSpec⟩ := exists_commonKernel E model source family targetOne
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceGroup.2.1)
  have targetCart : Realize E ![targetSquare, target, target] (cartesian 0 1 2) :=
    (realize_cartesian E ![targetSquare, target, target] 0 1 2).mpr
      ((realize_cartesian E ![targetSquare, target] 0 1 1).mp targetGroup.2.1)
  have sourceResult {a b c : M} (ha : E a source) (hb : E b source)
      (step : StepValue E sourceOp a b c) : E c source := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![sourceSquare, source, source] 0 1 2).mp sourceCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![sourceOp, sourceSquare, source] 0 1 2).mp sourceGroup.2.2.1).2 pair c hp edge
  have subset : ∀ x, E x kernel → E x source := fun x hx => ((kernelSpec x).mp hx).1
  have unitIn : E sourceOne kernel := (kernelSpec sourceOne).mpr
    ⟨sourceGroup.1, fun hom hh => (homFamily hom hh).2.1⟩
  have closed (a b c : M) (ha : E a kernel) (hb : E b kernel)
      (step : StepValue E sourceOp a b c) : E c kernel := by
    have hc := sourceResult (subset a ha) (subset b hb) step
    apply (kernelSpec c).mpr
    refine ⟨hc, ?_⟩
    intro hom hh
    have h := homFamily hom hh
    have hOn := ((realize_mapsTo E ![hom, source, target] 0 1 2).mp h.1).1
    obtain ⟨value, valueEdge, _⟩ := ((realize_functionOn E ![hom, source] 0 1).mp hOn).2 c hc
    have valueIn := ((realize_mapsTo E ![hom, source, target] 0 1 2).mp h.1).2 c value hc valueEdge
    have imageStep := h.2.2 a b c targetOne targetOne value step
      (((kernelSpec a).mp ha).2 hom hh) (((kernelSpec b).mp hb).2 hom hh) valueEdge
    obtain ⟨_, _, productUnique⟩ := existsUnique_stepValue E model targetCart targetGroup.2.2.1 targetGroup.1 targetGroup.1
    have eq := (productUnique value ⟨valueIn, imageStep⟩).trans
      (productUnique targetOne ⟨targetGroup.1, (targetGroup.2.2.2.2.1 targetOne targetGroup.1).1⟩).symm
    exact eq ▸ valueEdge
  have inverseClosed (a : M) (ha : E a kernel) : ∃ b, E b kernel ∧
      StepValue E sourceOp a b sourceOne ∧ StepValue E sourceOp b a sourceOne := by
    obtain ⟨b, hb, ab, ba⟩ := sourceGroup.2.2.2.2.2 a (subset a ha)
    have bKernel : E b kernel := by
      apply (kernelSpec b).mpr
      refine ⟨hb, ?_⟩
      intro hom hh
      have h := homFamily hom hh
      have info := (realize_mapsTo E ![hom, source, target] 0 1 2).mp h.1
      obtain ⟨value, valueEdge, _⟩ := ((realize_functionOn E ![hom, source] 0 1).mp info.1).2 b hb
      have valueIn := info.2 b value hb valueEdge
      have imageStep := h.2.2 a b sourceOne targetOne value targetOne ab
        (((kernelSpec a).mp ha).2 hom hh) valueEdge h.2.1
      obtain ⟨_, _, productUnique⟩ := existsUnique_stepValue E model targetCart targetGroup.2.2.1 targetGroup.1 valueIn
      have eq := (productUnique targetOne ⟨targetGroup.1, imageStep⟩).trans
        (productUnique value ⟨valueIn, (targetGroup.2.2.2.2.1 value valueIn).1⟩).symm
      exact eq ▸ valueEdge
    exact ⟨b, bKernel, ab, ba⟩
  obtain ⟨kernelSquare, kernelOp, kCart, kMaps, forward, backward⟩ :=
    exists_restrictedBinaryOperation E model sourceCart sourceGroup.2.2.1 subset subset closed
  have kGroup : GroupTable E kernel kernelSquare kernelOp sourceOne := by
    refine ⟨unitIn, (realize_cartesian E ![kernelSquare, kernel] 0 1 1).mpr
      ((realize_cartesian E ![kernelSquare, kernel, kernel] 0 1 2).mp kCart), kMaps, ?_, ?_, ?_⟩
    · intro a b c ab bc x y ha hb hc hab hbc hx hy
      exact sourceGroup.2.2.2.1 a b c ab bc x y (subset a ha) (subset b hb) (subset c hc)
        (forward a b ab hab) (forward b c bc hbc) (forward ab c x hx) (forward a bc y hy)
    · intro a ha
      have unit := sourceGroup.2.2.2.2.1 a (subset a ha)
      exact ⟨backward sourceOne a a unitIn ha unit.1, backward a sourceOne a ha unitIn unit.2⟩
    · intro a ha
      obtain ⟨b, hb, ab, ba⟩ := inverseClosed a ha
      exact ⟨b, hb, backward a b sourceOne ha hb ab, backward b a sourceOne hb ha ba⟩
  exact ⟨kernel, kernelSquare, kernelOp, kernelSpec, kGroup, forward, backward⟩

/-- The common kernel is normal: conjugation by an ambient element stays
in the kernel for each internal homomorphism in the family. -/
theorem commonKernel_is_normal (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne target targetSquare targetOp targetOne family kernel : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homFamily : ∀ hom, E hom family →
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom)
    (kernelSpec : ∀ x, E x kernel ↔ E x source ∧
      ∀ hom, E hom family → EdgeSpec E hom x targetOne)
    {g inverse k intermediate conjugate : M}
    (gIn : E g source) (inverseIn : E inverse source) (kIn : E k kernel)
    (inverseStep : StepValue E sourceOp g inverse sourceOne)
    (firstStep : StepValue E sourceOp g k intermediate)
    (secondStep : StepValue E sourceOp intermediate inverse conjugate) :
    E conjugate kernel := by
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceGroup.2.1)
  have targetCart : Realize E ![targetSquare, target, target] (cartesian 0 1 2) :=
    (realize_cartesian E ![targetSquare, target, target] 0 1 2).mpr
      ((realize_cartesian E ![targetSquare, target] 0 1 1).mp targetGroup.2.1)
  have resultIn {a b c : M} (ha : E a source) (hb : E b source)
      (step : StepValue E sourceOp a b c) : E c source := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![sourceSquare, source, source] 0 1 2).mp sourceCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![sourceOp, sourceSquare, source] 0 1 2).mp sourceGroup.2.2.1).2 pair c hp edge
  have intermediateIn := resultIn gIn ((kernelSpec k).mp kIn).1 firstStep
  have conjugateIn := resultIn intermediateIn inverseIn secondStep
  apply (kernelSpec conjugate).mpr
  refine ⟨conjugateIn, ?_⟩
  intro hom hh
  have h := homFamily hom hh
  have hMap := (realize_mapsTo E ![hom, source, target] 0 1 2).mp h.1
  have hOn := (realize_functionOn E ![hom, source] 0 1).mp hMap.1
  obtain ⟨gv, gEdge, _⟩ := hOn.2 g gIn
  obtain ⟨iv, inverseEdge, _⟩ := hOn.2 inverse inverseIn
  obtain ⟨mv, intermediateEdge, _⟩ := hOn.2 intermediate intermediateIn
  obtain ⟨cv, conjugateEdge, _⟩ := hOn.2 conjugate conjugateIn
  have gvIn := hMap.2 g gv gIn gEdge
  have ivIn := hMap.2 inverse iv inverseIn inverseEdge
  have mvIn := hMap.2 intermediate mv intermediateIn intermediateEdge
  have cvIn := hMap.2 conjugate cv conjugateIn conjugateEdge
  have inverseImage := h.2.2 g inverse sourceOne gv iv targetOne inverseStep gEdge inverseEdge h.2.1
  have firstImage := h.2.2 g k intermediate gv targetOne mv firstStep gEdge
    (((kernelSpec k).mp kIn).2 hom hh) intermediateEdge
  obtain ⟨_, _, firstUnique⟩ := existsUnique_stepValue E model targetCart targetGroup.2.2.1 gvIn targetGroup.1
  have intermediateEq : mv = gv := (firstUnique mv ⟨mvIn, firstImage⟩).trans
    (firstUnique gv ⟨gvIn, (targetGroup.2.2.2.2.1 gv gvIn).2⟩).symm
  have finalImage := h.2.2 intermediate inverse conjugate mv iv cv secondStep
    intermediateEdge inverseEdge conjugateEdge
  have finalImage' : StepValue E targetOp gv iv cv := by simpa [intermediateEq] using finalImage
  obtain ⟨_, _, finalUnique⟩ := existsUnique_stepValue E model targetCart targetGroup.2.2.1 gvIn ivIn
  have conjugateEq : cv = targetOne := (finalUnique cv ⟨cvIn, finalImage'⟩).trans
    (finalUnique targetOne ⟨targetGroup.1, inverseImage⟩).symm
  exact conjugateEq ▸ conjugateEdge

/-- Formula specifying a homomorphism and its action on free generators. -/
def freeExtensionFormula : Formula 11 :=
  (groupHomomorphism 1 5 2 7 3 8 10).conj (extendsGeneratorMap 4 9 10)

theorem realize_freeExtensionFormula
    (generators source sourceOp sourceOne genMap target targetSquare targetOp targetOne assignment hom : M) :
    Realize E (Fin.snoc (Fin.snoc
      ![generators, source, sourceOp, sourceOne, genMap, target, targetSquare, targetOp, targetOne]
      assignment) hom) freeExtensionFormula ↔
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom ∧
        ExtendsGeneratorMap E genMap assignment hom := by
  simp [freeExtensionFormula, Realize, realize_groupHomomorphism, realize_extendsGeneratorMap]

/-- Every internal family of assignments from free generators to a fixed
internal target group induces, uniformly by Replacement, a family of unique
homomorphisms and an internally presented common kernel. -/
theorem freeGroup_commonKernel_of_assignments (model : Models E ZF)
    {generators assignments target targetSquare targetOp targetOne : M}
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (assignmentsMap : ∀ assignment, E assignment assignments →
      Realize E ![assignment, generators, target] (mapsTo 0 1 2)) :
    ∃ source sourceSquare sourceOp sourceOne genMap homGraph homFamily kernel kernelSquare kernelOp,
      GroupTable E source sourceSquare sourceOp sourceOne ∧
      Realize E ![genMap, generators, source] (injection 0 1 2) ∧
      (∀ carrier targetSquare' targetOp' unit assignment,
        Realize E ![carrier, targetSquare', targetOp', unit] (groupTable 0 1 2 3) →
        Realize E ![assignment, generators, carrier] (mapsTo 0 1 2) →
        ∃! hom, GroupHomomorphism E source carrier sourceOp targetOp' sourceOne unit hom ∧
          ExtendsGeneratorMap E genMap assignment hom) ∧
      Realize E ![homGraph, assignments] (functionOn 0 1) ∧
      (∀ assignment hom, EdgeSpec E homGraph assignment hom ↔ E assignment assignments ∧
        GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom ∧
          ExtendsGeneratorMap E genMap assignment hom) ∧
      (∀ hom, E hom homFamily ↔ ∃ assignment, E assignment assignments ∧ EdgeSpec E homGraph assignment hom) ∧
      (∀ x, E x kernel ↔ E x source ∧ ∀ hom, E hom homFamily → EdgeSpec E hom x targetOne) ∧
      GroupTable E kernel kernelSquare kernelOp sourceOne ∧
      (∀ a b c, StepValue E kernelOp a b c → StepValue E sourceOp a b c) ∧
      (∀ a b c, E a kernel → E b kernel → StepValue E sourceOp a b c → StepValue E kernelOp a b c) ∧
      ∀ g inv k intermediate conjugate, E g source → E inv source → E k kernel →
        StepValue E sourceOp g inv sourceOne → StepValue E sourceOp g k intermediate →
        StepValue E sourceOp intermediate inv conjugate → E conjugate kernel := by
  obtain ⟨source, sourceSquare, sourceOp, sourceOne, genMap, group, genInj, universal⟩ :=
    exists_freeGroup_in_model E model generators
  have sourceGroup := (realize_groupTable E _ 0 1 2 3).mp group
  have targetFormula := (realize_groupTable E ![target, targetSquare, targetOp, targetOne] 0 1 2 3).mpr targetGroup
  let params : Fin 9 → M := ![generators, source, sourceOp, sourceOne, genMap, target, targetSquare, targetOp, targetOne]
  have total (assignment : M) (hAssignment : E assignment assignments) :
      ∃! hom, Realize E (Fin.snoc (Fin.snoc params assignment) hom) freeExtensionFormula := by
    obtain ⟨hom, spec, unique⟩ := universal target targetSquare targetOp targetOne assignment
      targetFormula (assignmentsMap assignment hAssignment)
    refine ⟨hom, ?_, ?_⟩
    · exact (realize_freeExtensionFormula E _ _ _ _ _ _ _ _ _ assignment hom).mpr spec
    · intro other h
      exact unique other ((realize_freeExtensionFormula E _ _ _ _ _ _ _ _ _ assignment other).mp h)
  obtain ⟨homGraph, graphOn, edges⟩ := exists_functionGraph E model freeExtensionFormula params assignments total
  have graphSpec (assignment hom : M) : EdgeSpec E homGraph assignment hom ↔
      E assignment assignments ∧ GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom ∧
        ExtendsGeneratorMap E genMap assignment hom :=
    (realize_edge E ![homGraph, assignment, hom] 0 1 2).symm.trans
      ((edges assignment hom).trans (and_congr_right fun _ =>
        realize_freeExtensionFormula E _ _ _ _ _ _ _ _ _ assignment hom))
  obtain ⟨homFamily, familySpec⟩ := exists_image E model graphOn (fun _ h => h)
  have familyHoms (hom : M) (hh : E hom homFamily) :
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom := by
    obtain ⟨assignment, _, edge⟩ := (familySpec hom).mp hh
    exact ((graphSpec assignment hom).mp edge).2.1
  obtain ⟨kernel, kernelSquare, kernelOp, kernelSpec, kernelGroup, forward, backward⟩ :=
    commonKernel_has_group E model sourceGroup targetGroup familyHoms
  refine ⟨source, sourceSquare, sourceOp, sourceOne, genMap, homGraph, homFamily, kernel, kernelSquare, kernelOp,
    sourceGroup, genInj, universal, graphOn, graphSpec, familySpec, kernelSpec, kernelGroup, forward, backward, ?_⟩
  intro g inv k intermediate conjugate hg hi hk gi gk conjugation
  exact commonKernel_is_normal E model sourceGroup targetGroup familyHoms kernelSpec hg hi hk gi gk conjugation

end OAI.PartitionConsistency.InternalGroupHomKernel
