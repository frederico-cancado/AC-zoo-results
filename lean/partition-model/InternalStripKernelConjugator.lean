import InternalGroupInnerHom

/-! Stripping a kernel factor which stabilizes a marker from a conjugator. -/

namespace OAI.PartitionConsistency.InternalStripKernelConjugator

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalGroupBridge InternalGroupConjugation InternalGroupInnerHom
  InternalEvaluationHomomorphism

variable {M : Type*} (E : M → M → Prop)

/-- If a right factor maps to the identity and stabilizes the marker, it can
be removed from a conjugator without changing either its coordinate or its
marker conjugate. This is a group-theoretic part of stripping terminal markers. -/
theorem strip_kernel_stabilizer (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne target targetSquare targetOp targetOne hom
      marker h k g : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homSpec : GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom)
    (markerIn : E marker source) (hIn : E h source) (kIn : E k source) (gIn : E g source)
    (kIdentity : EdgeSpec E hom k targetOne)
    (stabilizes : Conjugates E source sourceOp sourceOne marker k marker)
    (product : StepValue E sourceOp h k g) :
    (∀ q, E q source → (Conjugates E source sourceOp sourceOne marker g q ↔
      Conjugates E source sourceOp sourceOne marker h q)) ∧
    ∀ value, EdgeSpec E hom g value ↔ EdgeSpec E hom h value := by
  let := groupStructure E model sourceGroup
  let h' : Carrier E (carrier := source) := ⟨h, hIn⟩
  let k' : Carrier E (carrier := source) := ⟨k, kIn⟩
  let g' : Carrier E (carrier := source) := ⟨g, gIn⟩
  let marker' : Carrier E (carrier := source) := ⟨marker, markerIn⟩
  have gEq : h' * k' = g' := (group_mul_spec E model sourceGroup h' k' g').mp product
  have stableEq : marker' = k' * marker' * k'⁻¹ :=
    (conjugates_iff_group E model sourceGroup k' marker' marker').mp stabilizes
  have conjugateEq : g' * marker' * g'⁻¹ = h' * marker' * h'⁻¹ := by
    rw [← gEq]
    calc
      (h' * k') * marker' * (h' * k')⁻¹ = h' * (k' * marker' * k'⁻¹) * h'⁻¹ := by group
      _ = h' * marker' * h'⁻¹ := by rw [← stableEq]
  have mapInfo := (realize_mapsTo E ![hom, source, target] 0 1 2).mp homSpec.1
  have mapOn := (realize_functionOn E ![hom, source] 0 1).mp mapInfo.1
  obtain ⟨hv, hEdge, _⟩ := mapOn.2 h hIn
  obtain ⟨gv, gEdge, _⟩ := mapOn.2 g gIn
  have hvIn := mapInfo.2 h hv hIn hEdge
  have gvIn := mapInfo.2 g gv gIn gEdge
  have imageStep := homSpec.2.2 h k g hv targetOne gv product hEdge kIdentity gEdge
  have targetCart : Realize E ![targetSquare, target, target] (cartesian 0 1 2) :=
    (realize_cartesian E ![targetSquare, target, target] 0 1 2).mpr
      ((realize_cartesian E ![targetSquare, target] 0 1 1).mp targetGroup.2.1)
  obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model targetCart targetGroup.2.2.1 hvIn targetGroup.1
  have imageEq : gv = hv := (unique gv ⟨gvIn, imageStep⟩).trans
    (unique hv ⟨hvIn, (targetGroup.2.2.2.2.1 hv hvIn).2⟩).symm
  have hEdge' : EdgeSpec E hom h gv := imageEq.symm ▸ hEdge
  refine ⟨?_, ?_⟩
  · intro q qIn
    let q' : Carrier E (carrier := source) := ⟨q, qIn⟩
    rw [conjugates_iff_group E model sourceGroup g' marker' q',
      conjugates_iff_group E model sourceGroup h' marker' q', conjugateEq]
  · intro value
    obtain ⟨_, _, hUnique⟩ := mapOn.2 h hIn
    obtain ⟨_, _, gUnique⟩ := mapOn.2 g gIn
    constructor
    · intro edge
      have same := (gUnique value edge).trans (gUnique gv gEdge).symm
      exact same.symm ▸ hEdge'
    · intro edge
      have same := (hUnique value edge).trans (hUnique gv hEdge').symm
      exact same.symm ▸ gEdge

/-- The marker stabilizes itself under conjugation. -/
theorem marker_stabilizes_self (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne marker : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne) (markerIn : E marker source) :
    Conjugates E source sourceOp sourceOne marker marker marker := by
  let := groupStructure E model sourceGroup
  let marker' : Carrier E (carrier := source) := ⟨marker, markerIn⟩
  apply (conjugates_iff_group E model sourceGroup marker' marker' marker').mpr
  group

/-- An internal inverse of an identity-valued marker also has identity value
and stabilizes the marker under conjugation. -/
theorem exists_inverseMarker_stabilizer (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne target targetSquare targetOp targetOne hom marker : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homSpec : GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom)
    (markerIn : E marker source) (markerIdentity : EdgeSpec E hom marker targetOne) :
    ∃ inverse, E inverse source ∧ StepValue E sourceOp marker inverse sourceOne ∧
      StepValue E sourceOp inverse marker sourceOne ∧ EdgeSpec E hom inverse targetOne ∧
      Conjugates E source sourceOp sourceOne marker inverse marker := by
  let := groupStructure E model sourceGroup
  let marker' : Carrier E (carrier := source) := ⟨marker, markerIn⟩
  let inverse' : Carrier E (carrier := source) := marker'⁻¹
  have inverseStep := group_inv_spec E model sourceGroup marker'
  have info := (realize_mapsTo E ![hom, source, target] 0 1 2).mp homSpec.1
  have on := (realize_functionOn E ![hom, source] 0 1).mp info.1
  obtain ⟨value, valueEdge, _⟩ := on.2 inverse' inverse'.property
  have valueIn := info.2 inverse' value inverse'.property valueEdge
  have imageStep := homSpec.2.2 marker inverse' sourceOne targetOne value targetOne
    inverseStep.2 markerIdentity valueEdge homSpec.2.1
  have targetCart : Realize E ![targetSquare, target, target] (cartesian 0 1 2) :=
    (realize_cartesian E ![targetSquare, target, target] 0 1 2).mpr
      ((realize_cartesian E ![targetSquare, target] 0 1 1).mp targetGroup.2.1)
  obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model targetCart targetGroup.2.2.1 targetGroup.1 valueIn
  have valueEq : targetOne = value := (unique targetOne ⟨targetGroup.1, imageStep⟩).trans
    (unique value ⟨valueIn, (targetGroup.2.2.2.2.1 value valueIn).1⟩).symm
  have stabilizes : Conjugates E source sourceOp sourceOne marker inverse' marker := by
    apply (conjugates_iff_group E model sourceGroup inverse' marker' marker').mpr
    dsimp [inverse']
    group
  exact ⟨inverse', inverse'.property, inverseStep.2, inverseStep.1, valueEq.symm ▸ valueEdge, stabilizes⟩

end OAI.PartitionConsistency.InternalStripKernelConjugator
