import InternalGroupInnerHom

/-! Equal homomorphism fibers yield the same kernel conjugacy orbit. -/

namespace OAI.PartitionConsistency.InternalKernelConjugacyFibers

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalWordFold
  InternalGroupTable InternalGroupBridge InternalGroupConjugation InternalGroupInnerHom
  InternalEvaluationHomomorphism

variable {M : Type*} (E : M → M → Prop)

/-- Conjugates of a marker by two elements in the same homomorphism fiber
are conjugate by an element of the kernel. -/
theorem sameFiber_markerConjugates (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne target targetSquare targetOp targetOne hom kernel
      marker g r q t profile : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homSpec : GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom)
    (kernelSpec : ∀ x, E x kernel ↔ E x source ∧ EdgeSpec E hom x targetOne)
    (markerIn : E marker source) (gIn : E g source) (rIn : E r source)
    (qIn : E q source) (tIn : E t source) (profileIn : E profile target)
    (gProfile : EdgeSpec E hom g profile) (rProfile : EdgeSpec E hom r profile)
    (qConjugate : Conjugates E source sourceOp sourceOne marker g q)
    (tConjugate : Conjugates E source sourceOp sourceOne marker r t) :
    ∃ k, E k kernel ∧ Conjugates E source sourceOp sourceOne q k t := by
  let := groupStructure E model sourceGroup
  let := groupStructure E model targetGroup
  let g' : Carrier E (carrier := source) := ⟨g, gIn⟩
  let r' : Carrier E (carrier := source) := ⟨r, rIn⟩
  let q' : Carrier E (carrier := source) := ⟨q, qIn⟩
  let t' : Carrier E (carrier := source) := ⟨t, tIn⟩
  let marker' : Carrier E (carrier := source) := ⟨marker, markerIn⟩
  let p' : Carrier E (carrier := target) := ⟨profile, profileIn⟩
  let k' : Carrier E (carrier := source) := r' * g'⁻¹
  let inv' : Carrier E (carrier := source) := g'⁻¹
  have info := (realize_mapsTo E ![hom, source, target] 0 1 2).mp homSpec.1
  have on := (realize_functionOn E ![hom, source] 0 1).mp info.1
  obtain ⟨invValue, invEdge, _⟩ := on.2 inv' inv'.property
  obtain ⟨kValue, kEdge, _⟩ := on.2 k' k'.property
  let iv' : Carrier E (carrier := target) := ⟨invValue, info.2 inv' invValue inv'.property invEdge⟩
  let kv' : Carrier E (carrier := target) := ⟨kValue, info.2 k' kValue k'.property kEdge⟩
  have inverseStep : StepValue E sourceOp g inv' sourceOne := (group_inv_spec E model sourceGroup g').2
  have inverseImage := homSpec.2.2 g inv' sourceOne profile invValue targetOne inverseStep gProfile invEdge homSpec.2.1
  have inverseEq : p' * iv' = 1 := (group_mul_spec E model targetGroup p' iv' (unitEl E targetGroup)).mp inverseImage
  have kStep : StepValue E sourceOp r inv' k' := mul_spec E model sourceGroup r' inv'
  have kImage := homSpec.2.2 r inv' k' profile invValue kValue kStep rProfile invEdge kEdge
  have kEq : p' * iv' = kv' := (group_mul_spec E model targetGroup p' iv' kv').mp kImage
  have valueEq : kValue = targetOne := congrArg Subtype.val (kEq.symm.trans inverseEq)
  have kIn : E (k' : M) kernel := (kernelSpec k').mpr ⟨k'.property, valueEq ▸ kEdge⟩
  have qEq := (conjugates_iff_group E model sourceGroup g' marker' q').mp qConjugate
  have tEq := (conjugates_iff_group E model sourceGroup r' marker' t').mp tConjugate
  have conjugateEq : t' = k' * q' * k'⁻¹ := by
    rw [qEq, tEq]
    dsimp [k']
    group
  exact ⟨k', kIn, (conjugates_iff_group E model sourceGroup k' q' t').mpr conjugateEq⟩

/-- Conjugating a marker conjugate by a kernel element preserves the fiber
of its ambient conjugator. -/
theorem kernelConjugate_staysInFiber (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne target targetSquare targetOp targetOne hom kernel
      marker g k q t profile : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homSpec : GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom)
    (kernelSpec : ∀ x, E x kernel ↔ E x source ∧ EdgeSpec E hom x targetOne)
    (markerIn : E marker source) (gIn : E g source) (kIn : E k kernel)
    (qIn : E q source) (tIn : E t source) (profileIn : E profile target)
    (gProfile : EdgeSpec E hom g profile)
    (qConjugate : Conjugates E source sourceOp sourceOne marker g q)
    (tConjugate : Conjugates E source sourceOp sourceOne q k t) :
    ∃ r, E r source ∧ EdgeSpec E hom r profile ∧ Conjugates E source sourceOp sourceOne marker r t := by
  let := groupStructure E model sourceGroup
  let := groupStructure E model targetGroup
  have kData := (kernelSpec k).mp kIn
  let g' : Carrier E (carrier := source) := ⟨g, gIn⟩
  let k' : Carrier E (carrier := source) := ⟨k, kData.1⟩
  let q' : Carrier E (carrier := source) := ⟨q, qIn⟩
  let t' : Carrier E (carrier := source) := ⟨t, tIn⟩
  let marker' : Carrier E (carrier := source) := ⟨marker, markerIn⟩
  let p' : Carrier E (carrier := target) := ⟨profile, profileIn⟩
  let r' : Carrier E (carrier := source) := k' * g'
  have info := (realize_mapsTo E ![hom, source, target] 0 1 2).mp homSpec.1
  have on := (realize_functionOn E ![hom, source] 0 1).mp info.1
  obtain ⟨rValue, rEdge, _⟩ := on.2 r' r'.property
  let rv' : Carrier E (carrier := target) := ⟨rValue, info.2 r' rValue r'.property rEdge⟩
  have productStep : StepValue E sourceOp k g r' := mul_spec E model sourceGroup k' g'
  have productImage := homSpec.2.2 k g r' targetOne profile rValue productStep kData.2 gProfile rEdge
  have valueEq : (1 : Carrier E (carrier := target)) * p' = rv' :=
    (group_mul_spec E model targetGroup (unitEl E targetGroup) p' rv').mp productImage
  have eq : rValue = profile := congrArg Subtype.val (valueEq.symm.trans (one_mul p'))
  have qEq := (conjugates_iff_group E model sourceGroup g' marker' q').mp qConjugate
  have tEq := (conjugates_iff_group E model sourceGroup k' q' t').mp tConjugate
  have resultEq : t' = r' * marker' * r'⁻¹ := by
    rw [tEq, qEq]
    dsimp [r']
    group
  exact ⟨r', r'.property, eq ▸ rEdge, (conjugates_iff_group E model sourceGroup r' marker' t').mpr resultEq⟩

/-- A marker-conjugacy class over one homomorphism fiber is exactly one
conjugacy orbit under the kernel. -/
theorem fiberMarkerClass_iff_kernelOrbit (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne target targetSquare targetOp targetOne hom kernel
      marker g q t profile : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homSpec : GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom)
    (kernelSpec : ∀ x, E x kernel ↔ E x source ∧ EdgeSpec E hom x targetOne)
    (markerIn : E marker source) (gIn : E g source) (qIn : E q source) (tIn : E t source)
    (profileIn : E profile target) (gProfile : EdgeSpec E hom g profile)
    (qConjugate : Conjugates E source sourceOp sourceOne marker g q) :
    (∃ r, E r source ∧ EdgeSpec E hom r profile ∧ Conjugates E source sourceOp sourceOne marker r t) ↔
      ∃ k, E k kernel ∧ Conjugates E source sourceOp sourceOne q k t := by
  constructor
  · rintro ⟨r, rIn, rProfile, tConjugate⟩
    exact sameFiber_markerConjugates E model sourceGroup targetGroup homSpec kernelSpec markerIn gIn rIn
      qIn tIn profileIn gProfile rProfile qConjugate tConjugate
  · rintro ⟨k, kIn, tConjugate⟩
    exact kernelConjugate_staysInFiber E model sourceGroup targetGroup homSpec kernelSpec markerIn gIn kIn
      qIn tIn profileIn gProfile qConjugate tConjugate

end OAI.PartitionConsistency.InternalKernelConjugacyFibers
