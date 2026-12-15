import InternalBlockProfiles

/-! The common kernel is the zero fiber of the internal block profile map. -/

namespace OAI.PartitionConsistency.InternalBlockProfileKernel

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty
  InternalPointwiseOperations InternalBlockProfiles

variable {M : Type*} (E : M → M → Prop)

/-- For any source element and its internal block profile, membership in
the common kernel is equivalent to that profile being the zero function. -/
theorem kernel_iff_zeroProfile (model : Models E ZF)
    {source sourceOp sourceOne genMap blocks byBlock assignments homGraph homFamily kernel
      target targetOp targetOne finiteZero code profile : M}
    (byBlockOn : Realize E ![byBlock, blocks] (functionOn 0 1))
    (assignmentSpec : ∀ assignment, E assignment assignments ↔
      ∃ block, E block blocks ∧ EdgeSpec E byBlock block assignment)
    (homOn : Realize E ![homGraph, assignments] (functionOn 0 1))
    (homSpec : ∀ assignment hom, EdgeSpec E homGraph assignment hom ↔ E assignment assignments ∧
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom ∧
        ExtendsGeneratorMap E genMap assignment hom)
    (familySpec : ∀ hom, E hom homFamily ↔
      ∃ assignment, E assignment assignments ∧ EdgeSpec E homGraph assignment hom)
    (kernelSpec : ∀ x, E x kernel ↔ E x source ∧ ∀ hom, E hom homFamily → EdgeSpec E hom x targetOne)
    (zeroOn : Realize E ![finiteZero, blocks] (functionOn 0 1))
    (zeroSpec : ∀ block value, EdgeSpec E finiteZero block value ↔ E block blocks ∧ value = targetOne)
    (codeIn : E code source) (profileSpec : ProfileSpec E blocks byBlock homGraph code profile) :
    E code kernel ↔ profile = finiteZero := by
  have byBlockData := (realize_functionOn E ![byBlock, blocks] 0 1).mp byBlockOn
  have homData := (realize_functionOn E ![homGraph, assignments] 0 1).mp homOn
  constructor
  · intro kernelIn
    apply graph_eq_of_edges E model profileSpec.1 zeroOn
    intro block value
    constructor
    · intro edge
      obtain ⟨blockIn, assignment, hom, assignmentEdge, homEdge, valEdge⟩ := (profileSpec.2 block value).mp edge
      have assignmentIn := (assignmentSpec assignment).mpr ⟨block, blockIn, assignmentEdge⟩
      have homIn := (familySpec hom).mpr ⟨assignment, assignmentIn, homEdge⟩
      have identityEdge := ((kernelSpec code).mp kernelIn).2 hom homIn
      have homMap := ((homSpec assignment hom).mp homEdge).2.1.1
      have on := ((realize_mapsTo E ![hom, source, target] 0 1 2).mp homMap).1
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![hom, source] 0 1).mp on).2 code codeIn
      exact (zeroSpec block value).mpr ⟨blockIn,
        (unique value valEdge).trans (unique targetOne identityEdge).symm⟩
    · intro edge
      obtain ⟨blockIn, valueEq⟩ := (zeroSpec block value).mp edge
      subst value
      obtain ⟨assignment, assignmentEdge, _⟩ := byBlockData.2 block blockIn
      have assignmentIn := (assignmentSpec assignment).mpr ⟨block, blockIn, assignmentEdge⟩
      obtain ⟨hom, homEdge, _⟩ := homData.2 assignment assignmentIn
      have homIn := (familySpec hom).mpr ⟨assignment, assignmentIn, homEdge⟩
      exact (profileSpec.2 block targetOne).mpr
        ⟨blockIn, assignment, hom, assignmentEdge, homEdge, ((kernelSpec code).mp kernelIn).2 hom homIn⟩
  · intro profileEq
    apply (kernelSpec code).mpr
    refine ⟨codeIn, ?_⟩
    intro hom homIn
    obtain ⟨assignment, assignmentIn, homEdge⟩ := (familySpec hom).mp homIn
    obtain ⟨block, blockIn, assignmentEdge⟩ := (assignmentSpec assignment).mp assignmentIn
    have h := ((homSpec assignment hom).mp homEdge).2.1
    have on := ((realize_mapsTo E ![hom, source, target] 0 1 2).mp h.1).1
    obtain ⟨value, valueEdge, _⟩ := ((realize_functionOn E ![hom, source] 0 1).mp on).2 code codeIn
    have profileEdge := (profileSpec.2 block value).mpr ⟨blockIn, assignment, hom, assignmentEdge, homEdge, valueEdge⟩
    have zeroEdge : EdgeSpec E finiteZero block value := profileEq ▸ profileEdge
    have eq := ((zeroSpec block value).mp zeroEdge).2
    exact eq ▸ valueEdge

end OAI.PartitionConsistency.InternalBlockProfileKernel
