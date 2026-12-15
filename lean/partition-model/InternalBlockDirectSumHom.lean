import InternalBlockProfileHom

/-! Construct the finite-support block-coordinate group homomorphism and
identify its kernel inside any model of ZF. -/

namespace OAI.PartitionConsistency.InternalBlockDirectSumHom

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalWordFold
  InternalGroupTable InternalFunctionSpaces InternalPointwiseLaws InternalEvaluationHomomorphism
  InternalFreeUniversalProperty InternalBlockProfiles InternalBlockProfileKernel InternalBlockProfileHom

variable {M : Type*} (E : M → M → Prop)

/-- A uniformly presented family of block homomorphisms with finite support
assembles into a homomorphism into the internal finite-support group, whose
zero fiber is the common kernel. -/
theorem exists_blockDirectSumHom (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne genMap blocks byBlock assignments homGraph homFamily kernel
      target targetSquare targetOp targetOne : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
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
    (finiteSupport : ∀ code, E code source → ∃ touched, Realize E ![touched] finiteFormula ∧
      ∀ block assignment hom, E block blocks → ¬ E block touched →
        EdgeSpec E byBlock block assignment → EdgeSpec E homGraph assignment hom → EdgeSpec E hom code targetOne) :
    ∃ finiteSpace finiteSquare finiteOp finiteZero profiles,
      GroupTable E finiteSpace finiteSquare finiteOp finiteZero ∧
      (∀ f, E f finiteSpace ↔ Realize E ![f, blocks, target] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E blocks targetOne f support) ∧
      (∀ x y, EdgeSpec E finiteZero x y ↔ E x blocks ∧ y = targetOne) ∧
      PointwiseSpec E blocks target finiteSpace targetOp finiteOp ∧
      GroupHomomorphism E source finiteSpace sourceOp finiteOp sourceOne finiteZero profiles ∧
      (∀ code profile, EdgeSpec E profiles code profile ↔ E code source ∧
        ProfileSpec E blocks byBlock homGraph code profile) ∧
      ∀ code profile, E code source → EdgeSpec E profiles code profile →
        (E code kernel ↔ profile = finiteZero) := by
  obtain ⟨finiteSpace, finiteSquare, finiteOp, finiteZero, profiles, finiteGroup, finiteSpec,
    zeroSpec, pointwise, profileMaps, profileSpec⟩ :=
    exists_blockProfileMap E model targetGroup byBlockOn assignmentSpec homOn homSpec finiteSupport
  have profileHom := blockProfileMap_is_hom E model sourceGroup targetGroup finiteGroup pointwise zeroSpec
    byBlockOn assignmentSpec homOn homSpec familySpec kernelSpec profileMaps profileSpec
  have zeroOn := ((realize_mapsTo E ![finiteZero, blocks, target] 0 1 2).mp
    (pointwise.1 finiteZero finiteGroup.1)).1
  refine ⟨finiteSpace, finiteSquare, finiteOp, finiteZero, profiles, finiteGroup, finiteSpec, zeroSpec,
    pointwise, profileHom, profileSpec, ?_⟩
  intro code profile codeIn edge
  exact kernel_iff_zeroProfile E model byBlockOn assignmentSpec homOn homSpec familySpec kernelSpec
    zeroOn zeroSpec codeIn ((profileSpec code profile).mp edge).2

end OAI.PartitionConsistency.InternalBlockDirectSumHom
