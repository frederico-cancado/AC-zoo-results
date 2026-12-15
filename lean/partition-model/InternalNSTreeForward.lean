import InternalNSTreeBasis
import InternalNSWreathExtension

/-!
# Choice implies Nielsen–Schreier inside an arbitrary model of ZF

Choice selects the connected transversal. The wreath-product construction
extends assignments on the resulting Schreier generators. Generation gives
uniqueness, and extension to a free target gives injectivity.
-/

namespace OAI.PartitionConsistency.InternalNSTree

open Formula SetLanguage InternalNSPrinciples InternalNSWreathExtension

variable {M : Type*} (E : M → M → Prop)

/-- Every internal subgroup of an internally free group has an internal basis. -/
theorem ac_implies_ns (model : Models E ZF) (choice : Realize E Fin.elim0 AC) :
    NielsenSchreier E := by
  intro G sq m e H hs n grp freeG grpH sub
  obtain ⟨B, genMap, free⟩ := freeG
  obtain ⟨reps, s, L, u, data⟩ := exists_schreier_data E model choice grp grpH sub free
  refine ⟨L, u, free_on_of_extensions E model grp grpH sub free data ?_⟩
  intro D ds t d input target inputMap
  exact exists_extension E model grp grpH sub free data target inputMap

end OAI.PartitionConsistency.InternalNSTree
