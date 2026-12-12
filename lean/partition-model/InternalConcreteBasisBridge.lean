import InternalVectorBridge
import OAI.SetTheory.PartitionConsistency.Logic.GroundModels
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! In the concrete `ZFSet` universe, the vectors of an external Lean basis
can be collected into a `ZFSet`. This does not yet identify the internal
finite-word basis predicate with the external basis. -/
namespace OAI.PartitionConsistency.InternalConcreteBasisBridge
open Formula SetLanguage InternalFields InternalFunctionVectorSpace
open InternalFieldBridge InternalVectorBridge

abbrev E : ZFSet.{0} → ZFSet.{0} → Prop := (· ∈ ·)

variable {scalars scalarSquare add mul zero one : ZFSet.{0}}
variable (field : FieldTable E scalars scalarSquare add mul zero one)
variable {vectors square addOp z product action : ZFSet.{0}}
variable (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action)

/-- The concrete universe contains a set whose members are exactly the vectors
of some external Lean basis of the interpreted module. -/
theorem exists_set_representing_basis :
    letI := fieldStructure E ZFUniverse.models_ZF field
    letI := groupStructure E ZFUniverse.models_ZF space
    letI := moduleStructure E ZFUniverse.models_ZF field space
    ∃ (basisSet : ZFSet.{0}) (ι : Type 1) (basis : Module.Basis ι (Carrier E (scalars := scalars))
      (V E (vectors := vectors))),
      (∀ x, x ∈ basisSet ↔ ∃ i, (basis i).val = x) ∧ basisSet ⊆ vectors := by
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  let _ : Small.{0} (V E (vectors := vectors)) := ZFSet.small_coe vectors
  let _ : Small.{0} (Module.Basis.ofVectorSpaceIndex (Carrier E (scalars := scalars))
      (V E (vectors := vectors))) := small_of_injective Subtype.val_injective
  let basis := Module.Basis.ofVectorSpace (Carrier E (scalars := scalars)) (V E (vectors := vectors))
  let s : ZFSet.{0} := ZFSet.range (fun i => (basis i).val)
  refine ⟨s, _, basis, ?_, ?_⟩
  · intro x
    exact ZFSet.mem_range
  · intro x hx
    obtain ⟨i, hi⟩ := ZFSet.mem_range.mp hx
    rw [← hi]
    exact (basis i).property

/-- Membership in the concrete omega is externally a standard natural numeral. -/
theorem mem_omega_iff_standard (x : ZFSet.{0}) :
    x ∈ ZFSet.omega ↔ ∃ n : ℕ, x = ZFSet.mk (PSet.ofNat n) := by
  induction x using Quotient.inductionOn with
  | h a =>
    constructor
    · rintro ⟨⟨n⟩, h⟩
      exact ⟨n, ZFSet.sound h⟩
    · rintro ⟨n, h⟩
      exact ⟨⟨n⟩, ZFSet.exact h⟩

/-- Any member of an internally specified omega in the concrete model is
an externally standard natural numeral. -/
theorem internal_omega_mem_standard {w x : ZFSet.{0}}
    (hw : Realize E ![w] (InternalAntichains.omega 0)) (hx : x ∈ w) :
    ∃ n : ℕ, x = ZFSet.mk (PSet.ofNat n) := by
  have omegaInd : InternalAntichains.InductiveSpec E ZFSet.omega := by
    constructor
    · exact ⟨∅, ZFSet.omega_zero, ZFSet.notMem_empty⟩
    · intro a ha
      refine ⟨insert a a, ZFSet.omega_succ ha, ?_⟩
      intro y
      simp [E, or_comm]
  have subset := ((InternalAntichains.realize_omega E ![w] 0).mp hw).2 ZFSet.omega omegaInd x hx
  exact (mem_omega_iff_standard x).mp subset

end OAI.PartitionConsistency.InternalConcreteBasisBridge
#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.mem_omega_iff_standard

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.exists_set_representing_basis

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.internal_omega_mem_standard
