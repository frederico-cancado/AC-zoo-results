import InternalVectorBridge
import InternalF2Witness
import OAI.SetTheory.PartitionConsistency.Logic.GroundModels
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! In the concrete `ZFSet` universe, the vectors of an external Lean basis
can be collected into a `ZFSet`. This does not yet identify the internal
finite-word basis predicate with the external basis. -/
namespace OAI.PartitionConsistency.InternalConcreteBasisBridge
open Formula SetLanguage InternalFields InternalFunctionVectorSpace
open InternalGraphs InternalSlices InternalGraphOperations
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


/-- Members of a concrete numeral are exactly its smaller standard numerals. -/
theorem numeral_mem_iff (x : ZFSet.{0}) (n : ℕ) :
    x ∈ ZFSet.mk (PSet.ofNat n) ↔ ∃ k : ℕ, k < n ∧ x = ZFSet.mk (PSet.ofNat k) := by
  induction n with
  | zero =>
    change x ∈ (∅ : ZFSet.{0}) ↔ ∃ k : ℕ, k < 0 ∧ x = ZFSet.mk (PSet.ofNat k)
    simp
  | succ n ih =>
    change x ∈ insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n)) ↔ _
    rw [ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨n, Nat.lt_succ_self n, h⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact Or.inr ⟨k, hk, h⟩
      · exact Or.inl h


/-- Distinct standard numerals give distinct sets. -/
theorem numeral_injective : Function.Injective (fun n : ℕ => (ZFSet.mk (PSet.ofNat n) : ZFSet.{0})) := by
  intro m n same
  change (ZFSet.mk (PSet.ofNat m) : ZFSet.{0}) = ZFSet.mk (PSet.ofNat n) at same
  by_contra h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have member : (ZFSet.mk (PSet.ofNat m) : ZFSet.{0}) ∈ ZFSet.mk (PSet.ofNat n) :=
      (numeral_mem_iff _ n).mpr ⟨m, hlt, rfl⟩
    rw [← same] at member
    exact ZFSet.mem_irrefl _ member
  · have member : (ZFSet.mk (PSet.ofNat n) : ZFSet.{0}) ∈ ZFSet.mk (PSet.ofNat m) :=
      (numeral_mem_iff _ m).mpr ⟨n, hgt, rfl⟩
    rw [same] at member
    exact ZFSet.mem_irrefl _ member


/-- The members of an internal natural numeral are indexed exactly by `Fin n`. -/
noncomputable def numeralEquiv (n : ℕ) :
    Fin n ≃ {x : ZFSet.{0} // x ∈ ZFSet.mk (PSet.ofNat n)} where
  toFun i := ⟨ZFSet.mk (PSet.ofNat i.val), (numeral_mem_iff _ n).mpr ⟨i.val, i.isLt, rfl⟩⟩
  invFun x := ⟨Classical.choose ((numeral_mem_iff x.val n).mp x.property),
    (Classical.choose_spec ((numeral_mem_iff x.val n).mp x.property)).1⟩
  left_inv i := by
    apply Fin.ext
    apply numeral_injective
    exact ((Classical.choose_spec ((numeral_mem_iff _ n).mp
      ((numeral_mem_iff _ n).mpr ⟨i.val, i.isLt, rfl⟩))).2).symm
  right_inv x := by
    apply Subtype.ext
    exact ((Classical.choose_spec ((numeral_mem_iff x.val n).mp x.property)).2).symm



/-- An internal finite function graph has a unique value in its codomain
at each standard index. -/
theorem finite_graph_value (f target : ZFSet.{0}) (n : ℕ)
    (maps : Realize E ![f, ZFSet.mk (PSet.ofNat n), target] (mapsTo 0 1 2)) (i : Fin n) :
    ∃! value, value ∈ target ∧ EdgeSpec E f (ZFSet.mk (PSet.ofNat i.val)) value := by
  let x := ZFSet.mk (PSet.ofNat i.val)
  have xIn : x ∈ ZFSet.mk (PSet.ofNat n) := (numeral_mem_iff x n).mpr ⟨i.val, i.isLt, rfl⟩
  have map := (realize_mapsTo E ![f, ZFSet.mk (PSet.ofNat n), target] 0 1 2).mp maps
  obtain ⟨value, edge, unique⟩ :=
    ((realize_functionOn E ![f, ZFSet.mk (PSet.ofNat n)] 0 1).mp map.1).2 x xIn
  exact ⟨value, ⟨map.2 x value xIn edge, edge⟩, fun y hy => unique y hy.2⟩

/-- Decode an internally presented finite function as an ordinary finite-indexed function. -/
noncomputable def decodeFiniteGraph (f target : ZFSet.{0}) (n : ℕ)
    (maps : Realize E ![f, ZFSet.mk (PSet.ofNat n), target] (mapsTo 0 1 2)) :
    Fin n → {x : ZFSet.{0} // x ∈ target} := fun i =>
  ⟨Classical.choose (finite_graph_value f target n maps i),
   (Classical.choose_spec (finite_graph_value f target n maps i)).1.1⟩

theorem decodeFiniteGraph_edge (f target : ZFSet.{0}) (n : ℕ)
    (maps : Realize E ![f, ZFSet.mk (PSet.ofNat n), target] (mapsTo 0 1 2)) (i : Fin n) :
    EdgeSpec E f (ZFSet.mk (PSet.ofNat i.val)) (decodeFiniteGraph f target n maps i) :=
  (Classical.choose_spec (finite_graph_value f target n maps i)).1.2

/-- An internal injection decodes to an injective finite-indexed function. -/
theorem decodeFiniteGraph_injective (f target : ZFSet.{0}) (n : ℕ)
    (inj : Realize E ![f, ZFSet.mk (PSet.ofNat n), target] (injection 0 1 2)) :
    Function.Injective (decodeFiniteGraph f target n ((realize_injection E
      ![f, ZFSet.mk (PSet.ofNat n), target] 0 1 2).mp inj).1) := by
  let h := (realize_injection E ![f, ZFSet.mk (PSet.ofNat n), target] 0 1 2).mp inj
  intro i j same
  apply Fin.ext
  apply numeral_injective
  have iIn : ZFSet.mk (PSet.ofNat i.val) ∈ ZFSet.mk (PSet.ofNat n) :=
    (numeral_mem_iff _ n).mpr ⟨i.val, i.isLt, rfl⟩
  have jIn : ZFSet.mk (PSet.ofNat j.val) ∈ ZFSet.mk (PSet.ofNat n) :=
    (numeral_mem_iff _ n).mpr ⟨j.val, j.isLt, rfl⟩
  have ei := decodeFiniteGraph_edge f target n h.1 i
  have ej := decodeFiniteGraph_edge f target n h.1 j
  have values := congrArg Subtype.val same
  rw [values] at ei
  exact h.2 _ _ _ iIn jIn ei ej



/-- The graph of an ordinary finite-indexed function in the concrete model. -/
noncomputable def encodeFiniteGraph (n : ℕ) (f : Fin n → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range (fun i => ZFSet.pair (ZFSet.mk (PSet.ofNat i.val)) (f i))

theorem encodeFiniteGraph_edge (n : ℕ) (f : Fin n → ZFSet.{0}) (x y : ZFSet.{0}) :
    EdgeSpec E (encodeFiniteGraph n f) x y ↔
      ∃ i, ZFSet.mk (PSet.ofNat i.val) = x ∧ f i = y := by
  simp only [InternalF2Witness.edge_spec, encodeFiniteGraph, ZFSet.mem_range, ZFSet.pair_inj]

/-- Encoding a finite function gives an internal map into its target set. -/
theorem encodeFiniteGraph_maps (target : ZFSet.{0}) (n : ℕ) (f : Fin n → ZFSet.{0})
    (hf : ∀ i, f i ∈ target) :
    Realize E ![encodeFiniteGraph n f, ZFSet.mk (PSet.ofNat n), target] (mapsTo 0 1 2) := by
  apply (realize_mapsTo E ![encodeFiniteGraph n f, ZFSet.mk (PSet.ofNat n), target] 0 1 2).mpr
  constructor
  · apply (realize_functionOn E ![encodeFiniteGraph n f, ZFSet.mk (PSet.ofNat n)] 0 1).mpr
    constructor
    · intro pair hp
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hp
      exact ⟨_, (numeral_mem_iff _ n).mpr ⟨i.val, i.isLt, rfl⟩, _,
        (InternalF2Witness.pair_spec _ _ _).mpr rfl⟩
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := (numeral_mem_iff x n).mp hx
      let i : Fin n := ⟨k, hk⟩
      refine ⟨f i, (encodeFiniteGraph_edge n f _ _).mpr ⟨i, rfl, rfl⟩, ?_⟩
      intro other edge
      obtain ⟨j, eqNum, eqVal⟩ := (encodeFiniteGraph_edge n f _ _).mp edge
      have eqIndex : j = i := Fin.ext (numeral_injective eqNum)
      simpa [eqIndex] using eqVal.symm
  · intro x y _ edge
    obtain ⟨i, _, rfl⟩ := (encodeFiniteGraph_edge n f x y).mp edge
    exact hf i

/-- An injective finite-indexed function yields an internal injection graph. -/
theorem encodeFiniteGraph_injection (target : ZFSet.{0}) (n : ℕ) (f : Fin n → ZFSet.{0})
    (hf : ∀ i, f i ∈ target) (hinj : Function.Injective f) :
    Realize E ![encodeFiniteGraph n f, ZFSet.mk (PSet.ofNat n), target] (injection 0 1 2) := by
  apply (realize_injection E ![encodeFiniteGraph n f, ZFSet.mk (PSet.ofNat n), target] 0 1 2).mpr
  refine ⟨encodeFiniteGraph_maps target n f hf, ?_⟩
  intro x y z _ _ ex ey
  obtain ⟨i, rfl, hi⟩ := (encodeFiniteGraph_edge n f x z).mp ex
  obtain ⟨j, rfl, hj⟩ := (encodeFiniteGraph_edge n f y z).mp ey
  have eq : i = j := hinj (hi.trans hj.symm)
  cases eq
  rfl



/-- Encoding and then decoding a finite function recovers the original function. -/
theorem decode_encode_finiteGraph (target : ZFSet.{0}) (n : ℕ)
    (f : Fin n → {x : ZFSet.{0} // x ∈ target}) :
    decodeFiniteGraph (encodeFiniteGraph n (fun i => (f i).val)) target n
      (encodeFiniteGraph_maps target n (fun i => (f i).val) (fun i => (f i).property)) = f := by
  funext i
  apply Subtype.ext
  have edge := decodeFiniteGraph_edge (encodeFiniteGraph n (fun i => (f i).val)) target n
    (encodeFiniteGraph_maps target n (fun i => (f i).val) (fun i => (f i).property)) i
  obtain ⟨j, numEq, valEq⟩ := (encodeFiniteGraph_edge n (fun i => (f i).val) _ _).mp edge
  have indices : j = i := Fin.ext (numeral_injective numEq)
  simpa [indices] using valEq.symm


/-- Decoding and then encoding an internal finite function recovers its graph. -/
theorem encode_decode_finiteGraph (f target : ZFSet.{0}) (n : ℕ)
    (maps : Realize E ![f, ZFSet.mk (PSet.ofNat n), target] (mapsTo 0 1 2)) :
    encodeFiniteGraph n (fun i => (decodeFiniteGraph f target n maps i).val) = f := by
  apply ZFSet.ext
  intro pair
  constructor
  · intro hp
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hp
    exact (InternalF2Witness.edge_spec f _ _).mp (decodeFiniteGraph_edge f target n maps i)
  · intro hp
    have spec := (realize_mapsTo E ![f, ZFSet.mk (PSet.ofNat n), target] 0 1 2).mp maps
    have on := (realize_functionOn E ![f, ZFSet.mk (PSet.ofNat n)] 0 1).mp spec.1
    obtain ⟨x, xIn, y, pairSpec⟩ := on.1 pair hp
    have edge : EdgeSpec E f x y := ⟨pair, hp, pairSpec⟩
    obtain ⟨k, hk, rfl⟩ := (numeral_mem_iff x n).mp xIn
    let i : Fin n := ⟨k, hk⟩
    have yIn : y ∈ target := spec.2 _ _ xIn edge
    have value : (decodeFiniteGraph f target n maps i).val = y := by
      exact ((Classical.choose_spec (finite_graph_value f target n maps i)).2 y ⟨yIn, edge⟩).symm
    have eqPair := (InternalF2Witness.pair_spec pair _ _).mp pairSpec
    rw [eqPair]
    apply ZFSet.mem_range.mpr
    exact ⟨i, congrArg (ZFSet.pair (ZFSet.mk (PSet.ofNat k))) value⟩



/-- The encoded graph is internally injective exactly when the original finite function is. -/
theorem encodeFiniteGraph_injection_iff (target : ZFSet.{0}) (n : ℕ)
    (f : Fin n → {x : ZFSet.{0} // x ∈ target}) :
    Realize E ![encodeFiniteGraph n (fun i => (f i).val), ZFSet.mk (PSet.ofNat n), target]
      (injection 0 1 2) ↔ Function.Injective f := by
  constructor
  · intro inj
    have h := decodeFiniteGraph_injective (encodeFiniteGraph n (fun i => (f i).val)) target n inj
    rw [decode_encode_finiteGraph target n f] at h
    exact h
  · intro hinj
    apply encodeFiniteGraph_injection target n (fun i => (f i).val) (fun i => (f i).property)
    intro i j h
    exact hinj (Subtype.ext h)


end OAI.PartitionConsistency.InternalConcreteBasisBridge
#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.mem_omega_iff_standard

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.exists_set_representing_basis

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.internal_omega_mem_standard

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.numeral_mem_iff
#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.numeral_injective
#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.numeralEquiv

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.decodeFiniteGraph_injective

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.encodeFiniteGraph_injection

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.decode_encode_finiteGraph

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.encode_decode_finiteGraph

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.encodeFiniteGraph_injection_iff
