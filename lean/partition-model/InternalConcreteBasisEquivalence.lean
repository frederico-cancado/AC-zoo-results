import InternalConcreteCombinationBridge
import InternalFixedFieldBasis

/-! Consequences of the internal basis predicate for ordinary finite sums in
the concrete membership model. -/
namespace OAI.PartitionConsistency.InternalConcreteBasisBridge
open Formula SetLanguage InternalGraphs InternalSlices InternalWordFold InternalLinearBasis
open InternalFields InternalFunctionVectorSpace InternalFieldBridge InternalVectorBridge InternalFixedFieldBasis
open InternalConcreteCombinationBridge

/-- An internal basis has no nontrivial ordinary finite relation among
injectively indexed basis vectors in the interpreted module. -/
theorem basisSpec_finite_independent
    {scalars scalarSquare add mul zero one vectors square addOp z product action
      alphabet foldProduct foldOp w basis : ZFSet.{0}}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action)
    (setup : CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp)
    (hw : Realize E ![w] (InternalAntichains.omega 0))
    (hbasis : BasisSpec E w scalars vectors basis zero z alphabet foldOp) :
    letI := fieldStructure E ZFUniverse.models_ZF field
    letI := groupStructure E ZFUniverse.models_ZF space
    letI := moduleStructure E ZFUniverse.models_ZF field space
    ∀ (n : ℕ) (coefficients : Fin n → Carrier E (scalars := scalars))
      (terms : Fin n → {x : ZFSet.{0} // x ∈ basis}), Function.Injective terms →
      (∑ i, coefficients i • (⟨(terms i).val, hbasis.1 _ (terms i).property⟩ : V E (vectors := vectors))) = 0 →
      ∀ i, coefficients i = 0 := by
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  intro n coefficients terms hinj sumZero i
  obtain ⟨result, combination, fold, value⟩ :=
    combination_and_sum_encoded field space setup hw n coefficients terms hbasis.1 hinj
  have resultZero : result = z := by
    change result = ((0 : V E (vectors := vectors)) : ZFSet.{0})
    simpa only [sumZero] using value
  have zeroFold := resultZero ▸ fold
  have edge : EdgeSpec E (encodeFiniteGraph n (fun i => (coefficients i).val))
      (ZFSet.mk (PSet.ofNat i.val)) (coefficients i) :=
    (encodeFiniteGraph_edge n _ _ _).mpr ⟨i, rfl, rfl⟩
  have coefficientZero := hbasis.2.2 _ _ combination zeroFold _ _ edge
  apply Subtype.ext
  change (coefficients i).val = zero
  exact coefficientZero


/-- Vanishing of all injectively indexed finite relations implies ordinary
linear independence. -/
theorem linearIndependent_of_finite_relations {K W I : Type*}
    [Field K] [AddCommGroup W] [Module K W] (v : I → W)
    (h : ∀ (n : ℕ) (c : Fin n → K) (indices : Fin n → I),
      Function.Injective indices → (∑ i, c i • v (indices i)) = 0 → ∀ i, c i = 0) :
    LinearIndependent K v := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s
  apply Fintype.linearIndependent_iff.mpr
  intro c zeroSum i
  let e := Fintype.equivFin (↥s)
  let indices : Fin (Fintype.card ↥s) → I := fun j => (e.symm j).val
  let coeff : Fin (Fintype.card ↥s) → K := fun j => c (e.symm j)
  have injective : Function.Injective indices := Subtype.val_injective.comp e.symm.injective
  have sumEq : (∑ j, coeff j • v (indices j)) = (∑ x : ↥s, c x • v x.val) := by
    exact e.symm.sum_comp (fun x : ↥s => c x • v x.val)
  have zero' : (∑ j, coeff j • v (indices j)) = 0 := sumEq.trans zeroSum
  have each := h (Fintype.card ↥s) coeff indices injective zero' (e i)
  simpa [coeff] using each

/-- The internal basis predicate implies ordinary linear independence of the
corresponding external basis-set inclusion. -/
theorem basisSpec_linearIndependent
    {scalars scalarSquare add mul zero one vectors square addOp z product action
      alphabet foldProduct foldOp w basis : ZFSet.{0}}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action)
    (setup : CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp)
    (hw : Realize E ![w] (InternalAntichains.omega 0))
    (hbasis : BasisSpec E w scalars vectors basis zero z alphabet foldOp) :
    letI := fieldStructure E ZFUniverse.models_ZF field
    letI := groupStructure E ZFUniverse.models_ZF space
    letI := moduleStructure E ZFUniverse.models_ZF field space
    LinearIndependent (Carrier E (scalars := scalars))
      (fun x : {x : ZFSet.{0} // x ∈ basis} => (⟨x.val, hbasis.1 _ x.property⟩ : V E (vectors := vectors))) := by
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  apply linearIndependent_of_finite_relations
  intro n coefficients terms hinj sumZero i
  exact basisSpec_finite_independent field space setup hw hbasis n coefficients terms hinj sumZero i


/-- The internal basis predicate makes its external carrier span the
interpreted module in the concrete model. -/
theorem basisSpec_span_eq_top
    {scalars scalarSquare add mul zero one vectors square addOp z product action
      alphabet foldProduct foldOp w basis : ZFSet.{0}}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action)
    (setup : CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp)
    (hw : Realize E ![w] (InternalAntichains.omega 0))
    (hbasis : BasisSpec E w scalars vectors basis zero z alphabet foldOp) :
    letI := fieldStructure E ZFUniverse.models_ZF field
    letI := groupStructure E ZFUniverse.models_ZF space
    letI := moduleStructure E ZFUniverse.models_ZF field space
    Submodule.span (Carrier E (scalars := scalars))
      (Set.range (fun x : {x : ZFSet.{0} // x ∈ basis} =>
        (⟨x.val, hbasis.1 _ x.property⟩ : V E (vectors := vectors)))) = ⊤ := by
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  let inc : {x : ZFSet.{0} // x ∈ basis} → V E (vectors := vectors) :=
    fun x => ⟨x.val, hbasis.1 _ x.property⟩
  apply top_unique
  intro x _
  obtain ⟨code, coeffGraph, comb, fold⟩ := hbasis.2.1 x.val x.property
  obtain ⟨n, vectorGraph, coeffMap, vectorInj, _, resultEq⟩ :=
    combination_and_sum_decoded field space setup hw hbasis.1 comb fold
  let vectorMap := ((InternalGraphOperations.realize_injection E
    ![vectorGraph, ZFSet.mk (PSet.ofNat n), basis] 0 1 2).mp vectorInj).1
  let terms := decodeFiniteGraph vectorGraph basis n vectorMap
  have sumIn : (∑ i, decodeFiniteGraph coeffGraph scalars n coeffMap i • inc (terms i)) ∈
      Submodule.span (Carrier E (scalars := scalars)) (Set.range inc) := by
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨terms i, rfl⟩)
  have valueEq : x = ∑ i, decodeFiniteGraph coeffGraph scalars n coeffMap i • inc (terms i) := by
    apply Subtype.ext
    exact resultEq
  rw [valueEq]
  exact sumIn


/-- In the concrete model, every internally specified basis induces an
ordinary Lean basis on exactly the same set of vectors. -/
theorem basisSpec_has_lean_basis
    {scalars scalarSquare add mul zero one vectors square addOp z product action
      alphabet foldProduct foldOp w basis : ZFSet.{0}}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action)
    (setup : CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp)
    (hw : Realize E ![w] (InternalAntichains.omega 0))
    (hbasis : BasisSpec E w scalars vectors basis zero z alphabet foldOp) :
    letI := fieldStructure E ZFUniverse.models_ZF field
    letI := groupStructure E ZFUniverse.models_ZF space
    letI := moduleStructure E ZFUniverse.models_ZF field space
    ∃ b : Module.Basis {x : ZFSet.{0} // x ∈ basis} (Carrier E (scalars := scalars))
        (V E (vectors := vectors)), ∀ x, (b x).val = x.val := by
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  let indep := basisSpec_linearIndependent field space setup hw hbasis
  have spans := basisSpec_span_eq_top field space setup hw hbasis
  let b := Module.Basis.mk indep (by rw [spans])
  refine ⟨b, ?_⟩
  intro x
  change (Module.Basis.mk indep (by rw [spans]) x).val = x.val
  rw [Module.Basis.mk_apply]


/-- External linear independence implies the independence clause of the
internal basis predicate in the concrete model. -/
theorem linearIndependent_implies_internal_independence
    {scalars scalarSquare add mul zero one vectors square addOp z product action
      alphabet foldProduct foldOp w basis : ZFSet.{0}}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action)
    (setup : CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp)
    (hw : Realize E ![w] (InternalAntichains.omega 0))
    (basisSub : ∀ x, x ∈ basis → x ∈ vectors) :
    letI := fieldStructure E ZFUniverse.models_ZF field
    letI := groupStructure E ZFUniverse.models_ZF space
    letI := moduleStructure E ZFUniverse.models_ZF field space
    LinearIndependent (Carrier E (scalars := scalars))
      (fun x : {x : ZFSet.{0} // x ∈ basis} => (⟨x.val, basisSub _ x.property⟩ : V E (vectors := vectors))) →
    ∀ code coefficients, Combination E w scalars basis alphabet code coefficients →
      WordFold E w alphabet foldOp vectors z code z →
      ∀ i c, EdgeSpec E coefficients i c → c = zero := by
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  intro independent code coeffGraph comb fold pos c edge
  obtain ⟨n, vectorGraph, coeffMap, vectorInj, inj, resultEq⟩ :=
    combination_and_sum_decoded field space setup hw basisSub comb fold
  let vectorMap := ((InternalGraphOperations.realize_injection E
    ![vectorGraph, ZFSet.mk (PSet.ofNat n), basis] 0 1 2).mp vectorInj).1
  let terms := decodeFiniteGraph vectorGraph basis n vectorMap
  let inc : {x : ZFSet.{0} // x ∈ basis} → V E (vectors := vectors) :=
    fun x => ⟨x.val, basisSub _ x.property⟩
  have termsIndependent : LinearIndependent (Carrier E (scalars := scalars)) (inc ∘ terms) :=
    independent.comp terms inj
  have sumZero : (∑ i, decodeFiniteGraph coeffGraph scalars n coeffMap i • inc (terms i)) = 0 := by
    apply Subtype.ext
    change (∑ i, decodeFiniteGraph coeffGraph scalars n coeffMap i • inc (terms i)).val = z
    exact resultEq.symm
  have every := (Fintype.linearIndependent_iff.mp termsIndependent)
    (decodeFiniteGraph coeffGraph scalars n coeffMap) sumZero
  have fOn := ((InternalSlices.realize_mapsTo E
    ![coeffGraph, ZFSet.mk (PSet.ofNat n), scalars] 0 1 2).mp coeffMap).1
  have posIn := InternalWordInduction.edge_mem_domain E fOn edge
  obtain ⟨k, hk, posEq⟩ := (numeral_mem_iff pos n).mp posIn
  subst pos
  let i : Fin n := ⟨k, hk⟩
  have valueEq := decodeFiniteGraph_value_eq coeffGraph scalars n coeffMap i c edge
  have coeffZero := every i
  have coeffVal := congrArg Subtype.val coeffZero
  change (decodeFiniteGraph coeffGraph scalars n coeffMap i).val = zero at coeffVal
  exact valueEq.symm.trans coeffVal


/-- A vector in a span has an injectively indexed finite-sum representation. -/
theorem span_range_finite_rep {K W I : Type*} [Field K] [AddCommGroup W] [Module K W]
    (v : I → W) (x : W) (hx : x ∈ Submodule.span K (Set.range v)) :
    ∃ (n : ℕ) (coefficients : Fin n → K) (terms : Fin n → I),
      Function.Injective terms ∧ (∑ i, coefficients i • v (terms i)) = x := by
  classical
  obtain ⟨d, deq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  let e := Fintype.equivFin (↥d.support)
  let terms : Fin (Fintype.card ↥d.support) → I := fun i => (e.symm i).val
  let coeff : Fin (Fintype.card ↥d.support) → K := fun i => d (terms i)
  refine ⟨Fintype.card ↥d.support, coeff, terms,
    Subtype.val_injective.comp e.symm.injective, ?_⟩
  calc
    (∑ i, coeff i • v (terms i)) = ∑ j : ↥d.support, d j.val • v j.val :=
      e.symm.sum_comp (fun j : ↥d.support => d j.val • v j.val)
    _ = d.sum (fun i a => a • v i) := by
      exact d.support.sum_coe_sort (fun i => d i • v i)
    _ = x := deq


/-- External spanning implies the spanning clause of the internal basis
predicate in the concrete model. -/
theorem span_implies_internal_spanning
    {scalars scalarSquare add mul zero one vectors square addOp z product action
      alphabet foldProduct foldOp w basis : ZFSet.{0}}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action)
    (setup : CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp)
    (hw : Realize E ![w] (InternalAntichains.omega 0))
    (basisSub : ∀ x, x ∈ basis → x ∈ vectors) :
    letI := fieldStructure E ZFUniverse.models_ZF field
    letI := groupStructure E ZFUniverse.models_ZF space
    letI := moduleStructure E ZFUniverse.models_ZF field space
    Submodule.span (Carrier E (scalars := scalars))
      (Set.range (fun x : {x : ZFSet.{0} // x ∈ basis} =>
        (⟨x.val, basisSub _ x.property⟩ : V E (vectors := vectors)))) = ⊤ →
    ∀ x, x ∈ vectors → ∃ code coefficients,
      Combination E w scalars basis alphabet code coefficients ∧
      WordFold E w alphabet foldOp vectors z code x := by
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  intro spans x xIn
  let inc : {x : ZFSet.{0} // x ∈ basis} → V E (vectors := vectors) :=
    fun x => ⟨x.val, basisSub _ x.property⟩
  have hx : (⟨x, xIn⟩ : V E (vectors := vectors)) ∈
      Submodule.span (Carrier E (scalars := scalars)) (Set.range inc) := by
    rw [spans]
    exact Submodule.mem_top
  obtain ⟨n, coefficients, terms, hinj, sumEq⟩ := span_range_finite_rep inc ⟨x, xIn⟩ hx
  obtain ⟨result, comb, fold, resultEq⟩ :=
    combination_and_sum_encoded field space setup hw n coefficients terms basisSub hinj
  have resultX : result = x := resultEq.trans (congrArg Subtype.val sumEq)
  exact ⟨_, _, comb, resultX ▸ fold⟩


/-- In the concrete membership model the internal basis predicate is
exactly external linear independence together with spanning. -/
theorem basisSpec_iff_external
    {scalars scalarSquare add mul zero one vectors square addOp z product action
      alphabet foldProduct foldOp w basis : ZFSet.{0}}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action)
    (setup : CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp)
    (hw : Realize E ![w] (InternalAntichains.omega 0))
    (basisSub : ∀ x, x ∈ basis → x ∈ vectors) :
    letI := fieldStructure E ZFUniverse.models_ZF field
    letI := groupStructure E ZFUniverse.models_ZF space
    letI := moduleStructure E ZFUniverse.models_ZF field space
    BasisSpec E w scalars vectors basis zero z alphabet foldOp ↔
      LinearIndependent (Carrier E (scalars := scalars))
        (fun x : {x : ZFSet.{0} // x ∈ basis} => (⟨x.val, basisSub _ x.property⟩ : V E (vectors := vectors))) ∧
      Submodule.span (Carrier E (scalars := scalars))
        (Set.range (fun x : {x : ZFSet.{0} // x ∈ basis} =>
          (⟨x.val, basisSub _ x.property⟩ : V E (vectors := vectors)))) = ⊤ := by
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  constructor
  · intro hbasis
    exact ⟨basisSpec_linearIndependent field space setup hw hbasis,
      basisSpec_span_eq_top field space setup hw hbasis⟩
  · rintro ⟨independent, spans⟩
    exact ⟨basisSub, span_implies_internal_spanning field space setup hw basisSub spans,
      linearIndependent_implies_internal_independence field space setup hw basisSub independent⟩


/-- Every encoded vector space in the concrete membership model has an
internal basis, for each valid combination setup. -/
theorem concrete_internal_basis_exists
    {scalars scalarSquare add mul zero one vectors square addOp z product action
      alphabet foldProduct foldOp w : ZFSet.{0}}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action)
    (setup : CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp)
    (hw : Realize E ![w] (InternalAntichains.omega 0)) :
    ∃ basis, BasisSpec E w scalars vectors basis zero z alphabet foldOp := by
  classical
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  obtain ⟨basisSet, ι, b, basisMem, basisSub⟩ := exists_set_representing_basis field space
  let inc : {x : ZFSet.{0} // x ∈ basisSet} → V E (vectors := vectors) :=
    fun x => ⟨x.val, basisSub x.property⟩
  let idx : ι → {x : ZFSet.{0} // x ∈ basisSet} := fun i =>
    ⟨(b i).val, (basisMem _).mpr ⟨i, rfl⟩⟩
  have idxInj : Function.Injective idx := by
    intro i j h
    apply b.injective
    apply Subtype.ext
    have vals := congrArg (fun x : {x : ZFSet.{0} // x ∈ basisSet} => x.val) h
    exact vals
  have idxSurj : Function.Surjective idx := by
    intro x
    obtain ⟨i, hi⟩ := (basisMem x.val).mp x.property
    exact ⟨i, Subtype.ext hi⟩
  let e := Equiv.ofBijective idx ⟨idxInj, idxSurj⟩
  have incEq (i : ι) : inc (e i) = b i := Subtype.ext rfl
  have families : (b ∘ e.symm) = inc := by
    funext x
    change b (e.symm x) = inc x
    have h := incEq (e.symm x)
    simpa only [Equiv.apply_symm_apply] using h.symm
  have independent : LinearIndependent (Carrier E (scalars := scalars)) inc := by
    rw [← families]
    exact b.linearIndependent.comp e.symm e.symm.injective
  have ranges : Set.range inc = Set.range b := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e.symm i, (by simpa only [Equiv.apply_symm_apply] using (incEq (e.symm i)).symm)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨e i, incEq i⟩
  have spans : Submodule.span (Carrier E (scalars := scalars)) (Set.range inc) = ⊤ := by
    rw [ranges]
    exact b.span_eq
  refine ⟨basisSet, ?_⟩
  exact (basisSpec_iff_external field space setup hw (fun x hx => basisSub hx)).mpr ⟨independent, spans⟩


/-- Every internal field in the concrete membership model satisfies the
internal universal basis hypothesis. This is a metatheoretic ZFC-model
witness, not a derivation of the converse inside arbitrary models of ZF. -/
theorem concrete_basesForField
    {scalars scalarSquare add mul zero one : ZFSet.{0}}
    (field : FieldTable E scalars scalarSquare add mul zero one) :
    BasesForField E scalars scalarSquare add mul zero one := by
  intro vectors square addOp z product action alphabet foldProduct foldOp w hw space setup
  exact concrete_internal_basis_exists field space setup hw

/-- The explicit two-element field satisfies the entire internal basis
hypothesis in the concrete membership model. -/
theorem concrete_two_field_bases :
    BasesForField E InternalF2Witness.scalars InternalF2Witness.square
      InternalF2Witness.addition InternalF2Witness.multiply
      (InternalF2Witness.encode false) (InternalF2Witness.encode true) :=
  concrete_basesForField InternalF2Witness.two_field

/-- A nontrivial field and the universal basis hypothesis jointly hold in
the concrete membership model. -/
theorem concrete_joint_field_basis_witness :
    ∃ scalars scalarSquare add mul zero one : ZFSet.{0},
      FieldTable E scalars scalarSquare add mul zero one ∧
        BasesForField E scalars scalarSquare add mul zero one :=
  ⟨InternalF2Witness.scalars, InternalF2Witness.square, InternalF2Witness.addition,
    InternalF2Witness.multiply, InternalF2Witness.encode false, InternalF2Witness.encode true,
    InternalF2Witness.two_field, concrete_two_field_bases⟩


/-- The concrete model of ZFC satisfies the nontrivial field and universal
basis hypotheses jointly. -/
theorem concrete_ZFC_joint_witness :
    Models E (ZF ∪ {AC}) ∧
      ∃ scalars scalarSquare add mul zero one : ZFSet.{0},
        FieldTable E scalars scalarSquare add mul zero one ∧
          BasesForField E scalars scalarSquare add mul zero one :=
  ⟨ZFUniverse.models_ZFC, concrete_joint_field_basis_witness⟩

end OAI.PartitionConsistency.InternalConcreteBasisBridge
#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.basisSpec_finite_independent

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.basisSpec_linearIndependent

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.basisSpec_span_eq_top

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.basisSpec_has_lean_basis

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.linearIndependent_implies_internal_independence

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.span_range_finite_rep

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.span_implies_internal_spanning

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.basisSpec_iff_external

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.concrete_internal_basis_exists

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.concrete_basesForField
#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.concrete_joint_field_basis_witness

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.concrete_ZFC_joint_witness
