import InternalConcreteWordBridge
import InternalLinearBasis

/-! Relating the internal scalar-vector combination step to ordinary
scalar multiplication and addition in the external module. -/
namespace OAI.PartitionConsistency.InternalConcreteCombinationBridge
open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalWordFold InternalLinearBasis
open InternalFunctionVectorSpace InternalFields InternalFieldBridge InternalVectorBridge
open InternalConcreteBasisBridge

variable {scalars scalarSquare add mul zero one : ZFSet.{0}}
variable (field : FieldTable E scalars scalarSquare add mul zero one)
variable {vectors square addOp z product action : ZFSet.{0}}
variable (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action)
variable {alphabet foldProduct foldOp : ZFSet.{0}}
variable (setup : CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp)

/-- Every letter in the internal alphabet has a scalar and vector component. -/
theorem letter_pair_exists
    (setup : CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp) (letter : {x : ZFSet.{0} // x ∈ alphabet}) :
    ∃ a, a ∈ scalars ∧ ∃ v, v ∈ vectors ∧ OrderedPairSpec E letter a v := by
  have h := ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp setup.1 letter).mp
    letter.property
  obtain ⟨a, v, ha, hv, pair⟩ := h
  exact ⟨a, ha, v, hv, pair⟩

noncomputable def letterScalar (letter : {x : ZFSet.{0} // x ∈ alphabet}) :
    Carrier E (scalars := scalars) :=
  ⟨Classical.choose (letter_pair_exists setup letter),
   (Classical.choose_spec (letter_pair_exists setup letter)).1⟩

noncomputable def letterVector (letter : {x : ZFSet.{0} // x ∈ alphabet}) :
    V E (vectors := vectors) :=
  ⟨Classical.choose (Classical.choose_spec (letter_pair_exists setup letter)).2,
   (Classical.choose_spec (Classical.choose_spec (letter_pair_exists setup letter)).2).1⟩

theorem letterPairSpec (letter : {x : ZFSet.{0} // x ∈ alphabet}) :
    OrderedPairSpec E letter (letterScalar setup letter) (letterVector setup letter) :=
  (Classical.choose_spec (Classical.choose_spec (letter_pair_exists setup letter)).2).2

/-- The step `state + scalar • vector` on the external module. -/
noncomputable def combinationUpdate :
    V E (vectors := vectors) → {x : ZFSet.{0} // x ∈ alphabet} → V E (vectors := vectors) := by
  letI := fieldStructure E ZFUniverse.models_ZF field
  letI := groupStructure E ZFUniverse.models_ZF space
  letI := moduleStructure E ZFUniverse.models_ZF field space
  exact fun state letter => state + letterScalar setup letter • letterVector setup letter

/-- The external scalar-vector update is exactly the encoded transition. -/
theorem combinationUpdate_spec (state : V E (vectors := vectors))
    (letter : {x : ZFSet.{0} // x ∈ alphabet}) :
    StepValue E foldOp state letter (combinationUpdate field space setup state letter) := by
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  let a := letterScalar setup letter
  let v := letterVector setup letter
  let scaled : V E (vectors := vectors) := a • v
  let sum : V E (vectors := vectors) := state + scaled
  have actionSpec : StepValue E action a v scaled :=
    (module_smul_spec E ZFUniverse.models_ZF field space a v scaled).mpr rfl
  have addSpec : StepValue E addOp state scaled sum :=
    (group_add_spec E ZFUniverse.models_ZF space state scaled sum).mpr rfl
  apply (setup.2.2.2 state letter _).mpr
  exact ⟨state.property, letter.property, a, v, scaled, letterPairSpec setup letter,
    actionSpec, addSpec⟩


/-- A scalar and vector form a letter of the internal combination alphabet. -/
def letterOf (a : Carrier E (scalars := scalars)) (v : V E (vectors := vectors)) :
    {x : ZFSet.{0} // x ∈ alphabet} :=
  ⟨ZFSet.pair a v, ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp setup.1 _).mpr
    ⟨a, v, a.property, v.property, (InternalF2Witness.pair_spec _ _ _).mpr rfl⟩⟩

theorem letterOf_scalar (a : Carrier E (scalars := scalars)) (v : V E (vectors := vectors)) :
    letterScalar setup (letterOf setup a v) = a := by
  apply Subtype.ext
  have h := (InternalF2Witness.pair_spec _ _ _).mp (letterPairSpec setup (letterOf setup a v))
  exact ((ZFSet.pair_inj).mp h).1.symm

theorem letterOf_vector (a : Carrier E (scalars := scalars)) (v : V E (vectors := vectors)) :
    letterVector setup (letterOf setup a v) = v := by
  apply Subtype.ext
  have h := (InternalF2Witness.pair_spec _ _ _).mp (letterPairSpec setup (letterOf setup a v))
  exact ((ZFSet.pair_inj).mp h).2.symm

theorem combinationUpdate_letterOf (state : V E (vectors := vectors))
    (a : Carrier E (scalars := scalars)) (v : V E (vectors := vectors)) :
    letI := fieldStructure E ZFUniverse.models_ZF field
    letI := groupStructure E ZFUniverse.models_ZF space
    letI := moduleStructure E ZFUniverse.models_ZF field space
    combinationUpdate field space setup state (letterOf setup a v) = state + a • v := by
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  change state + letterScalar setup (letterOf setup a v) • letterVector setup (letterOf setup a v) = _
  rw [letterOf_scalar, letterOf_vector]


/-- A concrete internal combination fold decodes to an ordinary ordered sum
of scalar multiples in the external module. -/
theorem combinationFold_decoded {w code result : ZFSet.{0}}
    (hw : Realize E ![w] (InternalAntichains.omega 0))
    (fold : WordFold E w alphabet foldOp vectors z code result) :
    letI := fieldStructure E ZFUniverse.models_ZF field
    letI := groupStructure E ZFUniverse.models_ZF space
    letI := moduleStructure E ZFUniverse.models_ZF field space
    ∃ (n : ℕ) (word : ZFSet.{0})
      (wordMap : Realize E ![word, ZFSet.mk (PSet.ofNat n), alphabet] (mapsTo 0 1 2)),
      OrderedPairSpec E code (ZFSet.mk (PSet.ofNat n)) word ∧
      result = (Fin.foldl n (fun state i =>
        state + letterScalar setup (decodeFiniteGraph word alphabet n wordMap i) •
          letterVector setup (decodeFiniteGraph word alphabet n wordMap i))
        (0 : V E (vectors := vectors))).val := by
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  obtain ⟨n, word, wordMap, pair, resultEq⟩ :=
    wordFold_decoded hw fold space.additiveGroup.1 setup.2.1 setup.2.2.1
      (combinationUpdate field space setup) (combinationUpdate_spec field space setup)
  exact ⟨n, word, wordMap, pair, resultEq⟩


/-- Every ordinary finite ordered sum of scalar multiples has an internal
combination word and fold in the concrete model. -/
theorem combinationFold_encoded {w : ZFSet.{0}}
    (hw : Realize E ![w] (InternalAntichains.omega 0)) (n : ℕ)
    (coefficients : Fin n → Carrier E (scalars := scalars))
    (terms : Fin n → V E (vectors := vectors)) :
    letI := fieldStructure E ZFUniverse.models_ZF field
    letI := groupStructure E ZFUniverse.models_ZF space
    letI := moduleStructure E ZFUniverse.models_ZF field space
    ∃ result, WordFold E w alphabet foldOp vectors z
      (ZFSet.pair (ZFSet.mk (PSet.ofNat n))
        (encodeFiniteGraph n (fun i => (letterOf setup (coefficients i) (terms i)).val))) result ∧
      result = (Fin.foldl n (fun state i => state + coefficients i • terms i)
        (0 : V E (vectors := vectors))).val := by
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  obtain ⟨result, fold, eq⟩ := wordFold_encoded hw space.additiveGroup.1 setup.2.1 setup.2.2.1
    (combinationUpdate field space setup) (combinationUpdate_spec field space setup) n
    (fun i => letterOf setup (coefficients i) (terms i))
  refine ⟨result, fold, ?_⟩
  change result = (Fin.foldl n (fun state i => state + coefficients i • terms i)
    ⟨z, space.additiveGroup.1⟩).val
  simpa only [combinationUpdate_letterOf] using eq


/-- An injective finite family of basis vectors and its coefficients give
an internal combination code with the same letters. -/
theorem combination_encoded {w basis : ZFSet.{0}}
    (hw : Realize E ![w] (InternalAntichains.omega 0)) (n : ℕ)
    (coefficients : Fin n → Carrier E (scalars := scalars))
    (terms : Fin n → {x : ZFSet.{0} // x ∈ basis})
    (basisSub : ∀ x, x ∈ basis → x ∈ vectors) (hinj : Function.Injective terms) :
    let vectors' : Fin n → V E (vectors := vectors) := fun i => ⟨(terms i).val, basisSub _ (terms i).property⟩
    Combination E w scalars basis alphabet
      (ZFSet.pair (ZFSet.mk (PSet.ofNat n))
        (encodeFiniteGraph n (fun i => (letterOf setup (coefficients i) (vectors' i)).val)))
      (encodeFiniteGraph n (fun i => (coefficients i).val)) := by
  let vectors' : Fin n → V E (vectors := vectors) := fun i => ⟨(terms i).val, basisSub _ (terms i).property⟩
  let coeffGraph := encodeFiniteGraph n (fun i => (coefficients i).val)
  let vectorGraph := encodeFiniteGraph n (fun i => (terms i).val)
  let wordGraph := encodeFiniteGraph n (fun i => (letterOf setup (coefficients i) (vectors' i)).val)
  have coeffMap := encodeFiniteGraph_maps scalars n (fun i => (coefficients i).val)
    (fun i => (coefficients i).property)
  have vectorInj := encodeFiniteGraph_injection basis n (fun i => (terms i).val)
    (fun i => (terms i).property) (fun i j h => hinj (Subtype.ext h))
  have wordMap := encodeFiniteGraph_maps alphabet n (fun i => (letterOf setup (coefficients i) (vectors' i)).val)
    (fun i => (letterOf setup (coefficients i) (vectors' i)).property)
  refine ⟨ZFSet.mk (PSet.ofNat n), vectorGraph, wordGraph, numeral_mem_internal_omega hw n,
    coeffMap, vectorInj, wordMap, (InternalF2Witness.pair_spec _ _ _).mpr rfl, ?_⟩
  intro pos posIn
  obtain ⟨k, hk, rfl⟩ := (numeral_mem_iff pos n).mp posIn
  let i : Fin n := ⟨k, hk⟩
  refine ⟨coefficients i, terms i, letterOf setup (coefficients i) (vectors' i), ?_, ?_, ?_, ?_⟩
  · exact (encodeFiniteGraph_edge n _ _ _).mpr ⟨i, rfl, rfl⟩
  · exact (encodeFiniteGraph_edge n _ _ _).mpr ⟨i, rfl, rfl⟩
  · exact (encodeFiniteGraph_edge n _ _ _).mpr ⟨i, rfl, rfl⟩
  · exact (InternalF2Witness.pair_spec _ _ _).mpr rfl


/-- An injective ordinary finite family and its coefficients are represented
by an internal combination whose fold has the same value. -/
theorem combination_and_fold_encoded {w basis : ZFSet.{0}}
    (hw : Realize E ![w] (InternalAntichains.omega 0)) (n : ℕ)
    (coefficients : Fin n → Carrier E (scalars := scalars))
    (terms : Fin n → {x : ZFSet.{0} // x ∈ basis})
    (basisSub : ∀ x, x ∈ basis → x ∈ vectors) (hinj : Function.Injective terms) :
    letI := fieldStructure E ZFUniverse.models_ZF field
    letI := groupStructure E ZFUniverse.models_ZF space
    letI := moduleStructure E ZFUniverse.models_ZF field space
    let vectors' : Fin n → V E (vectors := vectors) := fun i => ⟨(terms i).val, basisSub _ (terms i).property⟩
    let code := ZFSet.pair (ZFSet.mk (PSet.ofNat n))
      (encodeFiniteGraph n (fun i => (letterOf setup (coefficients i) (vectors' i)).val))
    ∃ result, Combination E w scalars basis alphabet code
      (encodeFiniteGraph n (fun i => (coefficients i).val)) ∧
      WordFold E w alphabet foldOp vectors z code result ∧
      result = (Fin.foldl n (fun state i => state + coefficients i • vectors' i)
        (0 : V E (vectors := vectors))).val := by
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  let vectors' : Fin n → V E (vectors := vectors) := fun i => ⟨(terms i).val, basisSub _ (terms i).property⟩
  obtain ⟨result, fold, resultEq⟩ := combinationFold_encoded field space setup hw n coefficients vectors'
  exact ⟨result, combination_encoded setup hw n coefficients terms basisSub hinj, fold, resultEq⟩


/-- A finite left fold of addition is the corresponding finite sum. -/
theorem finite_foldl_add_eq_sum {A : Type*} [AddCommMonoid A] :
    ∀ n (f : Fin n → A),
      Fin.foldl n (fun total i => total + f i) 0 = ∑ i, f i := by
  intro n
  induction n with
  | zero =>
    intro f
    simp
  | succ n ih =>
    intro f
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, ih]

/-- An injective finite family of basis vectors and coefficients is encoded
by an internal combination whose fold is the corresponding finite sum. -/
theorem combination_and_sum_encoded {w basis : ZFSet.{0}}
    (hw : Realize E ![w] (InternalAntichains.omega 0)) (n : ℕ)
    (coefficients : Fin n → Carrier E (scalars := scalars))
    (terms : Fin n → {x : ZFSet.{0} // x ∈ basis})
    (basisSub : ∀ x, x ∈ basis → x ∈ vectors) (hinj : Function.Injective terms) :
    letI := fieldStructure E ZFUniverse.models_ZF field
    letI := groupStructure E ZFUniverse.models_ZF space
    letI := moduleStructure E ZFUniverse.models_ZF field space
    let vectors' : Fin n → V E (vectors := vectors) := fun i => ⟨(terms i).val, basisSub _ (terms i).property⟩
    let code := ZFSet.pair (ZFSet.mk (PSet.ofNat n))
      (encodeFiniteGraph n (fun i => (letterOf setup (coefficients i) (vectors' i)).val))
    ∃ result, Combination E w scalars basis alphabet code
      (encodeFiniteGraph n (fun i => (coefficients i).val)) ∧
      WordFold E w alphabet foldOp vectors z code result ∧
      result = (∑ i, coefficients i • vectors' i).val := by
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  obtain ⟨result, comb, fold, eq⟩ :=
    combination_and_fold_encoded field space setup hw n coefficients terms basisSub hinj
  refine ⟨result, comb, fold, ?_⟩
  simpa only [finite_foldl_add_eq_sum] using eq


/-- Any value at a standard index of an internal finite function agrees with
its decoded value. -/
theorem decodeFiniteGraph_value_eq (graph target : ZFSet.{0}) (n : ℕ)
    (maps : Realize E ![graph, ZFSet.mk (PSet.ofNat n), target] (mapsTo 0 1 2))
    (i : Fin n) (value : ZFSet.{0})
    (edge : EdgeSpec E graph (ZFSet.mk (PSet.ofNat i.val)) value) :
    (decodeFiniteGraph graph target n maps i).val = value := by
  have inDomain : ZFSet.mk (PSet.ofNat i.val) ∈ ZFSet.mk (PSet.ofNat n) :=
    (numeral_mem_iff _ n).mpr ⟨i.val, i.isLt, rfl⟩
  have map := (realize_mapsTo E ![graph, ZFSet.mk (PSet.ofNat n), target] 0 1 2).mp maps
  have valueIn : value ∈ target := map.2 _ _ inDomain edge
  exact ((Classical.choose_spec (finite_graph_value graph target n maps i)).2 value
    ⟨valueIn, edge⟩).symm

/-- In the concrete model an internal combination decodes to finite
coefficient and injective basis-vector families, and each decoded letter has
exactly those components. -/
theorem combination_decoded
    {w scalars vectors alphabet addOp action foldProduct foldOp basis code coeffGraph : ZFSet.{0}}
    (setup : CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp)
    (hw : Realize E ![w] (InternalAntichains.omega 0))
    (comb : Combination E w scalars basis alphabet code coeffGraph) :
    ∃ (n : ℕ) (vectorGraph wordGraph : ZFSet.{0})
      (coeffMap : Realize E ![coeffGraph, ZFSet.mk (PSet.ofNat n), scalars] (mapsTo 0 1 2))
      (vectorInj : Realize E ![vectorGraph, ZFSet.mk (PSet.ofNat n), basis] (injection 0 1 2))
      (wordMap : Realize E ![wordGraph, ZFSet.mk (PSet.ofNat n), alphabet] (mapsTo 0 1 2)),
      OrderedPairSpec E code (ZFSet.mk (PSet.ofNat n)) wordGraph ∧
      Function.Injective (decodeFiniteGraph vectorGraph basis n
        ((realize_injection E ![vectorGraph, ZFSet.mk (PSet.ofNat n), basis] 0 1 2).mp vectorInj).1) ∧
      ∀ i : Fin n,
        letterScalar setup (decodeFiniteGraph wordGraph alphabet n wordMap i) =
          decodeFiniteGraph coeffGraph scalars n coeffMap i ∧
        (letterVector setup (decodeFiniteGraph wordGraph alphabet n wordMap i)).val =
          (decodeFiniteGraph vectorGraph basis n
            ((realize_injection E ![vectorGraph, ZFSet.mk (PSet.ofNat n), basis] 0 1 2).mp vectorInj).1 i).val := by
  obtain ⟨length, vectorGraph, wordGraph, lenIn, coeffMap, vectorInj, wordMap, codePair, point⟩ := comb
  obtain ⟨n, lenEq⟩ := internal_omega_mem_standard hw lenIn
  subst length
  refine ⟨n, vectorGraph, wordGraph, coeffMap, vectorInj, wordMap, codePair,
    decodeFiniteGraph_injective vectorGraph basis n vectorInj, ?_⟩
  intro i
  have posIn : ZFSet.mk (PSet.ofNat i.val) ∈ ZFSet.mk (PSet.ofNat n) :=
    (numeral_mem_iff _ n).mpr ⟨i.val, i.isLt, rfl⟩
  obtain ⟨a, v, letter, ea, ev, el, pair⟩ := point _ posIn
  let vectorMap := ((realize_injection E ![vectorGraph, ZFSet.mk (PSet.ofNat n), basis] 0 1 2).mp vectorInj).1
  have aEq := decodeFiniteGraph_value_eq coeffGraph scalars n coeffMap i a ea
  have vEq := decodeFiniteGraph_value_eq vectorGraph basis n vectorMap i v ev
  have letterEq := decodeFiniteGraph_value_eq wordGraph alphabet n wordMap i letter el
  have actual : OrderedPairSpec E (decodeFiniteGraph wordGraph alphabet n wordMap i)
      (decodeFiniteGraph coeffGraph scalars n coeffMap i)
      (decodeFiniteGraph vectorGraph basis n vectorMap i) := by
    simpa only [letterEq, aEq, vEq] using pair
  have decodedPair := letterPairSpec setup (decodeFiniteGraph wordGraph alphabet n wordMap i)
  obtain ⟨scalarEq, vectorEq⟩ := orderedPair_injective E decodedPair actual
  exact ⟨Subtype.ext scalarEq, vectorEq⟩



/-- A concrete internal combination and its fold decode to an ordinary finite
sum with injectively indexed basis vectors. -/
theorem combination_and_sum_decoded
    {scalars scalarSquare add mul zero one vectors square addOp z product action
      alphabet foldProduct foldOp w basis code coeffGraph result : ZFSet.{0}}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors square addOp z product action)
    (setup : CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp)
    (hw : Realize E ![w] (InternalAntichains.omega 0))
    (basisSub : ∀ x, x ∈ basis → x ∈ vectors)
    (comb : Combination E w scalars basis alphabet code coeffGraph)
    (fold : WordFold E w alphabet foldOp vectors z code result) :
    letI := fieldStructure E ZFUniverse.models_ZF field
    letI := groupStructure E ZFUniverse.models_ZF space
    letI := moduleStructure E ZFUniverse.models_ZF field space
    ∃ (n : ℕ) (vectorGraph : ZFSet.{0})
      (coeffMap : Realize E ![coeffGraph, ZFSet.mk (PSet.ofNat n), scalars] (mapsTo 0 1 2))
      (vectorInj : Realize E ![vectorGraph, ZFSet.mk (PSet.ofNat n), basis] (injection 0 1 2)),
      let vectorMap := ((realize_injection E ![vectorGraph, ZFSet.mk (PSet.ofNat n), basis] 0 1 2).mp vectorInj).1
      let terms : Fin n → V E (vectors := vectors) := fun i =>
        ⟨(decodeFiniteGraph vectorGraph basis n vectorMap i).val,
          basisSub _ (decodeFiniteGraph vectorGraph basis n vectorMap i).property⟩
      Function.Injective (decodeFiniteGraph vectorGraph basis n vectorMap) ∧
      result = (∑ i, decodeFiniteGraph coeffGraph scalars n coeffMap i • terms i).val := by
  let _ := fieldStructure E ZFUniverse.models_ZF field
  let _ := groupStructure E ZFUniverse.models_ZF space
  let _ := moduleStructure E ZFUniverse.models_ZF field space
  obtain ⟨n, vectorGraph, wordGraph, coeffMap, vectorInj, wordMap, codePair, inj, components⟩ :=
    combination_decoded setup hw comb
  obtain ⟨m, otherWord, otherMap, otherPair, resultEq⟩ :=
    combinationFold_decoded field space setup hw fold
  obtain ⟨lengthEq, wordEq⟩ := orderedPair_injective E otherPair codePair
  have mn : m = n := numeral_injective lengthEq
  subst m
  subst otherWord
  let vectorMap := ((realize_injection E ![vectorGraph, ZFSet.mk (PSet.ofNat n), basis] 0 1 2).mp vectorInj).1
  let terms : Fin n → V E (vectors := vectors) := fun i =>
    ⟨(decodeFiniteGraph vectorGraph basis n vectorMap i).val,
      basisSub _ (decodeFiniteGraph vectorGraph basis n vectorMap i).property⟩
  have updateEq : (fun state i =>
      state + letterScalar setup (decodeFiniteGraph wordGraph alphabet n otherMap i) •
        letterVector setup (decodeFiniteGraph wordGraph alphabet n otherMap i)) =
      (fun state i => state + decodeFiniteGraph coeffGraph scalars n coeffMap i • terms i) := by
    funext state i
    have h := components i
    have vec : letterVector setup (decodeFiniteGraph wordGraph alphabet n otherMap i) = terms i :=
      Subtype.ext h.2
    rw [h.1, vec]
  rw [updateEq, finite_foldl_add_eq_sum] at resultEq
  exact ⟨n, vectorGraph, coeffMap, vectorInj, inj, resultEq⟩


end OAI.PartitionConsistency.InternalConcreteCombinationBridge
#print axioms OAI.PartitionConsistency.InternalConcreteCombinationBridge.combinationUpdate_spec

#print axioms OAI.PartitionConsistency.InternalConcreteCombinationBridge.combinationUpdate_letterOf

#print axioms OAI.PartitionConsistency.InternalConcreteCombinationBridge.combinationFold_decoded

#print axioms OAI.PartitionConsistency.InternalConcreteCombinationBridge.combinationFold_encoded

#print axioms OAI.PartitionConsistency.InternalConcreteCombinationBridge.combination_encoded

#print axioms OAI.PartitionConsistency.InternalConcreteCombinationBridge.combination_and_fold_encoded

#print axioms OAI.PartitionConsistency.InternalConcreteCombinationBridge.combination_and_sum_encoded

#print axioms OAI.PartitionConsistency.InternalConcreteCombinationBridge.combination_decoded

#print axioms OAI.PartitionConsistency.InternalConcreteCombinationBridge.combination_and_sum_decoded
