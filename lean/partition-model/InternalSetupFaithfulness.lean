import InternalFixedFieldBasis
import InternalWordOperations

/-!
# Canonical finite-combination setup

The encoded basis principle quantifies over auxiliary alphabet and fold
tables. This file shows that these tables are uniquely determined by the
vector-space operations and always exist for a valid vector-space table.
Thus the auxiliary quantifiers do not weaken or strengthen the basis claim.
-/

namespace OAI.PartitionConsistency.InternalSetupFaithfulness

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
  InternalWordFold InternalWordOperations InternalWordInduction InternalLinearBasis InternalFixedFieldBasis
  InternalAntichains InternalFunctionVectorSpace InternalAlgebraFormulas

variable {M : Type*} (E : M → M → Prop)

/-- The auxiliary alphabet, fold domain and fold operation are uniquely
determined by the scalar action and vector addition. -/
theorem combinationSetup_unique (model : Models E ZF)
    {scalars vectors add action alphabet product eval alphabet' product' eval' : M}
    (h : CombinationSetup E scalars vectors add action alphabet product eval)
    (h' : CombinationSetup E scalars vectors add action alphabet' product' eval') :
    alphabet = alphabet' ∧ product = product' ∧ eval = eval' := by
  have alphaEq : alphabet = alphabet' := model_extensionality E model fun p =>
    (((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp h.1) p).trans
      (((realize_cartesian E ![alphabet', scalars, vectors] 0 1 2).mp h'.1) p).symm
  subst alphabet'
  have productEq : product = product' := model_extensionality E model fun p =>
    (((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp h.2.1) p).trans
      (((realize_cartesian E ![product', vectors, alphabet] 0 1 2).mp h'.2.1) p).symm
  subst product'
  have graph : Realize E ![eval, product] (functionOn 0 1) :=
    ((realize_mapsTo E ![eval, product, vectors] 0 1 2).mp h.2.2.1).1
  have graph' : Realize E ![eval', product] (functionOn 0 1) :=
    ((realize_mapsTo E ![eval', product, vectors] 0 1 2).mp h'.2.2.1).1
  have edgeStep (op : M) (opGraph : Realize E ![op, product] (functionOn 0 1))
      (pair result : M) :
      EdgeSpec E op pair result ↔ ∃ state letter, OrderedPairSpec E pair state letter ∧
        StepValue E op state letter result := by
    constructor
    · intro edge
      have hp : E pair product := edge_mem_domain E opGraph edge
      obtain ⟨state, letter, _, _, ordered⟩ :=
        ((realize_cartesian E ![product, vectors, alphabet] 0 1 2).mp h.2.1 pair).mp hp
      exact ⟨state, letter, ordered, pair, ordered, edge⟩
    · rintro ⟨state, letter, ordered, pair', ordered', edge⟩
      have eq := orderedPair_unique E model ordered' ordered
      exact eq ▸ edge
  have evalEq : eval = eval' := functionGraph_ext E model graph graph' (fun pair result => by
    rw [edgeStep eval graph, edgeStep eval' graph']
    apply exists_congr
    intro state
    apply exists_congr
    intro letter
    exact and_congr_right fun _ => (h.2.2.2 state letter result).trans
      (h'.2.2.2 state letter result).symm)
  exact ⟨rfl, rfl, evalEq⟩

/-- For a fixed vector-space table, using any valid combination setup gives
the same basis predicate. -/
theorem basisSpec_iff_of_combinationSetups (model : Models E ZF)
    {w scalars vectors basis scalarZero vectorZero add action
      alphabet product eval alphabet' product' eval' : M}
    (h : CombinationSetup E scalars vectors add action alphabet product eval)
    (h' : CombinationSetup E scalars vectors add action alphabet' product' eval') :
    BasisSpec E w scalars vectors basis scalarZero vectorZero alphabet eval ↔
      BasisSpec E w scalars vectors basis scalarZero vectorZero alphabet' eval' := by
  obtain ⟨rfl, _, rfl⟩ := combinationSetup_unique E model h h'
  rfl

/-- The quantified encoded basis hypothesis is equivalent to the assertion
that every space has a basis using one valid finite-combination setup.
In particular, the setup quantifiers cannot make the hypothesis vacuous. -/
theorem basesForField_iff_exists_setup_basis (model : Models E ZF)
    {scalars scalarSquare add mul zero one : M} :
    BasesForField E scalars scalarSquare add mul zero one ↔
      ∀ vectors square addOp z product action w,
        Realize E ![w] (omega 0) →
        VectorSpaceTable E scalars add mul zero one vectors square addOp z product action →
        ∃ alphabet foldProduct foldOp basis,
          CombinationSetup E scalars vectors addOp action alphabet foldProduct foldOp ∧
          BasisSpec E w scalars vectors basis zero z alphabet foldOp := by
  constructor
  · intro bases vectors square addOp z product action w omegaSpec space
    have addCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
      (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
        ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
    obtain ⟨alphabet, foldProduct, foldOp, setup⟩ :=
      exists_combinationSetup E model space.productCart space.actionMap addCart
        space.additiveGroup.2.2.1
    obtain ⟨basis, hb⟩ :=
      bases vectors square addOp z product action alphabet foldProduct foldOp w omegaSpec space setup
    exact ⟨alphabet, foldProduct, foldOp, basis, setup, hb⟩
  · intro hypothesis vectors square addOp z product action alphabet foldProduct foldOp w
      omegaSpec space setup
    obtain ⟨alphabet', foldProduct', foldOp', basis, setup', hb⟩ :=
      hypothesis vectors square addOp z product action w omegaSpec space
    exact ⟨basis, (basisSpec_iff_of_combinationSetups E model setup setup').mpr hb⟩

end OAI.PartitionConsistency.InternalSetupFaithfulness
