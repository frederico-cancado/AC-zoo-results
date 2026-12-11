import InternalQuotientModuleLaws
import InternalCommutativeMedial
import InternalPointwiseInverses

/-! Coset relations for internal vector subspaces. -/

namespace OAI.PartitionConsistency.InternalSubspaceCosets

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionVectorSpace InternalCommutativeMedial
open InternalDefinableQuotient InternalQuotientModuleLaws InternalPointwiseInverses

variable {M : Type*} (E : M → M → Prop)

/-- Closure data for a subspace, stated only using internal operation graphs. -/
structure SubspaceClosure (scalars vectors add zero action subspace : M) : Prop where
  subset : ∀ x, E x subspace → E x vectors
  zeroIn : E zero subspace
  addClosed : ∀ x y z, E x subspace → E y subspace → StepValue E add x y z → E z subspace
  inverseClosed : ∀ x, E x subspace → ∃ y, E y subspace ∧ StepValue E add x y zero ∧ StepValue E add y x zero
  scaleClosed : ∀ scalar x y, E scalar scalars → E x subspace → StepValue E action scalar x y → E y subspace

def CosetRelated (add subspace x y : M) : Prop :=
  ∃ k, E k subspace ∧ StepValue E add x k y

/-- The coset relation of an internal additive subgroup is an equivalence
relation. -/
theorem coset_relation_laws (model : Models E ZF)
    {scalars vectors square add zero action subspace : M}
    (group : GroupTable E vectors square add zero)
    (sub : SubspaceClosure E scalars vectors add zero action subspace) :
    (∀ x, E x vectors → CosetRelated E add subspace x x) ∧
    (∀ x y, E x vectors → E y vectors → CosetRelated E add subspace x y → CosetRelated E add subspace y x) ∧
    ∀ x y z, E x vectors → E y vectors → E z vectors →
      CosetRelated E add subspace x y → CosetRelated E add subspace y z → CosetRelated E add subspace x z := by
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp group.2.1)
  refine ⟨fun x hx => ⟨zero, sub.zeroIn, (group.2.2.2.2.1 x hx).2⟩, ?_, ?_⟩
  · intro x y hx hy h
    obtain ⟨k, hk, xk⟩ := h
    have kIn := sub.subset k hk
    obtain ⟨neg, negIn, kNeg, _⟩ := sub.inverseClosed k hk
    have negV := sub.subset neg negIn
    obtain ⟨out, ⟨_, yNeg⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hy negV
    have same := group.2.2.2.1 x k neg y zero out x hx kIn negV xk kNeg yNeg
      (group.2.2.2.2.1 x hx).2
    exact ⟨neg, negIn, same ▸ yNeg⟩
  · intro x y z hx hy _ hxy hyz
    obtain ⟨k, hk, xk⟩ := hxy
    obtain ⟨l, hl, yl⟩ := hyz
    have kIn := sub.subset k hk
    have lIn := sub.subset l hl
    obtain ⟨kl, ⟨klIn, klStep⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 kIn lIn
    obtain ⟨out, ⟨_, outStep⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hx klIn
    have same := group.2.2.2.1 x k l y kl z out hx kIn lIn xk klStep yl outStep
    exact ⟨kl, sub.addClosed k l kl hk hl klStep, same.symm ▸ outStep⟩

/-- Addition respects the coset relation in an internal commutative group. -/
theorem coset_add_congruent (model : Models E ZF)
    {scalars vectors square add zero action subspace x x' y y' z z' : M}
    (group : GroupTable E vectors square add zero)
    (comm : ∀ a b ab ba, E a vectors → E b vectors → StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (hx : E x vectors) (_hx' : E x' vectors) (hy : E y vectors) (_hy' : E y' vectors)
    (hxx : CosetRelated E add subspace x x') (hyy : CosetRelated E add subspace y y')
    (sum : StepValue E add x y z) (sum' : StepValue E add x' y' z') : CosetRelated E add subspace z z' := by
  obtain ⟨k, hk, xk⟩ := hxx
  obtain ⟨l, hl, yl⟩ := hyy
  have kIn := sub.subset k hk
  have lIn := sub.subset l hl
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp group.2.1)
  obtain ⟨kl, ⟨klIn, klStep⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 kIn lIn
  have zIn : E z vectors := by
    obtain ⟨pair, ordered, edge⟩ := sum
    have pairIn := ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp cart pair).mpr ⟨x, y, hx, hy, ordered⟩
    exact ((realize_mapsTo E ![add, square, vectors] 0 1 2).mp group.2.2.1).2 pair z pairIn edge
  obtain ⟨out, ⟨_, outStep⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 zIn klIn
  have same := commutative_medial E model group comm hx kIn hy lIn xk yl sum klStep sum' outStep
  exact ⟨kl, sub.addClosed k l kl hk hl klStep, same ▸ outStep⟩

/-- Scalar action respects the coset relation for an internal subspace. -/
theorem coset_action_congruent (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action subspace scalar x x' z z' : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (hs : E scalar scalars) (hx : E x vectors) (_hx' : E x' vectors)
    (hxx : CosetRelated E add subspace x x')
    (act : StepValue E action scalar x z) (act' : StepValue E action scalar x' z') :
    CosetRelated E add subspace z z' := by
  obtain ⟨k, hk, xk⟩ := hxx
  have kIn := sub.subset k hk
  have actionInfo := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  have actionOutput (a v result : M) (ha : E a scalars) (hv : E v vectors) (step : StepValue E action a v result) : E result vectors := by
    obtain ⟨pair, ordered, edge⟩ := step
    have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
      ⟨a, v, ha, hv, ordered⟩
    exact actionInfo.2 pair result pairIn edge
  obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar k
  have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
    ⟨scalar, k, hs, kIn, ordered⟩
  obtain ⟨scaled, scaledEdge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 pair pairIn
  have scaledIn := actionInfo.2 pair scaled pairIn scaledEdge
  have scaleK : StepValue E action scalar k scaled := ⟨pair, ordered, scaledEdge⟩
  have zIn := actionOutput scalar x z hs hx act
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨out, ⟨_, sum⟩, _⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1 zIn scaledIn
  have same := space.vectorDistrib scalar x k x' z scaled z' out hs hx kIn xk act scaleK act' sum
  exact ⟨scaled, sub.scaleClosed scalar k scaled hs hk scaleK, same ▸ sum⟩

/-- A vector is related to zero exactly when it belongs to the subspace. -/
theorem coset_related_zero_iff {scalars vectors square add zero action subspace x : M}
    (group : GroupTable E vectors square add zero)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (hx : E x vectors) : CosetRelated E add subspace x zero ↔ E x subspace := by
  constructor
  · rintro ⟨k, hk, xk⟩
    obtain ⟨inv, invIn, kInv, _⟩ := sub.inverseClosed k hk
    have equal := scalar_inverse_unique E group (sub.subset k hk) (sub.subset inv invIn) hx kInv xk
    exact equal ▸ invIn
  · intro xIn
    obtain ⟨inv, invIn, xInv, _⟩ := sub.inverseClosed x xIn
    exact ⟨inv, invIn, xInv⟩

#print axioms coset_related_zero_iff

private def cosetPair : Formula 3 := .ex (.ex ((orderedPair 2 3 4).conj
  (.ex ((mem 5 1).conj (stepValue 0 3 5 4)))))

private theorem realize_cosetPair (add subspace pair : M) :
    Realize E (Fin.snoc ![add, subspace] pair) cosetPair ↔ ∃ x y,
      OrderedPairSpec E pair x y ∧ CosetRelated E add subspace x y := by
  simp [cosetPair, CosetRelated, Realize, realize_orderedPair, realize_stepValue]

/-- Separation collects the coset relation as an internal graph. -/
theorem exists_cosetRelation (model : Models E ZF) {vectors square add subspace : M}
    (cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2)) :
    ∃ relation, ∀ x y, EdgeSpec E relation x y ↔
      E x vectors ∧ E y vectors ∧ CosetRelated E add subspace x y := by
  obtain ⟨relation, spec⟩ := (realize_separation E cosetPair).mp
    (model _ (IsZFAxiom.separation cosetPair)) ![add, subspace] square
  refine ⟨relation, fun x y => ?_⟩
  constructor
  · rintro ⟨pair, member, ordered⟩
    obtain ⟨inSquare, rel⟩ := (spec pair).mp member
    obtain ⟨x', y', hx, hy, ordered'⟩ :=
      ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp cart pair).mp inSquare
    obtain ⟨eqX, eqY⟩ := orderedPair_injective E ordered' ordered
    subst x'; subst y'
    obtain ⟨x', y', ordered', coset⟩ := (realize_cosetPair E add subspace pair).mp rel
    obtain ⟨eqX, eqY⟩ := orderedPair_injective E ordered' ordered
    subst x'; subst y'
    exact ⟨hx, hy, coset⟩
  · rintro ⟨hx, hy, coset⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model x y
    have inSquare := ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp cart pair).mpr
      ⟨x, y, hx, hy, ordered⟩
    exact ⟨pair, (spec pair).mpr ⟨inSquare, (realize_cosetPair E add subspace pair).mpr ⟨x, y, ordered, coset⟩⟩, ordered⟩

/-- Quotienting an internal vector-space table by a closed subspace gives an
internal vector-space table whose projection identifies precisely the cosets. -/
theorem exists_subspaceQuotientVectorSpace (model : Models E ZF)
    {scalars scalarAdd scalarMul scalarZero one vectors square add zero product action subspace : M}
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (oneIn : E one scalars)
    (sub : SubspaceClosure E scalars vectors add zero action subspace) :
    ∃ quotient projection quotientSquare quotientAdd quotientZero quotientProduct quotientAction,
      Realize E ![projection, vectors, quotient] (surjection 0 1 2) ∧
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one quotient quotientSquare quotientAdd quotientZero quotientProduct quotientAction ∧
      EdgeSpec E projection zero quotientZero ∧
      (∀ x cx, E x vectors → EdgeSpec E projection x cx → (cx = quotientZero ↔ E x subspace)) ∧
      (∀ x y cx cy, E x vectors → E y vectors → EdgeSpec E projection x cx → EdgeSpec E projection y cy →
        (cx = cy ↔ CosetRelated E add subspace x y)) ∧
      (∀ x y z cx cy cz, E x vectors → E y vectors → EdgeSpec E projection x cx → EdgeSpec E projection y cy →
        EdgeSpec E projection z cz → StepValue E add x y z → StepValue E quotientAdd cx cy cz) ∧
      ∀ scalar x z cx cz, E scalar scalars → E x vectors → EdgeSpec E projection x cx → EdgeSpec E projection z cz →
        StepValue E action scalar x z → StepValue E quotientAction scalar cx cz := by
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨relation, rel⟩ := exists_cosetRelation E model cart (add := add) (subspace := subspace)
  obtain ⟨refl, symm, trans⟩ := coset_relation_laws E model space.additiveGroup sub
  have equiv : EquivalenceOn E relation vectors := by
    refine ⟨fun x hx => (rel x x).mpr ⟨hx, hx, refl x hx⟩, ?_, ?_⟩
    · intro x y hx hy edge
      exact (rel y x).mpr ⟨hy, hx, symm x y hx hy ((rel x y).mp edge).2.2⟩
    · intro x y z hx hy hz xy yz
      exact (rel x z).mpr ⟨hx, hz, trans x y z hx hy hz ((rel x y).mp xy).2.2 ((rel y z).mp yz).2.2⟩
  obtain ⟨quotient, projection, surj, _, sameClass⟩ := exists_quotientByEquivalence E model equiv
  have pm := (realize_mapsTo E ![projection, vectors, quotient] 0 1 2).mp
    ((realize_surjection E ![projection, vectors, quotient] 0 1 2).mp surj).1
  have classes (x y cx cy : M) (hx : E x vectors) (hy : E y vectors)
      (px : EdgeSpec E projection x cx) (py : EdgeSpec E projection y cy) :
      cx = cy ↔ CosetRelated E add subspace x y :=
    (sameClass x y cx cy hx hy px py).trans ⟨fun h => ((rel x y).mp h).2.2, fun h => (rel x y).mpr ⟨hx, hy, h⟩⟩
  have addCongruent : ∀ x x' y y' z z' a b c c', E x vectors → E x' vectors → E y vectors → E y' vectors →
      EdgeSpec E projection x a → EdgeSpec E projection x' a → EdgeSpec E projection y b → EdgeSpec E projection y' b →
      StepValue E add x y z → StepValue E add x' y' z' → EdgeSpec E projection z c → EdgeSpec E projection z' c' → c = c' := by
    intro x x' y y' z z' a b c c' hx hx' hy hy' px px' py py' step step' pz pz'
    have hxx := (classes x x' a a hx hx' px px').mp rfl
    have hyy := (classes y y' b b hy hy' py py').mp rfl
    have hz := edge_mem_domain E pm.1 pz
    have hz' := edge_mem_domain E pm.1 pz'
    exact (classes z z' c c' hz hz' pz pz').mpr
      (coset_add_congruent E model space.additiveGroup space.addComm sub hx hx' hy hy' hxx hyy step step')
  have actionCongruent : ∀ scalar x x' z z' cls c c', E scalar scalars → E x vectors → E x' vectors →
      EdgeSpec E projection x cls → EdgeSpec E projection x' cls → StepValue E action scalar x z →
      StepValue E action scalar x' z' → EdgeSpec E projection z c → EdgeSpec E projection z' c' → c = c' := by
    intro scalar x x' z z' cls c c' hs hx hx' px px' step step' pz pz'
    have hxx := (classes x x' cls cls hx hx' px px').mp rfl
    have hz := edge_mem_domain E pm.1 pz
    have hz' := edge_mem_domain E pm.1 pz'
    exact (classes z z' c c' hz hz' pz pz').mpr (coset_action_congruent E model space sub hs hx hx' hxx step step')
  obtain ⟨qSquare, qAdd, qZero, qProduct, qAction, qSpace, zeroEdge, addPreserves, actionPreserves⟩ :=
    exists_quotientVectorSpace_of_compatibleSurjection E model space oneIn surj addCongruent actionCongruent
  have zeroClass (x cx : M) (hx : E x vectors) (px : EdgeSpec E projection x cx) :
      cx = qZero ↔ E x subspace :=
    (classes x zero cx qZero hx space.additiveGroup.1 px zeroEdge).trans
      (coset_related_zero_iff E space.additiveGroup sub hx)
  exact ⟨quotient, projection, qSquare, qAdd, qZero, qProduct, qAction, surj, qSpace, zeroEdge,
    zeroClass, classes, addPreserves, actionPreserves⟩

#print axioms exists_subspaceQuotientVectorSpace

#print axioms coset_action_congruent

#print axioms coset_relation_laws
#print axioms coset_add_congruent

end OAI.PartitionConsistency.InternalSubspaceCosets
