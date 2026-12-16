module

public import ACZoo.Part01
public import ACZoo.Part02
public import ACZoo.Part03
public import ACZoo.Part05
public import ACZoo.Part06
public import ACZoo.Part07
public import ACZoo.Part08
public import ACZoo.Part09

@[expose] public section

/- InternalBasisSupportMap · Frederico Cançado, CC BY 4.0. -/
section

/-! Canonical finite supports of all vectors relative to an internal basis. -/

namespace OAI.PartitionConsistency.InternalBasisSupportMap

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalBasisCoordinates InternalBasisCoordinateUniqueness InternalVectorSupports

variable {M : Type*} (E : M → M → Prop)

/-- A basis determines one internal graph sending each vector to its
finite set of nonzero coordinates. Nonzero vectors have nonempty support. -/
theorem exists_basisSupportMap (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval) :
    ∃ coefficientMap supports, Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
      Realize E ![supports, vectors] (functionOn 0 1) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      (∀ vector support, EdgeSpec E supports vector support ↔ E vector vectors ∧ ∃ graph,
        EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph support) ∧
      (∀ vector support, EdgeSpec E supports vector support → Realize E ![support] finiteFormula) ∧
      (∀ vector support, EdgeSpec E supports vector support → vector ≠ zero → ∃ b, E b support) := by
  obtain ⟨coeffMap, coeffOn, coeffSpec, properties⟩ :=
    exists_basisCoefficientMap E model omegaSpec field space setup basisSpec
  obtain ⟨supports, supportOn, supportEdges⟩ :=
    exists_vectorSupportGraph E model (domain := basis) (zero := scalarZero) coeffOn
  refine ⟨coeffMap, supports, coeffOn, supportOn, coeffSpec, supportEdges, ?_, ?_⟩
  · intro vector support edge
    obtain ⟨_, graph, graphEdge, supportSpec⟩ := (supportEdges vector support).mp edge
    obtain ⟨_, canonical, finite, canonicalSpec⟩ := properties vector graph graphEdge
    have same := model_extensionality E model fun b => (supportSpec b).trans (canonicalSpec b).symm
    exact same.symm ▸ finite
  · intro vector support edge nonzero
    obtain ⟨vectorIn, graph, graphEdge, supportSpec⟩ := (supportEdges vector support).mp edge
    obtain ⟨b, coordinate, value, otherMap, bIn, _, coordinateEdge, valueNe, otherSpec, coordinateSpec⟩ :=
      nonzero_has_nonzero_basisCoordinate E model omegaSpec field space setup basisSpec vectorIn nonzero
    obtain ⟨_, otherGraph, otherEdge, valueEdge⟩ := (coordinateSpec vector value).mp coordinateEdge
    obtain ⟨code, graphCode, fold⟩ := ((coeffSpec vector graph).mp graphEdge).2
    obtain ⟨otherCode, otherGraphCode, otherFold⟩ := ((otherSpec vector otherGraph).mp otherEdge).2
    have same := basisCombinationGraph_unique E model omegaSpec field space setup basisSpec graphCode otherGraphCode fold otherFold
    subst otherGraph
    exact ⟨b, (supportSpec b).mpr ⟨bIn, value, valueEdge, valueNe⟩⟩



end OAI.PartitionConsistency.InternalBasisSupportMap

end

/- InternalBasisTransitionFamily · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite basis-coordinate transitions for an internal family of operators. -/

namespace OAI.PartitionConsistency.InternalBasisTransitionFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalWordFold InternalWordInduction InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates InternalFunctionVectorSpace InternalBasisSupportMap

variable {M : Type*} (E : M → M → Prop)

def transitionValue : Formula 4 :=
  .ex (.ex (.ex (.ex ((orderedPair 2 4 5).conj
    ((edge 0 4 6).conj ((edge 6 5 7).conj (edge 1 7 3)))))))

private theorem realize_transitionValue (family supports pair support : M) :
    Realize E (Fin.snoc (Fin.snoc ![family, supports] pair) support) transitionValue ↔
      ∃ index basisVector operator vector, OrderedPairSpec E pair index basisVector ∧
        EdgeSpec E family index operator ∧ EdgeSpec E operator basisVector vector ∧ EdgeSpec E supports vector support := by
  simp [transitionValue, Realize, realize_orderedPair, realize_edge]

/-- Every operator in an internal family determines, simultaneously, finite
basis-coordinate transitions for each basis element. -/
theorem exists_basisTransitionFamily (model : Models E ZF)
    {vectors basis scalarZero coefficientMap supports indices family : M}
    (basisSub : ∀ b, E b basis → E b vectors)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (operatorMap : ∀ i op, EdgeSpec E family i op → Realize E ![op, vectors, vectors] (mapsTo 0 1 2))
    (supportOn : Realize E ![supports, vectors] (functionOn 0 1))
    (supportEdges : ∀ vector support, EdgeSpec E supports vector support ↔ E vector vectors ∧ ∃ graph,
      EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph support)
    (supportFinite : ∀ vector support, EdgeSpec E supports vector support → Realize E ![support] finiteFormula) :
    ∃ product transitions, Realize E ![product, indices, basis] (cartesian 0 1 2) ∧
      Realize E ![transitions, product] (functionOn 0 1) ∧
      (∀ pair support, EdgeSpec E transitions pair support ↔ E pair product ∧ ∃ i b op vector,
        OrderedPairSpec E pair i b ∧ EdgeSpec E family i op ∧ EdgeSpec E op b vector ∧ EdgeSpec E supports vector support) ∧
      ∀ pair support, EdgeSpec E transitions pair support →
        Realize E ![support] finiteFormula ∧ ∀ c, E c support → E c basis := by
  obtain ⟨product, cart⟩ := exists_cartesian E model indices basis
  have total (pair : M) (hp : E pair product) : ∃! support,
      Realize E (Fin.snoc (Fin.snoc ![family, supports] pair) support) transitionValue := by
    obtain ⟨i, b, hi, hb, pairSpec⟩ := ((realize_cartesian E ![product, indices, basis] 0 1 2).mp cart pair).mp hp
    obtain ⟨op, opEdge, opUnique⟩ := ((realize_functionOn E ![family, indices] 0 1).mp familyOn).2 i hi
    have opInfo := (realize_mapsTo E ![op, vectors, vectors] 0 1 2).mp (operatorMap i op opEdge)
    obtain ⟨vector, vectorEdge, vectorUnique⟩ := ((realize_functionOn E ![op, vectors] 0 1).mp opInfo.1).2 b (basisSub b hb)
    have vectorIn := opInfo.2 b vector (basisSub b hb) vectorEdge
    obtain ⟨support, supportEdge, supportUnique⟩ := ((realize_functionOn E ![supports, vectors] 0 1).mp supportOn).2 vector vectorIn
    refine ⟨support, (realize_transitionValue E family supports pair support).mpr ⟨i, b, op, vector, pairSpec, opEdge, vectorEdge, supportEdge⟩, ?_⟩
    intro other h
    obtain ⟨j, c, op', vector', pair', opEdge', vectorEdge', supportEdge'⟩ :=
      (realize_transitionValue E family supports pair other).mp h
    obtain ⟨ei, eb⟩ := orderedPair_injective E pair' pairSpec
    subst j
    subst c
    have eo := opUnique op' opEdge'
    subst op'
    have ev := vectorUnique vector' vectorEdge'
    subst vector'
    exact supportUnique other supportEdge'
  obtain ⟨transitions, on, edgesRaw⟩ := exists_functionGraph E model transitionValue ![family, supports] product total
  have edges (pair support : M) : EdgeSpec E transitions pair support ↔ E pair product ∧ ∃ i b op vector,
      OrderedPairSpec E pair i b ∧ EdgeSpec E family i op ∧ EdgeSpec E op b vector ∧ EdgeSpec E supports vector support :=
    (realize_edge E ![transitions, pair, support] 0 1 2).symm.trans
      ((edgesRaw pair support).trans (and_congr_right fun _ => realize_transitionValue E family supports pair support))
  refine ⟨product, transitions, cart, on, edges, ?_⟩
  intro pair support edge
  obtain ⟨_, i, b, op, vector, _, _, _, supportEdge⟩ := (edges pair support).mp edge
  obtain ⟨_, graph, _, spec⟩ := (supportEdges vector support).mp supportEdge
  exact ⟨supportFinite vector support supportEdge, fun c hc => ((spec c).mp hc).1⟩

/-- Construct the finite transition family directly from an internal basis. -/
theorem exists_basisTransitions (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (operatorMap : ∀ i op, EdgeSpec E family i op → Realize E ![op, vectors, vectors] (mapsTo 0 1 2)) :
    ∃ coefficientMap supports pairSpace transitions,
      Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
      Realize E ![supports, vectors] (functionOn 0 1) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      (∀ vector support, EdgeSpec E supports vector support ↔ E vector vectors ∧ ∃ graph,
        EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph support) ∧
      Realize E ![pairSpace, indices, basis] (cartesian 0 1 2) ∧
      Realize E ![transitions, pairSpace] (functionOn 0 1) ∧
      (∀ pair support, EdgeSpec E transitions pair support ↔ E pair pairSpace ∧ ∃ i b op vector,
        OrderedPairSpec E pair i b ∧ EdgeSpec E family i op ∧ EdgeSpec E op b vector ∧ EdgeSpec E supports vector support) ∧
      ∀ pair support, EdgeSpec E transitions pair support →
        Realize E ![support] finiteFormula ∧ ∀ c, E c support → E c basis := by
  obtain ⟨coefficientMap, supports, coeffOn, supportOn, coeffEdges, supportEdges, finite, _⟩ :=
    exists_basisSupportMap E model omegaSpec field space setup basisSpec
  obtain ⟨pairSpace, transitions, cart, transitionOn, transitionEdges, transitionFinite⟩ :=
    exists_basisTransitionFamily E model basisSpec.1 familyOn operatorMap supportOn supportEdges finite
  exact ⟨coefficientMap, supports, pairSpace, transitions, coeffOn, supportOn, coeffEdges, supportEdges,
    cart, transitionOn, transitionEdges, transitionFinite⟩




end OAI.PartitionConsistency.InternalBasisTransitionFamily

end

/- InternalFiniteFamilyUnion · Frederico Cançado, CC BY 4.0. -/
section

/-! A union indexed by an internal finite family of internal finite sets is
finite. The induction takes place over the model's own omega. -/

namespace OAI.PartitionConsistency.InternalFiniteFamilyUnion

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteRanges InternalFiniteUnions InternalOmegaInduction InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def familyUnion {n : ℕ} (family domain union : Fin n) : Formula n :=
  rename ![family, domain, union] (.all ((mem 3 2).iff
    (.ex (.ex ((mem 4 1).conj ((edge 0 4 5).conj (mem 3 5)))))) : Formula 3)

theorem realize_familyUnion {n : ℕ} (v : Fin n → M) (family domain union : Fin n) :
    Realize E v (familyUnion family domain union) ↔
      ∀ x, E x (v union) ↔ ∃ i block, E i (v domain) ∧ EdgeSpec E (v family) i block ∧ E x block := by
  simp [familyUnion, Realize, realize_edge, iff_def, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def finiteFamilyUnion : Formula 1 :=
  let finiteMembers : Formula 2 := .all (.all ((mem 2 0).imp ((edge 1 2 3).imp (finiteSet 3))))
  .all ((functionOn 1 0).imp (finiteMembers.imp (.all ((familyUnion 1 0 2).imp (finiteSet 2)))))

theorem realize_finiteFamilyUnion (n : M) : Realize E (Fin.snoc Fin.elim0 n) finiteFamilyUnion ↔
    ∀ family, Realize E ![family, n] (functionOn 0 1) →
      (∀ i block, E i n → EdgeSpec E family i block → Realize E ![block] finiteFormula) →
      ∀ union, (∀ x, E x union ↔ ∃ i block, E i n ∧ EdgeSpec E family i block ∧ E x block) →
        Realize E ![union] finiteFormula := by
  simp [finiteFamilyUnion, Realize, realize_functionOn, realize_edge, realize_finiteSet, realize_familyUnion,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- Internal finite ordinal-indexed unions preserve finiteness. -/
theorem finite_union_of_omega_family (model : Models E ZF) {w n family union : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (graph : Realize E ![family, n] (functionOn 0 1))
    (membersFinite : ∀ i block, E i n → EdgeSpec E family i block → Realize E ![block] finiteFormula)
    (unionSpec : ∀ x, E x union ↔ ∃ i block, E i n ∧ EdgeSpec E family i block ∧ E x block) :
    Realize E ![union] finiteFormula := by
  have claim := omega_induction E model omegaSpec finiteFamilyUnion Fin.elim0 (by
    intro z _ empty
    apply (realize_finiteFamilyUnion E z).mpr
    intro f _ _ u spec
    obtain ⟨e, he⟩ := model emptySet IsZFAxiom.emptySet
    have emptyE := (realize_empty E _ 0).mp he
    have same : u = e := model_extensionality E model fun x =>
      ⟨fun hx => by obtain ⟨i, _, hi, _, _⟩ := (spec x).mp hx; exact (empty i hi).elim,
       fun hx => (emptyE x hx).elim⟩
    exact same.symm ▸ empty_is_finite E model emptyE) (by
    intro i j _ _ succ ih
    apply (realize_finiteFamilyUnion E j).mpr
    intro f fGraph finiteMembers u spec
    obtain ⟨g, last, graphG, rangeEq⟩ := exists_succRangeRestriction E model fGraph succ
    obtain ⟨range, rangeSpec⟩ := exists_image E model graphG (fun _ h => h)
    obtain ⟨oldUnion, oldSpec⟩ := exists_union E model range
    have oldMeaning (x : M) : E x oldUnion ↔ ∃ k block, E k i ∧ EdgeSpec E g k block ∧ E x block := by
      rw [oldSpec x]
      constructor
      · rintro ⟨block, blockIn, xIn⟩
        obtain ⟨k, hk, edge⟩ := (rangeSpec block).mp blockIn
        exact ⟨k, block, hk, edge, xIn⟩
      · rintro ⟨k, block, hk, edge, xIn⟩
        exact ⟨block, (rangeSpec block).mpr ⟨k, hk, edge⟩, xIn⟩
    have finiteOldMembers (k block : M) (hk : E k i) (edge : EdgeSpec E g k block) :
        Realize E ![block] finiteFormula := by
      have inOriginal := (rangeEq block).mpr (.inl ⟨k, hk, edge⟩)
      obtain ⟨index, indexIn, originalEdge⟩ := inOriginal
      exact finiteMembers index block indexIn originalEdge
    have oldFinite := (realize_finiteFamilyUnion E i).mp ih g graphG finiteOldMembers oldUnion oldMeaning
    have lastFinite : Realize E ![last] finiteFormula := by
      have inOriginal := (rangeEq last).mpr (.inr rfl)
      obtain ⟨index, indexIn, originalEdge⟩ := inOriginal
      exact finiteMembers index last indexIn originalEdge
    have finalSpec (x : M) : E x u ↔ E x oldUnion ∨ E x last := by
      rw [spec x, oldMeaning x]
      constructor
      · rintro ⟨k, block, hk, edge, member⟩
        rcases (rangeEq block).mp ⟨k, hk, edge⟩ with ⟨k', hk', edge'⟩ | eq
        · exact .inl ⟨k', block, hk', edge', member⟩
        · exact .inr (eq ▸ member)
      · rintro (⟨k, block, hk, edge, member⟩ | member)
        · obtain ⟨k', hk', edge'⟩ := (rangeEq block).mpr (.inl ⟨k, hk, edge⟩)
          exact ⟨k', block, hk', edge', member⟩
        · obtain ⟨k', hk', edge'⟩ := (rangeEq last).mpr (.inr rfl)
          exact ⟨k', last, hk', edge', member⟩
    exact finite_union E model oldFinite lastFinite finalSpec)
  exact (realize_finiteFamilyUnion E n).mp (claim n hn) family graph membersFinite union unionSpec

/-- A union of an internally finite family of internally finite sets is finite. -/
theorem finite_union_of_finite_family (model : Models E ZF) {domain family union : M}
    (finiteDomain : Realize E ![domain] finiteFormula)
    (graph : Realize E ![family, domain] (functionOn 0 1))
    (membersFinite : ∀ i block, E i domain → EdgeSpec E family i block → Realize E ![block] finiteFormula)
    (unionSpec : ∀ x, E x union ↔ ∃ i block, E i domain ∧ EdgeSpec E family i block ∧ E x block) :
    Realize E ![union] finiteFormula := by
  obtain ⟨w, hw, n, hn, enumeration, _, surj⟩ := (realize_finiteFormula E domain).mp finiteDomain
  have onto := (realize_surjection E ![enumeration, n, domain] 0 1 2).mp surj
  obtain ⟨range, rangeSpec⟩ := exists_image E model graph (fun _ h => h)
  have maps : Realize E ![family, domain, range] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![family, domain, range] 0 1 2).mpr
      ⟨graph, fun x y hx hy => (rangeSpec y).mpr ⟨x, hx, hy⟩⟩
  obtain ⟨composed, compMaps, compEdge⟩ := exists_composition E model onto.1 maps
  have compGraph := ((realize_mapsTo E ![composed, n, range] 0 1 2).mp compMaps).1
  have finiteMembers (i block : M) (hi : E i n) (edge : EdgeSpec E composed i block) :
      Realize E ![block] finiteFormula := by
    obtain ⟨_, index, enumEdge, familyEdge⟩ := (compEdge i block).mp edge
    have enumMaps := (realize_mapsTo E ![enumeration, n, domain] 0 1 2).mp onto.1
    exact membersFinite index block (enumMaps.2 i index hi enumEdge) familyEdge
  have unionMeaning (x : M) : E x union ↔
      ∃ i block, E i n ∧ EdgeSpec E composed i block ∧ E x block := by
    rw [unionSpec x]
    constructor
    · rintro ⟨index, block, indexIn, edge, member⟩
      obtain ⟨i, hi, enumEdge⟩ := onto.2 index indexIn
      exact ⟨i, block, hi, (compEdge i block).mpr ⟨hi, index, enumEdge, edge⟩, member⟩
    · rintro ⟨i, block, hi, edge, member⟩
      obtain ⟨_, index, enumEdge, familyEdge⟩ := (compEdge i block).mp edge
      have enumMaps := (realize_mapsTo E ![enumeration, n, domain] 0 1 2).mp onto.1
      exact ⟨index, block, enumMaps.2 i index hi enumEdge, familyEdge, member⟩
  exact finite_union_of_omega_family E model hw hn compGraph finiteMembers unionMeaning



end OAI.PartitionConsistency.InternalFiniteFamilyUnion

end

/- InternalFiniteTransitionStep · Frederico Cançado, CC BY 4.0. -/
section

/-! A single label sends a finite set through finitely branching transitions. -/

namespace OAI.PartitionConsistency.InternalFiniteTransitionStep

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordInduction InternalFiniteSets InternalFiniteFamilyUnion

variable {M : Type*} (E : M → M → Prop)

def transitionAt : Formula 4 := .ex ((orderedPair 4 0 2).conj (edge 1 4 3))

private theorem realize_transitionAt (label transitions point result : M) :
    Realize E (Fin.snoc (Fin.snoc ![label, transitions] point) result) transitionAt ↔
      ∃ pair, OrderedPairSpec E pair label point ∧ EdgeSpec E transitions pair result := by
  simp [transitionAt, Realize, realize_orderedPair, realize_edge]

/-- The union of all one-step transition sets from an internal finite set is
internally finite, uniformly in the supplied label. -/
theorem exists_finiteTransitionStep (model : Models E ZF)
    {labels points product transitions label source : M}
    (cart : Realize E ![product, labels, points] (cartesian 0 1 2))
    (transitionOn : Realize E ![transitions, product] (functionOn 0 1))
    (transitionFinite : ∀ pair out, EdgeSpec E transitions pair out →
      Realize E ![out] finiteFormula ∧ ∀ x, E x out → E x points)
    (labelIn : E label labels) (finite : Realize E ![source] finiteFormula)
    (sourceSub : ∀ x, E x source → E x points) :
    ∃ result, Realize E ![result] finiteFormula ∧
      (∀ x, E x result ↔ ∃ point pair out, E point source ∧ OrderedPairSpec E pair label point ∧
        EdgeSpec E transitions pair out ∧ E x out) ∧
      ∀ x, E x result → E x points := by
  have total (point : M) (hp : E point source) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![label, transitions] point) result) transitionAt := by
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model label point
    have pairIn := ((realize_cartesian E ![product, labels, points] 0 1 2).mp cart pair).mpr
      ⟨label, point, labelIn, sourceSub point hp, pairSpec⟩
    obtain ⟨out, edge, unique⟩ := ((realize_functionOn E ![transitions, product] 0 1).mp transitionOn).2 pair pairIn
    refine ⟨out, (realize_transitionAt E label transitions point out).mpr ⟨pair, pairSpec, edge⟩, ?_⟩
    intro other h
    obtain ⟨otherPair, otherPairSpec, otherEdge⟩ := (realize_transitionAt E label transitions point other).mp h
    have same := orderedPair_unique E model otherPairSpec pairSpec
    subst otherPair
    exact unique other otherEdge
  obtain ⟨family, familyOn, edgesRaw⟩ := exists_functionGraph E model transitionAt ![label, transitions] source total
  have edges (point out : M) : EdgeSpec E family point out ↔ E point source ∧ ∃ pair,
      OrderedPairSpec E pair label point ∧ EdgeSpec E transitions pair out :=
    (realize_edge E ![family, point, out] 0 1 2).symm.trans
      ((edgesRaw point out).trans (and_congr_right fun _ => realize_transitionAt E label transitions point out))
  obtain ⟨range, rangeSpec⟩ := exists_image E model familyOn (fun _ h => h)
  obtain ⟨result, resultSpec⟩ := exists_union E model range
  have resultEdges (x : M) : E x result ↔ ∃ point pair out, E point source ∧ OrderedPairSpec E pair label point ∧
      EdgeSpec E transitions pair out ∧ E x out := by
    rw [resultSpec x]
    constructor
    · rintro ⟨out, rangeIn, hx⟩
      obtain ⟨point, hp, edge⟩ := (rangeSpec out).mp rangeIn
      obtain ⟨_, pair, ordered, transitionEdge⟩ := (edges point out).mp edge
      exact ⟨point, pair, out, hp, ordered, transitionEdge, hx⟩
    · rintro ⟨point, pair, out, hp, ordered, transitionEdge, hx⟩
      exact ⟨out, (rangeSpec out).mpr ⟨point, hp, (edges point out).mpr ⟨hp, pair, ordered, transitionEdge⟩⟩, hx⟩
  have finiteResult := finite_union_of_finite_family E model finite familyOn
    (fun point out hp edge => by obtain ⟨_, pair, _, e⟩ := (edges point out).mp edge; exact (transitionFinite pair out e).1)
    (fun x => (resultSpec x).trans (by
      constructor
      · rintro ⟨out, rangeIn, hx⟩
        obtain ⟨point, hp, edge⟩ := (rangeSpec out).mp rangeIn
        exact ⟨point, out, hp, edge, hx⟩
      · rintro ⟨point, out, hp, edge, hx⟩
        exact ⟨out, (rangeSpec out).mpr ⟨point, hp, edge⟩, hx⟩))
  refine ⟨result, finiteResult, resultEdges, ?_⟩
  intro x hx
  obtain ⟨point, pair, out, _, _, edge, member⟩ := (resultEdges x).mp hx
  exact (transitionFinite pair out edge).2 x member



end OAI.PartitionConsistency.InternalFiniteTransitionStep

end

/- InternalOwnerHartogs · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The finite-subset Hartogs bound for owner blocks

The target is exactly the product of the internal set of finite subsets of
the character set with omega. Given disjoint finite nonempty blocks, an owner
function and finite owner holdings, the associated owner-set map contradicts
the Hartogs property. Construction of these hypotheses from the fixed-field
basis remains separate.
-/

namespace OAI.PartitionConsistency.InternalOwnerHartogs

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteOwnerSets InternalFiniteOrdinalTypes InternalHartogs

variable {M : Type*} (E : M → M → Prop)

/-- ZF constructs the internal set of all finite subsets of a given set. -/
theorem exists_finiteSubsetSet (model : Models E ZF) (characters : M) :
    ∃ finiteSets, ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula := by
  obtain ⟨power, hp⟩ := exists_powerSet E model characters
  let p : Formula 1 := finiteSet 0
  obtain ⟨finiteSets, hs⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) Fin.elim0 power
  exact ⟨finiteSets, fun a => (hs a).trans
    (and_congr (hp a) (realize_finiteSet E (Fin.snoc Fin.elim0 a) 0))⟩

/-- ZF constructs the exact finite-subset product and its Hartogs ordinal. -/
theorem exists_finiteSubsetHartogsSetup (model : Models E ZF) (characters : M) :
    ∃ finiteSets w target theta,
      (∀ a, E a finiteSets ↔ (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula) ∧
      Realize E ![w] (omega 0) ∧ Realize E ![target, finiteSets, w] (cartesian 0 1 2) ∧
      Realize E ![target, theta] (hartogsFor 0 1) := by
  obtain ⟨finiteSets, finiteSpec⟩ := exists_finiteSubsetSet E model characters
  obtain ⟨w, wInd, wLeast⟩ := exists_omega E model
  have hw := (realize_omega E ![w] 0).mpr ⟨wInd, wLeast⟩
  obtain ⟨target, product⟩ := exists_cartesian E model finiteSets w
  obtain ⟨theta, htheta, _⟩ := existsUnique_hartogs E model target
  exact ⟨finiteSets, w, target, theta, finiteSpec, hw, product,
    (realize_hartogsFor E ![target, theta] 0 1).mpr htheta⟩

/-- Finite nonempty blocks and an owner map determine the owner-set map
into the internal finite-subset set. -/
theorem exists_finiteOwnerLabelMap (model : Models E ZF)
    {indices points characters finiteSets blocks owner : M}
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (ownerMap : Realize E ![owner, points, characters] (mapsTo 0 1 2))
    (blockSub : ∀ i block, E i indices → EdgeSpec E blocks i block → ∀ c, E c block → E c points)
    (blockFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockNonempty : ∀ i block, E i indices → EdgeSpec E blocks i block → ∃ c, E c block) :
    ∃ labels, Realize E ![labels, indices, finiteSets] (mapsTo 0 1 2) ∧
      (∀ i a, EdgeSpec E labels i a ↔ E i indices ∧
        ∃ block, EdgeSpec E blocks i block ∧
          ∀ b, E b a ↔ ∃ c, E c block ∧ EdgeSpec E owner c b) ∧
      ∀ i a, E i indices → EdgeSpec E labels i a → ∃ b, E b a := by
  have owner := (realize_mapsTo E ![owner, points, characters] 0 1 2).mp ownerMap
  obtain ⟨labels, graph, edges, finiteNonempty⟩ :=
    exists_finiteOwnerSetGraph E model blocksGraph owner.1 blockSub blockFinite blockNonempty
  refine ⟨labels, (realize_mapsTo E ![labels, indices, finiteSets] 0 1 2).mpr ⟨graph, ?_⟩,
    edges, fun i a hi edge => (finiteNonempty i a hi edge).2⟩
  intro i a hi edge
  obtain ⟨_, block, blockEdge, image⟩ := (edges i a).mp edge
  refine (finiteSpec a).mpr ⟨?_, (finiteNonempty i a hi edge).1⟩
  intro b hb
  obtain ⟨c, hc, ownerEdge⟩ := (image b).mp hb
  exact owner.2 c b (blockSub i block hi blockEdge c hc) ownerEdge

def fiberMember : Formula 3 := edge 0 2 1

/-- Hartogs excludes a disjoint finite nonempty block family covered by
finite owner holdings. The target uses all finite subsets, including the
empty set, exactly as in the manuscript. -/
theorem no_disjoint_blocks_at_finiteSubsetHartogs (model : Models E ZF)
    {theta points characters finiteSets w target blocks owner : M}
    (hw : Realize E ![w] (omega 0))
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (product : Realize E ![target, finiteSets, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (blocksGraph : Realize E ![blocks, theta] (functionOn 0 1))
    (ownerMap : Realize E ![owner, points, characters] (mapsTo 0 1 2))
    (blockSub : ∀ i block, E i theta → EdgeSpec E blocks i block → ∀ c, E c block → E c points)
    (blockFinite : ∀ i block, E i theta → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (blockNonempty : ∀ i block, E i theta → EdgeSpec E blocks i block → ∃ c, E c block)
    (finiteHoldings : ∀ b, E b characters → ∃ holdings, Realize E ![holdings] finiteFormula ∧
      ∀ c, EdgeSpec E owner c b → E c holdings)
    (disjoint : ∀ i j bi bj c, E i theta → E j theta →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j) : False := by
  classical
  obtain ⟨labels, labelMap, labelSpec, nonempty⟩ :=
    exists_finiteOwnerLabelMap E model finiteSpec blocksGraph ownerMap blockSub blockFinite blockNonempty
  apply no_finiteFiberMap_at_hartogs E model hw hartogs labelMap product
  intro a ha
  by_cases occurs : ∃ i, E i theta ∧ EdgeSpec E labels i a
  · obtain ⟨i, hi, edge⟩ := occurs
    obtain ⟨b, hb⟩ := nonempty i a hi edge
    have bChar := ((finiteSpec a).mp ha).1 b hb
    obtain ⟨holdings, finite, contains⟩ := finiteHoldings b bChar
    exact finite_repeated_ownerSet_indices E model hb finite contains
      (fun i hi edge => ((labelSpec i a).mp edge).2) disjoint
  · obtain ⟨fiber, hf⟩ := (realize_separation E fiberMember).mp
      (model _ (IsZFAxiom.separation fiberMember)) ![labels, a] theta
    have spec (i : M) : E i fiber ↔ E i theta ∧ EdgeSpec E labels i a := by
      simpa [fiberMember, realize_edge] using hf i
    have emptyFiber : EmptySpec E fiber := fun i hi => occurs ⟨i, (spec i).mp hi⟩
    exact ⟨fiber, empty_is_finite E model emptyFiber, spec⟩

end OAI.PartitionConsistency.InternalOwnerHartogs

end

/- InternalFiniteTransitionAction · Frederico Cançado, CC BY 4.0. -/
section

/-! Internal action of labels on finite sets of transition states. -/

namespace OAI.PartitionConsistency.InternalFiniteTransitionAction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalFiniteFamilyUnion InternalWordCodes InternalWordFold InternalWordInduction InternalFiniteSets InternalOwnerHartogs InternalFiniteTransitionStep

variable {M : Type*} (E : M → M → Prop)

def stepValue : Formula 3 :=
  .ex (.ex ((orderedPair 1 4 3).conj (.all ((Formula.mem 5 2).iff
    (.ex (.ex (.ex ((Formula.mem 6 4).conj ((orderedPair 7 3 6).conj
      ((edge 0 7 8).conj (Formula.mem 5 8)))))))))))

private theorem realize_stepValue (transitions pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![transitions] pair) result) stepValue ↔
      ∃ label source, OrderedPairSpec E pair source label ∧ ∀ x, E x result ↔
        ∃ point p out, E point source ∧ OrderedPairSpec E p label point ∧ EdgeSpec E transitions p out ∧ E x out := by
  simp [stepValue, Realize, realize_orderedPair, realize_edge, iff_def]

/-- There is a single internal operation taking a finite state set and a
label to the finite set of all states reachable in one step. -/
theorem exists_finiteTransitionAction (model : Models E ZF)
    {labels points transitionProduct transitions : M}
    (transitionCart : Realize E ![transitionProduct, labels, points] (cartesian 0 1 2))
    (transitionOn : Realize E ![transitions, transitionProduct] (functionOn 0 1))
    (transitionFinite : ∀ pair out, EdgeSpec E transitions pair out →
      Realize E ![out] finiteFormula ∧ ∀ x, E x out → E x points) :
    ∃ finiteSets product action,
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x points) ∧ Realize E ![s] finiteFormula) ∧
      Realize E ![product, finiteSets, labels] (cartesian 0 1 2) ∧
      Realize E ![action, product, finiteSets] (mapsTo 0 1 2) ∧
      ∀ source label result, StepValue E action source label result ↔
        E source finiteSets ∧ E label labels ∧ ∀ x, E x result ↔
          ∃ point pair out, E point source ∧ OrderedPairSpec E pair label point ∧ EdgeSpec E transitions pair out ∧ E x out := by
  obtain ⟨finiteSets, finiteSpec⟩ := exists_finiteSubsetSet E model points
  obtain ⟨product, cart⟩ := exists_cartesian E model finiteSets labels
  have total (pair : M) (hp : E pair product) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![transitions] pair) result) stepValue := by
    obtain ⟨source, label, sourceIn, labelIn, ordered⟩ :=
      ((realize_cartesian E ![product, finiteSets, labels] 0 1 2).mp cart pair).mp hp
    obtain ⟨result, _, resultSpec, _⟩ := exists_finiteTransitionStep E model transitionCart transitionOn transitionFinite
      labelIn ((finiteSpec source).mp sourceIn).2 ((finiteSpec source).mp sourceIn).1
    refine ⟨result, (realize_stepValue E transitions pair result).mpr ⟨label, source, ordered, resultSpec⟩, ?_⟩
    intro other h
    obtain ⟨label', source', ordered', otherSpec⟩ := (realize_stepValue E transitions pair other).mp h
    obtain ⟨es, el⟩ := orderedPair_injective E ordered' ordered
    subst source'
    subst label'
    exact model_extensionality E model fun x => (otherSpec x).trans (resultSpec x).symm
  obtain ⟨action, actionOn, edgesRaw⟩ := exists_functionGraph E model stepValue ![transitions] product total
  have edges (pair result : M) : EdgeSpec E action pair result ↔ E pair product ∧
      ∃ label source, OrderedPairSpec E pair source label ∧ ∀ x, E x result ↔
        ∃ point p out, E point source ∧ OrderedPairSpec E p label point ∧ EdgeSpec E transitions p out ∧ E x out :=
    (realize_edge E ![action, pair, result] 0 1 2).symm.trans
      ((edgesRaw pair result).trans (and_congr_right fun _ => realize_stepValue E transitions pair result))
  have maps : Realize E ![action, product, finiteSets] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![action, product, finiteSets] 0 1 2).mpr ⟨actionOn, ?_⟩
    intro pair result hp edge
    obtain ⟨source, label, sourceIn, labelIn, ordered⟩ :=
      ((realize_cartesian E ![product, finiteSets, labels] 0 1 2).mp cart pair).mp hp
    obtain ⟨_, label', source', ordered', spec⟩ := (edges pair result).mp edge
    obtain ⟨es, el⟩ := orderedPair_injective E ordered' ordered
    subst source'
    subst label'
    obtain ⟨other, otherFinite, otherSpec, otherSub⟩ := exists_finiteTransitionStep E model transitionCart transitionOn transitionFinite
      labelIn ((finiteSpec source).mp sourceIn).2 ((finiteSpec source).mp sourceIn).1
    have same := model_extensionality E model fun x => (spec x).trans (otherSpec x).symm
    exact (finiteSpec result).mpr ⟨fun x hx => otherSub x (same ▸ hx), same.symm ▸ otherFinite⟩
  refine ⟨finiteSets, product, action, finiteSpec, cart, maps, ?_⟩
  intro source label result
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨hp, label', source', ordered', spec⟩ := (edges pair result).mp edge
    obtain ⟨es, el⟩ := orderedPair_injective E ordered' ordered
    subst source'
    subst label'
    obtain ⟨s, l, hs, hl, pair'⟩ := ((realize_cartesian E ![product, finiteSets, labels] 0 1 2).mp cart pair).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' ordered
    exact ⟨hs, hl, spec⟩
  · rintro ⟨hs, hl, spec⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model source label
    have hp := ((realize_cartesian E ![product, finiteSets, labels] 0 1 2).mp cart pair).mpr ⟨source, label, hs, hl, ordered⟩
    exact ⟨pair, ordered, (edges pair result).mpr ⟨hp, label, source, ordered, spec⟩⟩

/-- Every internally finite word of labels can be folded through the
transition action, producing a finite set of states. -/
theorem exists_finiteWordTransition (model : Models E ZF)
    {w labels points transitionProduct transitions source code : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (transitionCart : Realize E ![transitionProduct, labels, points] (cartesian 0 1 2))
    (transitionOn : Realize E ![transitions, transitionProduct] (functionOn 0 1))
    (transitionFinite : ∀ pair out, EdgeSpec E transitions pair out →
      Realize E ![out] finiteFormula ∧ ∀ x, E x out → E x points)
    (sourceFinite : Realize E ![source] finiteFormula) (sourceSub : ∀ x, E x source → E x points)
    (word : Realize E ![w, labels, code] (wordCode 0 1 2)) :
    ∃ finiteSets product action result,
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x points) ∧ Realize E ![s] finiteFormula) ∧
      Realize E ![product, finiteSets, labels] (cartesian 0 1 2) ∧
      Realize E ![action, product, finiteSets] (mapsTo 0 1 2) ∧
      (∀ current label next, StepValue E action current label next ↔
        E current finiteSets ∧ E label labels ∧ ∀ x, E x next ↔
          ∃ point pair out, E point current ∧ OrderedPairSpec E pair label point ∧ EdgeSpec E transitions pair out ∧ E x out) ∧
      WordFold E w labels action finiteSets source code result ∧
      Realize E ![result] finiteFormula ∧ ∀ x, E x result → E x points := by
  obtain ⟨finiteSets, product, action, finiteSpec, cart, maps, actionSpec⟩ :=
    exists_finiteTransitionAction E model transitionCart transitionOn transitionFinite
  have sourceIn := (finiteSpec source).mpr ⟨sourceSub, sourceFinite⟩
  obtain ⟨result, ⟨resultIn, fold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart maps sourceIn word
  exact ⟨finiteSets, product, action, result, finiteSpec, cart, maps, actionSpec,
    (realize_wordFold E ![w, labels, action, finiteSets, source, code, result] 0 1 2 3 4 5 6).mp fold,
    ((finiteSpec result).mp resultIn).2, ((finiteSpec result).mp resultIn).1⟩

/-- A finite family of internally finite words reaches only finitely many
states from a finite starting set. -/
theorem exists_finiteWordFamilyReachability (model : Models E ZF)
    {w labels points transitionProduct transitions source wordFamily : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (transitionCart : Realize E ![transitionProduct, labels, points] (cartesian 0 1 2))
    (transitionOn : Realize E ![transitions, transitionProduct] (functionOn 0 1))
    (transitionFinite : ∀ pair out, EdgeSpec E transitions pair out →
      Realize E ![out] finiteFormula ∧ ∀ x, E x out → E x points)
    (sourceFinite : Realize E ![source] finiteFormula) (sourceSub : ∀ x, E x source → E x points)
    (familyFinite : Realize E ![wordFamily] finiteFormula)
    (familyWords : ∀ code, E code wordFamily → Realize E ![w, labels, code] (wordCode 0 1 2)) :
    ∃ finiteSets product action evaluation result,
      (∀ s, E s finiteSets ↔ (∀ x, E x s → E x points) ∧ Realize E ![s] finiteFormula) ∧
      Realize E ![product, finiteSets, labels] (cartesian 0 1 2) ∧
      Realize E ![action, product, finiteSets] (mapsTo 0 1 2) ∧
      (∀ current label next, StepValue E action current label next ↔
        E current finiteSets ∧ E label labels ∧ ∀ x, E x next ↔
          ∃ point pair out, E point current ∧ OrderedPairSpec E pair label point ∧ EdgeSpec E transitions pair out ∧ E x out) ∧
      Realize E ![evaluation, wordFamily, finiteSets] (mapsTo 0 1 2) ∧
      (∀ code output, EdgeSpec E evaluation code output ↔ E code wordFamily ∧ E output finiteSets ∧
        WordFold E w labels action finiteSets source code output) ∧
      Realize E ![result] finiteFormula ∧
      (∀ x, E x result ↔ ∃ code output, E code wordFamily ∧ EdgeSpec E evaluation code output ∧ E x output) ∧
      ∀ x, E x result → E x points := by
  obtain ⟨finiteSets, product, action, finiteSpec, cart, maps, actionSpec⟩ :=
    exists_finiteTransitionAction E model transitionCart transitionOn transitionFinite
  have sourceIn := (finiteSpec source).mpr ⟨sourceSub, sourceFinite⟩
  obtain ⟨words, wordSpec⟩ := exists_wordCodes E model w labels
  have wordsSpec : Realize E ![words, w, labels] (wordCodesSet 0 1 2) :=
    (realize_wordCodesSet E ![words, w, labels] 0 1 2).mpr wordSpec
  obtain ⟨allEval, allEvalMap, allEvalEdges⟩ := exists_wordFoldGraph E model omegaSpec cart maps sourceIn wordsSpec
  have sub (code : M) (h : E code wordFamily) : E code words := (wordSpec code).mpr (familyWords code h)
  obtain ⟨evaluation, on, restriction⟩ := exists_graphRestriction E model
    ((realize_mapsTo E ![allEval, words, finiteSets] 0 1 2).mp allEvalMap).1 sub
  have evalEdges (code output : M) : EdgeSpec E evaluation code output ↔ E code wordFamily ∧ E output finiteSets ∧
      WordFold E w labels action finiteSets source code output := by
    rw [restriction code output]
    change (E code wordFamily ∧ EdgeSpec E allEval code output) ↔ _
    rw [allEvalEdges code output]
    constructor
    · rintro ⟨hc, _, hr, fold⟩
      exact ⟨hc, hr, fold⟩
    · rintro ⟨hc, hr, fold⟩
      exact ⟨hc, sub code hc, hr, fold⟩
  have evalMap : Realize E ![evaluation, wordFamily, finiteSets] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![evaluation, wordFamily, finiteSets] 0 1 2).mpr
      ⟨on, fun code output _ edge => ((evalEdges code output).mp edge).2.1⟩
  obtain ⟨range, rangeSpec⟩ := exists_image E model on (fun _ h => h)
  obtain ⟨result, resultSpec⟩ := exists_union E model range
  have resultEdges (x : M) : E x result ↔ ∃ code output, E code wordFamily ∧ EdgeSpec E evaluation code output ∧ E x output := by
    rw [resultSpec x]
    constructor
    · rintro ⟨output, outputIn, hx⟩
      obtain ⟨code, hc, edge⟩ := (rangeSpec output).mp outputIn
      exact ⟨code, output, hc, edge, hx⟩
    · rintro ⟨code, output, hc, edge, hx⟩
      exact ⟨output, (rangeSpec output).mpr ⟨code, hc, edge⟩, hx⟩
  have finiteResult := finite_union_of_finite_family E model familyFinite on
    (fun code output _ edge => ((finiteSpec output).mp ((evalEdges code output).mp edge).2.1).2) resultEdges
  refine ⟨finiteSets, product, action, evaluation, result, finiteSpec, cart, maps, actionSpec, evalMap,
    evalEdges, finiteResult, resultEdges, ?_⟩
  intro x hx
  obtain ⟨code, output, _, edge, member⟩ := (resultEdges x).mp hx
  exact ((finiteSpec output).mp ((evalEdges code output).mp edge).2.1).1 x member





end OAI.PartitionConsistency.InternalFiniteTransitionAction

end

/- InternalWordFoldAllStarts · Frederico Cançado, CC BY 4.0. -/
section

/-! Simultaneous evaluation of internally finite words from every state. -/

namespace OAI.PartitionConsistency.InternalWordFoldAllStarts

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordCodes InternalWordFold

variable {M : Type*} (E : M → M → Prop)

def foldValue : Formula 6 :=
  .ex (.ex ((orderedPair 4 6 7).conj (wordFold 0 1 2 3 6 7 5)))

private theorem realize_foldValue (w alphabet action states pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![w, alphabet, action, states] pair) result) foldValue ↔
      ∃ initial code, OrderedPairSpec E pair initial code ∧ WordFold E w alphabet action states initial code result := by
  simp [foldValue, Realize, realize_orderedPair, realize_wordFold]

/-- An internal graph evaluates every coded word from every state. -/
theorem exists_wordFoldAllStarts (model : Models E ZF)
    {w alphabet product action states words : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![action, product, states] (mapsTo 0 1 2))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    ∃ inputs evaluation, Realize E ![inputs, states, words] (cartesian 0 1 2) ∧
      Realize E ![evaluation, inputs, states] (mapsTo 0 1 2) ∧
      ∀ pair result, EdgeSpec E evaluation pair result ↔ E pair inputs ∧
        ∃ initial code, OrderedPairSpec E pair initial code ∧ WordFold E w alphabet action states initial code result := by
  obtain ⟨inputs, inputCart⟩ := exists_cartesian E model states words
  have total (pair : M) (hp : E pair inputs) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![w, alphabet, action, states] pair) result) foldValue := by
    obtain ⟨initial, code, initialIn, codeIn, ordered⟩ :=
      ((realize_cartesian E ![inputs, states, words] 0 1 2).mp inputCart pair).mp hp
    have word := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec code).mp codeIn
    obtain ⟨result, ⟨_, fold⟩, unique⟩ := existsUnique_wordFold E model omegaSpec cart maps initialIn word
    have fold' := (realize_wordFold E ![w, alphabet, action, states, initial, code, result] 0 1 2 3 4 5 6).mp fold
    refine ⟨result, (realize_foldValue E w alphabet action states pair result).mpr ⟨initial, code, ordered, fold'⟩, ?_⟩
    intro other h
    obtain ⟨initial', code', ordered', otherFold⟩ := (realize_foldValue E w alphabet action states pair other).mp h
    obtain ⟨ei, ec⟩ := orderedPair_injective E ordered' ordered
    subst initial'
    subst code'
    exact unique other ⟨InternalWordMonoid.wordFold_mem E otherFold,
      (realize_wordFold E ![w, alphabet, action, states, initial, code, other] 0 1 2 3 4 5 6).mpr otherFold⟩
  obtain ⟨evaluation, on, edgesRaw⟩ := exists_functionGraph E model foldValue ![w, alphabet, action, states] inputs total
  have edges (pair result : M) : EdgeSpec E evaluation pair result ↔ E pair inputs ∧
      ∃ initial code, OrderedPairSpec E pair initial code ∧ WordFold E w alphabet action states initial code result :=
    (realize_edge E ![evaluation, pair, result] 0 1 2).symm.trans
      ((edgesRaw pair result).trans (and_congr_right fun _ => realize_foldValue E w alphabet action states pair result))
  have evalMap : Realize E ![evaluation, inputs, states] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![evaluation, inputs, states] 0 1 2).mpr
      ⟨on, fun pair result _ edge => by
        obtain ⟨_, initial, code, _, fold⟩ := (edges pair result).mp edge
        exact InternalWordMonoid.wordFold_mem E fold⟩
  exact ⟨inputs, evaluation, inputCart, evalMap, edges⟩



end OAI.PartitionConsistency.InternalWordFoldAllStarts

end

/- InternalUniformFiniteReachability · Frederico Cançado, CC BY 4.0. -/
section

/-! Uniform finite-word-family reachability. -/

namespace OAI.PartitionConsistency.InternalUniformFiniteReachability

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordCodes InternalWordFold InternalWordInduction InternalFiniteSets InternalFiniteFamilyUnion
open InternalOwnerHartogs InternalFiniteTransitionAction InternalWordFoldAllStarts

variable {M : Type*} (E : M → M → Prop)

def reachValue : Formula 3 :=
  .ex (.ex ((orderedPair 1 3 4).conj (.all ((Formula.mem 5 2).iff
    (.ex (.ex (.ex ((Formula.mem 6 4).conj ((orderedPair 7 3 6).conj
      ((edge 0 7 8).conj (Formula.mem 5 8)))))))))))

private theorem realize_reachValue (evaluation pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![evaluation] pair) result) reachValue ↔
      ∃ source wordFamily, OrderedPairSpec E pair source wordFamily ∧ ∀ x, E x result ↔
        ∃ code input output, E code wordFamily ∧ OrderedPairSpec E input source code ∧
          EdgeSpec E evaluation input output ∧ E x output := by
  simp [reachValue, Realize, realize_orderedPair, realize_edge, iff_def]

def evalAt : Formula 4 := .ex ((orderedPair 4 0 2).conj (edge 1 4 3))

private theorem realize_evalAt (source evaluation code output : M) :
    Realize E (Fin.snoc (Fin.snoc ![source, evaluation] code) output) evalAt ↔
      ∃ input, OrderedPairSpec E input source code ∧ EdgeSpec E evaluation input output := by
  simp [evalAt, Realize, realize_orderedPair, realize_edge]

/-- Given a finite-set transition action, one internal graph assigns each
finite start set and finite family of words its finite reachable set. -/
theorem exists_uniformFiniteReachability (model : Models E ZF)
    {w labels points finiteSets product action words : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (finiteSpec : ∀ s, E s finiteSets ↔ (∀ x, E x s → E x points) ∧ Realize E ![s] finiteFormula)
    (cart : Realize E ![product, finiteSets, labels] (cartesian 0 1 2))
    (maps : Realize E ![action, product, finiteSets] (mapsTo 0 1 2))
    (wordsSpec : Realize E ![words, w, labels] (wordCodesSet 0 1 2)) :
    ∃ wordFamilies evalInputs evaluation reachInputs reachable,
      (∀ l, E l wordFamilies ↔ (∀ code, E code l → E code words) ∧ Realize E ![l] finiteFormula) ∧
      Realize E ![evalInputs, finiteSets, words] (cartesian 0 1 2) ∧
      Realize E ![evaluation, evalInputs, finiteSets] (mapsTo 0 1 2) ∧
      (∀ pair output, EdgeSpec E evaluation pair output ↔ E pair evalInputs ∧
        ∃ source code, OrderedPairSpec E pair source code ∧ WordFold E w labels action finiteSets source code output) ∧
      Realize E ![reachInputs, finiteSets, wordFamilies] (cartesian 0 1 2) ∧
      Realize E ![reachable, reachInputs, finiteSets] (mapsTo 0 1 2) ∧
      ∀ pair result, EdgeSpec E reachable pair result ↔ E pair reachInputs ∧
        ∃ source family, OrderedPairSpec E pair source family ∧ ∀ x, E x result ↔
          ∃ code input output, E code family ∧ OrderedPairSpec E input source code ∧
            EdgeSpec E evaluation input output ∧ E x output := by
  obtain ⟨wordFamilies, wordFamilySpec⟩ := exists_finiteSubsetSet E model words
  obtain ⟨evalInputs, evaluation, evalCart, evalMap, evalEdges⟩ :=
    exists_wordFoldAllStarts E model omegaSpec cart maps wordsSpec
  obtain ⟨reachInputs, reachCart⟩ := exists_cartesian E model finiteSets wordFamilies
  have evalInfo := (realize_mapsTo E ![evaluation, evalInputs, finiteSets] 0 1 2).mp evalMap
  have evalFamily (source family : M) (sourceIn : E source finiteSets) (familyIn : E family wordFamilies) :
      ∃ graph, Realize E ![graph, family, finiteSets] (mapsTo 0 1 2) ∧
        ∀ code output, EdgeSpec E graph code output ↔ E code family ∧ ∃ input,
          OrderedPairSpec E input source code ∧ EdgeSpec E evaluation input output := by
    have total (code : M) (hc : E code family) : ∃! output,
        Realize E (Fin.snoc (Fin.snoc ![source, evaluation] code) output) evalAt := by
      obtain ⟨input, ordered⟩ := orderedPair_exists E model source code
      have inputIn := ((realize_cartesian E ![evalInputs, finiteSets, words] 0 1 2).mp evalCart input).mpr
        ⟨source, code, sourceIn, ((wordFamilySpec family).mp familyIn).1 code hc, ordered⟩
      obtain ⟨output, edge, unique⟩ := ((realize_functionOn E ![evaluation, evalInputs] 0 1).mp evalInfo.1).2 input inputIn
      refine ⟨output, (realize_evalAt E source evaluation code output).mpr ⟨input, ordered, edge⟩, ?_⟩
      intro other h
      obtain ⟨input', ordered', edge'⟩ := (realize_evalAt E source evaluation code other).mp h
      have same := orderedPair_unique E model ordered' ordered
      subst input'
      exact unique other edge'
    obtain ⟨graph, on, edgesRaw⟩ := exists_functionGraph E model evalAt ![source, evaluation] family total
    have edges (code output : M) : EdgeSpec E graph code output ↔ E code family ∧ ∃ input,
        OrderedPairSpec E input source code ∧ EdgeSpec E evaluation input output :=
      (realize_edge E ![graph, code, output] 0 1 2).symm.trans
        ((edgesRaw code output).trans (and_congr_right fun _ => realize_evalAt E source evaluation code output))
    have map : Realize E ![graph, family, finiteSets] (mapsTo 0 1 2) := by
      refine (realize_mapsTo E ![graph, family, finiteSets] 0 1 2).mpr ⟨on, ?_⟩
      intro code output hc edge
      obtain ⟨_, input, ordered, inputEdge⟩ := (edges code output).mp edge
      have inputIn := edge_mem_domain E evalInfo.1 inputEdge
      exact evalInfo.2 input output inputIn inputEdge
    exact ⟨graph, map, edges⟩
  have reachExists (source family : M) (sourceIn : E source finiteSets) (familyIn : E family wordFamilies) :
      ∃ result, E result finiteSets ∧ ∀ x, E x result ↔ ∃ code input output,
        E code family ∧ OrderedPairSpec E input source code ∧ EdgeSpec E evaluation input output ∧ E x output := by
    obtain ⟨graph, graphMap, graphEdges⟩ := evalFamily source family sourceIn familyIn
    have graphInfo := (realize_mapsTo E ![graph, family, finiteSets] 0 1 2).mp graphMap
    obtain ⟨range, rangeSpec⟩ := exists_image E model graphInfo.1 (fun _ h => h)
    obtain ⟨result, resultSpec⟩ := exists_union E model range
    have relation (x : M) : E x result ↔ ∃ code output, E code family ∧ EdgeSpec E graph code output ∧ E x output := by
      rw [resultSpec x]
      constructor
      · rintro ⟨output, hr, hx⟩
        obtain ⟨code, hc, he⟩ := (rangeSpec output).mp hr
        exact ⟨code, output, hc, he, hx⟩
      · rintro ⟨code, output, hc, he, hx⟩
        exact ⟨output, (rangeSpec output).mpr ⟨code, hc, he⟩, hx⟩
    have finiteResult := finite_union_of_finite_family E model ((wordFamilySpec family).mp familyIn).2 graphInfo.1
      (fun code output hc edge => ((finiteSpec output).mp (graphInfo.2 code output hc edge)).2) relation
    have subResult (x : M) (hx : E x result) : E x points := by
      obtain ⟨code, output, hc, edge, member⟩ := (relation x).mp hx
      exact ((finiteSpec output).mp (graphInfo.2 code output hc edge)).1 x member
    refine ⟨result, (finiteSpec result).mpr ⟨subResult, finiteResult⟩, ?_⟩
    intro x
    rw [relation x]
    constructor
    · rintro ⟨code, output, hc, edge, hx⟩
      obtain ⟨_, input, ordered, inputEdge⟩ := (graphEdges code output).mp edge
      exact ⟨code, input, output, hc, ordered, inputEdge, hx⟩
    · rintro ⟨code, input, output, hc, ordered, inputEdge, hx⟩
      exact ⟨code, output, hc, (graphEdges code output).mpr ⟨hc, input, ordered, inputEdge⟩, hx⟩
  have total (pair : M) (hp : E pair reachInputs) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![evaluation] pair) result) reachValue := by
    obtain ⟨source, family, sourceIn, familyIn, ordered⟩ :=
      ((realize_cartesian E ![reachInputs, finiteSets, wordFamilies] 0 1 2).mp reachCart pair).mp hp
    obtain ⟨result, _, spec⟩ := reachExists source family sourceIn familyIn
    refine ⟨result, (realize_reachValue E evaluation pair result).mpr ⟨source, family, ordered, spec⟩, ?_⟩
    intro other h
    obtain ⟨source', family', ordered', otherSpec⟩ := (realize_reachValue E evaluation pair other).mp h
    obtain ⟨es, ef⟩ := orderedPair_injective E ordered' ordered
    subst source'
    subst family'
    exact model_extensionality E model fun x => (otherSpec x).trans (spec x).symm
  obtain ⟨reachable, on, edgesRaw⟩ := exists_functionGraph E model reachValue ![evaluation] reachInputs total
  have edges (pair result : M) : EdgeSpec E reachable pair result ↔ E pair reachInputs ∧
      ∃ source family, OrderedPairSpec E pair source family ∧ ∀ x, E x result ↔
        ∃ code input output, E code family ∧ OrderedPairSpec E input source code ∧ EdgeSpec E evaluation input output ∧ E x output :=
    (realize_edge E ![reachable, pair, result] 0 1 2).symm.trans
      ((edgesRaw pair result).trans (and_congr_right fun _ => realize_reachValue E evaluation pair result))
  have reachMap : Realize E ![reachable, reachInputs, finiteSets] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![reachable, reachInputs, finiteSets] 0 1 2).mpr ⟨on, ?_⟩
    intro pair result hp edge
    obtain ⟨source, family, sourceIn, familyIn, ordered⟩ :=
      ((realize_cartesian E ![reachInputs, finiteSets, wordFamilies] 0 1 2).mp reachCart pair).mp hp
    obtain ⟨_, source', family', ordered', spec⟩ := (edges pair result).mp edge
    obtain ⟨es, ef⟩ := orderedPair_injective E ordered' ordered
    subst source'
    subst family'
    obtain ⟨other, otherIn, otherSpec⟩ := reachExists source family sourceIn familyIn
    have same := model_extensionality E model fun x => (spec x).trans (otherSpec x).symm
    exact same.symm ▸ otherIn
  exact ⟨wordFamilies, evalInputs, evaluation, reachInputs, reachable, wordFamilySpec, evalCart, evalMap, evalEdges, reachCart, reachMap, edges⟩



end OAI.PartitionConsistency.InternalUniformFiniteReachability

end

/- InternalFiniteSingletonMap · Frederico Cançado, CC BY 4.0. -/
section

/-! The internal map sending a point to its singleton. -/

namespace OAI.PartitionConsistency.InternalFiniteSingletonMap

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalFiniteSets InternalOwnerHartogs

variable {M : Type*} (E : M → M → Prop)

def singletonValue : Formula 2 := .all ((Formula.mem 2 1).iff (Formula.equal 2 0))

private theorem realize_singletonValue (point result : M) :
    Realize E (Fin.snoc (Fin.snoc Fin.elim0 point) result) singletonValue ↔ ∀ x, E x result ↔ x = point := by
  simp [singletonValue, Realize, Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- Every point is assigned its singleton by one internal map into the set
of finite subsets. -/
theorem exists_finiteSingletonMap (model : Models E ZF) {points finiteSets : M}
    (finiteSpec : ∀ s, E s finiteSets ↔ (∀ x, E x s → E x points) ∧ Realize E ![s] finiteFormula) :
    ∃ singletons, Realize E ![singletons, points, finiteSets] (mapsTo 0 1 2) ∧
      ∀ point result, EdgeSpec E singletons point result ↔ E point points ∧ ∀ x, E x result ↔ x = point := by
  have total (point : M) (_ : E point points) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc Fin.elim0 point) result) singletonValue := by
    obtain ⟨result, pairSpec⟩ := unorderedPair_exists E model point point
    have spec (x : M) : E x result ↔ x = point := (pairSpec x).trans ⟨fun h => h.elim id id, fun h => .inl h⟩
    refine ⟨result, (realize_singletonValue E point result).mpr spec, ?_⟩
    intro other h
    exact model_extensionality E model fun x => ((realize_singletonValue E point other).mp h x).trans (spec x).symm
  obtain ⟨singletons, on, edgesRaw⟩ := exists_functionGraph E model singletonValue Fin.elim0 points total
  have edges (point result : M) : EdgeSpec E singletons point result ↔ E point points ∧ ∀ x, E x result ↔ x = point :=
    (realize_edge E ![singletons, point, result] 0 1 2).symm.trans
      ((edgesRaw point result).trans (and_congr_right fun _ => realize_singletonValue E point result))
  have maps : Realize E ![singletons, points, finiteSets] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![singletons, points, finiteSets] 0 1 2).mpr ⟨on, ?_⟩
    intro point result hp edge
    have spec := ((edges point result).mp edge).2
    obtain ⟨empty, he⟩ := model emptySet IsZFAxiom.emptySet
    have emptySpec := (realize_empty E _ 0).mp he
    have finiteEmpty := empty_is_finite E model emptySpec
    have add (x : M) : E x result ↔ E x empty ∨ x = point := by
      rw [spec x]
      exact ⟨fun h => .inr h, fun h => h.elim (fun he => (emptySpec x he).elim) id⟩
    have finiteResult := adjoin_is_finite E model finiteEmpty (emptySpec point) add
    exact (finiteSpec result).mpr ⟨fun x hx => (spec x).mp hx ▸ hp, finiteResult⟩
  exact ⟨singletons, maps, edges⟩



end OAI.PartitionConsistency.InternalFiniteSingletonMap

end

/- InternalPointFiniteReachability · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite-word-family reachability from singleton starting points. -/

namespace OAI.PartitionConsistency.InternalPointFiniteReachability

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordInduction InternalFiniteSingletonMap

variable {M : Type*} (E : M → M → Prop)

def pointReachValue : Formula 4 :=
  .ex (.ex (.ex (.ex ((orderedPair 2 4 5).conj ((edge 0 4 6).conj
    ((orderedPair 7 6 5).conj (edge 1 7 3)))))))

private theorem realize_pointReachValue (singletons reachable pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![singletons, reachable] pair) result) pointReachValue ↔
      ∃ point family singleton input, OrderedPairSpec E pair point family ∧ EdgeSpec E singletons point singleton ∧
        OrderedPairSpec E input singleton family ∧ EdgeSpec E reachable input result := by
  simp [pointReachValue, Realize, realize_orderedPair, realize_edge]

/-- Restrict a uniform finite reachability graph to singleton starts,
collecting all point/family outputs in one internal graph. -/
theorem exists_pointFiniteReachability (model : Models E ZF)
    {points finiteSets wordFamilies reachInputs reachable : M}
    (finiteSpec : ∀ s, E s finiteSets ↔ (∀ x, E x s → E x points) ∧ Realize E ![s] finiteFormula)
    (reachCart : Realize E ![reachInputs, finiteSets, wordFamilies] (cartesian 0 1 2))
    (reachMap : Realize E ![reachable, reachInputs, finiteSets] (mapsTo 0 1 2)) :
    ∃ singletons pointInputs pointReach,
      Realize E ![singletons, points, finiteSets] (mapsTo 0 1 2) ∧
      (∀ point singleton, EdgeSpec E singletons point singleton ↔ E point points ∧ ∀ x, E x singleton ↔ x = point) ∧
      Realize E ![pointInputs, points, wordFamilies] (cartesian 0 1 2) ∧
      Realize E ![pointReach, pointInputs, finiteSets] (mapsTo 0 1 2) ∧
      (∀ pair result, EdgeSpec E pointReach pair result ↔ E pair pointInputs ∧ ∃ point family singleton input,
        OrderedPairSpec E pair point family ∧ EdgeSpec E singletons point singleton ∧
          OrderedPairSpec E input singleton family ∧ EdgeSpec E reachable input result) ∧
      ∀ pair result, EdgeSpec E pointReach pair result →
        Realize E ![result] finiteFormula ∧ ∀ x, E x result → E x points := by
  obtain ⟨singletons, singletonMap, singletonEdges⟩ := exists_finiteSingletonMap E model finiteSpec
  obtain ⟨pointInputs, pointCart⟩ := exists_cartesian E model points wordFamilies
  have singletonInfo := (realize_mapsTo E ![singletons, points, finiteSets] 0 1 2).mp singletonMap
  have reachInfo := (realize_mapsTo E ![reachable, reachInputs, finiteSets] 0 1 2).mp reachMap
  have total (pair : M) (hp : E pair pointInputs) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![singletons, reachable] pair) result) pointReachValue := by
    obtain ⟨point, family, hpnt, hfamily, ordered⟩ :=
      ((realize_cartesian E ![pointInputs, points, wordFamilies] 0 1 2).mp pointCart pair).mp hp
    obtain ⟨singleton, singletonEdge, singletonUnique⟩ :=
      ((realize_functionOn E ![singletons, points] 0 1).mp singletonInfo.1).2 point hpnt
    have singletonIn := singletonInfo.2 point singleton hpnt singletonEdge
    obtain ⟨input, inputPair⟩ := orderedPair_exists E model singleton family
    have inputIn := ((realize_cartesian E ![reachInputs, finiteSets, wordFamilies] 0 1 2).mp reachCart input).mpr
      ⟨singleton, family, singletonIn, hfamily, inputPair⟩
    obtain ⟨result, edge, unique⟩ := ((realize_functionOn E ![reachable, reachInputs] 0 1).mp reachInfo.1).2 input inputIn
    refine ⟨result, (realize_pointReachValue E singletons reachable pair result).mpr
      ⟨point, family, singleton, input, ordered, singletonEdge, inputPair, edge⟩, ?_⟩
    intro other h
    obtain ⟨point', family', singleton', input', ordered', singletonEdge', inputPair', edge'⟩ :=
      (realize_pointReachValue E singletons reachable pair other).mp h
    obtain ⟨ep, ef⟩ := orderedPair_injective E ordered' ordered
    subst point'
    subst family'
    have es := singletonUnique singleton' singletonEdge'
    subst singleton'
    have ei := orderedPair_unique E model inputPair' inputPair
    subst input'
    exact unique other edge'
  obtain ⟨pointReach, on, edgesRaw⟩ := exists_functionGraph E model pointReachValue ![singletons, reachable] pointInputs total
  have edges (pair result : M) : EdgeSpec E pointReach pair result ↔ E pair pointInputs ∧ ∃ point family singleton input,
      OrderedPairSpec E pair point family ∧ EdgeSpec E singletons point singleton ∧
        OrderedPairSpec E input singleton family ∧ EdgeSpec E reachable input result :=
    (realize_edge E ![pointReach, pair, result] 0 1 2).symm.trans
      ((edgesRaw pair result).trans (and_congr_right fun _ => realize_pointReachValue E singletons reachable pair result))
  have map : Realize E ![pointReach, pointInputs, finiteSets] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![pointReach, pointInputs, finiteSets] 0 1 2).mpr ⟨on, ?_⟩
    intro pair result hp edge
    obtain ⟨_, point, family, singleton, input, _, singletonEdge, inputPair, inputEdge⟩ := (edges pair result).mp edge
    have inputIn := edge_mem_domain E reachInfo.1 inputEdge
    exact reachInfo.2 input result inputIn inputEdge
  refine ⟨singletons, pointInputs, pointReach, singletonMap, singletonEdges, pointCart, map, edges, ?_⟩
  intro pair result edge
  have pairIn := edge_mem_domain E ((realize_mapsTo E ![pointReach, pointInputs, finiteSets] 0 1 2).mp map).1 edge
  have resultIn := ((realize_mapsTo E ![pointReach, pointInputs, finiteSets] 0 1 2).mp map).2 pair result pairIn edge
  exact ⟨((finiteSpec result).mp resultIn).2, ((finiteSpec result).mp resultIn).1⟩



end OAI.PartitionConsistency.InternalPointFiniteReachability

end

/- InternalPointReachabilitySystem · Frederico Cançado, CC BY 4.0. -/
section

/-! The simultaneous finite-word reachability system for a transition graph. -/

namespace OAI.PartitionConsistency.InternalPointReachabilitySystem

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalFunctionSpaces
open InternalFiniteTransitionAction InternalUniformFiniteReachability InternalPointFiniteReachability

variable {M : Type*} (E : M → M → Prop)

/-- All internal graphs needed to interpret finite-word reachability from
points, together with their exact specifications. -/
structure PointReachabilitySystem (w labels points transitions : M) where
  finiteSets : M
  actionProduct : M
  action : M
  words : M
  wordFamilies : M
  evalInputs : M
  evaluation : M
  reachInputs : M
  reachable : M
  singletons : M
  pointInputs : M
  pointReach : M
  finiteSpec : ∀ s, E s finiteSets ↔ (∀ x, E x s → E x points) ∧ Realize E ![s] finiteFormula
  actionCart : Realize E ![actionProduct, finiteSets, labels] (cartesian 0 1 2)
  actionMap : Realize E ![action, actionProduct, finiteSets] (mapsTo 0 1 2)
  actionSpec : ∀ source label result, StepValue E action source label result ↔
    E source finiteSets ∧ E label labels ∧ ∀ x, E x result ↔
      ∃ point pair out, E point source ∧ OrderedPairSpec E pair label point ∧ EdgeSpec E transitions pair out ∧ E x out
  wordsSpec : Realize E ![words, w, labels] (wordCodesSet 0 1 2)
  wordFamilySpec : ∀ l, E l wordFamilies ↔ (∀ code, E code l → E code words) ∧ Realize E ![l] finiteFormula
  evalCart : Realize E ![evalInputs, finiteSets, words] (cartesian 0 1 2)
  evalMap : Realize E ![evaluation, evalInputs, finiteSets] (mapsTo 0 1 2)
  evalEdges : ∀ pair result, EdgeSpec E evaluation pair result ↔ E pair evalInputs ∧
    ∃ source code, OrderedPairSpec E pair source code ∧ WordFold E w labels action finiteSets source code result
  reachCart : Realize E ![reachInputs, finiteSets, wordFamilies] (cartesian 0 1 2)
  reachMap : Realize E ![reachable, reachInputs, finiteSets] (mapsTo 0 1 2)
  reachEdges : ∀ pair result, EdgeSpec E reachable pair result ↔ E pair reachInputs ∧
    ∃ source family, OrderedPairSpec E pair source family ∧ ∀ x, E x result ↔
      ∃ code input output, E code family ∧ OrderedPairSpec E input source code ∧ EdgeSpec E evaluation input output ∧ E x output
  singletonMap : Realize E ![singletons, points, finiteSets] (mapsTo 0 1 2)
  singletonEdges : ∀ point singleton, EdgeSpec E singletons point singleton ↔ E point points ∧ ∀ x, E x singleton ↔ x = point
  pointCart : Realize E ![pointInputs, points, wordFamilies] (cartesian 0 1 2)
  pointMap : Realize E ![pointReach, pointInputs, finiteSets] (mapsTo 0 1 2)
  pointEdges : ∀ pair result, EdgeSpec E pointReach pair result ↔ E pair pointInputs ∧ ∃ point family singleton input,
    OrderedPairSpec E pair point family ∧ EdgeSpec E singletons point singleton ∧
      OrderedPairSpec E input singleton family ∧ EdgeSpec E reachable input result
  pointFinite : ∀ pair result, EdgeSpec E pointReach pair result →
    Realize E ![result] finiteFormula ∧ ∀ x, E x result → E x points

/-- Every internal finitely branching transition graph has a uniform
finite-word reachability system. -/
theorem exists_pointReachabilitySystem (model : Models E ZF)
    {w labels points transitionProduct transitions : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (transitionCart : Realize E ![transitionProduct, labels, points] (cartesian 0 1 2))
    (transitionOn : Realize E ![transitions, transitionProduct] (functionOn 0 1))
    (transitionFinite : ∀ pair out, EdgeSpec E transitions pair out →
      Realize E ![out] finiteFormula ∧ ∀ x, E x out → E x points) :
    Nonempty (PointReachabilitySystem E w labels points transitions) := by
  obtain ⟨finiteSets, product, action, finiteSpec, cart, maps, actionSpec⟩ :=
    exists_finiteTransitionAction E model transitionCart transitionOn transitionFinite
  obtain ⟨words, wordsMeaning⟩ := exists_wordCodes E model w labels
  have wordsSpec : Realize E ![words, w, labels] (wordCodesSet 0 1 2) :=
    (realize_wordCodesSet E ![words, w, labels] 0 1 2).mpr wordsMeaning
  obtain ⟨wordFamilies, evalInputs, evaluation, reachInputs, reachable, wordFamilySpec, evalCart, evalMap,
    evalEdges, reachCart, reachMap, reachEdges⟩ :=
      exists_uniformFiniteReachability E model omegaSpec finiteSpec cart maps wordsSpec
  obtain ⟨singletons, pointInputs, pointReach, singletonMap, singletonEdges, pointCart, pointMap, pointEdges, pointFinite⟩ :=
    exists_pointFiniteReachability E model finiteSpec reachCart reachMap
  exact ⟨⟨finiteSets, product, action, words, wordFamilies, evalInputs, evaluation, reachInputs, reachable,
    singletons, pointInputs, pointReach, finiteSpec, cart, maps, actionSpec, wordsSpec, wordFamilySpec,
    evalCart, evalMap, evalEdges, reachCart, reachMap, reachEdges, singletonMap, singletonEdges, pointCart,
    pointMap, pointEdges, pointFinite⟩⟩



end OAI.PartitionConsistency.InternalPointReachabilitySystem

end

/- InternalBasisReachability · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite-word reachability in a basis under a family of operators. -/

namespace OAI.PartitionConsistency.InternalBasisReachability

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalBasisTransitionFamily InternalPointReachabilitySystem

variable {M : Type*} (E : M → M → Prop)

/-- An internal basis and an internal family of self-maps determine finite
basis transitions and the complete point-based finite-word reachability system. -/
theorem exists_basisReachability (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (operatorMap : ∀ i op, EdgeSpec E family i op → Realize E ![op, vectors, vectors] (mapsTo 0 1 2)) :
    ∃ coefficientMap supports pairSpace transitions,
      Realize E ![coefficientMap, vectors] (functionOn 0 1) ∧
      Realize E ![supports, vectors] (functionOn 0 1) ∧
      (∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
        VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph) ∧
      (∀ vector support, EdgeSpec E supports vector support ↔ E vector vectors ∧ ∃ graph,
        EdgeSpec E coefficientMap vector graph ∧ SupportSpec E basis scalarZero graph support) ∧
      Realize E ![pairSpace, indices, basis] (cartesian 0 1 2) ∧
      Realize E ![transitions, pairSpace] (functionOn 0 1) ∧
      (∀ pair support, EdgeSpec E transitions pair support ↔ E pair pairSpace ∧ ∃ i b op vector,
        OrderedPairSpec E pair i b ∧ EdgeSpec E family i op ∧ EdgeSpec E op b vector ∧ EdgeSpec E supports vector support) ∧
      (∀ pair support, EdgeSpec E transitions pair support →
        Realize E ![support] finiteFormula ∧ ∀ c, E c support → E c basis) ∧
      Nonempty (PointReachabilitySystem E w indices basis transitions) := by
  obtain ⟨coefficientMap, supports, pairSpace, transitions, coeffOn, supportOn, coeffEdges, supportEdges,
    cart, transitionOn, transitionEdges, transitionFinite⟩ :=
      exists_basisTransitions E model omegaSpec field space setup basisSpec familyOn operatorMap
  have reach := exists_pointReachabilitySystem E model omegaSpec cart transitionOn transitionFinite
  exact ⟨coefficientMap, supports, pairSpace, transitions, coeffOn, supportOn, coeffEdges, supportEdges,
    cart, transitionOn, transitionEdges, transitionFinite, reach⟩



end OAI.PartitionConsistency.InternalBasisReachability

end

/- InternalCompressedCharacters · Frederico Cançado, CC BY 4.0. -/
section

/-! First-order compressed joint characters on a finite basis subset. -/

namespace OAI.PartitionConsistency.InternalCompressedCharacters

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalBasisCoordinates

variable {M : Type*} (E : M → M → Prop)

/-- A nonzero vector supported on `d` witnesses the bit-valued joint
character of the family after restricting output coordinates to `d`. -/
def CompressedCharacter (vectors basis scalarZero zero indices family coefficientMap d character : M) : Prop :=
  ∃ vector graph, E vector vectors ∧ vector ≠ zero ∧ EdgeSpec E coefficientMap vector graph ∧
    (∀ b a, E b basis → EdgeSpec E graph b a → a ≠ scalarZero → E b d) ∧
    ∀ i op output outputGraph b a t, E i indices → EdgeSpec E family i op → EdgeSpec E op vector output →
      EdgeSpec E coefficientMap output outputGraph → E b d → EdgeSpec E graph b a → EdgeSpec E outputGraph b t →
      (E i character → t = a) ∧ (¬ E i character → t = scalarZero)

def compressedSupport : Formula 11 :=
  .all (.all (((Formula.mem 11 1).conj ((edge 10 11 12).conj ((Formula.equal 12 2).neg))).imp (Formula.mem 11 7)))

def compressedEigen : Formula 11 :=
  let premises : Formula 18 := (Formula.mem 11 4).conj ((edge 5 11 12).conj ((edge 12 9 13).conj
    ((edge 6 13 14).conj ((Formula.mem 15 7).conj ((edge 10 15 16).conj (edge 14 15 17))))))
  let conclusions : Formula 18 := ((Formula.mem 11 8).imp (Formula.equal 17 16)).conj
    (((Formula.mem 11 8).neg).imp (Formula.equal 17 2))
  .all <| .all <| .all <| .all <| .all <| .all <| .all <| premises.imp conclusions

/-- Formula with parameters vectors, basis, scalar zero, vector zero,
index set, operator family, coefficient map, coordinate subset, character. -/
def compressedCharacter : Formula 9 :=
  .ex (.ex ((Formula.mem 9 0).conj (((Formula.equal 9 3).neg).conj
    ((edge 6 9 10).conj (compressedSupport.conj compressedEigen)))))

theorem realize_compressedCharacter (vectors basis scalarZero zero indices family coefficientMap d character : M) :
    Realize E ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, character] compressedCharacter ↔
      CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  simp [compressedCharacter, compressedSupport, compressedEigen, CompressedCharacter, Realize, realize_edge,
    Fin.snoc, Fin.castLT, Fin.castPred, and_imp]

/-- Separation forms the set of characters realized by the compression to
one specified coordinate subset. -/
theorem exists_compressedCharacterSet (model : Models E ZF)
    (vectors basis scalarZero zero indices family coefficientMap d characters : M) :
    ∃ result, ∀ character, E character result ↔ E character characters ∧
      CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  obtain ⟨result, spec⟩ := (realize_separation E compressedCharacter).mp
    (model _ (IsZFAxiom.separation compressedCharacter))
      ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d] characters
  refine ⟨result, fun character => (spec character).trans ?_⟩
  have env : Fin.snoc ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d] character =
      ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, character] := by
    funext i; fin_cases i <;> rfl
  rw [env]
  exact and_congr_right fun _ => realize_compressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character

def compressedSetValue : Formula 10 :=
  .all ((Formula.mem 10 9).iff ((Formula.mem 10 7).conj
    (rename ![0, 1, 2, 3, 4, 5, 6, 8, 10] compressedCharacter)))

private theorem realize_compressedSetValue
    (vectors basis scalarZero zero indices family coefficientMap characters d result : M) :
    Realize E (Fin.snoc (Fin.snoc ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, characters] d) result)
      compressedSetValue ↔
      ∀ character, E character result ↔ E character characters ∧
        CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  have env (character : M) :
      ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, characters, d, result, character] ∘
        ![0, 1, 2, 3, 4, 5, 6, 8, 10] =
          ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, character] := by
    funext i; fin_cases i <;> rfl
  simp [compressedSetValue, Realize, realize_rename, env, realize_compressedCharacter,
    Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- One internal function assigns every supplied coordinate subset its set
of compressed bit-valued joint characters. -/
theorem exists_compressedCharacterGraph (model : Models E ZF)
    (vectors basis scalarZero zero indices family coefficientMap characters subsets : M) :
    ∃ graph, Realize E ![graph, subsets] (functionOn 0 1) ∧
      ∀ d result, EdgeSpec E graph d result ↔ E d subsets ∧ ∀ character,
        E character result ↔ E character characters ∧
          CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  have total (d : M) (_ : E d subsets) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, characters] d) result)
        compressedSetValue := by
    obtain ⟨result, spec⟩ := exists_compressedCharacterSet E model vectors basis scalarZero zero indices family coefficientMap d characters
    refine ⟨result, (realize_compressedSetValue E vectors basis scalarZero zero indices family coefficientMap characters d result).mpr spec, ?_⟩
    intro other h
    have otherSpec := (realize_compressedSetValue E vectors basis scalarZero zero indices family coefficientMap characters d other).mp h
    exact model_extensionality E model fun character => (otherSpec character).trans (spec character).symm
  obtain ⟨graph, on, edges⟩ := exists_functionGraph E model compressedSetValue
    ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, characters] subsets total
  exact ⟨graph, on, fun d result => (realize_edge E ![graph, d, result] 0 1 2).symm.trans
    ((edges d result).trans (and_congr_right fun _ => realize_compressedSetValue E vectors basis scalarZero zero indices family coefficientMap characters d result))⟩




end OAI.PartitionConsistency.InternalCompressedCharacters

end

/- InternalCompressedNonempty · Frederico Cançado, CC BY 4.0. -/
section

/-! Nonzero compressed eigenvectors require a nonempty coordinate set. -/

namespace OAI.PartitionConsistency.InternalCompressedNonempty

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalBasisCoordinateUniqueness InternalCompressedCharacters

variable {M : Type*} (E : M → M → Prop)

/-- A compressed character has a nonzero coordinate in its specified subset. -/
theorem compressedCharacter_has_coordinate (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d character : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (compressed : CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character) :
    ∃ b, E b basis ∧ E b d := by
  obtain ⟨vector, graph, vectorIn, nonzero, graphEdge, supported, _⟩ := compressed
  obtain ⟨b, coordinate, value, otherMap, bIn, _, coordinateEdge, valueNe, otherSpec, coordinateSpec⟩ :=
    nonzero_has_nonzero_basisCoordinate E model omegaSpec field space setup basisSpec vectorIn nonzero
  obtain ⟨_, otherGraph, otherEdge, valueEdge⟩ := (coordinateSpec vector value).mp coordinateEdge
  obtain ⟨code, graphCode, fold⟩ := ((coeffSpec vector graph).mp graphEdge).2
  obtain ⟨otherCode, otherGraphCode, otherFold⟩ := ((otherSpec vector otherGraph).mp otherEdge).2
  have same := basisCombinationGraph_unique E model omegaSpec field space setup basisSpec graphCode otherGraphCode fold otherFold
  subst otherGraph
  exact ⟨b, bIn, supported b value bIn valueEdge valueNe⟩

/-- The compressed-character set of an empty coordinate subset is empty. -/
theorem empty_has_no_compressedCharacter (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d character : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (empty : EmptySpec E d) :
    ¬ CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  intro compressed
  obtain ⟨b, _, hb⟩ := compressedCharacter_has_coordinate E model omegaSpec field space setup basisSpec coeffSpec compressed
  exact empty b hb




end OAI.PartitionConsistency.InternalCompressedNonempty

end

/- InternalCompressedWitnessUnique · Frederico Cançado, CC BY 4.0. -/
section

/-! A nonzero compressed eigenvector has a unique bit character. -/

namespace OAI.PartitionConsistency.InternalCompressedWitnessUnique

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis InternalBasisCoordinates
open InternalBasisCoordinateUniqueness InternalCompressedCharacters

variable {M : Type*} (E : M → M → Prop)

def CompressedWitness (vectors basis scalarZero zero indices family coefficientMap d character vector graph : M) : Prop :=
  E vector vectors ∧ vector ≠ zero ∧ EdgeSpec E coefficientMap vector graph ∧
    (∀ b a, E b basis → EdgeSpec E graph b a → a ≠ scalarZero → E b d) ∧
    ∀ i op output outputGraph b a t, E i indices → EdgeSpec E family i op → EdgeSpec E op vector output →
      EdgeSpec E coefficientMap output outputGraph → E b d → EdgeSpec E graph b a → EdgeSpec E outputGraph b t →
      (E i character → t = a) ∧ (¬ E i character → t = scalarZero)

theorem compressedCharacter_iff_witness {vectors basis scalarZero zero indices family coefficientMap d character : M} :
    CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character ↔
      ∃ vector graph, CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph := by
  rfl

/-- The coordinate graph of a nonzero compressed witness has a nonzero
coordinate inside the compression set. -/
theorem compressedWitness_has_nonzero_coordinate (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d character vector graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (witness : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph) :
    ∃ b a, E b basis ∧ E b d ∧ EdgeSpec E graph b a ∧ a ≠ scalarZero := by
  obtain ⟨vectorIn, nonzero, graphEdge, supported, _⟩ := witness
  obtain ⟨b, coordinate, value, otherMap, bIn, _, coordinateEdge, valueNe, otherSpec, coordinateSpec⟩ :=
    nonzero_has_nonzero_basisCoordinate E model omegaSpec field space setup basisSpec vectorIn nonzero
  obtain ⟨_, otherGraph, otherEdge, valueEdge⟩ := (coordinateSpec vector value).mp coordinateEdge
  obtain ⟨code, graphCode, fold⟩ := ((coeffSpec vector graph).mp graphEdge).2
  obtain ⟨otherCode, otherGraphCode, otherFold⟩ := ((otherSpec vector otherGraph).mp otherEdge).2
  have same := basisCombinationGraph_unique E model omegaSpec field space setup basisSpec graphCode otherGraphCode fold otherFold
  subst otherGraph
  exact ⟨b, value, bIn, supported b value bIn valueEdge valueNe, valueEdge, valueNe⟩

/-- If a single nonzero vector witnesses two compressed bit characters,
then those characters coincide. -/
theorem compressedWitness_character_unique (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d charA charB vector graph : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (operatorMap : ∀ i op, EdgeSpec E family i op → Realize E ![op, vectors, vectors] (mapsTo 0 1 2))
    (coeffOn : Realize E ![coefficientMap, vectors] (functionOn 0 1))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (coefficientMaps : ∀ vector graph, EdgeSpec E coefficientMap vector graph → Realize E ![graph, basis, scalars] (mapsTo 0 1 2))
    (subA : ∀ i, E i charA → E i indices) (subB : ∀ i, E i charB → E i indices)
    (witnessA : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d charA vector graph)
    (witnessB : CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d charB vector graph) :
    charA = charB := by
  classical
  obtain ⟨b, a, bIn, bd, graphValue, nonzeroA⟩ :=
    compressedWitness_has_nonzero_coordinate E model omegaSpec field space setup basisSpec coeffSpec witnessA
  have vectorIn := witnessA.1
  have compare (i : M) (hi : E i indices) : E i charA ↔ E i charB := by
    obtain ⟨op, opEdge, _⟩ := ((realize_functionOn E ![family, indices] 0 1).mp familyOn).2 i hi
    have opInfo := (realize_mapsTo E ![op, vectors, vectors] 0 1 2).mp (operatorMap i op opEdge)
    obtain ⟨output, outputEdge, _⟩ := ((realize_functionOn E ![op, vectors] 0 1).mp opInfo.1).2 vector vectorIn
    have outputIn := opInfo.2 vector output vectorIn outputEdge
    obtain ⟨outputGraph, outputGraphEdge, _⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffOn).2 output outputIn
    have outInfo := (realize_mapsTo E ![outputGraph, basis, scalars] 0 1 2).mp (coefficientMaps output outputGraph outputGraphEdge)
    obtain ⟨t, outValue, _⟩ := ((realize_functionOn E ![outputGraph, basis] 0 1).mp outInfo.1).2 b bIn
    have lawA := witnessA.2.2.2.2 i op output outputGraph b a t hi opEdge outputEdge outputGraphEdge bd graphValue outValue
    have lawB := witnessB.2.2.2.2 i op output outputGraph b a t hi opEdge outputEdge outputGraphEdge bd graphValue outValue
    constructor
    · intro inA
      by_contra notB
      exact nonzeroA ((lawA.1 inA).symm.trans (lawB.2 notB))
    · intro inB
      by_contra notA
      exact nonzeroA ((lawB.1 inB).symm.trans (lawA.2 notA))
  exact model_extensionality E model fun i => ⟨fun h => (compare i (subA i h)).mp h, fun h => (compare i (subB i h)).mpr h⟩




end OAI.PartitionConsistency.InternalCompressedWitnessUnique

end

/- InternalDefinableQuotient · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Quotients by internal equivalence relations

The carrier of equivalence classes and the quotient projection are constructed
inside an arbitrary ZF model. This is groundwork for the quotient by a
functional kernel; no vector-space quotient is asserted here.
-/

namespace OAI.PartitionConsistency.InternalDefinableQuotient

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

def EquivalenceOn (relation domain : M) : Prop :=
  (∀ x, E x domain → EdgeSpec E relation x x) ∧
  (∀ x y, E x domain → E y domain → EdgeSpec E relation x y → EdgeSpec E relation y x) ∧
  ∀ x y z, E x domain → E y domain → E z domain →
    EdgeSpec E relation x y → EdgeSpec E relation y z → EdgeSpec E relation x z

def equivalenceOn {n : ℕ} (relation domain : Fin n) : Formula n :=
  let reflexive : Formula 2 := .all ((mem 2 1).imp (edge 0 2 2))
  let symmetric : Formula 2 := .all (.all ((mem 2 1).imp ((mem 3 1).imp
    ((edge 0 2 3).imp (edge 0 3 2)))))
  let transitive : Formula 2 := .all (.all (.all ((mem 2 1).imp ((mem 3 1).imp ((mem 4 1).imp
    ((edge 0 2 3).imp ((edge 0 3 4).imp (edge 0 2 4))))))))
  rename ![relation, domain] (reflexive.conj (symmetric.conj transitive))

theorem realize_equivalenceOn {n : ℕ} (v : Fin n → M) (relation domain : Fin n) :
    Realize E v (equivalenceOn relation domain) ↔ EquivalenceOn E (v relation) (v domain) := by
  simp [equivalenceOn, EquivalenceOn, Realize, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

def EquivalenceClass (relation domain x cls : M) : Prop :=
  ∀ y, E y cls ↔ E y domain ∧ EdgeSpec E relation x y

def equivalenceClass : Formula 4 :=
  .all ((mem 4 3).iff ((mem 4 1).conj (edge 0 2 4)))

theorem realize_equivalenceClass (relation domain x cls : M) :
    Realize E (Fin.snoc (Fin.snoc ![relation, domain] x) cls) equivalenceClass ↔
      EquivalenceClass E relation domain x cls := by
  simp [equivalenceClass, EquivalenceClass, Realize, realize_edge, iff_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- Separation constructs each class uniquely, without any choice of
representatives. -/
theorem existsUnique_equivalenceClass (model : Models E ZF) (relation domain x : M) :
    ∃! cls, EquivalenceClass E relation domain x cls := by
  let p : Formula 3 := edge 0 1 2
  obtain ⟨cls, spec⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) ![relation, x] domain
  have clsSpec : EquivalenceClass E relation domain x cls := fun y =>
    (spec y).trans (and_congr_right fun _ => realize_edge E (Fin.snoc ![relation, x] y) 0 1 2)
  exact ⟨cls, clsSpec, fun other h => model_extensionality E model fun y => (h y).trans (clsSpec y).symm⟩

/-- Replacement constructs the quotient map and its set of equivalence
classes. Its equality criterion is the original relation. -/
theorem exists_quotientByEquivalence (model : Models E ZF) {relation domain : M}
    (equiv : EquivalenceOn E relation domain) :
    ∃ quotient projection,
      Realize E ![projection, domain, quotient] (surjection 0 1 2) ∧
      (∀ x cls, EdgeSpec E projection x cls ↔ E x domain ∧ EquivalenceClass E relation domain x cls) ∧
      ∀ x y clsX clsY, E x domain → E y domain → EdgeSpec E projection x clsX →
        EdgeSpec E projection y clsY → (clsX = clsY ↔ EdgeSpec E relation x y) := by
  have total (x : M) (_ : E x domain) : ∃! cls,
      Realize E (Fin.snoc (Fin.snoc ![relation, domain] x) cls) equivalenceClass := by
    obtain ⟨cls, spec, unique⟩ := existsUnique_equivalenceClass E model relation domain x
    exact ⟨cls, (realize_equivalenceClass E relation domain x cls).mpr spec,
      fun other h => unique other ((realize_equivalenceClass E relation domain x other).mp h)⟩
  obtain ⟨projection, graph, edges⟩ := exists_functionGraph E model equivalenceClass ![relation, domain] domain total
  have projectionEdges (x cls : M) : EdgeSpec E projection x cls ↔
      E x domain ∧ EquivalenceClass E relation domain x cls :=
    (realize_edge E ![projection, x, cls] 0 1 2).symm.trans
      ((edges x cls).trans (and_congr_right fun _ => realize_equivalenceClass E relation domain x cls))
  obtain ⟨quotient, quotientSpec⟩ := exists_image E model graph (fun _ h => h)
  have maps : Realize E ![projection, domain, quotient] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![projection, domain, quotient] 0 1 2).mpr
      ⟨graph, fun x cls hx edge => (quotientSpec cls).mpr ⟨x, hx, edge⟩⟩
  refine ⟨quotient, projection, (realize_surjection E ![projection, domain, quotient] 0 1 2).mpr
    ⟨maps, fun cls hc => (quotientSpec cls).mp hc⟩, projectionEdges, ?_⟩
  intro x y clsX clsY hx hy px py
  have classX := ((projectionEdges x clsX).mp px).2
  have classY := ((projectionEdges y clsY).mp py).2
  constructor
  · intro equal
    have self : E y clsY := (classY y).mpr ⟨hy, equiv.1 y hy⟩
    exact ((classX y).mp (equal.symm ▸ self)).2
  · intro xy
    apply model_extensionality E model
    intro z
    rw [classX z, classY z]
    apply and_congr_right
    intro hz
    constructor
    · intro xz
      exact equiv.2.2 y x z hy hx hz (equiv.2.1 x y hx hy xy) xz
    · intro yz
      exact equiv.2.2 x y z hx hy hz xy yz

def liftedOperationValue : Formula 4 :=
  .ex (.ex (.ex (.ex (.ex ((orderedPair 2 4 5).conj
    ((edge 1 6 4).conj ((edge 1 7 5).conj
      ((stepValue 0 6 7 8).conj (edge 1 8 3)))))))))

private theorem realize_liftedOperationValue (op projection pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![op, projection] pair) result) liftedOperationValue ↔
      ∃ a b x y z, OrderedPairSpec E pair a b ∧ EdgeSpec E projection x a ∧
        EdgeSpec E projection y b ∧ StepValue E op x y z ∧ EdgeSpec E projection z result := by
  simp [liftedOperationValue, Realize, realize_orderedPair, realize_edge, realize_stepValue]

/-- A binary operation that respects a surjective projection descends to an
internal operation on its quotient. The representatives are quantified
inside the defining formula; no global selection is made. -/
theorem exists_descendedBinaryOperation (model : Models E ZF)
    {domain quotient projection product op : M}
    (projectionSurj : Realize E ![projection, domain, quotient] (surjection 0 1 2))
    (cart : Realize E ![product, domain, domain] (cartesian 0 1 2))
    (opMap : Realize E ![op, product, domain] (mapsTo 0 1 2))
    (congruent : ∀ x x' y y' z z' a b c c', E x domain → E x' domain → E y domain → E y' domain →
      EdgeSpec E projection x a → EdgeSpec E projection x' a →
      EdgeSpec E projection y b → EdgeSpec E projection y' b →
      StepValue E op x y z → StepValue E op x' y' z' →
      EdgeSpec E projection z c → EdgeSpec E projection z' c' → c = c') :
    ∃ quotientProduct quotientOp,
      Realize E ![quotientProduct, quotient, quotient] (cartesian 0 1 2) ∧
      Realize E ![quotientOp, quotientProduct, quotient] (mapsTo 0 1 2) ∧
      ∀ a b c, StepValue E quotientOp a b c ↔ E a quotient ∧ E b quotient ∧
        ∃ x y z, E x domain ∧ E y domain ∧ EdgeSpec E projection x a ∧
          EdgeSpec E projection y b ∧ StepValue E op x y z ∧ EdgeSpec E projection z c := by
  have onto := (realize_surjection E ![projection, domain, quotient] 0 1 2).mp projectionSurj
  have pm := (realize_mapsTo E ![projection, domain, quotient] 0 1 2).mp onto.1
  have opInfo := (realize_mapsTo E ![op, product, domain] 0 1 2).mp opMap
  have opOutput (x y z : M) (hx : E x domain) (hy : E y domain) (step : StepValue E op x y z) : E z domain := by
    obtain ⟨pair, ordered, edge⟩ := step
    have inProduct := ((realize_cartesian E ![product, domain, domain] 0 1 2).mp cart pair).mpr
      ⟨x, y, hx, hy, ordered⟩
    exact opInfo.2 pair z inProduct edge
  obtain ⟨quotientProduct, quotientCart⟩ := exists_cartesian E model quotient quotient
  have total (pair : M) (hp : E pair quotientProduct) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![op, projection] pair) result) liftedOperationValue := by
    obtain ⟨a, b, ha, hb, ordered⟩ :=
      ((realize_cartesian E ![quotientProduct, quotient, quotient] 0 1 2).mp quotientCart pair).mp hp
    obtain ⟨x, hx, px⟩ := onto.2 a ha
    obtain ⟨y, hy, py⟩ := onto.2 b hb
    obtain ⟨z, ⟨hz, step⟩, _⟩ := existsUnique_stepValue E model cart opMap hx hy
    obtain ⟨result, output, _⟩ := ((realize_functionOn E ![projection, domain] 0 1).mp pm.1).2 z hz
    refine ⟨result, (realize_liftedOperationValue E op projection pair result).mpr ⟨a, b, x, y, z, ordered, px, py, step, output⟩, ?_⟩
    intro other h
    obtain ⟨a', b', x', y', z', ordered', px', py', step', output'⟩ :=
      (realize_liftedOperationValue E op projection pair other).mp h
    obtain ⟨eqA, eqB⟩ := orderedPair_injective E ordered' ordered
    subst a'
    subst b'
    have hx' := edge_mem_domain E pm.1 px'
    have hy' := edge_mem_domain E pm.1 py'
    exact (congruent x x' y y' z z' a b result other hx hx' hy hy' px px' py py' step step' output output').symm
  obtain ⟨quotientOp, graph, edges⟩ := exists_functionGraph E model liftedOperationValue ![op, projection] quotientProduct total
  have opEdges (pair result : M) : EdgeSpec E quotientOp pair result ↔ E pair quotientProduct ∧
      ∃ a b x y z, OrderedPairSpec E pair a b ∧ EdgeSpec E projection x a ∧
        EdgeSpec E projection y b ∧ StepValue E op x y z ∧ EdgeSpec E projection z result :=
    (realize_edge E ![quotientOp, pair, result] 0 1 2).symm.trans
      ((edges pair result).trans (and_congr_right fun _ => realize_liftedOperationValue E op projection pair result))
  have maps : Realize E ![quotientOp, quotientProduct, quotient] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![quotientOp, quotientProduct, quotient] 0 1 2).mpr ⟨graph, ?_⟩
    intro pair result _ edge
    obtain ⟨_, _, _, x, y, z, _, px, py, step, output⟩ := (opEdges pair result).mp edge
    have hx := edge_mem_domain E pm.1 px
    have hy := edge_mem_domain E pm.1 py
    exact pm.2 z result (opOutput x y z hx hy step) output
  refine ⟨quotientProduct, quotientOp, quotientCart, maps, ?_⟩
  intro a b c
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨inProduct, a', b', x, y, z, ordered', px, py, step, output⟩ := (opEdges pair c).mp edge
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered' ordered
    obtain ⟨a', b', ha, hb, ordered'⟩ :=
      ((realize_cartesian E ![quotientProduct, quotient, quotient] 0 1 2).mp quotientCart pair).mp inProduct
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered' ordered
    exact ⟨ha, hb, x, y, z, edge_mem_domain E pm.1 px, edge_mem_domain E pm.1 py, px, py, step, output⟩
  · rintro ⟨ha, hb, x, y, z, hx, hy, px, py, step, output⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model a b
    have inProduct := ((realize_cartesian E ![quotientProduct, quotient, quotient] 0 1 2).mp quotientCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ⟨pair, ordered, (opEdges pair c).mpr ⟨inProduct, a, b, x, y, z, ordered, px, py, step, output⟩⟩





end OAI.PartitionConsistency.InternalDefinableQuotient

end

/- InternalQuotientAction · Frederico Cançado, CC BY 4.0. -/
section

/-! Descending scalar actions through internal quotient projections. -/

namespace OAI.PartitionConsistency.InternalQuotientAction

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

def liftedActionValue : Formula 4 :=
  .ex (.ex (.ex (.ex ((orderedPair 2 4 5).conj ((edge 1 6 5).conj
    ((stepValue 0 4 6 7).conj (edge 1 7 3)))))))

private theorem realize_liftedActionValue (action projection pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![action, projection] pair) result) liftedActionValue ↔
      ∃ scalar cls vector image, OrderedPairSpec E pair scalar cls ∧ EdgeSpec E projection vector cls ∧
        StepValue E action scalar vector image ∧ EdgeSpec E projection image result := by
  simp [liftedActionValue, Realize, realize_orderedPair, realize_edge, realize_stepValue]

attribute [irreducible] liftedActionValue

/-- An action compatible with a surjective projection descends to the
quotient, without choosing representatives simultaneously. -/
theorem exists_descendedAction (model : Models E ZF)
    {scalars domain quotient projection product action : M}
    (projectionSurj : Realize E ![projection, domain, quotient] (surjection 0 1 2))
    (cart : Realize E ![product, scalars, domain] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, domain] (mapsTo 0 1 2))
    (congruent : ∀ scalar x x' z z' cls c c', E scalar scalars → E x domain → E x' domain →
      EdgeSpec E projection x cls → EdgeSpec E projection x' cls →
      StepValue E action scalar x z → StepValue E action scalar x' z' →
      EdgeSpec E projection z c → EdgeSpec E projection z' c' → c = c') :
    ∃ quotientProduct quotientAction,
      Realize E ![quotientProduct, scalars, quotient] (cartesian 0 1 2) ∧
      Realize E ![quotientAction, quotientProduct, quotient] (mapsTo 0 1 2) ∧
      ∀ scalar cls result, StepValue E quotientAction scalar cls result ↔
        E scalar scalars ∧ E cls quotient ∧ ∃ vector image, E vector domain ∧
          EdgeSpec E projection vector cls ∧ StepValue E action scalar vector image ∧
            EdgeSpec E projection image result := by
  have onto := (realize_surjection E ![projection, domain, quotient] 0 1 2).mp projectionSurj
  have pm := (realize_mapsTo E ![projection, domain, quotient] 0 1 2).mp onto.1
  have actionInfo := (realize_mapsTo E ![action, product, domain] 0 1 2).mp actionMap
  have actionOutput (scalar vector image : M) (hs : E scalar scalars) (hv : E vector domain)
      (step : StepValue E action scalar vector image) : E image domain := by
    obtain ⟨pair, ordered, edge⟩ := step
    have inProduct := ((realize_cartesian E ![product, scalars, domain] 0 1 2).mp cart pair).mpr
      ⟨scalar, vector, hs, hv, ordered⟩
    exact actionInfo.2 pair image inProduct edge
  obtain ⟨quotientProduct, quotientCart⟩ := exists_cartesian E model scalars quotient
  have total (pair : M) (hp : E pair quotientProduct) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![action, projection] pair) result) liftedActionValue := by
    obtain ⟨scalar, cls, hs, hc, ordered⟩ :=
      ((realize_cartesian E ![quotientProduct, scalars, quotient] 0 1 2).mp quotientCart pair).mp hp
    obtain ⟨vector, hv, pv⟩ := onto.2 cls hc
    obtain ⟨inputPair, inputOrdered⟩ := orderedPair_exists E model scalar vector
    have inputIn : E inputPair product :=
      ((realize_cartesian E ![product, scalars, domain] 0 1 2).mp cart inputPair).mpr
        ⟨scalar, vector, hs, hv, inputOrdered⟩
    obtain ⟨image, imageEdge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionInfo.1).2 inputPair inputIn
    have hi := actionInfo.2 inputPair image inputIn imageEdge
    have step : StepValue E action scalar vector image := ⟨inputPair, inputOrdered, imageEdge⟩
    obtain ⟨result, output, _⟩ := ((realize_functionOn E ![projection, domain] 0 1).mp pm.1).2 image hi
    refine ⟨result, (realize_liftedActionValue E action projection pair result).mpr
      ⟨scalar, cls, vector, image, ordered, pv, step, output⟩, ?_⟩
    intro other h
    obtain ⟨scalar', cls', vector', image', ordered', pv', step', output'⟩ :=
      (realize_liftedActionValue E action projection pair other).mp h
    obtain ⟨eqScalar, eqClass⟩ := orderedPair_injective E ordered' ordered
    subst scalar'; subst cls'
    have hv' := edge_mem_domain E pm.1 pv'
    exact (congruent scalar vector vector' image image' cls result other hs hv hv'
      pv pv' step step' output output').symm
  obtain ⟨quotientAction, graph, edges⟩ :=
    exists_functionGraph E model liftedActionValue ![action, projection] quotientProduct total
  have actionEdges (pair result : M) : EdgeSpec E quotientAction pair result ↔ E pair quotientProduct ∧
      ∃ scalar cls vector image, OrderedPairSpec E pair scalar cls ∧ EdgeSpec E projection vector cls ∧
        StepValue E action scalar vector image ∧ EdgeSpec E projection image result :=
    (realize_edge E ![quotientAction, pair, result] 0 1 2).symm.trans
      ((edges pair result).trans (and_congr_right fun _ => realize_liftedActionValue E action projection pair result))
  have maps : Realize E ![quotientAction, quotientProduct, quotient] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![quotientAction, quotientProduct, quotient] 0 1 2).mpr ⟨graph, ?_⟩
    intro pair result inProduct edge
    obtain ⟨scalar, cls, hs, _, ordered⟩ :=
      ((realize_cartesian E ![quotientProduct, scalars, quotient] 0 1 2).mp quotientCart pair).mp inProduct
    obtain ⟨_, scalar', cls', vector, image, ordered', pv, step, output⟩ := (actionEdges pair result).mp edge
    obtain ⟨eqScalar, eqClass⟩ := orderedPair_injective E ordered' ordered
    subst scalar'; subst cls'
    have hv := edge_mem_domain E pm.1 pv
    exact pm.2 image result (actionOutput scalar vector image hs hv step) output
  refine ⟨quotientProduct, quotientAction, quotientCart, maps, ?_⟩
  intro scalar cls result
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨inProduct, scalar', cls', vector, image, ordered', pv, step, output⟩ := (actionEdges pair result).mp edge
    obtain ⟨eqScalar, eqClass⟩ := orderedPair_injective E ordered' ordered
    subst scalar'; subst cls'
    obtain ⟨scalar', cls', hs, hc, ordered'⟩ :=
      ((realize_cartesian E ![quotientProduct, scalars, quotient] 0 1 2).mp quotientCart pair).mp inProduct
    obtain ⟨eqScalar, eqClass⟩ := orderedPair_injective E ordered' ordered
    subst scalar'; subst cls'
    exact ⟨hs, hc, vector, image, edge_mem_domain E pm.1 pv, pv, step, output⟩
  · rintro ⟨hs, hc, vector, image, _, pv, step, output⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar cls
    have inProduct := ((realize_cartesian E ![quotientProduct, scalars, quotient] 0 1 2).mp quotientCart pair).mpr
      ⟨scalar, cls, hs, hc, ordered⟩
    exact ⟨pair, ordered, (actionEdges pair result).mpr ⟨inProduct, scalar, cls, vector, image, ordered, pv, step, output⟩⟩



end OAI.PartitionConsistency.InternalQuotientAction

end

/- InternalQuotientGroup · Frederico Cançado, CC BY 4.0. -/
section

/-! Transfer internal group laws through a surjective homomorphism. -/

namespace OAI.PartitionConsistency.InternalQuotientGroup

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalDefinableQuotient

variable {M : Type*} (E : M → M → Prop)

/-- A surjective operation-preserving map transfers an internal group table
to the target operation, using only pointwise preimages. -/
theorem groupTable_of_surjectiveHom (model : Models E ZF)
    {source sourceSquare sourceOp sourceZero target targetSquare targetOp targetZero projection : M}
    (group : GroupTable E source sourceSquare sourceOp sourceZero)
    (surj : Realize E ![projection, source, target] (surjection 0 1 2))
    (targetCart : Realize E ![targetSquare, target, target] (cartesian 0 1 2))
    (targetMap : Realize E ![targetOp, targetSquare, target] (mapsTo 0 1 2))
    (zeroEdge : EdgeSpec E projection sourceZero targetZero)
    (preserves : ∀ x y z a b c, E x source → E y source →
      EdgeSpec E projection x a → EdgeSpec E projection y b → EdgeSpec E projection z c →
      StepValue E sourceOp x y z → StepValue E targetOp a b c) :
    GroupTable E target targetSquare targetOp targetZero := by
  have onto := (realize_surjection E ![projection, source, target] 0 1 2).mp surj
  have pm := (realize_mapsTo E ![projection, source, target] 0 1 2).mp onto.1
  have zeroIn := pm.2 sourceZero targetZero group.1 zeroEdge
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp group.2.1)
  have sourceResult (x y : M) (hx : E x source) (hy : E y source) :
      ∃ z, E z source ∧ StepValue E sourceOp x y z := by
    obtain ⟨z, ⟨hz, step⟩, _⟩ := existsUnique_stepValue E model sourceCart group.2.2.1 hx hy
    exact ⟨z, hz, step⟩
  have image (x : M) (hx : E x source) : ∃ a, E a target ∧ EdgeSpec E projection x a := by
    obtain ⟨a, edge, _⟩ := ((realize_functionOn E ![projection, source] 0 1).mp pm.1).2 x hx
    exact ⟨a, pm.2 x a hx edge, edge⟩
  have targetResultMem (a b c : M) (ha : E a target) (hb : E b target)
      (step : StepValue E targetOp a b c) : E c target := by
    obtain ⟨pair, ordered, edge⟩ := step
    have inProduct := ((realize_cartesian E ![targetSquare, target, target] 0 1 2).mp targetCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![targetOp, targetSquare, target] 0 1 2).mp targetMap).2 pair c inProduct edge
  have targetUnique (a b c d : M) (ha : E a target) (hb : E b target)
      (hc : StepValue E targetOp a b c) (hd : StepValue E targetOp a b d) : c = d := by
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model targetCart targetMap ha hb
    exact (unique c ⟨targetResultMem a b c ha hb hc, hc⟩).trans
      (unique d ⟨targetResultMem a b d ha hb hd, hd⟩).symm
  have cart' : Realize E ![targetSquare, target] (cartesian 0 1 1) :=
    (realize_cartesian E ![targetSquare, target] 0 1 1).mpr
      ((realize_cartesian E ![targetSquare, target, target] 0 1 2).mp targetCart)
  refine ⟨zeroIn, cart', targetMap, ?_, ?_, ?_⟩
  · intro a b c ab bc l r ha hb hc hab hbc hl hr
    obtain ⟨u, hu, pu⟩ := onto.2 a ha
    obtain ⟨v, hv, pv⟩ := onto.2 b hb
    obtain ⟨t, ht, pt⟩ := onto.2 c hc
    obtain ⟨uv, huv, suv⟩ := sourceResult u v hu hv
    obtain ⟨vt, hvt, svt⟩ := sourceResult v t hv ht
    obtain ⟨left, hleft, sl⟩ := sourceResult uv t huv ht
    obtain ⟨right, hright, sr⟩ := sourceResult u vt hu hvt
    have same := group.2.2.2.1 u v t uv vt left right hu hv ht suv svt sl sr
    subst right
    obtain ⟨aUV, haUV, puv⟩ := image uv huv
    obtain ⟨aVT, haVT, pvt⟩ := image vt hvt
    obtain ⟨out, _, pout⟩ := image left hleft
    have liftUV := preserves u v uv a b aUV hu hv pu pv puv suv
    have liftVT := preserves v t vt b c aVT hv ht pv pt pvt svt
    have liftL := preserves uv t left aUV c out huv ht puv pt pout sl
    have liftR := preserves u vt left a aVT out hu hvt pu pvt pout sr
    have eqUV := targetUnique a b ab aUV ha hb hab liftUV
    have eqVT := targetUnique b c bc aVT hb hc hbc liftVT
    subst aUV; subst aVT
    have habIn := targetResultMem a b ab ha hb hab
    have hbcIn := targetResultMem b c bc hb hc hbc
    exact (targetUnique ab c l out habIn hc hl liftL).trans
      (targetUnique a bc r out ha hbcIn hr liftR).symm
  · intro a ha
    obtain ⟨u, hu, pu⟩ := onto.2 a ha
    exact ⟨preserves sourceZero u u targetZero a a group.1 hu zeroEdge pu pu (group.2.2.2.2.1 u hu).1,
      preserves u sourceZero u a targetZero a hu group.1 pu zeroEdge pu (group.2.2.2.2.1 u hu).2⟩
  · intro a ha
    obtain ⟨u, hu, pu⟩ := onto.2 a ha
    obtain ⟨v, hv, uv, vu⟩ := group.2.2.2.2.2 u hu
    obtain ⟨b, hb, pv⟩ := image v hv
    exact ⟨b, hb, preserves u v sourceZero a b targetZero hu hv pu pv zeroEdge uv,
      preserves v u sourceZero b a targetZero hv hu pv pu zeroEdge vu⟩

/-- A compatible surjective projection carries a group structure on its
quotient and becomes a homomorphism. -/
theorem exists_quotientGroup (model : Models E ZF)
    {source sourceSquare sourceOp sourceZero target projection : M}
    (group : GroupTable E source sourceSquare sourceOp sourceZero)
    (surj : Realize E ![projection, source, target] (surjection 0 1 2))
    (congruent : ∀ x x' y y' z z' a b c c', E x source → E x' source → E y source → E y' source →
      EdgeSpec E projection x a → EdgeSpec E projection x' a → EdgeSpec E projection y b →
      EdgeSpec E projection y' b → StepValue E sourceOp x y z → StepValue E sourceOp x' y' z' →
      EdgeSpec E projection z c → EdgeSpec E projection z' c' → c = c') :
    ∃ targetSquare targetOp targetZero, GroupTable E target targetSquare targetOp targetZero ∧
      EdgeSpec E projection sourceZero targetZero ∧
      ∀ x y z a b c, E x source → E y source → EdgeSpec E projection x a →
        EdgeSpec E projection y b → EdgeSpec E projection z c →
        StepValue E sourceOp x y z → StepValue E targetOp a b c := by
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp group.2.1)
  obtain ⟨targetSquare, targetOp, targetCart, targetMap, values⟩ :=
    exists_descendedBinaryOperation E model surj sourceCart group.2.2.1 congruent
  have pm := (realize_mapsTo E ![projection, source, target] 0 1 2).mp
    ((realize_surjection E ![projection, source, target] 0 1 2).mp surj).1
  obtain ⟨targetZero, zeroEdge, _⟩ := ((realize_functionOn E ![projection, source] 0 1).mp pm.1).2 sourceZero group.1
  have preserves (x y z a b c : M) (hx : E x source) (hy : E y source)
      (px : EdgeSpec E projection x a) (py : EdgeSpec E projection y b)
      (pz : EdgeSpec E projection z c) (step : StepValue E sourceOp x y z) : StepValue E targetOp a b c :=
    (values a b c).mpr ⟨pm.2 x a hx px, pm.2 y b hy py, x, y, z, hx, hy, px, py, step, pz⟩
  exact ⟨targetSquare, targetOp, targetZero,
    groupTable_of_surjectiveHom E model group surj targetCart targetMap zeroEdge preserves, zeroEdge, preserves⟩

/-- A surjective homomorphic image of an internal commutative group is
commutative. -/
theorem quotientGroup_commutative (model : Models E ZF)
    {source sourceSquare sourceOp sourceZero target targetSquare targetOp targetZero projection : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceZero)
    (targetGroup : GroupTable E target targetSquare targetOp targetZero)
    (surj : Realize E ![projection, source, target] (surjection 0 1 2))
    (sourceComm : ∀ x y xy yx, E x source → E y source → StepValue E sourceOp x y xy →
      StepValue E sourceOp y x yx → xy = yx)
    (preserves : ∀ x y z a b c, E x source → E y source →
      EdgeSpec E projection x a → EdgeSpec E projection y b → EdgeSpec E projection z c →
      StepValue E sourceOp x y z → StepValue E targetOp a b c) :
    ∀ a b ab ba, E a target → E b target → StepValue E targetOp a b ab →
      StepValue E targetOp b a ba → ab = ba := by
  intro a b ab ba ha hb hab hba
  have onto := (realize_surjection E ![projection, source, target] 0 1 2).mp surj
  have pm := (realize_mapsTo E ![projection, source, target] 0 1 2).mp onto.1
  obtain ⟨x, hx, px⟩ := onto.2 a ha
  obtain ⟨y, hy, py⟩ := onto.2 b hb
  have scart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceGroup.2.1)
  have tcart : Realize E ![targetSquare, target, target] (cartesian 0 1 2) :=
    (realize_cartesian E ![targetSquare, target, target] 0 1 2).mpr
      ((realize_cartesian E ![targetSquare, target] 0 1 1).mp targetGroup.2.1)
  obtain ⟨xy, ⟨hxy, xyStep⟩, _⟩ := existsUnique_stepValue E model scart sourceGroup.2.2.1 hx hy
  obtain ⟨yx, ⟨_, yxStep⟩, _⟩ := existsUnique_stepValue E model scart sourceGroup.2.2.1 hy hx
  have same := sourceComm x y xy yx hx hy xyStep yxStep
  subst yx
  obtain ⟨c, pc, _⟩ := ((realize_functionOn E ![projection, source] 0 1).mp pm.1).2 xy hxy
  have hc := pm.2 xy c hxy pc
  have hcAB := preserves x y xy a b c hx hy px py pc xyStep
  have hcBA := preserves y x xy b a c hy hx py px pc yxStep
  have resultMem (u v z : M) (hu : E u target) (hv : E v target) (step : StepValue E targetOp u v z) : E z target := by
    obtain ⟨pair, ordered, edge⟩ := step
    have inProduct := ((realize_cartesian E ![targetSquare, target, target] 0 1 2).mp tcart pair).mpr ⟨u, v, hu, hv, ordered⟩
    exact ((realize_mapsTo E ![targetOp, targetSquare, target] 0 1 2).mp targetGroup.2.2.1).2 pair z inProduct edge
  obtain ⟨_, _, uniqueAB⟩ := existsUnique_stepValue E model tcart targetGroup.2.2.1 ha hb
  obtain ⟨_, _, uniqueBA⟩ := existsUnique_stepValue E model tcart targetGroup.2.2.1 hb ha
  exact ((uniqueAB ab ⟨resultMem a b ab ha hb hab, hab⟩).trans (uniqueAB c ⟨hc, hcAB⟩).symm).trans
    ((uniqueBA ba ⟨resultMem b a ba hb ha hba, hba⟩).trans (uniqueBA c ⟨hc, hcBA⟩).symm).symm







end OAI.PartitionConsistency.InternalQuotientGroup

end

/- InternalQuotientModuleLaws · Frederico Cançado, CC BY 4.0. -/
section

/-! Scalar-action laws transferred through an internal surjection. -/

namespace OAI.PartitionConsistency.InternalQuotientModuleLaws

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionVectorSpace InternalQuotientGroup
open InternalQuotientAction

variable {M : Type*} (E : M → M → Prop)

/-- A functional operation graph has a unique result on each ordered pair. -/
theorem operation_value_unique (model : Models E ZF) {op domain x y a b : M}
    (graph : Realize E ![op, domain] (functionOn 0 1))
    (left : StepValue E op x y a) (right : StepValue E op x y b) : a = b := by
  obtain ⟨p, pp, ep⟩ := left
  obtain ⟨q, pq, eq⟩ := right
  have same : q = p := orderedPair_unique E model pq pp
  subst q
  have domainIn := edge_mem_domain E graph ep
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![op, domain] 0 1).mp graph).2 p domainIn
  exact (unique a ep).trans (unique b eq).symm

/-- Associativity and the identity law of a scalar action descend through a
surjective action homomorphism. -/
theorem quotientAction_assoc_and_unit (model : Models E ZF)
    {scalars add mul zero one source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetProduct targetAction projection : M}
    (sourceSpace : VectorSpaceTable E scalars add mul zero one source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (oneIn : E one scalars)
    (surj : Realize E ![projection, source, target] (surjection 0 1 2))
    (targetMap : Realize E ![targetAction, targetProduct, target] (mapsTo 0 1 2))
    (preserves : ∀ scalar x z cls result, E scalar scalars → E x source →
      EdgeSpec E projection x cls → EdgeSpec E projection z result →
      StepValue E sourceAction scalar x z → StepValue E targetAction scalar cls result) :
    (∀ a b ab f bf l r, E a scalars → E b scalars → E ab scalars → E f target →
      StepValue E mul a b ab → StepValue E targetAction b f bf → StepValue E targetAction a bf l →
      StepValue E targetAction ab f r → l = r) ∧
    ∀ f r, E f target → StepValue E targetAction one f r → r = f := by
  have onto := (realize_surjection E ![projection, source, target] 0 1 2).mp surj
  have pm := (realize_mapsTo E ![projection, source, target] 0 1 2).mp onto.1
  have actionInfo := (realize_mapsTo E ![sourceAction, sourceProduct, source] 0 1 2).mp sourceSpace.actionMap
  have targetGraph := ((realize_mapsTo E ![targetAction, targetProduct, target] 0 1 2).mp targetMap).1
  have image (x : M) (hx : E x source) : ∃ cls, E cls target ∧ EdgeSpec E projection x cls := by
    obtain ⟨cls, edge, _⟩ := ((realize_functionOn E ![projection, source] 0 1).mp pm.1).2 x hx
    exact ⟨cls, pm.2 x cls hx edge, edge⟩
  have actionResult (a x : M) (ha : E a scalars) (hx : E x source) :
      ∃ y, E y source ∧ StepValue E sourceAction a x y := by
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model a x
    have pairIn := ((realize_cartesian E ![sourceProduct, scalars, source] 0 1 2).mp sourceSpace.productCart pair).mpr
      ⟨a, x, ha, hx, ordered⟩
    obtain ⟨y, edge, _⟩ := ((realize_functionOn E ![sourceAction, sourceProduct] 0 1).mp actionInfo.1).2 pair pairIn
    exact ⟨y, actionInfo.2 pair y pairIn edge, pair, ordered, edge⟩
  constructor
  · intro a b ab f bf l r ha hb hab hf scalarStep bfStep leftStep rightStep
    obtain ⟨u, hu, pu⟩ := onto.2 f hf
    obtain ⟨bu, hbu, bStep⟩ := actionResult b u hb hu
    obtain ⟨left, hleft, sourceLeft⟩ := actionResult a bu ha hbu
    obtain ⟨right, hright, sourceRight⟩ := actionResult ab u hab hu
    have same := sourceSpace.actionAssoc a b ab u bu left right ha hb hab hu scalarStep bStep sourceLeft sourceRight
    subst right
    obtain ⟨bf', _, pbu⟩ := image bu hbu
    obtain ⟨result, _, pleft⟩ := image left hleft
    have bfLift := preserves b u bu f bf' hb hu pu pbu bStep
    have sameBF := operation_value_unique E model targetGraph bfStep bfLift
    subst bf'
    have leftLift := preserves a bu left bf result ha hbu pbu pleft sourceLeft
    have rightLift := preserves ab u left f result hab hu pu pleft sourceRight
    exact (operation_value_unique E model targetGraph leftStep leftLift).trans
      (operation_value_unique E model targetGraph rightStep rightLift).symm
  · intro f r hf resultStep
    obtain ⟨u, hu, pu⟩ := onto.2 f hf
    obtain ⟨unitValue, _, unitStep⟩ := actionResult one u oneIn hu
    have same := sourceSpace.actionUnit u unitValue hu unitStep
    subst unitValue
    exact operation_value_unique E model targetGraph resultStep (preserves one u u f f oneIn hu pu pu unitStep)

/-- Both distributive laws transfer through a surjective map preserving
addition and scalar action. -/
theorem quotientAction_distributive (model : Models E ZF)
    {scalars add mul zero one source sourceSquare sourceAdd sourceZero sourceProduct sourceAction
      target targetSquare targetAdd targetProduct targetAction projection : M}
    (sourceSpace : VectorSpaceTable E scalars add mul zero one source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (surj : Realize E ![projection, source, target] (surjection 0 1 2))
    (targetAddMap : Realize E ![targetAdd, targetSquare, target] (mapsTo 0 1 2))
    (targetActionMap : Realize E ![targetAction, targetProduct, target] (mapsTo 0 1 2))
    (preservesAdd : ∀ x y z a b c, E x source → E y source → EdgeSpec E projection x a →
      EdgeSpec E projection y b → EdgeSpec E projection z c → StepValue E sourceAdd x y z → StepValue E targetAdd a b c)
    (preservesAction : ∀ scalar x z cls result, E scalar scalars → E x source →
      EdgeSpec E projection x cls → EdgeSpec E projection z result →
      StepValue E sourceAction scalar x z → StepValue E targetAction scalar cls result) :
    (∀ a f g fg af ag l r, E a scalars → E f target → E g target →
      StepValue E targetAdd f g fg → StepValue E targetAction a f af → StepValue E targetAction a g ag →
      StepValue E targetAction a fg l → StepValue E targetAdd af ag r → l = r) ∧
    ∀ a b ab f af bf l r, E a scalars → E b scalars → E ab scalars → E f target →
      StepValue E add a b ab → StepValue E targetAction a f af → StepValue E targetAction b f bf →
      StepValue E targetAction ab f l → StepValue E targetAdd af bf r → l = r := by
  have onto := (realize_surjection E ![projection, source, target] 0 1 2).mp surj
  have pm := (realize_mapsTo E ![projection, source, target] 0 1 2).mp onto.1
  have targetAddGraph := ((realize_mapsTo E ![targetAdd, targetSquare, target] 0 1 2).mp targetAddMap).1
  have targetActionGraph := ((realize_mapsTo E ![targetAction, targetProduct, target] 0 1 2).mp targetActionMap).1
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceSpace.additiveGroup.2.1)
  have actionInfo := (realize_mapsTo E ![sourceAction, sourceProduct, source] 0 1 2).mp sourceSpace.actionMap
  have image (x : M) (hx : E x source) : ∃ cls, E cls target ∧ EdgeSpec E projection x cls := by
    obtain ⟨cls, edge, _⟩ := ((realize_functionOn E ![projection, source] 0 1).mp pm.1).2 x hx
    exact ⟨cls, pm.2 x cls hx edge, edge⟩
  have sumResult (x y : M) (hx : E x source) (hy : E y source) :
      ∃ z, E z source ∧ StepValue E sourceAdd x y z := by
    obtain ⟨z, ⟨hz, step⟩, _⟩ := existsUnique_stepValue E model sourceCart sourceSpace.additiveGroup.2.2.1 hx hy
    exact ⟨z, hz, step⟩
  have actionResult (a x : M) (ha : E a scalars) (hx : E x source) :
      ∃ y, E y source ∧ StepValue E sourceAction a x y := by
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model a x
    have pairIn := ((realize_cartesian E ![sourceProduct, scalars, source] 0 1 2).mp sourceSpace.productCart pair).mpr
      ⟨a, x, ha, hx, ordered⟩
    obtain ⟨y, edge, _⟩ := ((realize_functionOn E ![sourceAction, sourceProduct] 0 1).mp actionInfo.1).2 pair pairIn
    exact ⟨y, actionInfo.2 pair y pairIn edge, pair, ordered, edge⟩
  constructor
  · intro a f g fg af ag l r ha hf hg fgStep afStep agStep leftStep rightStep
    obtain ⟨u, hu, pu⟩ := onto.2 f hf
    obtain ⟨v, hv, pv⟩ := onto.2 g hg
    obtain ⟨uv, huv, uvStep⟩ := sumResult u v hu hv
    obtain ⟨au, hau, auStep⟩ := actionResult a u ha hu
    obtain ⟨av, hav, avStep⟩ := actionResult a v ha hv
    obtain ⟨left, hleft, leftSource⟩ := actionResult a uv ha huv
    obtain ⟨right, _, rightSource⟩ := sumResult au av hau hav
    have same := sourceSpace.vectorDistrib a u v uv au av left right ha hu hv uvStep auStep avStep leftSource rightSource
    subst right
    obtain ⟨fg', _, puv⟩ := image uv huv
    obtain ⟨af', _, pau⟩ := image au hau
    obtain ⟨ag', _, pav⟩ := image av hav
    obtain ⟨result, _, pleft⟩ := image left hleft
    have eqFG := operation_value_unique E model targetAddGraph fgStep (preservesAdd u v uv f g fg' hu hv pu pv puv uvStep)
    have eqAF := operation_value_unique E model targetActionGraph afStep (preservesAction a u au f af' ha hu pu pau auStep)
    have eqAG := operation_value_unique E model targetActionGraph agStep (preservesAction a v av g ag' ha hv pv pav avStep)
    subst fg'; subst af'; subst ag'
    have leftLift := preservesAction a uv left fg result ha huv puv pleft leftSource
    have rightLift := preservesAdd au av left af ag result hau hav pau pav pleft rightSource
    exact (operation_value_unique E model targetActionGraph leftStep leftLift).trans
      (operation_value_unique E model targetAddGraph rightStep rightLift).symm
  · intro a b ab f af bf l r ha hb hab hf scalarStep afStep bfStep leftStep rightStep
    obtain ⟨u, hu, pu⟩ := onto.2 f hf
    obtain ⟨au, hau, auStep⟩ := actionResult a u ha hu
    obtain ⟨bu, hbu, buStep⟩ := actionResult b u hb hu
    obtain ⟨left, hleft, leftSource⟩ := actionResult ab u hab hu
    obtain ⟨right, _, rightSource⟩ := sumResult au bu hau hbu
    have same := sourceSpace.scalarDistrib a b ab u au bu left right ha hb hab hu scalarStep auStep buStep leftSource rightSource
    subst right
    obtain ⟨af', _, pau⟩ := image au hau
    obtain ⟨bf', _, pbu⟩ := image bu hbu
    obtain ⟨result, _, pleft⟩ := image left hleft
    have eqAF := operation_value_unique E model targetActionGraph afStep (preservesAction a u au f af' ha hu pu pau auStep)
    have eqBF := operation_value_unique E model targetActionGraph bfStep (preservesAction b u bu f bf' hb hu pu pbu buStep)
    subst af'; subst bf'
    have leftLift := preservesAction ab u left f result hab hu pu pleft leftSource
    have rightLift := preservesAdd au bu left af bf result hau hbu pau pbu pleft rightSource
    exact (operation_value_unique E model targetActionGraph leftStep leftLift).trans
      (operation_value_unique E model targetAddGraph rightStep rightLift).symm

/-- A compatible internal quotient of a vector-space table has a vector-space
table, and the quotient projection preserves addition and scalar action. -/
theorem exists_quotientVectorSpace_of_compatibleSurjection (model : Models E ZF)
    {scalars add mul zero one source sourceSquare sourceAdd sourceZero sourceProduct sourceAction target projection : M}
    (sourceSpace : VectorSpaceTable E scalars add mul zero one source sourceSquare sourceAdd sourceZero sourceProduct sourceAction)
    (oneIn : E one scalars)
    (surj : Realize E ![projection, source, target] (surjection 0 1 2))
    (addCongruent : ∀ x x' y y' z z' a b c c', E x source → E x' source → E y source → E y' source →
      EdgeSpec E projection x a → EdgeSpec E projection x' a → EdgeSpec E projection y b →
      EdgeSpec E projection y' b → StepValue E sourceAdd x y z → StepValue E sourceAdd x' y' z' →
      EdgeSpec E projection z c → EdgeSpec E projection z' c' → c = c')
    (actionCongruent : ∀ scalar x x' z z' cls c c', E scalar scalars → E x source → E x' source →
      EdgeSpec E projection x cls → EdgeSpec E projection x' cls →
      StepValue E sourceAction scalar x z → StepValue E sourceAction scalar x' z' →
      EdgeSpec E projection z c → EdgeSpec E projection z' c' → c = c') :
    ∃ targetSquare targetAdd targetZero targetProduct targetAction,
      VectorSpaceTable E scalars add mul zero one target targetSquare targetAdd targetZero targetProduct targetAction ∧
      EdgeSpec E projection sourceZero targetZero ∧
      (∀ x y z a b c, E x source → E y source → EdgeSpec E projection x a →
        EdgeSpec E projection y b → EdgeSpec E projection z c → StepValue E sourceAdd x y z → StepValue E targetAdd a b c) ∧
      ∀ scalar x z cls result, E scalar scalars → E x source → EdgeSpec E projection x cls →
        EdgeSpec E projection z result → StepValue E sourceAction scalar x z → StepValue E targetAction scalar cls result := by
  obtain ⟨targetSquare, targetAdd, targetZero, targetGroup, zeroEdge, preservesAdd⟩ :=
    exists_quotientGroup E model sourceSpace.additiveGroup surj addCongruent
  obtain ⟨targetProduct, targetAction, targetCart, targetMap, actionValues⟩ :=
    exists_descendedAction E model surj sourceSpace.productCart sourceSpace.actionMap actionCongruent
  have pm := (realize_mapsTo E ![projection, source, target] 0 1 2).mp
    ((realize_surjection E ![projection, source, target] 0 1 2).mp surj).1
  have preservesAction (scalar x z cls result : M) (hs : E scalar scalars) (hx : E x source)
      (px : EdgeSpec E projection x cls) (pz : EdgeSpec E projection z result)
      (step : StepValue E sourceAction scalar x z) : StepValue E targetAction scalar cls result :=
    (actionValues scalar cls result).mpr ⟨hs, pm.2 x cls hx px, x, z, hx, px, step, pz⟩
  have comm := quotientGroup_commutative E model sourceSpace.additiveGroup targetGroup surj sourceSpace.addComm preservesAdd
  have laws := quotientAction_assoc_and_unit E model sourceSpace oneIn surj targetMap preservesAction
  have distrib := quotientAction_distributive E model sourceSpace surj targetGroup.2.2.1 targetMap preservesAdd preservesAction
  exact ⟨targetSquare, targetAdd, targetZero, targetProduct, targetAction,
    ⟨targetGroup, comm, targetCart, targetMap, laws.1, laws.2, distrib.1, distrib.2⟩,
    zeroEdge, preservesAdd, preservesAction⟩







end OAI.PartitionConsistency.InternalQuotientModuleLaws

end

/- InternalSubspaceCosets · Frederico Cançado, CC BY 4.0. -/
section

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



def cosetPair : Formula 3 := .ex (.ex ((orderedPair 2 3 4).conj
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








end OAI.PartitionConsistency.InternalSubspaceCosets

end

/- InternalFunctionalKernel · Frederico Cançado, CC BY 4.0. -/
section

/-! The kernel of a scalar linear functional on an internal subspace. -/

namespace OAI.PartitionConsistency.InternalFunctionalKernel

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionVectorSpace InternalFields
open InternalSubspaceCosets InternalAdditiveFunctional

variable {M : Type*} (E : M → M → Prop)

def isKernelMember : Formula 3 := edge 0 2 1

private theorem realize_isKernelMember (hom scalarZero x : M) :
    Realize E (Fin.snoc ![hom, scalarZero] x) isKernelMember ↔ EdgeSpec E hom x scalarZero := by
  simp only [isKernelMember, realize_edge]
  rfl

/-- The zero fiber of a scalar linear functional on an internal subspace is
itself a closed subspace of the ambient internal vector space. -/
theorem exists_functionalKernel (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result →
      StepValue E scalarMul scalar value result) :
    ∃ kernel, (∀ x, E x kernel ↔ E x subspace ∧ EdgeSpec E hom x scalarZero) ∧
      SubspaceClosure E scalars vectors add zero action kernel := by
  obtain ⟨kernel, kernelSpec⟩ := (realize_separation E isKernelMember).mp
    (model _ (IsZFAxiom.separation isKernelMember)) ![hom, scalarZero] subspace
  have spec (x : M) : E x kernel ↔ E x subspace ∧ EdgeSpec E hom x scalarZero :=
    (kernelSpec x).trans (and_congr_right fun _ => realize_isKernelMember E hom scalarZero x)
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have hm := (realize_mapsTo E ![hom, subspace, scalars] 0 1 2).mp functional.1
  have homValue (x : M) (hx : E x subspace) : ∃ value, E value scalars ∧ EdgeSpec E hom x value := by
    obtain ⟨value, edge, _⟩ := ((realize_functionOn E ![hom, subspace] 0 1).mp hm.1).2 x hx
    exact ⟨value, hm.2 x value hx edge, edge⟩
  obtain ⟨zeroImage, zeroImageIn, zeroImageEdge⟩ := homValue zero sub.zeroIn
  obtain ⟨sum, ⟨_, sumStep⟩, _⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 zeroImageIn zeroImageIn
  have same := functional.2 zero zero zero zeroImage zeroImage zeroImage sum sub.zeroIn sub.zeroIn
    (space.additiveGroup.2.2.2.2.1 zero space.additiveGroup.1).1 zeroImageEdge zeroImageEdge zeroImageEdge sumStep
  subst sum
  obtain ⟨inverse, inverseIn, inverseStep, _⟩ := scalarGroup.2.2.2.2.2 zeroImage zeroImageIn
  have zeroEq := scalarGroup.2.2.2.1 zeroImage zeroImage inverse zeroImage scalarZero scalarZero zeroImage
    zeroImageIn zeroImageIn inverseIn sumStep inverseStep inverseStep (scalarGroup.2.2.2.2.1 zeroImage zeroImageIn).2
  have zeroEdge : EdgeSpec E hom zero scalarZero := zeroEq ▸ zeroImageEdge
  refine ⟨kernel, spec, ?_⟩
  refine ⟨fun x hx => sub.subset x ((spec x).mp hx).1, (spec zero).mpr ⟨sub.zeroIn, zeroEdge⟩, ?_, ?_, ?_⟩
  · intro x y z hx hy step
    obtain ⟨hxW, hxZero⟩ := (spec x).mp hx
    obtain ⟨hyW, hyZero⟩ := (spec y).mp hy
    have hzW := sub.addClosed x y z hxW hyW step
    obtain ⟨value, _, hzValue⟩ := homValue z hzW
    have scalarStep := (scalarGroup.2.2.2.2.1 scalarZero scalarGroup.1).1
    have same := functional.2 x y z scalarZero scalarZero value scalarZero hxW hyW step hxZero hyZero hzValue scalarStep
    exact (spec z).mpr ⟨hzW, same ▸ hzValue⟩
  · intro x hx
    obtain ⟨hxW, hxZero⟩ := (spec x).mp hx
    obtain ⟨inverse, inverseW, inverseStep, reverseStep⟩ := sub.inverseClosed x hxW
    obtain ⟨value, valueIn, inverseEdge⟩ := homValue inverse inverseW
    have scalarStep := (scalarGroup.2.2.2.2.1 value valueIn).1
    have same := functional.2 x inverse zero scalarZero value scalarZero value hxW inverseW
      inverseStep hxZero inverseEdge zeroEdge scalarStep
    exact ⟨inverse, (spec inverse).mpr ⟨inverseW, same.symm ▸ inverseEdge⟩, inverseStep, reverseStep⟩
  · intro scalar x z hs hx step
    obtain ⟨hxW, hxZero⟩ := (spec x).mp hx
    have hzW := sub.scaleClosed scalar x z hs hxW step
    obtain ⟨value, valueIn, hzValue⟩ := homValue z hzW
    have scalarStep := scalePreserves scalar x z scalarZero value hs hxW step hxZero hzValue
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap hs scalarGroup.1
    have same := (unique value ⟨valueIn, scalarStep⟩).trans
      (unique scalarZero ⟨scalarGroup.1, field.scalarLaws.zeroAbsorbs scalar hs⟩).symm
    exact (spec z).mpr ⟨hzW, same ▸ hzValue⟩

/-- The ambient space modulo the kernel of a functional on a subspace is an
internal vector space; a vector maps to zero exactly when it is in that kernel. -/
theorem exists_functionalKernelQuotient (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result →
      StepValue E scalarMul scalar value result) :
    ∃ kernel quotient projection quotientSquare quotientAdd quotientZero quotientProduct quotientAction,
      (∀ x, E x kernel ↔ E x subspace ∧ EdgeSpec E hom x scalarZero) ∧
      Realize E ![projection, vectors, quotient] (surjection 0 1 2) ∧
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one quotient quotientSquare quotientAdd quotientZero quotientProduct quotientAction ∧
      EdgeSpec E projection zero quotientZero ∧
      (∀ x cx, E x vectors → EdgeSpec E projection x cx →
        (cx = quotientZero ↔ E x subspace ∧ EdgeSpec E hom x scalarZero)) ∧
      (∀ x y z cx cy cz, E x vectors → E y vectors → EdgeSpec E projection x cx → EdgeSpec E projection y cy →
        EdgeSpec E projection z cz → StepValue E add x y z → StepValue E quotientAdd cx cy cz) ∧
      ∀ scalar x z cx cz, E scalar scalars → E x vectors → EdgeSpec E projection x cx → EdgeSpec E projection z cz →
        StepValue E action scalar x z → StepValue E quotientAction scalar cx cz := by
  obtain ⟨kernel, kernelSpec, kernelClosed⟩ := exists_functionalKernel E model field space sub functional scalePreserves
  obtain ⟨quotient, projection, qSquare, qAdd, qZero, qProduct, qAction, surj, qSpace, zeroEdge,
    zeroClass, _, addPreserves, actionPreserves⟩ :=
      exists_subspaceQuotientVectorSpace E model space field.scalarLaws.oneIn kernelClosed
  refine ⟨kernel, quotient, projection, qSquare, qAdd, qZero, qProduct, qAction,
    kernelSpec, surj, qSpace, zeroEdge, ?_, addPreserves, actionPreserves⟩
  intro x cx hx edge
  exact (zeroClass x cx hx edge).trans (kernelSpec x)





end OAI.PartitionConsistency.InternalFunctionalKernel

end

/- InternalFunctionalDecomposition · Frederico Cançado, CC BY 4.0. -/
section

/-! Decomposition relative to a normalized internal functional. -/

namespace OAI.PartitionConsistency.InternalFunctionalDecomposition

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionVectorSpace InternalFields
open InternalSubspaceCosets InternalAdditiveFunctional InternalFunctionalKernel InternalQuotientModuleLaws

variable {M : Type*} (E : M → M → Prop)

/-- If a functional sends `witness` to one, every vector in its domain is
the sum of a kernel vector and its functional value times `witness`. -/
theorem functional_decomposition (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom witness x value : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result →
      StepValue E scalarMul scalar value result)
    (witnessIn : E witness subspace) (witnessOne : EdgeSpec E hom witness one)
    (xIn : E x subspace) (xValue : EdgeSpec E hom x value) :
    ∃ scaled difference, E scaled subspace ∧ E difference subspace ∧
      StepValue E action value witness scaled ∧ StepValue E add difference scaled x ∧
      EdgeSpec E hom difference scalarZero := by
  obtain ⟨kernel, kernelSpec, kernelClosed⟩ := exists_functionalKernel E model field space sub functional scalePreserves
  have zeroEdge := ((kernelSpec zero).mp kernelClosed.zeroIn).2
  have scalarGroup := field.scalarLaws.addGroup
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have vectorCart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  have hm := (realize_mapsTo E ![hom, subspace, scalars] 0 1 2).mp functional.1
  have valueIn := hm.2 x value xIn xValue
  have homValue (z : M) (hz : E z subspace) : ∃ image, E image scalars ∧ EdgeSpec E hom z image := by
    obtain ⟨image, edge, _⟩ := ((realize_functionOn E ![hom, subspace] 0 1).mp hm.1).2 z hz
    exact ⟨image, hm.2 z image hz edge, edge⟩
  obtain ⟨pair, ordered⟩ := orderedPair_exists E model value witness
  have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
    ⟨value, witness, valueIn, sub.subset witness witnessIn, ordered⟩
  have am := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  obtain ⟨scaled, scaleEdge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp am.1).2 pair pairIn
  have scaleStep : StepValue E action value witness scaled := ⟨pair, ordered, scaleEdge⟩
  have scaledW := sub.scaleClosed value witness scaled valueIn witnessIn scaleStep
  obtain ⟨scaledImage, scaledImageIn, scaledImageEdge⟩ := homValue scaled scaledW
  have scaledScalar := scalePreserves value witness scaled one scaledImage valueIn witnessIn scaleStep witnessOne scaledImageEdge
  have scaledEq := field.mulComm value one scaledImage value valueIn field.scalarLaws.oneIn
    scaledScalar (field.scalarLaws.mulUnit value valueIn)
  have scaledValue : EdgeSpec E hom scaled value := scaledEq ▸ scaledImageEdge
  obtain ⟨inverse, inverseW, scaledInv, invScaled⟩ := sub.inverseClosed scaled scaledW
  have inverseIn := sub.subset inverse inverseW
  obtain ⟨inverseImage, inverseImageIn, inverseImageEdge⟩ := homValue inverse inverseW
  obtain ⟨sum, ⟨_, sumStep⟩, _⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 inverseImageIn valueIn
  have sumZero := functional.2 inverse scaled zero inverseImage value scalarZero sum inverseW scaledW
    invScaled inverseImageEdge scaledValue zeroEdge sumStep
  have sumStepZero : StepValue E scalarAdd inverseImage value scalarZero := sumZero.symm ▸ sumStep
  obtain ⟨sum', ⟨_, sumStep'⟩, _⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 valueIn inverseImageIn
  have commEq := field.scalarLaws.addComm inverseImage value scalarZero sum' inverseImageIn valueIn sumStepZero sumStep'
  have reverseZero : StepValue E scalarAdd value inverseImage scalarZero := commEq.symm ▸ sumStep'
  obtain ⟨difference, ⟨differenceIn, diffStep⟩, _⟩ :=
    existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 (sub.subset x xIn) inverseIn
  have differenceW := sub.addClosed x inverse difference xIn inverseW diffStep
  obtain ⟨differenceImage, _, differenceEdge⟩ := homValue difference differenceW
  have differenceZero := functional.2 x inverse difference value inverseImage differenceImage scalarZero xIn inverseW
    diffStep xValue inverseImageEdge differenceEdge reverseZero
  have diffZeroEdge : EdgeSpec E hom difference scalarZero := differenceZero ▸ differenceEdge
  obtain ⟨out, ⟨_, outStep⟩, _⟩ :=
    existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 differenceIn (sub.subset scaled scaledW)
  have outEq := space.additiveGroup.2.2.2.1 x inverse scaled difference zero out x
    (sub.subset x xIn) inverseIn (sub.subset scaled scaledW) diffStep invScaled outStep
    (space.additiveGroup.2.2.2.2.1 x (sub.subset x xIn)).2
  exact ⟨scaled, difference, scaledW, differenceW, scaleStep, outEq ▸ outStep, diffZeroEdge⟩

/-- In the quotient by the kernel, the image of a subspace vector is its
functional value times the image of a normalized witness. -/
theorem functional_quotient_relation (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom witness
      quotient projection qSquare qAdd qZero qProduct qAction qWitness : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result →
      StepValue E scalarMul scalar value result)
    (qSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one quotient qSquare qAdd qZero qProduct qAction)
    (projectionMap : Realize E ![projection, vectors, quotient] (mapsTo 0 1 2))
    (zeroClass : ∀ x cx, E x vectors → EdgeSpec E projection x cx →
      (cx = qZero ↔ E x subspace ∧ EdgeSpec E hom x scalarZero))
    (addPreserves : ∀ x y z cx cy cz, E x vectors → E y vectors → EdgeSpec E projection x cx → EdgeSpec E projection y cy →
      EdgeSpec E projection z cz → StepValue E add x y z → StepValue E qAdd cx cy cz)
    (actionPreserves : ∀ scalar x z cx cz, E scalar scalars → E x vectors → EdgeSpec E projection x cx → EdgeSpec E projection z cz →
      StepValue E action scalar x z → StepValue E qAction scalar cx cz)
    (witnessIn : E witness subspace) (witnessOne : EdgeSpec E hom witness one)
    (witnessEdge : EdgeSpec E projection witness qWitness) :
    qWitness ≠ qZero ∧ ∀ x value qx, E x subspace → EdgeSpec E hom x value → EdgeSpec E projection x qx →
      StepValue E qAction value qWitness qx := by
  have pm := (realize_mapsTo E ![projection, vectors, quotient] 0 1 2).mp projectionMap
  have hm := (realize_mapsTo E ![hom, subspace, scalars] 0 1 2).mp functional.1
  have witnessV := sub.subset witness witnessIn
  have qWitnessIn := pm.2 witness qWitness witnessV witnessEdge
  constructor
  · intro equal
    have witnessZero := ((zeroClass witness qWitness witnessV witnessEdge).mp equal).2
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![hom, subspace] 0 1).mp hm.1).2 witness witnessIn
    have oneEq := (unique one witnessOne).trans (unique scalarZero witnessZero).symm
    exact field.distinct oneEq.symm
  · intro x value qx xIn xValue qxEdge
    obtain ⟨scaled, difference, scaledW, differenceW, scaleStep, diffScaled, diffZero⟩ :=
      functional_decomposition E model field space sub functional scalePreserves witnessIn witnessOne xIn xValue
    have scaledIn := sub.subset scaled scaledW
    have differenceIn := sub.subset difference differenceW
    obtain ⟨qScaled, qScaledEdge, _⟩ := ((realize_functionOn E ![projection, vectors] 0 1).mp pm.1).2 scaled scaledIn
    obtain ⟨qDifference, qDifferenceEdge, _⟩ := ((realize_functionOn E ![projection, vectors] 0 1).mp pm.1).2 difference differenceIn
    have qScaledIn := pm.2 scaled qScaled scaledIn qScaledEdge
    have qDifferenceZero := (zeroClass difference qDifference differenceIn qDifferenceEdge).mpr ⟨differenceW, diffZero⟩
    subst qDifference
    have qSum := addPreserves difference scaled x qZero qScaled qx differenceIn scaledIn qDifferenceEdge qScaledEdge qxEdge diffScaled
    have qUnit := (qSpace.additiveGroup.2.2.2.2.1 qScaled qScaledIn).1
    have qAddGraph := ((realize_mapsTo E ![qAdd, qSquare, quotient] 0 1 2).mp qSpace.additiveGroup.2.2.1).1
    have equal : qx = qScaled := operation_value_unique E model qAddGraph qSum qUnit
    have valueIn := hm.2 x value xIn xValue
    have qScale := actionPreserves value witness scaled qWitness qScaled valueIn witnessV witnessEdge qScaledEdge scaleStep
    exact equal.symm ▸ qScale

/-- A normalized scalar functional on the kernel quotient composes with the
projection to extend the original functional. -/
theorem functional_extends_of_quotient_separator (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom witness
      quotient projection qSquare qAdd qZero qProduct qAction qWitness separator : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result)
    (qSpace : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one quotient qSquare qAdd qZero qProduct qAction)
    (projectionMap : Realize E ![projection, vectors, quotient] (mapsTo 0 1 2))
    (zeroClass : ∀ x cx, E x vectors → EdgeSpec E projection x cx →
      (cx = qZero ↔ E x subspace ∧ EdgeSpec E hom x scalarZero))
    (addPreserves : ∀ x y z cx cy cz, E x vectors → E y vectors → EdgeSpec E projection x cx → EdgeSpec E projection y cy →
      EdgeSpec E projection z cz → StepValue E add x y z → StepValue E qAdd cx cy cz)
    (actionPreserves : ∀ scalar x z cx cz, E scalar scalars → E x vectors → EdgeSpec E projection x cx → EdgeSpec E projection z cz →
      StepValue E action scalar x z → StepValue E qAction scalar cx cz)
    (witnessIn : E witness subspace) (witnessOne : EdgeSpec E hom witness one)
    (witnessEdge : EdgeSpec E projection witness qWitness)
    (separatorAdd : AdditiveFunctional E quotient scalars qAdd scalarAdd separator)
    (separatorScale : ∀ scalar x z value result, E scalar scalars → E x quotient →
      StepValue E qAction scalar x z → EdgeSpec E separator x value → EdgeSpec E separator z result →
      StepValue E scalarMul scalar value result)
    (separatorOne : EdgeSpec E separator qWitness one) :
    ∃ extension, AdditiveFunctional E vectors scalars add scalarAdd extension ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E extension x value → EdgeSpec E extension z result → StepValue E scalarMul scalar value result) ∧
      ∀ x value, E x subspace → EdgeSpec E hom x value → EdgeSpec E extension x value := by
  obtain ⟨extension, extensionMap, extensionEdges⟩ := exists_composition E model projectionMap separatorAdd.1
  have pm := (realize_mapsTo E ![projection, vectors, quotient] 0 1 2).mp projectionMap
  have sm := (realize_mapsTo E ![separator, quotient, scalars] 0 1 2).mp separatorAdd.1
  have qRelation := (functional_quotient_relation E model field space sub functional scalePreserves qSpace projectionMap
    zeroClass addPreserves actionPreserves witnessIn witnessOne witnessEdge).2
  have addLaw : AdditiveFunctional E vectors scalars add scalarAdd extension := by
    refine ⟨extensionMap, ?_⟩
    intro x y z vx vy vz sum hx hy sourceStep ex ey ez scalarStep
    obtain ⟨_, qx, px, sx⟩ := (extensionEdges x vx).mp ex
    obtain ⟨_, qy, py, sy⟩ := (extensionEdges y vy).mp ey
    obtain ⟨hz, qz, pz, sz⟩ := (extensionEdges z vz).mp ez
    have qxIn := pm.2 x qx hx px
    have qyIn := pm.2 y qy hy py
    have qStep := addPreserves x y z qx qy qz hx hy px py pz sourceStep
    exact separatorAdd.2 qx qy qz vx vy vz sum qxIn qyIn qStep sx sy sz scalarStep
  have scaleLaw : ∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
      EdgeSpec E extension x value → EdgeSpec E extension z result → StepValue E scalarMul scalar value result := by
    intro scalar x z value result hs hx sourceStep ex ez
    obtain ⟨_, qx, px, sx⟩ := (extensionEdges x value).mp ex
    obtain ⟨_, qz, pz, sz⟩ := (extensionEdges z result).mp ez
    have qxIn := pm.2 x qx hx px
    exact separatorScale scalar qx qz value result hs qxIn
      (actionPreserves scalar x z qx qz hs hx px pz sourceStep) sx sz
  refine ⟨extension, addLaw, scaleLaw, ?_⟩
  intro x value hx edge
  have xV := sub.subset x hx
  obtain ⟨qx, qxEdge, _⟩ := ((realize_functionOn E ![projection, vectors] 0 1).mp pm.1).2 x xV
  have qxIn := pm.2 x qx xV qxEdge
  obtain ⟨result, resultEdge, _⟩ := ((realize_functionOn E ![separator, quotient] 0 1).mp sm.1).2 qx qxIn
  have resultIn := sm.2 qx result qxIn resultEdge
  have hm := (realize_mapsTo E ![hom, subspace, scalars] 0 1 2).mp functional.1
  have valueIn := hm.2 x value hx edge
  have qWitnessIn := pm.2 witness qWitness (sub.subset witness witnessIn) witnessEdge
  have scalarStep := separatorScale value qWitness qx one result valueIn qWitnessIn
    (qRelation x value qx hx edge qxEdge) separatorOne resultEdge
  have same := field.mulComm value one result value valueIn field.scalarLaws.oneIn
    scalarStep (field.scalarLaws.mulUnit value valueIn)
  have separatorValue : EdgeSpec E separator qx value := same ▸ resultEdge
  exact (extensionEdges x value).mpr ⟨xV, qx, qxEdge, separatorValue⟩

/-- Point separation on internal vector spaces extends a normalized scalar
functional from a closed subspace to the ambient space. -/
theorem functional_extends_of_point_separation (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom witness : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result)
    (witnessIn : E witness subspace) (witnessOne : EdgeSpec E hom witness one)
    (separates : ∀ quotient qSquare qAdd qZero qProduct qAction point,
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one quotient qSquare qAdd qZero qProduct qAction →
      E point quotient → point ≠ qZero → ∃ separator,
        AdditiveFunctional E quotient scalars qAdd scalarAdd separator ∧
        (∀ scalar x z value result, E scalar scalars → E x quotient → StepValue E qAction scalar x z →
          EdgeSpec E separator x value → EdgeSpec E separator z result → StepValue E scalarMul scalar value result) ∧
        EdgeSpec E separator point one) :
    ∃ extension, AdditiveFunctional E vectors scalars add scalarAdd extension ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E extension x value → EdgeSpec E extension z result → StepValue E scalarMul scalar value result) ∧
      ∀ x value, E x subspace → EdgeSpec E hom x value → EdgeSpec E extension x value := by
  obtain ⟨kernel, quotient, projection, qSquare, qAdd, qZero, qProduct, qAction, _, surj, qSpace, _,
    zeroClass, addPreserves, actionPreserves⟩ :=
      exists_functionalKernelQuotient E model field space sub functional scalePreserves
  have projectionMap := ((realize_surjection E ![projection, vectors, quotient] 0 1 2).mp surj).1
  have pm := (realize_mapsTo E ![projection, vectors, quotient] 0 1 2).mp projectionMap
  have witnessV := sub.subset witness witnessIn
  obtain ⟨qWitness, witnessEdge, _⟩ := ((realize_functionOn E ![projection, vectors] 0 1).mp pm.1).2 witness witnessV
  have qWitnessIn := pm.2 witness qWitness witnessV witnessEdge
  have qWitnessNonzero := (functional_quotient_relation E model field space sub functional scalePreserves qSpace projectionMap
    zeroClass addPreserves actionPreserves witnessIn witnessOne witnessEdge).1
  obtain ⟨separator, separatorAdd, separatorScale, separatorOne⟩ :=
    separates quotient qSquare qAdd qZero qProduct qAction qWitness qSpace qWitnessIn qWitnessNonzero
  exact functional_extends_of_quotient_separator E model field space sub functional scalePreserves qSpace projectionMap
    zeroClass addPreserves actionPreserves witnessIn witnessOne witnessEdge separatorAdd separatorScale separatorOne

/-- A nonzero scalar value can be normalized to one inside the subspace. -/
theorem functional_normalized_witness (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom x value : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result)
    (hx : E x subspace) (edge : EdgeSpec E hom x value) (nonzero : value ≠ scalarZero) :
    ∃ witness, E witness subspace ∧ EdgeSpec E hom witness one := by
  have hm := (realize_mapsTo E ![hom, subspace, scalars] 0 1 2).mp functional.1
  have valueIn := hm.2 x value hx edge
  obtain ⟨inverse, inverseIn, mulStep⟩ := field.inverse value valueIn nonzero
  obtain ⟨pair, ordered⟩ := orderedPair_exists E model inverse x
  have pairIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart pair).mpr
    ⟨inverse, x, inverseIn, sub.subset x hx, ordered⟩
  have actionMap := (realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap
  obtain ⟨witness, actionEdge, _⟩ := ((realize_functionOn E ![action, product] 0 1).mp actionMap.1).2 pair pairIn
  have actionStep : StepValue E action inverse x witness := ⟨pair, ordered, actionEdge⟩
  have witnessIn := sub.scaleClosed inverse x witness inverseIn hx actionStep
  obtain ⟨image, imageEdge, _⟩ := ((realize_functionOn E ![hom, subspace] 0 1).mp hm.1).2 witness witnessIn
  have scalarStep := scalePreserves inverse x witness value image inverseIn hx actionStep edge imageEdge
  have eq := field.mulComm inverse value image one inverseIn valueIn scalarStep mulStep
  exact ⟨witness, witnessIn, eq ▸ imageEdge⟩

/-- A zero scalar functional exists on every internal vector carrier. -/
theorem exists_zeroScalarFunctional (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors add action : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one) :
    ∃ hom, AdditiveFunctional E vectors scalars add scalarAdd hom ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result) ∧
      ∀ x value, EdgeSpec E hom x value ↔ E x vectors ∧ value = scalarZero := by
  let p : Formula 3 := Formula.equal 2 0
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc ![scalarZero] x) y) p ↔ y = scalarZero := by rfl
  have total (x : M) (_ : E x vectors) : ∃! y, Realize E (Fin.snoc (Fin.snoc ![scalarZero] x) y) p :=
    ⟨scalarZero, (meaning x scalarZero).mpr rfl, fun y h => (meaning x y).mp h⟩
  obtain ⟨hom, graph, edges⟩ := exists_functionGraph E model p ![scalarZero] vectors total
  have spec (x value : M) : EdgeSpec E hom x value ↔ E x vectors ∧ value = scalarZero :=
    (realize_edge E ![hom, x, value] 0 1 2).symm.trans
      ((edges x value).trans (and_congr_right fun _ => meaning x value))
  have maps : Realize E ![hom, vectors, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![hom, vectors, scalars] 0 1 2).mpr ⟨graph, fun x value _ edge =>
      ((spec x value).mp edge).2.symm ▸ field.scalarLaws.addGroup.1⟩
  have cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have addLaw : AdditiveFunctional E vectors scalars add scalarAdd hom := by
    refine ⟨maps, ?_⟩
    intro x y z vx vy vz sum _ _ _ ex ey ez scalarStep
    have eqX := ((spec x vx).mp ex).2
    have eqY := ((spec y vy).mp ey).2
    have eqZ := ((spec z vz).mp ez).2
    subst vx; subst vy; subst vz
    have zeroStep := (field.scalarLaws.addGroup.2.2.2.2.1 scalarZero field.scalarLaws.addGroup.1).1
    exact operation_value_unique E model
      ((realize_mapsTo E ![scalarAdd, scalarSquare, scalars] 0 1 2).mp field.scalarLaws.addGroup.2.2.1).1 zeroStep scalarStep
  refine ⟨hom, addLaw, ?_, spec⟩
  intro scalar x z value result hs _ _ ex ez
  have eqX := ((spec x value).mp ex).2
  have eqZ := ((spec z result).mp ez).2
  subst value; subst result
  exact field.scalarLaws.zeroAbsorbs scalar hs

/-- Point separation for internal vector spaces implies extension of every
scalar linear functional from a closed internal subspace. -/
theorem scalarFunctional_extension_of_point_separation (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action subspace hom : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (functional : AdditiveFunctional E subspace scalars add scalarAdd hom)
    (scalePreserves : ∀ scalar x z value result, E scalar scalars → E x subspace →
      StepValue E action scalar x z → EdgeSpec E hom x value → EdgeSpec E hom z result → StepValue E scalarMul scalar value result)
    (separates : ∀ quotient qSquare qAdd qZero qProduct qAction point,
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one quotient qSquare qAdd qZero qProduct qAction →
      E point quotient → point ≠ qZero → ∃ separator,
        AdditiveFunctional E quotient scalars qAdd scalarAdd separator ∧
        (∀ scalar x z value result, E scalar scalars → E x quotient → StepValue E qAction scalar x z →
          EdgeSpec E separator x value → EdgeSpec E separator z result → StepValue E scalarMul scalar value result) ∧
        EdgeSpec E separator point one) :
    ∃ extension, AdditiveFunctional E vectors scalars add scalarAdd extension ∧
      (∀ scalar x z value result, E scalar scalars → E x vectors → StepValue E action scalar x z →
        EdgeSpec E extension x value → EdgeSpec E extension z result → StepValue E scalarMul scalar value result) ∧
      ∀ x value, E x subspace → EdgeSpec E hom x value → EdgeSpec E extension x value := by
  classical
  by_cases nonzero : ∃ x value, E x subspace ∧ EdgeSpec E hom x value ∧ value ≠ scalarZero
  · obtain ⟨x, value, hx, edge, ne⟩ := nonzero
    obtain ⟨witness, witnessIn, witnessOne⟩ :=
      functional_normalized_witness E model field space sub functional scalePreserves hx edge ne
    exact functional_extends_of_point_separation E model field space sub functional scalePreserves witnessIn witnessOne separates
  · obtain ⟨extension, extAdd, extScale, extSpec⟩ := exists_zeroScalarFunctional E model field (vectors := vectors) (add := add) (action := action)
    refine ⟨extension, extAdd, extScale, ?_⟩
    intro x value hx edge
    have zero : value = scalarZero := by
      by_contra ne
      exact nonzero ⟨x, value, hx, edge, ne⟩
    exact (extSpec x value).mpr ⟨sub.subset x hx, zero⟩














end OAI.PartitionConsistency.InternalFunctionalDecomposition

end
