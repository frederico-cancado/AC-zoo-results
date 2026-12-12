import InternalFiniteLinearSortedSupports
import InternalFunctionSpaces
import InternalPointwiseOperations
import InternalSubspaceCosets
import InternalFields

/-! Canonical pivot coordinates for sets of finitely supported functions. -/

namespace OAI.PartitionConsistency.InternalCanonicalPivotCoordinates

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteLinearOrder InternalFunctionSpaces InternalPointwiseOperations
open InternalWordFold InternalFunctionVectorSpace InternalPointwiseLaws InternalSubspaceCosets InternalFields

variable {M : Type*} (E : M → M → Prop)

/-- A pivot is the least nonzero coordinate of some member of the family. -/
def PivotCoordinate (family domain zero relation coordinate : M) : Prop :=
  E coordinate domain ∧ ∃ vector value, E vector family ∧ EdgeSpec E vector coordinate value ∧ value ≠ zero ∧
    ∀ earlier, E earlier domain → EdgeSpec E relation earlier coordinate → EdgeSpec E vector earlier zero

private def pivotCoordinate : Formula 5 :=
  .ex (.ex ((Formula.mem 5 0).conj ((edge 5 4 6).conj (((Formula.equal 6 2).neg).conj
    (.all (((Formula.mem 7 1).conj (edge 3 7 4)).imp (edge 5 7 2)))))))

private theorem realize_pivotCoordinate (family domain zero relation coordinate : M) :
    Realize E (Fin.snoc ![family, domain, zero, relation] coordinate) pivotCoordinate ↔
      ∃ vector value, E vector family ∧ EdgeSpec E vector coordinate value ∧ value ≠ zero ∧
        ∀ earlier, E earlier domain → EdgeSpec E relation earlier coordinate → EdgeSpec E vector earlier zero := by
  simp [pivotCoordinate, Realize, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred]

/-- A nonzero finitely supported function has a least nonzero coordinate in
any internal linear order on its coordinate domain. -/
theorem nonzero_has_leastCoordinate (model : Models E ZF)
    {domain scalars zero vectors zeroVector relation vector : M}
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (linear : LinearOn E relation domain) (vectorIn : E vector vectors) (nonzero : vector ≠ zeroVector) :
    ∃ coordinate value, E coordinate domain ∧ EdgeSpec E vector coordinate value ∧ value ≠ zero ∧
      ∀ earlier, E earlier domain → EdgeSpec E relation earlier coordinate → EdgeSpec E vector earlier zero := by
  classical
  obtain ⟨maps, support, supportFinite, supportSpec⟩ := (finite vector).mp vectorIn
  have vm := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp maps
  have zm := (realize_mapsTo E ![zeroVector, domain, scalars] 0 1 2).mp ((finite zeroVector).mp zeroIn).1
  have supportSub (x : M) (hx : E x support) : E x domain := ((supportSpec x).mp hx).1
  have inhabited : ∃ x, E x support := by
    by_contra empty
    apply nonzero
    apply graph_eq_of_edges E model vm.1 zm.1
    intro x y
    constructor
    · intro edge
      have xIn := InternalWordInduction.edge_mem_domain E vm.1 edge
      have yZero : y = zero := by
        by_contra yNe
        exact empty ⟨x, (supportSpec x).mpr ⟨xIn, y, edge, yNe⟩⟩
      exact (zeroValues x y).mpr ⟨xIn, yZero⟩
    · intro edge
      obtain ⟨xIn, yZero⟩ := (zeroValues x y).mp edge
      obtain ⟨v, ve, _⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vm.1).2 x xIn
      have vZero : v = zero := by
        by_contra vNe
        exact empty ⟨x, (supportSpec x).mpr ⟨xIn, v, ve, vNe⟩⟩
      exact (vZero.trans yZero.symm) ▸ ve
  obtain ⟨coordinate, least, _⟩ := finite_set_has_unique_least E model supportFinite supportSub linear inhabited
  obtain ⟨coordinateIn, value, valueEdge, valueNe⟩ := (supportSpec coordinate).mp least.1
  refine ⟨coordinate, value, coordinateIn, valueEdge, valueNe, ?_⟩
  intro earlier earlierIn before
  have notSupport : ¬ E earlier support := by
    intro earlierSupport
    rcases least.2 earlier earlierSupport with equal | after
    · subst earlier
      exact linear.1 coordinate coordinateIn before
    · exact linear.1 coordinate coordinateIn
        (linear.2.1 coordinate earlier coordinate coordinateIn earlierIn coordinateIn after before)
  obtain ⟨v, edge, _⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vm.1).2 earlier earlierIn
  have eq : v = zero := by
    by_contra ne
    exact notSupport ((supportSpec earlier).mpr ⟨earlierIn, v, edge, ne⟩)
  exact eq ▸ edge

/-- Separation collects all pivot coordinates, and every nonzero member has
a nonzero entry at one of those pivots. -/
theorem exists_pivotCoordinateSet (model : Models E ZF)
    {domain scalars zero vectors zeroVector relation family : M}
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (linear : LinearOn E relation domain) (familySub : ∀ v, E v family → E v vectors) :
    ∃ pivots, (∀ p, E p pivots ↔ PivotCoordinate E family domain zero relation p) ∧
      ∀ v, E v family → v ≠ zeroVector → ∃ p a,
        E p pivots ∧ EdgeSpec E v p a ∧ a ≠ zero := by
  obtain ⟨pivots, spec⟩ := (realize_separation E pivotCoordinate).mp
    (model _ (IsZFAxiom.separation pivotCoordinate)) ![family, domain, zero, relation] domain
  have pivotSpec (p : M) : E p pivots ↔ PivotCoordinate E family domain zero relation p :=
    (spec p).trans (and_congr_right fun _ => realize_pivotCoordinate E family domain zero relation p)
  refine ⟨pivots, pivotSpec, ?_⟩
  intro v hv ne
  obtain ⟨p, a, hp, edge, aNe, before⟩ :=
    nonzero_has_leastCoordinate E model finite zeroIn zeroValues linear (familySub v hv) ne
  exact ⟨p, a, (pivotSpec p).mpr ⟨hp, v, a, hv, edge, aNe, before⟩, edge, aNe⟩

/-- If every nonzero vector in a subspace has a nonzero pivot entry, then
the pivot coordinates separate the subspace's vectors. -/
theorem pivotCoordinates_separate_subspace (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      subspace pivots x y : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (zeroValues : ∀ a b, EdgeSpec E zeroVector a b ↔ E a domain ∧ b = zero)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (pivotsSub : ∀ p, E p pivots → E p domain)
    (coverage : ∀ v, E v subspace → v ≠ zeroVector → ∃ p a,
      E p pivots ∧ EdgeSpec E v p a ∧ a ≠ zero)
    (hx : E x subspace) (hy : E y subspace)
    (agree : ∀ p a, E p pivots → (EdgeSpec E x p a ↔ EdgeSpec E y p a)) : x = y := by
  classical
  have xIn := sub.subset x hx
  have yIn := sub.subset y hy
  obtain ⟨negative, negativeSub, yNegative, negativeY⟩ := sub.inverseClosed y hy
  have negativeIn := sub.subset negative negativeSub
  have vectorCart : Realize E ![vectorSquare, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![vectorSquare, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![vectorSquare, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨difference, ⟨differenceIn, differenceStep⟩, _⟩ :=
    existsUnique_stepValue E model vectorCart space.additiveGroup.2.2.1 xIn negativeIn
  have differenceSub := sub.addClosed x negative difference hx negativeSub differenceStep
  have differenceZero : difference = zeroVector := by
    by_contra ne
    obtain ⟨p, value, hp, differenceValue, valueNe⟩ := coverage difference differenceSub ne
    have pIn := pivotsSub p hp
    have xMap := (realize_mapsTo E ![x, domain, scalars] 0 1 2).mp ((finite x).mp xIn).1
    have nMap := (realize_mapsTo E ![negative, domain, scalars] 0 1 2).mp ((finite negative).mp negativeIn).1
    have dMap := (realize_mapsTo E ![difference, domain, scalars] 0 1 2).mp ((finite difference).mp differenceIn).1
    obtain ⟨a, xa, _⟩ := ((realize_functionOn E ![x, domain] 0 1).mp xMap.1).2 p pIn
    obtain ⟨b, nb, _⟩ := ((realize_functionOn E ![negative, domain] 0 1).mp nMap.1).2 p pIn
    have ya := (agree p a hp).mp xa
    have aIn := xMap.2 p a pIn xa
    have bIn := nMap.2 p b pIn nb
    have valueIn := dMap.2 p value pIn differenceValue
    have scalarDifference := pointwise_value E pointwise xIn negativeIn differenceStep pIn xa nb differenceValue
    have scalarZero := pointwise_value E pointwise yIn negativeIn yNegative pIn ya nb
      ((zeroValues p zero).mpr ⟨pIn, rfl⟩)
    have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.addGroup.2.2.1 aIn bIn
    exact valueNe ((unique value ⟨valueIn, scalarDifference⟩).trans
      (unique zero ⟨field.scalarLaws.addGroup.1, scalarZero⟩).symm)
  subst difference
  have equal := space.additiveGroup.2.2.2.1 x negative y zeroVector zeroVector y x xIn negativeIn yIn
    differenceStep negativeY (space.additiveGroup.2.2.2.2.1 y yIn).1
    (space.additiveGroup.2.2.2.2.1 x xIn).2
  exact equal.symm

/-- A normalized pivot row has value one at its own pivot and zero at all
other pivots. Membership in the subspace is part of the specification. -/
def NormalizedPivotRow (subspace pivots zero one pivot vector : M) : Prop :=
  E vector subspace ∧ ∀ p a, E p pivots →
    (EdgeSpec E vector p a ↔ (p = pivot ∧ a = one) ∨ (p ≠ pivot ∧ a = zero))

/-- For a given pivot, at most one normalized row exists in the subspace.
This is the uniqueness half of the canonical replacement construction. -/
theorem normalizedPivotRow_unique (model : Models E ZF)
    {domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      subspace pivots pivot x y : M}
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (zeroValues : ∀ a b, EdgeSpec E zeroVector a b ↔ E a domain ∧ b = zero)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (pivotsSub : ∀ p, E p pivots → E p domain)
    (coverage : ∀ v, E v subspace → v ≠ zeroVector → ∃ p a,
      E p pivots ∧ EdgeSpec E v p a ∧ a ≠ zero)
    (rowX : NormalizedPivotRow E subspace pivots zero one pivot x)
    (rowY : NormalizedPivotRow E subspace pivots zero one pivot y) : x = y := by
  apply pivotCoordinates_separate_subspace E model field space finite pointwise zeroValues sub pivotsSub coverage rowX.1 rowY.1
  intro p a hp
  exact (rowX.2 p a hp).trans (rowY.2 p a hp).symm

#print axioms nonzero_has_leastCoordinate
#print axioms exists_pivotCoordinateSet
#print axioms pivotCoordinates_separate_subspace
#print axioms normalizedPivotRow_unique

end OAI.PartitionConsistency.InternalCanonicalPivotCoordinates
