import InternalDiscreteCover

/-!
# The internal zero-one metric and its ball topology

The distance values are the internal empty set and its singleton. The
zero-one triangle condition is expressed directly; this file does not
construct the reals or interpret these values as real numbers.
-/

namespace OAI.PartitionConsistency.InternalZeroOneMetric

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
  InternalDiscreteCover InternalOrdinalCoverSelections

variable {M : Type*} (E : M → M → Prop)

/-- The zero-one distance graph is defined on the internal square. -/
def ZeroOneDistance (zero one square dist space : M) : Prop :=
  (∀ x, ¬ E x zero) ∧ PairSpec E one zero zero ∧ zero ≠ one ∧
  Realize E ![square, space, space] (cartesian 0 1 2) ∧
  Realize E ![dist, square] (functionOn 0 1) ∧
  ∀ x y pair value, E x space → E y space → OrderedPairSpec E pair x y →
    (EdgeSpec E dist pair value ↔
      (x = y ∧ value = zero ∨ x ≠ y ∧ value = one))

theorem exists_zeroOneDistance (model : Models E ZF) (space : M) :
    ∃ zero one square dist, ZeroOneDistance E zero one square dist space :=
  InternalDiscreteCover.exists_zeroOneDistance E model space

/-- On points in the space, the zero-distance relation is equality and the
one-distance relation is inequality. -/
theorem distance_zero_iff {zero one square dist space x y pair : M}
    (metric : ZeroOneDistance E zero one square dist space)
    (hx : E x space) (hy : E y space) (pairSpec : OrderedPairSpec E pair x y) :
    EdgeSpec E dist pair zero ↔ x = y := by
  rw [metric.2.2.2.2.2 x y pair zero hx hy pairSpec]
  constructor
  · rintro (⟨eq, _⟩ | ⟨_, eq⟩)
    · exact eq
    · exact (metric.2.2.1 eq).elim
  · intro eq
    exact Or.inl ⟨eq, rfl⟩

theorem distance_one_iff {zero one square dist space x y pair : M}
    (metric : ZeroOneDistance E zero one square dist space)
    (hx : E x space) (hy : E y space) (pairSpec : OrderedPairSpec E pair x y) :
    EdgeSpec E dist pair one ↔ x ≠ y := by
  rw [metric.2.2.2.2.2 x y pair one hx hy pairSpec]
  constructor
  · rintro (⟨_, eq⟩ | ⟨ne, _⟩)
    · exact (metric.2.2.1 eq.symm).elim
    · exact ne
  · intro ne
    exact Or.inr ⟨ne, rfl⟩

/-- The zero-one triangle condition: if the endpoints have distance one,
at least one of the two intermediate distances is one. -/
theorem zeroOne_triangle {zero one square dist space x y z xy yz xz : M}
    (metric : ZeroOneDistance E zero one square dist space)
    (hx : E x space) (hy : E y space) (hz : E z space)
    (hxy : OrderedPairSpec E xy x y) (hyz : OrderedPairSpec E yz y z)
    (hxz : OrderedPairSpec E xz x z) (apart : EdgeSpec E dist xz one) :
    EdgeSpec E dist xy one ∨ EdgeSpec E dist yz one := by
  have ne := (distance_one_iff E metric hx hz hxz).mp apart
  by_cases eq : x = y
  · right
    exact (distance_one_iff E metric hy hz hyz).mpr (fun h => ne (eq.trans h))
  · left
    exact (distance_one_iff E metric hx hy hxy).mpr eq

/-- The unit ball consists of points with zero distance from the center. -/
def UnitBall (dist space center ball zero : M) : Prop :=
  ∀ y, E y ball ↔ E y space ∧ ∃ pair, OrderedPairSpec E pair center y ∧
    EdgeSpec E dist pair zero

/-- Every unit ball is exactly the singleton of its center. -/
theorem unitBall_iff_singleton (model : Models E ZF)
    {zero one square dist space center ball : M}
    (metric : ZeroOneDistance E zero one square dist space)
    (centerIn : E center space) :
    UnitBall E dist space center ball zero ↔ PairSpec E ball center center := by
  constructor
  · intro ballSpec y
    rw [ballSpec y]
    constructor
    · rintro ⟨hy, pair, ordered, edge⟩
      have eq := (distance_zero_iff E metric centerIn hy ordered).mp edge
      exact Or.inl eq.symm
    · intro h
      have eq : y = center := h.elim id id
      subst y
      obtain ⟨pair, ordered⟩ := orderedPair_exists E model center center
      exact ⟨centerIn, pair, ordered, (distance_zero_iff E metric centerIn centerIn ordered).mpr rfl⟩
  · intro singleton y
    rw [singleton y]
    constructor
    · intro h
      have eq : y = center := h.elim id id
      subst y
      obtain ⟨pair, ordered⟩ := orderedPair_exists E model center center
      exact ⟨centerIn, pair, ordered, (distance_zero_iff E metric centerIn centerIn ordered).mpr rfl⟩
    · rintro ⟨hy, pair, ordered, edge⟩
      have eq := (distance_zero_iff E metric centerIn hy ordered).mp edge
      exact Or.inl eq.symm

/-- Openness with respect to unit balls of the zero-one distance. -/
def ZeroOneOpen (dist space zero U : M) : Prop :=
  (∀ y, E y U → E y space) ∧
  ∀ center, E center U → ∃ ball,
    UnitBall E dist space center ball zero ∧ ∀ y, E y ball → E y U

/-- The unit-ball topology of a zero-one distance is the discrete topology. -/
theorem zeroOneOpen_iff_subset (model : Models E ZF)
    {zero one square dist space U : M}
    (metric : ZeroOneDistance E zero one square dist space) :
    ZeroOneOpen E dist space zero U ↔ ∀ y, E y U → E y space := by
  constructor
  · exact And.left
  · intro sub
    refine ⟨sub, ?_⟩
    intro center hc
    obtain ⟨ball, singleton⟩ := unorderedPair_exists E model center center
    refine ⟨ball, (unitBall_iff_singleton E model metric (sub center hc)).mpr singleton, ?_⟩
    intro y hy
    rcases (singleton y).mp hy with eq | eq <;> exact eq.symm ▸ hc

/-- The internally existing zero-one distance induces the internal powerset
topology through its unit balls. -/
theorem exists_zeroOneDistance_with_discrete_topology (model : Models E ZF) (space : M) :
    ∃ zero one square dist opens,
      ZeroOneDistance E zero one square dist space ∧ Topology E space opens ∧
      ∀ U, E U opens ↔ ZeroOneOpen E dist space zero U := by
  obtain ⟨zero, one, square, dist, metric⟩ := exists_zeroOneDistance E model space
  obtain ⟨opens, top, powerset⟩ := exists_discreteTopology E model space
  exact ⟨zero, one, square, dist, opens, metric, top,
    fun U => (powerset U).trans (zeroOneOpen_iff_subset E model metric).symm⟩

/-- Point-bounded ordinal decompositions for covers open in a zero-one
metric's unit-ball topology. -/
def ZeroOneMetricCoverDecomposition (bound : M) : Prop :=
  ∀ space zero one square dist family, ZeroOneDistance E zero one square dist space →
    (∀ U, E U family → ZeroOneOpen E dist space zero U) →
    (∀ x, E x space → ∃ U, E U family ∧ E x U) →
    CoverResult E bound family space

/-- The zero-one metric cover assertion is equivalent to bounded multiple
selection in every ZF model. -/
theorem zeroOneMetricCover_iff_boundedMultipleSelection (model : Models E ZF)
    {bound : M} :
    ZeroOneMetricCoverDecomposition E bound ↔ BoundedMultipleSelection E bound := by
  constructor
  · intro cover
    apply (discreteCover_iff_boundedMultipleSelection E model).mp
    intro space family subsets covered
    obtain ⟨zero, one, square, dist, metric⟩ := exists_zeroOneDistance E model space
    apply cover space zero one square dist family metric
    · intro U hU
      exact (zeroOneOpen_iff_subset E model metric).mpr (subsets U hU)
    · exact covered
  · intro selection space zero one square dist family _metric openFamily covered
    exact discreteCover_of_boundedMultipleSelection E model selection space family
      (fun U hU => (openFamily U hU).1) covered

end OAI.PartitionConsistency.InternalZeroOneMetric
