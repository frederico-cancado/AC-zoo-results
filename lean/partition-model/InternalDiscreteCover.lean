import InternalStarCover
import InternalSetOperations

/-!
# Point-bounded decompositions of covers

In a discrete topology every subset is open, so a discrete open cover is
exactly a set-theoretic cover. This file formalizes that cover statement in
arbitrary models of ZF. It does not encode metric spaces.
-/

namespace OAI.PartitionConsistency.InternalDiscreteCover

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
  InternalSetOperations InternalOrdinalCoverSelections InternalBoundedRemovalRecursion
  InternalStarCover

set_option maxHeartbeats 200000

variable {M : Type*} (E : M → M → Prop)

/-- A point-bounded ordinal decomposition of one internal family. -/
def CoverResult (bound family space : M) : Prop :=
  ∃ eta parts, Realize E ![eta] (ordinal 0) ∧
    Realize E ![parts, eta] (functionOn 0 1) ∧
    (∀ u, E u family →
      ∃ i layer, E i eta ∧ EdgeSpec E parts i layer ∧ E u layer) ∧
    (∀ i layer u, E i eta → EdgeSpec E parts i layer →
      E u layer → E u family) ∧
    ∀ i layer x, E i eta → EdgeSpec E parts i layer → E x space →
      ∃ incident, (∀ u, E u incident ↔ E u layer ∧ E x u) ∧
        ∃ f, Realize E ![f, incident, bound] (injection 0 1 2)

/-- Every cover of a set admits ordinal-indexed subfamilies whose
incidences at each point are individually bounded. Since all subsets of a
discrete space are open, this is the discrete-open-cover assertion in
set-theoretic form. -/
def DiscreteCoverDecomposition (bound : M) : Prop :=
  ∀ space family,
    (∀ u, E u family → ∀ x, E x u → E x space) →
    (∀ x, E x space → ∃ u, E u family ∧ E x u) →
    CoverResult E bound family space

/-- A discrete-cover decomposition supplies the special common-point
decomposition, including the empty-family case. -/
theorem twoPointStarDecomposition_of_discreteCover (model : Models E ZF)
    {bound : M} (covers : DiscreteCoverDecomposition E bound) :
    TwoPointStarDecomposition E bound := by
  intro star family X empty common tags
  obtain ⟨space, spaceSpec⟩ := exists_union E model family
  obtain ⟨eta, parts, ord, graph, covered, sub, pointBound⟩ :=
    covers space family
      (fun u hu x hx => (spaceSpec x).mpr ⟨u, hu, hx⟩)
      (fun x hx => (spaceSpec x).mp hx)
  refine ⟨eta, parts, ord, graph, covered, sub, ?_⟩
  intro i layer hi edge
  by_cases h : ∃ u, E u family
  · obtain ⟨u, hu⟩ := h
    exact pointBound i layer star hi edge ((spaceSpec star).mpr ⟨u, hu, common u hu⟩)
  · have noLayer (u : M) (hu : E u layer) : False := h ⟨u, sub i layer u hi edge hu⟩
    have layerSub : ∀ u, E u layer → E u bound := fun u hu => (noLayer u hu).elim
    obtain ⟨f, hf⟩ := exists_inclusion_injection E model layerSub
    exact ⟨layer, fun u => ⟨fun hu => (noLayer u hu).elim, And.left⟩, f, hf⟩

/-- Bounded multiple selection decomposes any set-theoretic cover into
point-bounded subfamilies, uniformly in the space and cover. -/
theorem discreteCover_of_boundedMultipleSelection (model : Models E ZF)
    {bound : M} (multiple : BoundedMultipleSelection E bound) :
    DiscreteCoverDecomposition E bound := by
  intro space family _subsets _cover
  obtain ⟨eta, parts, ord, graph, membership, bounded, _disjoint⟩ :=
    (ordinalNonemptyBoundedPartition_iff_boundedMultipleSelection E model).mpr multiple family
  refine ⟨eta, parts, ord, graph, ?_, ?_, ?_⟩
  · intro u hu
    exact (membership u).mp hu
  · intro i layer u hi edge hu
    exact (membership u).mpr ⟨i, layer, hi, edge, hu⟩
  · intro i layer x hi edge _hx
    let p : Formula 2 := Formula.mem 0 1
    obtain ⟨incident, hIncident⟩ := (realize_separation E p).mp
      (model _ (IsZFAxiom.separation p)) ![x] layer
    have spec (u : M) : E u incident ↔ E u layer ∧ E x u := by
      simpa [p, Realize, Fin.snoc] using hIncident u
    obtain ⟨inc, hInc⟩ := exists_inclusion_injection E model
      (fun u hu => ((spec u).mp hu).1)
    obtain ⟨f, hf⟩ := (bounded i layer hi edge).2
    obtain ⟨g, hg⟩ := exists_composition_injection E model hInc hf
    exact ⟨incident, spec, g, hg⟩

/-- The set-theoretic discrete-cover assertion is equivalent to bounded
multiple selection in every model of ZF. -/
theorem discreteCover_iff_boundedMultipleSelection (model : Models E ZF)
    {bound : M} :
    DiscreteCoverDecomposition E bound ↔ BoundedMultipleSelection E bound :=
  ⟨fun h => boundedMultipleSelection_of_twoPointStarDecomposition E model
    (twoPointStarDecomposition_of_discreteCover E model h),
    discreteCover_of_boundedMultipleSelection E model⟩

/-- An internal topology, with closure under internal unions and binary
intersections. All sets and quantifiers refer to the model. -/
def Topology (space opens : M) : Prop :=
  (∀ u, E u opens → ∀ x, E x u → E x space) ∧
  E space opens ∧
  (∃ empty, (∀ x, ¬ E x empty) ∧ E empty opens) ∧
  (∀ family, (∀ u, E u family → E u opens) →
    ∃ union, (∀ x, E x union ↔ ∃ u, E u family ∧ E x u) ∧ E union opens) ∧
  ∀ u v, E u opens → E v opens →
    ∃ inter, (∀ x, E x inter ↔ E x u ∧ E x v) ∧ E inter opens

/-- The internal powerset is the discrete topology. -/
theorem exists_discreteTopology (model : Models E ZF) (space : M) :
    ∃ opens, Topology E space opens ∧
      ∀ u, E u opens ↔ ∀ x, E x u → E x space := by
  obtain ⟨opens, hp⟩ := exists_powerSet E model space
  refine ⟨opens, ?_, hp⟩
  refine ⟨fun u hu => (hp u).mp hu, (hp space).mpr (fun _ h => h), ?_, ?_, ?_⟩
  · obtain ⟨empty, he⟩ := model emptySet IsZFAxiom.emptySet
    have hempty : ∀ x, ¬ E x empty := (InternalAntichains.realize_empty E _ 0).mp he
    exact ⟨empty, hempty, (hp empty).mpr (fun x hx => (hempty x hx).elim)⟩
  · intro family hfamily
    obtain ⟨union, hu⟩ := exists_union E model family
    refine ⟨union, hu, (hp union).mpr ?_⟩
    intro x hx
    obtain ⟨u, huf, hxu⟩ := (hu x).mp hx
    exact (hp u).mp (hfamily u huf) x hxu
  · intro u v hu _hv
    let p : Formula 2 := Formula.mem 1 0
    obtain ⟨inter, hi⟩ := (realize_separation E p).mp
      (model _ (IsZFAxiom.separation p)) ![v] u
    have spec (x : M) : E x inter ↔ E x u ∧ E x v := by
      simpa [p, Realize, Fin.snoc] using hi x
    exact ⟨inter, spec, (hp inter).mpr fun x hx => (hp u).mp hu x ((spec x).mp hx).1⟩

/-- Every open cover of every internal topological space admits such a
point-bounded ordinal decomposition. -/
def TopologicalCoverDecomposition (bound : M) : Prop :=
  ∀ space opens family, Topology E space opens →
    (∀ u, E u family → E u opens) →
    (∀ x, E x space → ∃ u, E u family ∧ E x u) →
    CoverResult E bound family space

/-- The topological open-cover assertion is equivalent to bounded multiple
selection; the converse uses the discrete topology. -/
theorem topologicalCover_iff_boundedMultipleSelection (model : Models E ZF)
    {bound : M} :
    TopologicalCoverDecomposition E bound ↔ BoundedMultipleSelection E bound := by
  constructor
  · intro top
    apply (discreteCover_iff_boundedMultipleSelection E model).mp
    intro space family subsets cover
    obtain ⟨opens, topology, hp⟩ := exists_discreteTopology E model space
    exact top space opens family topology (fun u hu => (hp u).mpr (subsets u hu)) cover
  · intro multiple space opens family topology openFamily cover
    exact discreteCover_of_boundedMultipleSelection E model multiple space family
      (fun u hu => topology.1 u (openFamily u hu)) cover

/-- A two-valued distance graph on an internal cartesian square. -/
def distanceFormula : Formula 4 :=
  .ex (.ex ((orderedPair 2 4 5).conj
    (((Formula.equal 4 5).conj (Formula.equal 3 0)).disj
      ((Formula.equal 4 5).neg.conj (Formula.equal 3 1)))))

theorem realize_distanceFormula (zero one pair value : M) :
    Realize E ![zero, one, pair, value] distanceFormula ↔
      ∃ x y, OrderedPairSpec E pair x y ∧
        (x = y ∧ value = zero ∨ x ≠ y ∧ value = one) := by
  simp [distanceFormula, Realize, realize_orderedPair, Fin.snoc, Fin.castPred, Fin.castLT]

/-- The discrete zero-one distance exists as an internal function graph,
even for an externally ill-founded model of ZF. The zero and one here are
distinct internal sets; their arithmetic interpretation is not used. -/
theorem exists_zeroOneDistance (model : Models E ZF) (space : M) :
    ∃ zero one square dist,
      (∀ x, ¬ E x zero) ∧ PairSpec E one zero zero ∧ zero ≠ one ∧
      Realize E ![square, space, space] (cartesian 0 1 2) ∧
      Realize E ![dist, square] (functionOn 0 1) ∧
      ∀ x y pair value, E x space → E y space → OrderedPairSpec E pair x y →
        (EdgeSpec E dist pair value ↔
          (x = y ∧ value = zero ∨ x ≠ y ∧ value = one)) := by
  obtain ⟨zero, hz⟩ := model emptySet IsZFAxiom.emptySet
  have empty : ∀ x, ¬ E x zero := (InternalAntichains.realize_empty E _ 0).mp hz
  obtain ⟨one, hone⟩ := unorderedPair_exists E model zero zero
  have distinct : zero ≠ one := by
    intro eq
    exact empty zero (eq.symm ▸ (hone zero).mpr (Or.inl rfl))
  obtain ⟨square, hsquare⟩ := exists_cartesian E model space space
  have squareSpec := (realize_cartesian E ![square, space, space] 0 1 2).mp hsquare
  have env (pair value : M) :
      Fin.snoc (Fin.snoc ![zero, one] pair) value = ![zero, one, pair, value] := by
    funext i
    fin_cases i <;> rfl
  have total (pair : M) (hp : E pair square) :
      ∃! value, Realize E (Fin.snoc (Fin.snoc ![zero, one] pair) value) distanceFormula := by
    obtain ⟨x, y, hx, hy, pairSpec⟩ := (squareSpec pair).mp hp
    by_cases eq : x = y
    · refine ⟨zero, ?_, ?_⟩
      · change Realize E (Fin.snoc (Fin.snoc ![zero, one] pair) zero) distanceFormula
        rw [env]
        exact (realize_distanceFormula E zero one pair zero).mpr ⟨x, y, pairSpec, Or.inl ⟨eq, rfl⟩⟩
      · intro value hv
        rw [env] at hv
        obtain ⟨a, b, hpair, choice⟩ := (realize_distanceFormula E zero one pair value).mp hv
        obtain ⟨ha, hb⟩ := orderedPair_injective E hpair pairSpec
        subst a
        subst b
        exact choice.elim And.right (fun h => (h.1 eq).elim)
    · refine ⟨one, ?_, ?_⟩
      · change Realize E (Fin.snoc (Fin.snoc ![zero, one] pair) one) distanceFormula
        rw [env]
        exact (realize_distanceFormula E zero one pair one).mpr ⟨x, y, pairSpec, Or.inr ⟨eq, rfl⟩⟩
      · intro value hv
        rw [env] at hv
        obtain ⟨a, b, hpair, choice⟩ := (realize_distanceFormula E zero one pair value).mp hv
        obtain ⟨ha, hb⟩ := orderedPair_injective E hpair pairSpec
        subst a
        subst b
        exact choice.elim (fun h => (eq h.1).elim) And.right
  obtain ⟨dist, graph, edges⟩ := exists_functionGraph E model distanceFormula ![zero, one] square total
  refine ⟨zero, one, square, dist, empty, hone, distinct, hsquare, graph, ?_⟩
  intro x y pair value hx hy pairSpec
  have hp : E pair square := (squareSpec pair).mpr ⟨x, y, hx, hy, pairSpec⟩
  have e : EdgeSpec E dist pair value ↔ E pair square ∧
      Realize E (Fin.snoc (Fin.snoc ![zero, one] pair) value) distanceFormula :=
    (realize_edge E ![dist, pair, value] 0 1 2).symm.trans (edges pair value)
  rw [e, env, realize_distanceFormula]
  constructor
  · rintro ⟨_, a, b, hpair, choice⟩
    obtain ⟨ha, hb⟩ := orderedPair_injective E hpair pairSpec
    subst a
    subst b
    exact choice
  · intro choice
    exact ⟨hp, x, y, pairSpec, choice⟩

end OAI.PartitionConsistency.InternalDiscreteCover
