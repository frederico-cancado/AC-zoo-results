import InternalOrdinalCoverSelections
import InternalAntichains
import InternalBoundedRemovalRecursion

/-!
# Common-point cover reduction

The set-theoretic part of the discrete-metric argument. A family all of whose
members contain a common point has bounded layers whenever the subfamily
incident at that point is bounded. No simultaneous choice of injections is
used.
-/

namespace OAI.PartitionConsistency.InternalStarCover

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
  InternalOrdinalCoverSelections InternalAntichains InternalBoundedRemovalRecursion

set_option maxHeartbeats 200000

variable {M : Type*} (E : M → M → Prop)

def tagFormula : Formula 3 :=
  .ex ((unorderedPair 3 1 1).conj (unorderedPair 2 0 3))

def Tag (star x u : M) : Prop :=
  ∃ singleton, PairSpec E singleton x x ∧ PairSpec E u star singleton

theorem realize_tag (star x u : M) :
    Realize E ![star, x, u] tagFormula ↔ Tag E star x u := by
  simp [tagFormula, Tag, Realize, realize_unorderedPair]

/-- Every set injects into a family of two-element sets sharing an empty
point. Replacement constructs the family and the injection inside the model. -/
theorem exists_common_point_family (model : Models E ZF) (X : M) :
    ∃ star family f, (∀ z, ¬ E z star) ∧
      Realize E ![f, X, family] (injection 0 1 2) ∧
      (∀ u, E u family → E star u) ∧
      ∀ u, E u family → ∃ x singleton, E x X ∧
        PairSpec E singleton x x ∧ PairSpec E u star singleton := by
  obtain ⟨star, emptyRaw⟩ := model emptySet IsZFAxiom.emptySet
  have empty : ∀ z, ¬ E z star := (realize_empty E _ 0).mp emptyRaw
  have uniqueTag (x u v : M) (hu : Tag E star x u) (hv : Tag E star x v) : u = v := by
    obtain ⟨s, hs, hu⟩ := hu
    obtain ⟨t, ht, hv⟩ := hv
    have eq : s = t := unorderedPair_unique E model hs ht
    subst t
    exact unorderedPair_unique E model hu hv
  have total (x : M) (_ : E x X) :
      ∃! u, Realize E (Fin.snoc (Fin.snoc ![star] x) u) tagFormula := by
    obtain ⟨s, hs⟩ := unorderedPair_exists E model x x
    obtain ⟨u, hu⟩ := unorderedPair_exists E model star s
    refine ⟨u, (realize_tag E star x u).mpr ⟨s, hs, hu⟩, ?_⟩
    intro v hv
    exact uniqueTag x v u ((realize_tag E star x v).mp hv) ⟨s, hs, hu⟩
  obtain ⟨f, graph, edge⟩ := exists_functionGraph E model tagFormula ![star] X total
  have tagEdge (x u : M) : EdgeSpec E f x u ↔ E x X ∧ Tag E star x u :=
    (realize_edge E ![f, x, u] 0 1 2).symm.trans
      ((edge x u).trans (and_congr_right fun _ => realize_tag E star x u))
  obtain ⟨family, image⟩ := exists_image E model graph (fun _ h => h)
  have map : Realize E ![f, X, family] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![f, X, family] 0 1 2).mpr
      ⟨graph, fun x u hx hu => (image u).mpr ⟨x, hx, hu⟩⟩
  have inj : Realize E ![f, X, family] (injection 0 1 2) := by
    apply (realize_injection E ![f, X, family] 0 1 2).mpr
    refine ⟨map, ?_⟩
    intro x y u _ _ hx hy
    obtain ⟨_, s, hs, hu⟩ := (tagEdge x u).mp hx
    obtain ⟨_, t, ht, hv⟩ := (tagEdge y u).mp hy
    have sMem : E s u := (hu s).mpr (Or.inr rfl)
    have sEq : s = t := by
      rcases (hv s).mp sMem with h | h
      · have xs : E x s := (hs x).mpr (Or.inl rfl)
        exact (empty x (h ▸ xs)).elim
      · exact h
    have xy : E x t := sEq ▸ (hs x).mpr (Or.inl rfl)
    rcases (ht x).mp xy with h | h <;> exact h
  refine ⟨star, family, f, empty, inj, ?_, ?_⟩
  · intro u hu
    obtain ⟨x, _, hx⟩ := (image u).mp hu
    obtain ⟨_, s, _, pair⟩ := (tagEdge x u).mp hx
    exact (pair star).mpr (Or.inl rfl)
  · intro u hu
    obtain ⟨x, hx, hxu⟩ := (image u).mp hu
    obtain ⟨_, s, hs, pair⟩ := (tagEdge x u).mp hxu
    exact ⟨x, s, hx, hs, pair⟩

/-- A point-bounded layer of a common-point family is itself bounded. -/
theorem layer_bounded_of_common_point (model : Models E ZF)
    {family layer star bound incident : M}
    (sub : ∀ u, E u layer → E u family)
    (common : ∀ u, E u family → E star u)
    (incidence : ∀ u, E u incident ↔ E u layer ∧ E star u)
    (bounded : ∃ f, Realize E ![f, incident, bound] (injection 0 1 2)) :
    ∃ f, Realize E ![f, layer, bound] (injection 0 1 2) := by
  have eq : incident = layer := model_extensionality E model fun u =>
    (incidence u).trans ⟨And.left, fun h => ⟨h, common u (sub u h)⟩⟩
  simpa [eq] using bounded

/-- A point-bounded ordinal decomposition of a common-point family is an
ordinal cover by individually bounded pieces. -/
theorem common_point_decomposition (model : Models E ZF)
    {family star bound eta parts : M}
    (ord : Realize E ![eta] (ordinal 0))
    (graph : Realize E ![parts, eta] (functionOn 0 1))
    (cover : ∀ u, E u family →
      ∃ i layer, E i eta ∧ EdgeSpec E parts i layer ∧ E u layer)
    (sub : ∀ i layer u, E i eta → EdgeSpec E parts i layer →
      E u layer → E u family)
    (common : ∀ u, E u family → E star u)
    (pointBound : ∀ i layer, E i eta → EdgeSpec E parts i layer →
      ∃ incident, (∀ u, E u incident ↔ E u layer ∧ E star u) ∧
        ∃ f, Realize E ![f, incident, bound] (injection 0 1 2)) :
    ∃ eta' parts', Realize E ![eta'] (ordinal 0) ∧
      Realize E ![parts', eta'] (functionOn 0 1) ∧
      (∀ u, E u family → ∃ i layer, E i eta' ∧ EdgeSpec E parts' i layer ∧ E u layer) ∧
      ∀ i layer, E i eta' → EdgeSpec E parts' i layer →
        ∃ f, Realize E ![f, layer, bound] (injection 0 1 2) := by
  refine ⟨eta, parts, ord, graph, cover, ?_⟩
  intro i layer hi edge
  obtain ⟨incident, spec, bounded⟩ := pointBound i layer hi edge
  exact layer_bounded_of_common_point E model (sub i layer · hi edge) common spec bounded

def preimageRow : Formula 5 :=
  .ex ((edge 0 3 5).conj
    (.all ((Formula.mem 6 4).iff ((Formula.mem 6 1).conj
      (.ex ((edge 2 6 7).conj (Formula.mem 7 5)))))))

def PreimageRow (parts X f i row : M) : Prop :=
  ∃ layer, EdgeSpec E parts i layer ∧
    ∀ x, E x row ↔ E x X ∧ ∃ u, EdgeSpec E f x u ∧ E u layer

theorem realize_preimageRow (parts X f i row : M) :
    Realize E ![parts, X, f, i, row] preimageRow ↔ PreimageRow E parts X f i row := by
  simp [preimageRow, PreimageRow, Realize, realize_edge, iff_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- Pull back an ordinal-indexed bounded cover along an internal injection. -/
theorem pullback_bounded_cover (model : Models E ZF)
    {X family f bound eta parts : M}
    (inj : Realize E ![f, X, family] (injection 0 1 2))
    (graph : Realize E ![parts, eta] (functionOn 0 1))
    (cover : ∀ u, E u family →
      ∃ i layer, E i eta ∧ EdgeSpec E parts i layer ∧ E u layer)
    (bounded : ∀ i layer, E i eta → EdgeSpec E parts i layer →
      ∃ g, Realize E ![g, layer, bound] (injection 0 1 2)) :
    ∃ rows, Realize E ![rows, eta] (functionOn 0 1) ∧
      (∀ x, E x X → ∃ i row, E i eta ∧ EdgeSpec E rows i row ∧ E x row) ∧
      ∀ i row, E i eta → EdgeSpec E rows i row →
        ∃ g, Realize E ![g, row, bound] (injection 0 1 2) := by
  have injF := (realize_injection E ![f, X, family] 0 1 2).mp inj
  have mapF := (realize_mapsTo E ![f, X, family] 0 1 2).mp injF.1
  have totalF := ((realize_functionOn E ![f, X] 0 1).mp mapF.1).2
  have totalP := ((realize_functionOn E ![parts, eta] 0 1).mp graph).2
  have env (i row : M) :
      Fin.snoc (Fin.snoc ![parts, X, f] i) row = ![parts, X, f, i, row] := by
    funext j
    fin_cases j <;> rfl
  have unique (i : M) (hi : E i eta) :
      ∃! row, Realize E (Fin.snoc (Fin.snoc ![parts, X, f] i) row) preimageRow := by
    obtain ⟨layer, hp, uniqueLayer⟩ := totalP i hi
    let p : Formula 4 := .ex ((edge 0 3 4).conj (Formula.mem 4 1))
    obtain ⟨row, hrow⟩ := (realize_separation E p).mp
      (model _ (IsZFAxiom.separation p)) ![f, layer, X] X
    have rowSpec (x : M) :
        E x row ↔ E x X ∧ ∃ u, EdgeSpec E f x u ∧ E u layer := by
      simpa [p, Realize, realize_edge, Fin.snoc, Fin.castPred, Fin.castLT] using hrow x
    refine ⟨row, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![parts, X, f] i) row) preimageRow
      rw [env]
      exact (realize_preimageRow E parts X f i row).mpr ⟨layer, hp, rowSpec⟩
    · intro other hOther
      rw [env] at hOther
      obtain ⟨q, hq, spec⟩ := (realize_preimageRow E parts X f i other).mp hOther
      have eq : q = layer := uniqueLayer q hq
      subst q
      exact model_extensionality E model fun x => (spec x).trans (rowSpec x).symm
  obtain ⟨rows, rowsGraph, edges⟩ := exists_functionGraph E model preimageRow ![parts, X, f] eta unique
  have rowEdge (i row : M) : EdgeSpec E rows i row ↔ E i eta ∧ PreimageRow E parts X f i row :=
    (realize_edge E ![rows, i, row] 0 1 2).symm.trans
      ((edges i row).trans (and_congr_right fun _ => by rw [env]; exact realize_preimageRow E parts X f i row))
  refine ⟨rows, rowsGraph, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hxu, _⟩ := totalF x hx
    obtain ⟨i, layer, hi, hp, hu⟩ := cover u (mapF.2 x u hx hxu)
    obtain ⟨row, hr, _⟩ := ((realize_functionOn E ![rows, eta] 0 1).mp rowsGraph).2 i hi
    obtain ⟨_, q, hq, spec⟩ := (rowEdge i row).mp hr
    have eq : q = layer := (totalP i hi).unique hq hp
    subst q
    exact ⟨i, row, hi, hr, (spec x).mpr ⟨hx, u, hxu, hu⟩⟩
  · intro i row hi hr
    obtain ⟨_, layer, hp, spec⟩ := (rowEdge i row).mp hr
    have sub (x : M) (hx : E x row) : E x X := ((spec x).mp hx).1
    obtain ⟨restricted, restrictedGraph, restrictedEdge⟩ :=
      exists_graphRestriction E model mapF.1 sub
    have restrictedInj : Realize E ![restricted, row, layer] (injection 0 1 2) := by
      apply (realize_injection E ![restricted, row, layer] 0 1 2).mpr
      refine ⟨(realize_mapsTo E ![restricted, row, layer] 0 1 2).mpr ⟨restrictedGraph, ?_⟩, ?_⟩
      · intro x u hx he
        obtain ⟨_, hxu⟩ := (restrictedEdge x u).mp he
        obtain ⟨_, v, hxv, hv⟩ := (spec x).mp hx
        have eq : u = v := (totalF x (sub x hx)).unique hxu hxv
        exact eq.symm ▸ hv
      · intro x y u hx hy hxu hyu
        exact injF.2 x y u (sub x hx) (sub y hy)
          ((restrictedEdge x u).mp hxu).2 ((restrictedEdge y u).mp hyu).2
    obtain ⟨g, hg⟩ := bounded i layer hi hp
    exact exists_composition_injection E model restrictedInj hg

/-- The special common-point decomposition required by the discrete-space
argument. It is stated in internal set language semantics; no metric-space
formalization is assumed here. -/
def TwoPointStarDecomposition (bound : M) : Prop :=
  ∀ star family X, (∀ z, ¬ E z star) →
    (∀ u, E u family → E star u) →
    (∀ u, E u family → ∃ x singleton, E x X ∧
      PairSpec E singleton x x ∧ PairSpec E u star singleton) →
    ∃ eta parts, Realize E ![eta] (ordinal 0) ∧
      Realize E ![parts, eta] (functionOn 0 1) ∧
      (∀ u, E u family →
        ∃ i layer, E i eta ∧ EdgeSpec E parts i layer ∧ E u layer) ∧
      (∀ i layer u, E i eta → EdgeSpec E parts i layer →
        E u layer → E u family) ∧
      ∀ i layer, E i eta → EdgeSpec E parts i layer →
        ∃ incident, (∀ u, E u incident ↔ E u layer ∧ E star u) ∧
          ∃ f, Realize E ![f, incident, bound] (injection 0 1 2)

/-- The two-point common-star decomposition yields the ordinal bounded
cover principle, without any global choice of bounding injections. -/
theorem ordinalBoundedCover_of_twoPointStarDecomposition (model : Models E ZF)
    {bound : M} (starCover : TwoPointStarDecomposition E bound) :
    OrdinalBoundedCover E bound := by
  intro X
  obtain ⟨star, family, f, empty, inj, common, tags⟩ :=
    exists_common_point_family E model X
  obtain ⟨eta, parts, ord, graph, cover, sub, pointBound⟩ :=
    starCover star family X empty common tags
  have bounded (i layer : M) (hi : E i eta) (edge : EdgeSpec E parts i layer) :
      ∃ g, Realize E ![g, layer, bound] (injection 0 1 2) := by
    obtain ⟨incident, spec, h⟩ := pointBound i layer hi edge
    exact layer_bounded_of_common_point E model (sub i layer · hi edge) common spec h
  obtain ⟨rows, rowsGraph, covers, bounds⟩ :=
    pullback_bounded_cover E model inj graph cover bounded
  exact ⟨eta, rows, ord, rowsGraph, covers, bounds⟩

/-- The same restricted common-point principle implies bounded multiple
selection in arbitrary models of ZF. -/
theorem boundedMultipleSelection_of_twoPointStarDecomposition (model : Models E ZF)
    {bound : M} (starCover : TwoPointStarDecomposition E bound) :
    BoundedMultipleSelection E bound :=
  boundedMultipleSelection_of_ordinalBoundedCover E model
    (ordinalBoundedCover_of_twoPointStarDecomposition E model starCover)

/-- The two-point common-star principle is equivalent to bounded multiple
selection. This identifies the set-theoretic core of the metric argument;
it does not yet formalize metrics or open covers. -/
theorem twoPointStarDecomposition_iff_boundedMultipleSelection (model : Models E ZF)
    {bound : M} :
    TwoPointStarDecomposition E bound ↔ BoundedMultipleSelection E bound := by
  constructor
  · exact boundedMultipleSelection_of_twoPointStarDecomposition E model
  · intro multiple star family X _empty common _tags
    obtain ⟨eta, parts, ord, graph, membership, bounded, _disjoint⟩ :=
      (ordinalNonemptyBoundedPartition_iff_boundedMultipleSelection E model).mpr multiple family
    refine ⟨eta, parts, ord, graph, ?_, ?_, ?_⟩
    · intro u hu
      exact (membership u).mp hu
    · intro i layer u hi edge hu
      exact (membership u).mpr ⟨i, layer, hi, edge, hu⟩
    · intro i layer hi edge
      refine ⟨layer, ?_, (bounded i layer hi edge).2⟩
      intro u
      constructor
      · intro hu
        exact ⟨hu, common u ((membership u).mpr ⟨i, layer, hi, edge, hu⟩)⟩
      · exact And.left

end OAI.PartitionConsistency.InternalStarCover
