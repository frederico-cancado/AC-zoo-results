import InternalCoordinateVectors
import InternalPointwiseOperations

/-!
# Indicator vectors of allocated blocks

Replacement constructs the 0–1 indicator of every block in a supplied internal
family. Nonempty pairwise disjoint blocks give an injective family of
finitely supported vectors without choosing a point from each block.
-/

namespace OAI.PartitionConsistency.InternalBlockIndicators

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFunctionSpaces InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

private def indicatorValue : Formula 5 :=
  ((Formula.mem 3 0).conj (Formula.equal 4 2)).disj
    (((Formula.mem 3 0).neg).conj (Formula.equal 4 1))

private theorem realize_indicatorValue (set zero one x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![set, zero, one] x) y) indicatorValue ↔
      (E x set ∧ y = one) ∨ (¬ E x set ∧ y = zero) := by
  simp only [indicatorValue, Realize]
  rfl

def IndicatorSpec (domain zero one selected vector : M) : Prop :=
  Realize E ![vector, domain] (functionOn 0 1) ∧
  ∀ x y, EdgeSpec E vector x y ↔ E x domain ∧
    ((E x selected ∧ y = one) ∨ (¬ E x selected ∧ y = zero))

def indicatorSpec : Formula 5 := (functionOn 4 0).conj
  (.all (.all ((edge 4 5 6).iff ((Formula.mem 5 0).conj
    (rename ![3, 1, 2, 5, 6] indicatorValue)))))

theorem realize_indicatorSpec (domain zero one selected vector : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, zero, one] selected) vector) indicatorSpec ↔
      IndicatorSpec E domain zero one selected vector := by
  simp [indicatorSpec, indicatorValue, IndicatorSpec, Realize, realize_functionOn, realize_edge,
    Fin.snoc, Fin.castLT, Fin.castPred]
  intro _ _
  constructor
  · intro h x y
    refine ⟨(h x y).1, ?_⟩
    rintro ⟨hx, out⟩
    exact (h x y).2 hx out
  · intro h x y
    exact ⟨(h x y).mp, fun hx out => (h x y).mpr ⟨hx, out⟩⟩

/-- The indicator of a supplied internal subset exists as an internal
function into the scalars. -/
theorem exists_indicator (model : Models E ZF) {domain scalars zero one selected : M}
    (zeroIn : E zero scalars) (oneIn : E one scalars) :
    ∃ vector, Realize E ![vector, domain, scalars] (mapsTo 0 1 2) ∧
      IndicatorSpec E domain zero one selected vector := by
  classical
  have total (x : M) (_ : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![selected, zero, one] x) y) indicatorValue := by
    by_cases hx : E x selected
    · exact ⟨one, (realize_indicatorValue E selected zero one x one).mpr (.inl ⟨hx, rfl⟩),
        fun y hy => ((realize_indicatorValue E selected zero one x y).mp hy).elim And.right
          (fun h => (h.1 hx).elim)⟩
    · exact ⟨zero, (realize_indicatorValue E selected zero one x zero).mpr (.inr ⟨hx, rfl⟩),
        fun y hy => ((realize_indicatorValue E selected zero one x y).mp hy).elim
          (fun h => (hx h.1).elim) And.right⟩
  obtain ⟨vector, graph, edges⟩ := exists_functionGraph E model indicatorValue ![selected, zero, one] domain total
  have value (x y : M) : EdgeSpec E vector x y ↔ E x domain ∧
      ((E x selected ∧ y = one) ∨ (¬ E x selected ∧ y = zero)) := by
    simpa using (realize_edge E ![vector, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_indicatorValue E selected zero one x y))
  have maps : Realize E ![vector, domain, scalars] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mpr ⟨graph, ?_⟩
    intro x y _ edge
    rcases ((value x y).mp edge).2 with ⟨_, eq⟩ | ⟨_, eq⟩
    · exact eq.symm ▸ oneIn
    · exact eq.symm ▸ zeroIn
  exact ⟨vector, maps, graph, value⟩

private def blockIndicator : Formula 6 :=
  .ex ((edge 3 4 6).conj (rename ![0, 1, 2, 6, 5] indicatorSpec))

private theorem realize_blockIndicator (domain zero one blocks index vector : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, zero, one, blocks] index) vector) blockIndicator ↔
      ∃ selected, EdgeSpec E blocks index selected ∧ IndicatorSpec E domain zero one selected vector := by
  have env (selected : M) : Fin.snoc (Fin.snoc (Fin.snoc ![domain, zero, one, blocks] index) vector) selected ∘
      ![0, 1, 2, 6, 5] = Fin.snoc (Fin.snoc ![domain, zero, one] selected) vector := by
    funext i; fin_cases i <;> rfl
  simp only [blockIndicator, Realize, realize_edge, realize_rename, env, realize_indicatorSpec]
  simp [Fin.snoc, Fin.castLT, Fin.castPred]

/-- A disjoint family of nonempty finite blocks has an injective internal
family of indicators in the finitely supported function space. -/
theorem exists_blockIndicatorInjection (model : Models E ZF)
    {indices domain scalars zero one blocks vectors : M}
    (zeroIn : E zero scalars) (oneIn : E one scalars) (distinct : one ≠ zero)
    (blockGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blockSub : ∀ i set, E i indices → EdgeSpec E blocks i set → ∀ c, E c set → E c domain)
    (blockFinite : ∀ i set, E i indices → EdgeSpec E blocks i set → Realize E ![set] finiteFormula)
    (blockNonempty : ∀ i set, E i indices → EdgeSpec E blocks i set → ∃ c, E c set)
    (disjoint : ∀ i j si sj c, E i indices → E j indices → EdgeSpec E blocks i si →
      EdgeSpec E blocks j sj → E c si → E c sj → i = j)
    (finiteSpace : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) :
    ∃ indicators, Realize E ![indicators, indices, vectors] (injection 0 1 2) ∧
      ∀ i vector, EdgeSpec E indicators i vector ↔ E i indices ∧
        ∃ selected, EdgeSpec E blocks i selected ∧ IndicatorSpec E domain zero one selected vector := by
  have blockValues := ((realize_functionOn E ![blocks, indices] 0 1).mp blockGraph).2
  have total (i : M) (hi : E i indices) : ∃! vector,
      Realize E (Fin.snoc (Fin.snoc ![domain, zero, one, blocks] i) vector) blockIndicator := by
    obtain ⟨set, edge, uniqueSet⟩ := blockValues i hi
    obtain ⟨vector, _, indicator⟩ := exists_indicator E model zeroIn oneIn (selected := set) (domain := domain)
    refine ⟨vector, (realize_blockIndicator E domain zero one blocks i vector).mpr ⟨set, edge, indicator⟩, ?_⟩
    intro other ho
    obtain ⟨otherSet, otherEdge, otherIndicator⟩ := (realize_blockIndicator E domain zero one blocks i other).mp ho
    have same := (uniqueSet otherSet otherEdge).trans (uniqueSet set edge).symm
    subst otherSet
    exact graph_eq_of_edges E model otherIndicator.1 indicator.1 (fun x y => (otherIndicator.2 x y).trans (indicator.2 x y).symm)
  obtain ⟨indicators, graph, edges⟩ := exists_functionGraph E model blockIndicator ![domain, zero, one, blocks] indices total
  have spec (i vector : M) : EdgeSpec E indicators i vector ↔ E i indices ∧
      ∃ selected, EdgeSpec E blocks i selected ∧ IndicatorSpec E domain zero one selected vector := by
    simpa using (realize_edge E ![indicators, i, vector] 0 1 2).symm.trans
      ((edges i vector).trans (and_congr_right fun _ => realize_blockIndicator E domain zero one blocks i vector))
  have maps : Realize E ![indicators, indices, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![indicators, indices, vectors] 0 1 2).mpr ⟨graph, ?_⟩
    intro i vector hi edge
    obtain ⟨_, set, setEdge, indicator⟩ := (spec i vector).mp edge
    have scalarMap : Realize E ![vector, domain, scalars] (mapsTo 0 1 2) := by
      refine (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mpr ⟨indicator.1, ?_⟩
      intro x y _ val
      rcases ((indicator.2 x y).mp val).2 with ⟨_, eq⟩ | ⟨_, eq⟩
      · exact eq.symm ▸ oneIn
      · exact eq.symm ▸ zeroIn
    refine (finiteSpace vector).mpr ⟨scalarMap, set, blockFinite i set hi setEdge, ?_⟩
    intro x
    constructor
    · intro hx
      exact ⟨blockSub i set hi setEdge x hx, one,
        (indicator.2 x one).mpr ⟨blockSub i set hi setEdge x hx, .inl ⟨hx, rfl⟩⟩, distinct⟩
    · rintro ⟨_, y, val, nonzero⟩
      rcases ((indicator.2 x y).mp val).2 with ⟨hx, _⟩ | ⟨_, eq⟩
      · exact hx
      · exact (nonzero eq).elim
  refine ⟨indicators, (realize_injection E ![indicators, indices, vectors] 0 1 2).mpr ⟨maps, ?_⟩, spec⟩
  intro i j vector hi hj ei ej
  obtain ⟨_, si, esi, vi⟩ := (spec i vector).mp ei
  obtain ⟨_, sj, esj, vj⟩ := (spec j vector).mp ej
  obtain ⟨c, hc⟩ := blockNonempty i si hi esi
  have val := (vi.2 c one).mpr ⟨blockSub i si hi esi c hc, .inl ⟨hc, rfl⟩⟩
  have cj : E c sj := by
    rcases ((vj.2 c one).mp val).2 with ⟨h, _⟩ | ⟨_, eq⟩
    · exact h
    · exact (distinct eq).elim
  exact disjoint i j si sj c hi hj esi esj hc cj

end OAI.PartitionConsistency.InternalBlockIndicators
