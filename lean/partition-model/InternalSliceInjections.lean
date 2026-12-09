import InternalEmbeddingOrdinals
import InternalGraphOperations
import InternalOrdinalBounds
import InternalOrdinalChoice
import InternalSetOperations

/-!
# Selecting the injections of well-orderable slices

Each injection of a well-orderable slice into its least ordinal is a member of
the same internal powerset. Ordinal choice over the original presentation
ordinal collects one injection graph for each well-orderable slice. Indices
outside that subfamily use the empty graph as a placeholder.
-/

namespace OAI.PartitionConsistency.InternalSliceInjections

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices
open InternalEmbeddingOrdinals InternalGraphOperations InternalOrdinalChoice InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- For the parameters `family`, `ordinals`, `good`, `placeholder`, `i`, and `j`,
select an injection `j` where the least ordinal is recorded, or the empty graph. -/
def injectionCandidate : Formula 6 :=
  ((Formula.mem 4 2).conj (.ex (.ex ((edge 0 4 6).conj ((edge 1 4 7).conj (injection 5 6 7)))))).disj
    ((Formula.mem 4 2).neg.conj (Formula.equal 5 3))

theorem realize_injectionCandidate (family ordinals good placeholder i j : M) :
    Realize E (Fin.snoc (Fin.snoc ![family, ordinals, good, placeholder] i) j) injectionCandidate ↔
      (E i good ∧ ∃ T o, EdgeSpec E family i T ∧ EdgeSpec E ordinals i o ∧
        Realize E ![j, T, o] (injection 0 1 2)) ∨
      (¬ E i good ∧ j = placeholder) := by
  let env (T o : M) : Fin 8 → M :=
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![family, ordinals, good, placeholder] i) j) T) o
  have hInj (T o : M) := injection_normalize E (env T o) 5 6 7
  dsimp only [env] at hInj
  simp only [injectionCandidate, Realize, realize_edge, hInj]
  rfl

/-- With both a source and target inclusion, the injection graph lies in the
same powerset bound as all the other slice injections. -/
private theorem graph_mem_outerPowerSet (model : Models E ZF) {j T o X bound P C : M}
    (hMap : Realize E ![j, T, o] (mapsTo 0 1 2))
    (hSource : ∀ x, E x T → E x X) (hTarget : ∀ y, E y o → E y bound)
    (hCart : Realize E ![C, X, bound] (cartesian 0 1 2))
    (hPower : ∀ z, E z P ↔ ∀ v, E v z → E v C) : E j P := by
  obtain ⟨C', hCart'⟩ := exists_cartesian E model T bound
  obtain ⟨P', hPower'⟩ := exists_powerSet E model C'
  have hMember := graph_mem_cartesianPowerSet E hMap hTarget hCart' hPower'
  have outer := (realize_cartesian E ![C, X, bound] 0 1 2).mp hCart
  have inner := (realize_cartesian E ![C', T, bound] 0 1 2).mp hCart'
  refine (hPower j).mpr fun p hp => ?_
  obtain ⟨x, y, hx, hy, pair⟩ := (inner p).mp ((hPower' j).mp hMember p hp)
  exact (outer p).mpr ⟨x, y, hSource x hx, hy, pair⟩

/-- Assemble the well-orderable slice injections into one internal function
on the original ordinal `eta`, given the least-ordinal graph on `good` and
one set containing all elements of its ordinal values. -/
theorem exists_sliceInjectionGraph (model : Models E ZF) {family ordinals good X eta bound : M}
    (hChoice : Realize E Fin.elim0 ACwo) (hOrdinal : Realize E ![eta] (ordinal 0))
    (hFamily : Realize E ![family, eta] (functionOn 0 1))
    (hOrdinals : Realize E ![ordinals, good] (functionOn 0 1))
    (hSliceSubset : ∀ i T, EdgeSpec E family i T → ∀ x, E x T → E x X)
    (hLeast : ∀ i o, EdgeSpec E ordinals i o → ∃ T, EdgeSpec E family i T ∧
      Realize E ![T, o] (leastEmbeddingOrdinal 0 1))
    (hBound : ∀ i o, EdgeSpec E ordinals i o → ∀ x, E x o → E x bound) :
    ∃ H, IsGraphOn E H eta ∧
      ∀ i T o, E i eta → E i good → EdgeSpec E family i T → EdgeSpec E ordinals i o →
        ∃! j, EdgeSpec E H i j ∧ Realize E ![j, T, o] (injection 0 1 2) := by
  classical
  obtain ⟨C, hCart⟩ := exists_cartesian E model X bound
  obtain ⟨P, hPower⟩ := exists_powerSet E model C
  obtain ⟨placeholder, hPlaceholder⟩ := model emptySet IsZFAxiom.emptySet
  have empty := (realize_empty E _ 0).mp hPlaceholder
  have hPlaceholderBound : E placeholder P :=
    (hPower placeholder).mpr fun p hp => False.elim (empty p hp)
  have families := (realize_functionOn E ![family, eta] 0 1).mp hFamily
  have ords := (realize_functionOn E ![ordinals, good] 0 1).mp hOrdinals
  have candidates (i : M) (_ : E i eta) : ∃ j, E j P ∧
      Realize E (Fin.snoc (Fin.snoc ![family, ordinals, good, placeholder] i) j) injectionCandidate := by
    by_cases hg : E i good
    · obtain ⟨o, hO, _⟩ := ords.2 i hg
      obtain ⟨T, hT, least⟩ := hLeast i o hO
      obtain ⟨j, hJ⟩ := ((realize_leastEmbeddingOrdinal E ![T, o] 0 1).mp least).2.1
      have maps := ((realize_injection E ![j, T, o] 0 1 2).mp hJ).1
      have hJP := graph_mem_outerPowerSet E model maps (hSliceSubset i T hT)
        (hBound i o hO) hCart hPower
      exact ⟨j, hJP, (realize_injectionCandidate E family ordinals good placeholder i j).mpr
        (.inl ⟨hg, T, o, hT, hO, hJ⟩)⟩
    · exact ⟨placeholder, hPlaceholderBound,
        (realize_injectionCandidate E family ordinals good placeholder i placeholder).mpr (.inr ⟨hg, rfl⟩)⟩
  obtain ⟨H, hGraph, selects⟩ := exists_bounded_choiceGraph E model hChoice eta P hOrdinal
    injectionCandidate ![family, ordinals, good, placeholder] candidates
  refine ⟨H, hGraph, ?_⟩
  intro i T o hi hg hT hO
  obtain ⟨j, ⟨hJ, _, hCandidate⟩, _⟩ := selects i hi
  obtain ⟨_, T', o', hT', hO', injection'⟩ :=
    ((realize_injectionCandidate E family ordinals good placeholder i j).mp hCandidate).resolve_right
      (fun h => h.1 hg)
  obtain ⟨centerT, _, uniqueT⟩ := families.2 i hi
  obtain ⟨centerO, _, uniqueO⟩ := ords.2 i hg
  have eqT := (uniqueT T' hT').trans (uniqueT T hT).symm
  have eqO := (uniqueO o' hO').trans (uniqueO o hO).symm
  obtain ⟨centerJ, _, uniqueJ⟩ := hGraph.2 i hi
  exact ⟨j, ⟨hJ, eqT ▸ eqO ▸ injection'⟩, fun other h => (uniqueJ other h.1).trans (uniqueJ j hJ).symm⟩

/-- The range of the least-ordinal graph is a set by Replacement. Its union
bounds the targets of all the selected injections. -/
theorem exists_boundedSliceInjectionGraph (model : Models E ZF) {family X eta : M}
    (hChoice : Realize E Fin.elim0 ACwo) (hOrdinal : Realize E ![eta] (ordinal 0))
    (hFamily : Realize E ![family, eta] (functionOn 0 1))
    (hSliceSubset : ∀ i T, EdgeSpec E family i T → ∀ x, E x T → E x X) :
    ∃ good ordinals bound H,
      (∀ i, E i good ↔ E i eta ∧ ∃ T, EdgeSpec E family i T ∧ Realize E ![T] (wellorderable 0)) ∧
      Realize E ![ordinals, good] (functionOn 0 1) ∧ Realize E ![bound] (ordinal 0) ∧ IsGraphOn E H eta ∧
      (∀ i o, EdgeSpec E ordinals i o → ∀ x, E x o → E x bound) ∧
      (∀ i T o, E i eta → E i good → EdgeSpec E family i T → EdgeSpec E ordinals i o →
        ∃! j, EdgeSpec E H i j ∧ Realize E ![j, T, o] (injection 0 1 2)) := by
  obtain ⟨good, ordinals, hGood, hOrdinals, hEdges⟩ := exists_sliceOrdinalGraph E model family eta hFamily
  obtain ⟨range, hRange⟩ := exists_image E model hOrdinals (fun _ h => h)
  have each (o : M) (ho : E o range) : Realize E ![o] (ordinal 0) := by
    obtain ⟨i, _, hO⟩ := (hRange o).mp ho
    obtain ⟨_, T, _, least⟩ := (hEdges i o).mp hO
    exact ((realize_leastEmbeddingOrdinal E ![T, o] 0 1).mp least).1
  obtain ⟨bound, hBoundOrdinal, hBound⟩ := InternalOrdinalBounds.exists_ordinalBound E model each
  have contains (i o : M) (hEdge : EdgeSpec E ordinals i o) (x : M) (hx : E x o) : E x bound :=
    (hBound x).mpr ⟨o, (hRange o).mpr ⟨i, ((hEdges i o).mp hEdge).1, hEdge⟩, hx⟩
  obtain ⟨H, graph, selects⟩ := exists_sliceInjectionGraph E model hChoice hOrdinal hFamily
    hOrdinals hSliceSubset (fun i o ho => ((hEdges i o).mp ho).2) contains
  exact ⟨good, ordinals, bound, H, hGood, hOrdinals, hBoundOrdinal, graph, contains, selects⟩

end OAI.PartitionConsistency.InternalSliceInjections
