import InternalSetOperations
import InternalOrdinalChoice

/-!
# Ordinal choice for the copied first-appearance slices

Every candidate bijection is a subset of one internal Cartesian product.
Ordinal choice on the bounded candidate family yields one internal graph of
bijections for the nonempty, non-well-orderable slices.
-/

namespace OAI.PartitionConsistency.InternalSliceCandidates

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def bijection {n : ℕ} (f a b : Fin n) : Formula n := (surjection f a b).conj (injection f a b)

/-- A nonempty slice that needs a bijection with the generator. -/
def needsCopy {n : ℕ} (s : Fin n) : Formula n := (nonempty s).conj (wellorderable s).neg

/-- Pick an eligible bijection, or the placeholder on indices without a nonempty
non-well-orderable slice. The domain is the original presentation ordinal. -/
def copyCandidate : Formula 5 := .ex ((edge 0 3 5).conj
  (((needsCopy 5).conj (bijection 4 1 5)).disj ((needsCopy 5).neg.conj (Formula.equal 4 2))))

def Copy (T : M) : Prop := (∃ t, E t T) ∧ ¬ Realize E ![T] (wellorderable 0)

theorem realize_copyCandidate (G A placeholder i b : M) :
    Realize E (Fin.snoc (Fin.snoc ![G, A, placeholder] i) b) copyCandidate ↔
      ∃ T, EdgeSpec E G i T ∧ ((Copy E T ∧
        Realize E ![b, A, T] (surjection 0 1 2) ∧
        Realize E ![b, A, T] (injection 0 1 2)) ∨ (¬ Copy E T ∧ b = placeholder)) := by
  let env (T : M) : Fin 6 → M := Fin.snoc (Fin.snoc (Fin.snoc ![G, A, placeholder] i) b) T
  have hs (T : M) := surjection_normalize E (env T) 4 1 5
  have hj (T : M) := injection_normalize E (env T) 4 1 5
  have hwo (T : M) := wellorderable_normalize E (env T) 5
  dsimp only [env] at hs hj hwo
  simp only [copyCandidate, needsCopy, bijection, Realize, realize_edge, realize_nonempty,
    hs, hj, hwo, Copy, and_assoc]
  rfl

theorem bounded_copyCandidates (model : Models E ZF) {G f A X eta C : M}
    (hImages : Realize E ![A] homogeneousImages)
    (hCart : Realize E ![C, A, eta] (cartesian 0 1 2))
    (hSurj : Realize E ![f, C, X] (surjection 0 1 2))
    (hSliceFn : Realize E ![G, eta] (functionOn 0 1))
    (hSlice : ∀ i T, EdgeSpec E G i T → ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x) :
    ∃ P placeholder, ∀ i, E i eta → ∃ b, E b P ∧
      Realize E (Fin.snoc (Fin.snoc ![G, A, placeholder] i) b) copyCandidate := by
  classical
  obtain ⟨D, hD⟩ := exists_cartesian E model A X
  obtain ⟨P, hP⟩ := exists_powerSet E model D
  have emptyAxiom := model emptySet IsZFAxiom.emptySet
  obtain ⟨d, hd⟩ := emptyAxiom
  have emptyD := (realize_empty E _ 0).mp hd
  have hdP : E d P := (hP d).mpr fun x hx => False.elim (emptyD x hx)
  have slices := ((realize_functionOn E ![G, eta] 0 1).mp hSliceFn).2
  refine ⟨P, d, fun i hi => ?_⟩
  obtain ⟨T, edge, _⟩ := slices i hi
  have hT := hSlice i T edge
  by_cases copy : Copy E T
  · obtain ⟨t, ht⟩ := copy.1
    obtain ⟨b, hs, hj⟩ := exists_bijectionToSlice E model hImages hCart hSurj hi hT ht copy.2
    have maps := ((realize_surjection E ![b, A, T] 0 1 2).mp hs).1
    have hbP := graph_mem_cartesianPowerSet E maps (fun x hx => ((hT x).mp hx).1) hD hP
    exact ⟨b, hbP, (realize_copyCandidate E G A d i b).mpr ⟨T, edge, .inl ⟨copy, hs, hj⟩⟩⟩
  · exact ⟨d, hdP, (realize_copyCandidate E G A d i d).mpr ⟨T, edge, .inr ⟨copy, rfl⟩⟩⟩

/-- Ordinal choice assembles one internal graph of bijections onto the nonempty
non-well-orderable slices. The remaining indices carry the empty graph. -/
theorem exists_sliceBijectionGraph (model : Models E ZF) {G f A X eta C : M}
    (hChoice : Realize E Fin.elim0 ACwo) (hOrd : Realize E ![eta] (ordinal 0))
    (hImages : Realize E ![A] homogeneousImages)
    (hCart : Realize E ![C, A, eta] (cartesian 0 1 2))
    (hSurj : Realize E ![f, C, X] (surjection 0 1 2))
    (hSliceFn : Realize E ![G, eta] (functionOn 0 1))
    (hSlice : ∀ i T, EdgeSpec E G i T → ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x) :
    ∃ H, InternalOrdinalChoice.IsGraphOn E H eta ∧
      ∀ i T, E i eta → EdgeSpec E G i T → Copy E T →
        ∃! b, EdgeSpec E H i b ∧ Realize E ![b, A, T] (surjection 0 1 2) ∧
        Realize E ![b, A, T] (injection 0 1 2) := by
  obtain ⟨P, d, candidates⟩ := bounded_copyCandidates E model hImages hCart hSurj hSliceFn hSlice
  obtain ⟨H, hGraph, selects⟩ := InternalOrdinalChoice.exists_bounded_choiceGraph E model hChoice
    eta P hOrd copyCandidate ![G, A, d] candidates
  have slices := ((realize_functionOn E ![G, eta] 0 1).mp hSliceFn).2
  refine ⟨H, hGraph, fun i T hi hEdge hCopy => ?_⟩
  obtain ⟨b, ⟨hb, _, hCandidate⟩, _⟩ := selects i hi
  obtain ⟨T', hT', eligible⟩ := (realize_copyCandidate E G A d i b).mp hCandidate
  obtain ⟨reference, _, hUnique⟩ := slices i hi
  have same := (hUnique T' hT').trans (hUnique T hEdge).symm
  subst T'
  obtain ⟨_, surj, inj⟩ := eligible.resolve_right fun h => h.1 hCopy
  obtain ⟨w, _, unique⟩ := hGraph.2 i hi
  exact ⟨b, ⟨hb, surj, inj⟩, fun z hz => (unique z hz.1).trans (unique b hb).symm⟩

end OAI.PartitionConsistency.InternalSliceCandidates
