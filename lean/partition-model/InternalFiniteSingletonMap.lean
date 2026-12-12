import InternalOwnerHartogs

/-! The internal map sending a point to its singleton. -/

namespace OAI.PartitionConsistency.InternalFiniteSingletonMap

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalFiniteSets InternalOwnerHartogs

variable {M : Type*} (E : M → M → Prop)

private def singletonValue : Formula 2 := .all ((Formula.mem 2 1).iff (Formula.equal 2 0))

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

#print axioms exists_finiteSingletonMap

end OAI.PartitionConsistency.InternalFiniteSingletonMap
