import InternalOmegaBounds
import InternalWordInduction

/-! First-order invariants propagate along internal finite function graphs.
The induction takes place inside the model, including nonstandard finite lengths. -/

namespace OAI.PartitionConsistency.InternalFiniteChainInvariant

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

def invariantAt {n : ℕ} (p : Formula (n + 1)) : Formula (n + 2) :=
  let trace : Fin (n + 3) := (Fin.last n).castSucc.castSucc
  let index : Fin (n + 3) := (Fin.last (n + 1)).castSucc
  let value : Fin (n + 3) := Fin.last (n + 2)
  .all ((edge trace index value).imp (rename
    (Fin.lastCases value (fun i => i.castSucc.castSucc.castSucc)) p))

theorem realize_invariantAt {n : ℕ} (p : Formula (n + 1)) (params : Fin n → M) (trace index : M) :
    Realize E (Fin.snoc (Fin.snoc params trace) index) (invariantAt p) ↔
      ∀ value, EdgeSpec E trace index value → Realize E (Fin.snoc params value) p := by
  have env (value : M) : Fin.snoc (Fin.snoc (Fin.snoc params trace) index) value ∘
      Fin.lastCases (Fin.last (n + 2)) (fun i : Fin n => i.castSucc.castSucc.castSucc) =
      Fin.snoc params value := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  simp only [invariantAt, Realize, realize_edge, Fin.snoc_last, Fin.snoc_castSucc, realize_rename, env]

/-- If the graph starts in a definable property and each adjacent pair of
values preserves it, the property holds at every index of its finite domain. -/
theorem finiteChain_invariant {n : ℕ} (model : Models E ZF) {w zero d trace initial : M}
    (omegaSpec : Realize E ![w] (omega 0)) (zeroSpec : EmptySpec E zero) (domainIn : E d w)
    (graph : Realize E ![trace, d] (functionOn 0 1))
    (initialEdge : E zero d → EdgeSpec E trace zero initial)
    (p : Formula (n + 1)) (params : Fin n → M) (initialProperty : Realize E (Fin.snoc params initial) p)
    (step : ∀ i j x y, E i d → E j d → SuccessorSpec E j i →
      EdgeSpec E trace i x → EdgeSpec E trace j y →
      Realize E (Fin.snoc params x) p → Realize E (Fin.snoc params y) p) :
    ∀ i, E i d → ∀ value, EdgeSpec E trace i value → Realize E (Fin.snoc params value) p := by
  have total := ((realize_functionOn E ![trace, d] 0 1).mp graph).2
  have all := omega_induction E model omegaSpec (invariantAt p) (Fin.snoc params trace) (by
    intro z _ emptyZ
    apply (realize_invariantAt E p params trace z).mpr
    intro value edge
    have eq : z = zero := model_extensionality E model fun x =>
      ⟨fun hx => (emptyZ x hx).elim, fun hx => (zeroSpec x hx).elim⟩
    subst z
    have inDomain := edge_mem_domain E graph edge
    obtain ⟨_, _, unique⟩ := total zero inDomain
    have same := (unique value edge).trans (unique initial (initialEdge inDomain)).symm
    exact same.symm ▸ initialProperty) (by
    intro i j _ _ successor ih
    apply (realize_invariantAt E p params trace j).mpr
    intro value edge
    have jIn := edge_mem_domain E graph edge
    have iIn := ordinal_transitive E (ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) domainIn) jIn
      ((successor i).mpr (.inr rfl))
    obtain ⟨previous, priorEdge, _⟩ := total i iIn
    exact step i j previous value iIn jIn successor priorEdge edge
      ((realize_invariantAt E p params trace i).mp ih previous priorEdge))
  intro i hi value edge
  have iOmega := ordinal_transitive E (omega_is_ordinal E model omegaSpec) domainIn hi
  exact (realize_invariantAt E p params trace i).mp (all i iOmega) value edge

end OAI.PartitionConsistency.InternalFiniteChainInvariant
