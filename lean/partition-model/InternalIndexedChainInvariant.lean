import InternalFiniteChainInvariant

/-! First-order invariants depending on both the index and the state. -/

namespace OAI.PartitionConsistency.InternalIndexedChainInvariant

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

def indexedInvariantAt {n : ℕ} (p : Formula (n + 2)) : Formula (n + 2) :=
  let trace : Fin (n + 3) := (Fin.last n).castSucc.castSucc
  let index : Fin (n + 3) := (Fin.last (n + 1)).castSucc
  let value : Fin (n + 3) := Fin.last (n + 2)
  .all ((edge trace index value).imp (rename
    (Fin.snoc (Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc) index) value) p))

theorem realize_indexedInvariantAt {n : ℕ} (p : Formula (n + 2)) (params : Fin n → M) (trace index : M) :
    Realize E (Fin.snoc (Fin.snoc params trace) index) (indexedInvariantAt p) ↔
      ∀ value, EdgeSpec E trace index value → Realize E (Fin.snoc (Fin.snoc params index) value) p := by
  have env (value : M) : Fin.snoc (Fin.snoc (Fin.snoc params trace) index) value ∘
      Fin.snoc (Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc)
        ((Fin.last (n + 1)).castSucc)) (Fin.last (n + 2)) = Fin.snoc (Fin.snoc params index) value := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  simp only [indexedInvariantAt, Realize, realize_edge, Fin.snoc_last, Fin.snoc_castSucc, realize_rename, env]

/-- Propagate an internal invariant which can depend on the ordinal index
as well as on the state stored there. -/
theorem finiteChain_indexedInvariant {n : ℕ} (model : Models E ZF) {w zero domain trace initial : M}
    (omegaSpec : Realize E ![w] (omega 0)) (zeroSpec : EmptySpec E zero) (domainIn : E domain w)
    (graph : Realize E ![trace, domain] (functionOn 0 1))
    (initialEdge : E zero domain → EdgeSpec E trace zero initial)
    (p : Formula (n + 2)) (params : Fin n → M)
    (initialProperty : Realize E (Fin.snoc (Fin.snoc params zero) initial) p)
    (step : ∀ i j x y, E i domain → E j domain → SuccessorSpec E j i →
      EdgeSpec E trace i x → EdgeSpec E trace j y →
      Realize E (Fin.snoc (Fin.snoc params i) x) p → Realize E (Fin.snoc (Fin.snoc params j) y) p) :
    ∀ i, E i domain → ∀ value, EdgeSpec E trace i value → Realize E (Fin.snoc (Fin.snoc params i) value) p := by
  have total := ((realize_functionOn E ![trace, domain] 0 1).mp graph).2
  have all := omega_induction E model omegaSpec (indexedInvariantAt p) (Fin.snoc params trace) (by
    intro z _ emptyZ
    apply (realize_indexedInvariantAt E p params trace z).mpr
    intro value edge
    have eq : z = zero := model_extensionality E model fun x =>
      ⟨fun hx => (emptyZ x hx).elim, fun hx => (zeroSpec x hx).elim⟩
    subst z
    have inDomain := edge_mem_domain E graph edge
    obtain ⟨_, _, unique⟩ := total zero inDomain
    have same := (unique value edge).trans (unique initial (initialEdge inDomain)).symm
    exact same.symm ▸ initialProperty) (by
    intro i j _ _ successor ih
    apply (realize_indexedInvariantAt E p params trace j).mpr
    intro value edge
    have jIn := edge_mem_domain E graph edge
    have iIn := ordinal_transitive E (ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) domainIn) jIn
      ((successor i).mpr (.inr rfl))
    obtain ⟨previous, priorEdge, _⟩ := total i iIn
    exact step i j previous value iIn jIn successor priorEdge edge
      ((realize_indexedInvariantAt E p params trace i).mp ih previous priorEdge))
  intro i hi value edge
  have iOmega := ordinal_transitive E (omega_is_ordinal E model omegaSpec) domainIn hi
  exact (realize_indexedInvariantAt E p params trace i).mp (all i iOmega) value edge

#print axioms finiteChain_indexedInvariant

end OAI.PartitionConsistency.InternalIndexedChainInvariant
