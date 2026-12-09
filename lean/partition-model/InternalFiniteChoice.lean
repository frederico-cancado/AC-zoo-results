import InternalFiniteSets
import InternalOmegaInduction

/-!
# Choice from finite definable families in models of ZF

Selection on a successor of a model natural number extends selection on the
predecessor by one edge. Internal omega induction proves the bounded first-order
selection assertion for every internal finite length.
-/

namespace OAI.PartitionConsistency.InternalFiniteChoice

open Formula SetLanguage InternalGraphs InternalAntichains InternalFiniteSets InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

def finiteSelectClaim {n : ℕ} (p : Formula (n + 2)) : Formula (n + 2) :=
  let dom : Fin (n + 3) := (Fin.last (n + 1)).castSucc
  let i : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let x : Fin (n + 4) := Fin.last (n + 3)
  let bound : Fin (n + 4) := (Fin.last n).castSucc.castSucc.castSucc
  let offered : Formula (n + 2) := .all ((Formula.mem (Fin.last (n + 2)) dom).imp
    (.ex ((Formula.mem x bound).conj (relation p (fun j => j.castSucc.castSucc.castSucc.castSucc) i x))))
  let dom' : Fin (n + 5) := dom.castSucc.castSucc
  let f' : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let i' : Fin (n + 5) := (Fin.last (n + 3)).castSucc
  let x' : Fin (n + 5) := Fin.last (n + 4)
  let picked : Formula (n + 2) := .ex ((functionOn (Fin.last (n + 2)) dom).conj
    (.all (.all ((Formula.mem i' dom').imp ((edge f' i' x').imp
      ((Formula.mem x' bound.castSucc).conj
        (relation p (fun j => j.castSucc.castSucc.castSucc.castSucc.castSucc) i' x')))))))
  offered.imp picked

theorem realize_finiteSelectClaim {n : ℕ} (p : Formula (n + 2)) (v : Fin n → M) (bound d : M) :
    Realize E (Fin.snoc (Fin.snoc v bound) d) (finiteSelectClaim p) ↔
      (∀ i, E i d → ∃ x, E x bound ∧ Realize E (Fin.snoc (Fin.snoc v i) x) p) →
      ∃ f, Realize E ![f, d] (functionOn 0 1) ∧
        ∀ i x, E i d → EdgeSpec E f i x → E x bound ∧ Realize E (Fin.snoc (Fin.snoc v i) x) p := by
  have offered (i x : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v bound) d) i) x ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j
    simp
  have picked (f i x : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v bound) d) f) i) x ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j
    simp
  simp only [finiteSelectClaim, Realize, realize_relation, realize_functionOn, realize_edge,
    Fin.snoc_castSucc, Fin.snoc_last, offered, picked]
  rfl

theorem exists_bounded_finiteChoiceGraph {n : ℕ} (model : Models E ZF) {w d bound : M}
    (hW : Realize E ![w] (omega 0)) (hd : E d w) (p : Formula (n + 2)) (v : Fin n → M)
    (candidates : ∀ i, E i d → ∃ y, E y bound ∧ Realize E (Fin.snoc (Fin.snoc v i) y) p) :
    ∃ f, Realize E ![f, d] (functionOn 0 1) ∧
      ∀ i x, E i d → EdgeSpec E f i x → E x bound ∧ Realize E (Fin.snoc (Fin.snoc v i) x) p := by
  apply (realize_finiteSelectClaim E p v bound d).mp _ candidates
  apply omega_induction E model hW (finiteSelectClaim p) (Fin.snoc v bound) _ _ d hd
  · intro z _ hz
    apply (realize_finiteSelectClaim E p v bound z).mpr
    intro _
    exact ⟨z, (realize_functionOn E ![z, z] 0 1).mpr
      ⟨fun i hi => (hz i hi).elim, fun i hi => (hz i hi).elim⟩, fun i _ hi => (hz i hi).elim⟩
  · intro i j _ _ succ ih
    apply (realize_finiteSelectClaim E p v bound j).mpr
    intro c
    obtain ⟨f, hf, selects⟩ := (realize_finiteSelectClaim E p v bound i).mp ih
      (fun x hx => c x ((succ x).mpr (.inl hx)))
    obtain ⟨y, hy⟩ := c i ((succ i).mpr (.inr rfl))
    obtain ⟨g, hg, edges⟩ := exists_extendedGraph E model hf (mem_irrefl E model i) succ
    refine ⟨g, hg, fun x b _ hb => ?_⟩
    rcases (edges x b).mp hb with ⟨rfl, rfl⟩ | ⟨hx, old⟩
    · exact hy
    · exact selects x b hx old

end OAI.PartitionConsistency.InternalFiniteChoice
