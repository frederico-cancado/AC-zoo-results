import InternalRejectionFixedPoint
import InternalOrdinalChoice

/-!
# Winning offers

This constructs, inside a model of ZF, the family of elements won by each
proposal at a rejection fixed point. A winning offer contains the element and
has no strictly better competing offer. Existence and uniqueness of owners
require the separate well-order and proposal hypotheses.
-/

namespace OAI.PartitionConsistency.InternalWinningOffers

open Formula SetLanguage InternalGraphs InternalAntichains InternalSetOperations
open InternalOrdinalChoice InternalRejectionFixedPoint

variable {M : Type*} (E : M → M → Prop)

def winning {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3)) :
    Formula (n + 4) :=
  let x : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let c : Fin (n + 5) := (Fin.last (n + 3)).castSucc
  let y : Fin (n + 5) := Fin.last (n + 4)
  (rename (fun j : Fin (n + 3) => j.castSucc) (offer earlier)).conj
    ((relation block (fun j => j.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (n + 2)).castSucc (Fin.last (n + 3))).conj
      (.all ((rename (Fin.lastCases y (fun j : Fin (n + 2) => j.castSucc.castSucc.castSucc))
          (offer earlier)).imp
        (relation3 better (fun j => j.castSucc.castSucc.castSucc.castSucc.castSucc) x c y).neg)))

theorem realize_winning {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r x c : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c)
      (winning earlier block better) ↔
    (E x s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v x) z) earlier → E z r) ∧
      Realize E (Fin.snoc (Fin.snoc v x) c) block ∧
      ∀ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) →
        ¬ Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better := by
  have env4 : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j; simp
  have env5 (y : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c) y ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j; simp
  have offerEnv (y : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c) y ∘
        Fin.lastCases (Fin.last (n + 4)) (fun j : Fin (n + 2) => j.castSucc.castSucc.castSucc) =
      Fin.snoc (Fin.snoc (Fin.snoc v s) r) y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have ownEnv : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c ∘
      (fun j : Fin (n + 3) => j.castSucc) = Fin.snoc (Fin.snoc (Fin.snoc v s) r) x := by
    funext j; simp
  simp only [winning, Realize, realize_relation, realize_relation3, realize_rename,
    Fin.snoc_castSucc, Fin.snoc_last, env4, env5, offerEnv, ownEnv, realize_offer]

/-- Internal Replacement assembles the won subsets of a supplied carrier for
all proposals. The fixed-point and priority hypotheses are not needed to
construct this graph. -/
theorem exists_winningBlockGraph {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r carrier : M) :
    ∃ f, Realize E ![f, s] (functionOn 0 1) ∧
      ∀ x set, EdgeSpec E f x set ↔ E x s ∧ ∀ c, E c set ↔ E c carrier ∧
        (E x s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v x) z) earlier → E z r) ∧
        Realize E (Fin.snoc (Fin.snoc v x) c) block ∧
        ∀ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) →
          ¬ Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better := by
  let params : Fin (n + 2) → M := Fin.snoc (Fin.snoc v s) r
  let p := winning earlier block better
  let spec := boundedCandidates p
  have meaning (x set : M) :
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc params carrier) x) set) spec ↔
        ∀ c, E c set ↔ E c carrier ∧ Realize E (Fin.snoc (Fin.snoc params x) c) p :=
    realize_boundedCandidates E p params carrier x set
  have total (x : M) (_ : E x s) :
      ∃! set, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params carrier) x) set) spec := by
    obtain ⟨set, hs⟩ := (realize_separation E p).mp
      (model _ (IsZFAxiom.separation p)) (Fin.snoc params x) carrier
    have hset := (meaning x set).mpr hs
    exact ⟨set, hset, fun other ho => model_extensionality E model fun c =>
      ((meaning x other).mp ho c).trans (hs c).symm⟩
  obtain ⟨f, graph, edges⟩ := exists_functionGraph E model spec (Fin.snoc params carrier) s total
  refine ⟨f, graph, ?_⟩
  intro x set
  have edgeMeaning : EdgeSpec E f x set ↔
      E x s ∧ Realize E (Fin.snoc (Fin.snoc (Fin.snoc params carrier) x) set) spec := by
    simpa using (realize_edge E ![f, x, set] 0 1 2).symm.trans (edges x set)
  rw [edgeMeaning]
  apply and_congr_right
  intro _
  rw [meaning]
  exact forall_congr' fun c => iff_congr Iff.rfl
    (and_congr_right fun _ => realize_winning E earlier block better v s r x c)

/-- An offered proposal outside a rejection fixed point has an element in its
block for which there is no better offer. This is the local nonemptiness step;
it does not assert that every character has such a proposal. -/
theorem exists_winner_of_offered_not_rejected {n : ℕ}
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r x : M)
    (fixed : ∀ x, E x r ↔ E x s ∧
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
        ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
          Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better)
    (offered : E x s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v x) z) earlier → E z r)
    (notRejected : ¬ E x r) :
    ∃ c, Realize E (Fin.snoc (Fin.snoc v x) c) block ∧
      ∀ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) →
        ¬ Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better := by
  classical
  by_contra noWinner
  apply notRejected
  apply (fixed x).mpr
  refine ⟨offered.1, ?_⟩
  intro c hc
  by_contra noBetter
  apply noWinner
  refine ⟨c, hc, ?_⟩
  intro y hy betterY
  exact noBetter ⟨y, hy, betterY⟩

/-- For each proposal, the graph value stays within its proposed block. -/
theorem winningBlock_subset {n : ℕ}
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r carrier f x set : M)
    (edges : ∀ x set, EdgeSpec E f x set ↔ E x s ∧ ∀ c, E c set ↔ E c carrier ∧
      (E x s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v x) z) earlier → E z r) ∧
      Realize E (Fin.snoc (Fin.snoc v x) c) block ∧
      ∀ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) →
        ¬ Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better)
    (edge : EdgeSpec E f x set) :
    ∀ c, E c set → Realize E (Fin.snoc (Fin.snoc v x) c) block := by
  intro c hc
  exact (((edges x set).mp edge).2 c).mp hc |>.2.2.1

/-- If competing offered proposals belonging to different characters are
comparable by priority, two winning proposals for one element belong to the
same character. The relation `sameCharacter` is supplied by the application. -/
theorem winners_same_character {n : ℕ}
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r x y c : M) (sameCharacter : M → M → Prop)
    (compares : ¬ sameCharacter x y →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better ∨
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc v y) c) x) better)
    (winX : Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c)
      (winning earlier block better))
    (winY : Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) y) c)
      (winning earlier block better)) : sameCharacter x y := by
  classical
  obtain ⟨offX, _, bestX⟩ := (realize_winning E earlier block better v s r x c).mp winX
  obtain ⟨offY, _, bestY⟩ := (realize_winning E earlier block better v s r y c).mp winY
  by_contra different
  rcases compares different with prior | prior
  · exact bestX y offY prior
  · exact bestY x offX prior

/-- Once a character has a least unrejected proposal, every element won by
any proposal of that character lies in its terminal block. The hypotheses
express the leastness and total order of that character's proposals; they are
not yet derived here from the ordinal-indexed construction. -/
theorem winning_of_character_in_terminal_block {n : ℕ}
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r terminal : M) (sameCharacter : M → M → Prop)
    (fixed : ∀ x, E x r ↔ E x s ∧
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
        ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
          Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better)
    (terminalNotRejected : ¬ E terminal r)
    (earlierRejected : ∀ y, sameCharacter y terminal →
      Realize E (Fin.snoc (Fin.snoc v terminal) y) earlier → E y r)
    (compares : ∀ y, sameCharacter y terminal →
      Realize E (Fin.snoc (Fin.snoc v terminal) y) earlier ∨ y = terminal ∨
      Realize E (Fin.snoc (Fin.snoc v y) terminal) earlier)
    (y c : M) (same : sameCharacter y terminal)
    (win : Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) y) c)
      (winning earlier block better)) :
    Realize E (Fin.snoc (Fin.snoc v terminal) c) block := by
  obtain ⟨offered, member, best⟩ := (realize_winning E earlier block better v s r y c).mp win
  rcases compares y same with before | equal | after
  · have rejected := earlierRejected y same before
    obtain ⟨other, otherOffered, betterOther⟩ := ((fixed y).mp rejected).2 c member
    exact (best other otherOffered betterOther).elim
  · exact equal ▸ member
  · exact (terminalNotRejected (offered.2 terminal after)).elim

/-- A character whose proposals are all rejected has no winning offer. -/
theorem no_winner_of_all_rejected {n : ℕ}
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r : M)
    (fixed : ∀ x, E x r ↔ E x s ∧
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
        ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
          Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better)
    (x c : M) (rejected : E x r) :
    ¬ Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c)
      (winning earlier block better) := by
  intro win
  obtain ⟨_, member, best⟩ := (realize_winning E earlier block better v s r x c).mp win
  obtain ⟨other, offered, prior⟩ := ((fixed x).mp rejected).2 c member
  exact best other offered prior

end OAI.PartitionConsistency.InternalWinningOffers
