import InternalWinningOffers
import InternalWellOrderCodes

/-!
# The internal owner graph

Given a graph assigning a character to each proposal, a unique winning
character at each point can be assembled by Replacement into one internal
function graph. Existence of winners and uniqueness of their characters are
explicit hypotheses, not consequences asserted by this construction.
-/

namespace OAI.PartitionConsistency.InternalOwnerGraph

open Formula SetLanguage InternalGraphs InternalAntichains InternalWinningOffers
open InternalGraphOperations InternalWellOrderCodes InternalRejectionFixedPoint

variable {M : Type*} (E : M → M → Prop)

def offersPoint {n : ℕ} (earlier block : Formula (n + 2)) : Formula (n + 4) :=
  let point : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let proposal : Fin (n + 4) := Fin.last (n + 3)
  (rename (Fin.lastCases proposal (fun j : Fin (n + 2) => j.castSucc.castSucc))
    (offer earlier)).conj
    (relation block (fun j => j.castSucc.castSucc.castSucc.castSucc) proposal point)

theorem realize_offersPoint {n : ℕ} (earlier block : Formula (n + 2))
    (v : Fin n → M) (s r point proposal : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) proposal)
      (offersPoint earlier block) ↔
      (E proposal s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v proposal) z) earlier → E z r) ∧
        Realize E (Fin.snoc (Fin.snoc v proposal) point) block := by
  have offerEnv : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) proposal ∘
      Fin.lastCases (Fin.last (n + 3)) (fun j : Fin (n + 2) => j.castSucc.castSucc) =
      Fin.snoc (Fin.snoc (Fin.snoc v s) r) proposal := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have params : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) proposal ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j; simp
  simp only [offersPoint, Realize, realize_rename, realize_relation, Fin.snoc_castSucc,
    Fin.snoc_last, offerEnv, params, realize_offer]

/-- A point with an offer has a winning proposal when its candidate characters
lie in a supplied internal well-order and the better-offer formula respects
that order. The candidate set is constructed inside the model. -/
theorem exists_winning_of_wellordered_candidates {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r projection point eligible priority : M)
    (projectionGraph : Realize E ![projection, s] (functionOn 0 1))
    (priorityOrder : WellOrderCode E eligible priority)
    (candidateEligible : ∀ x a,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block) →
      EdgeSpec E projection x a → E a eligible)
    (betterRespects : ∀ x y a b,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block) →
      (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) →
      EdgeSpec E projection x a → EdgeSpec E projection y b →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) point) y) better →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) y) (offersPoint earlier block) ∧
        EdgeSpec E priority b a)
    (hasOffer : ∃ x, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x)
      (offersPoint earlier block)) :
    ∃ x, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) point)
      (winning earlier block better) := by
  let params : Fin (n + 3) → M := Fin.snoc (Fin.snoc (Fin.snoc v s) r) point
  let p := offersPoint earlier block
  obtain ⟨offered, ho⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) params s
  have offeredSpec (x : M) : E x offered ↔ E x s ∧
      Realize E (Fin.snoc params x) p := ho x
  obtain ⟨candidates, image⟩ := exists_image E model projectionGraph
    (fun x hx => ((offeredSpec x).mp hx).1)
  have candidateSub (a : M) (ha : E a candidates) : E a eligible := by
    obtain ⟨x, hx, edge⟩ := (image a).mp ha
    exact candidateEligible x a ((offeredSpec x).mp hx).2 edge
  obtain ⟨x, hx⟩ := hasOffer
  have xIn : E x s := ((realize_offersPoint E earlier block v s r point x).mp hx).1.1
  obtain ⟨a, edge, _⟩ := ((realize_functionOn E ![projection, s] 0 1).mp projectionGraph).2 x xIn
  have inhabited : ∃ a, E a candidates :=
    ⟨a, (image a).mpr ⟨x, (offeredSpec x).mpr ⟨xIn, hx⟩, edge⟩⟩
  obtain ⟨first, firstIn, minimal⟩ := priorityOrder.minimum candidates candidateSub inhabited
  obtain ⟨proposal, proposalIn, projectionEdge⟩ := (image first).mp firstIn
  have proposalCandidate := ((offeredSpec proposal).mp proposalIn).2
  obtain ⟨proposalOffered, proposalBlock⟩ :=
    (realize_offersPoint E earlier block v s r point proposal).mp proposalCandidate
  refine ⟨proposal, (realize_winning E earlier block better v s r proposal point).mpr ?_⟩
  refine ⟨proposalOffered, proposalBlock, ?_⟩
  intro y yOff betterY
  obtain ⟨b, byEdge, _⟩ := ((realize_functionOn E ![projection, s] 0 1).mp projectionGraph).2 y yOff.1
  obtain ⟨candidateY, prior⟩ := betterRespects proposal y first b proposalCandidate yOff projectionEdge byEdge betterY
  have bIn : E b candidates := (image b).mpr ⟨y, (offeredSpec y).mpr ⟨yOff.1, candidateY⟩, byEdge⟩
  exact minimal b bIn prior

/-- Two winning proposals have the same projected character when their
candidate characters lie in a supplied well-order and its strict comparisons
are represented by the better-offer formula. -/
theorem winning_characters_unique {n : ℕ}
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r projection point eligible priority x y a b : M)
    (priorityOrder : WellOrderCode E eligible priority)
    (eligibleOf : ∀ x a,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block) →
      EdgeSpec E projection x a → E a eligible)
    (betterOf : ∀ x y a b,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block) →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) y) (offersPoint earlier block) →
      EdgeSpec E projection x a → EdgeSpec E projection y b → EdgeSpec E priority b a →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) point) y) better)
    (winX : Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) point)
      (winning earlier block better))
    (winY : Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) y) point)
      (winning earlier block better))
    (edgeX : EdgeSpec E projection x a) (edgeY : EdgeSpec E projection y b) : a = b := by
  obtain ⟨offX, blockX, bestX⟩ := (realize_winning E earlier block better v s r x point).mp winX
  obtain ⟨offY, blockY, bestY⟩ := (realize_winning E earlier block better v s r y point).mp winY
  have candX := (realize_offersPoint E earlier block v s r point x).mpr ⟨offX, blockX⟩
  have candY := (realize_offersPoint E earlier block v s r point y).mpr ⟨offY, blockY⟩
  rcases priorityOrder.total a b (eligibleOf x a candX edgeX) (eligibleOf y b candY edgeY) with eq | before | after
  · exact eq
  · exact (bestY x offX (betterOf y x b a candY candX edgeY edgeX before)).elim
  · exact (bestX y offY (betterOf x y a b candX candY edgeX edgeY after)).elim

def ownerValue {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3)) :
    Formula (n + 5) :=
  let projection : Fin (n + 6) := (Fin.last (n + 2)).castSucc.castSucc.castSucc
  let point : Fin (n + 6) := (Fin.last (n + 3)).castSucc.castSucc
  let character : Fin (n + 6) := (Fin.last (n + 4)).castSucc
  let proposal : Fin (n + 6) := Fin.last (n + 5)
  .ex ((rename (Fin.lastCases point (Fin.lastCases proposal
      (fun j : Fin (n + 2) => j.castSucc.castSucc.castSucc.castSucc)))
      (winning earlier block better)).conj (edge projection proposal character))

theorem realize_ownerValue {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r projection point character : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) projection) point) character)
      (ownerValue earlier block better) ↔
    ∃ proposal, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) proposal) point)
      (winning earlier block better) ∧ EdgeSpec E projection proposal character := by
  have env (x : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) projection) point) character) x ∘
        Fin.lastCases (Fin.last (n + 3)).castSucc.castSucc
          (Fin.lastCases (Fin.last (n + 5))
            (fun j : Fin (n + 2) => j.castSucc.castSucc.castSucc.castSucc)) =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) point := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  simp only [ownerValue, Realize, realize_rename, realize_edge, Fin.snoc_castSucc,
    Fin.snoc_last, env]

/-- Replacement turns uniquely determined winning characters into a function
on the supplied set of points. -/
theorem exists_ownerGraph {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r projection points : M)
    (projectionGraph : Realize E ![projection, s] (functionOn 0 1))
    (hasWinner : ∀ point, E point points → ∃ proposal,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) proposal) point)
        (winning earlier block better))
    (uniqueCharacter : ∀ point x y a b, E point points →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) point) (winning earlier block better) →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) y) point) (winning earlier block better) →
      EdgeSpec E projection x a → EdgeSpec E projection y b → a = b) :
    ∃ owner, Realize E ![owner, points] (functionOn 0 1) ∧
      ∀ point character, EdgeSpec E owner point character ↔ E point points ∧
        ∃ proposal, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) proposal) point)
          (winning earlier block better) ∧ EdgeSpec E projection proposal character := by
  let params : Fin (n + 3) → M := Fin.snoc (Fin.snoc (Fin.snoc v s) r) projection
  let p := ownerValue earlier block better
  have meaning (point character : M) :
      Realize E (Fin.snoc (Fin.snoc params point) character) p ↔
        ∃ proposal, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) proposal) point)
          (winning earlier block better) ∧ EdgeSpec E projection proposal character :=
    realize_ownerValue E earlier block better v s r projection point character
  have total (point : M) (hp : E point points) :
      ∃! character, Realize E (Fin.snoc (Fin.snoc params point) character) p := by
    obtain ⟨proposal, winner⟩ := hasWinner point hp
    have member := ((realize_winning E earlier block better v s r proposal point).mp winner).1.1
    obtain ⟨a, ha, _⟩ := ((realize_functionOn E ![projection, s] 0 1).mp projectionGraph).2 proposal member
    refine ⟨a, (meaning point a).mpr ⟨proposal, winner, ha⟩, ?_⟩
    intro b hb
    obtain ⟨other, hOther, hEdge⟩ := (meaning point b).mp hb
    exact uniqueCharacter point other proposal b a hp hOther winner hEdge ha
  obtain ⟨owner, graph, edges⟩ := exists_functionGraph E model p params points total
  refine ⟨owner, graph, ?_⟩
  intro point character
  simpa using (realize_edge E ![owner, point, character] 0 1 2).symm.trans
    ((edges point character).trans (and_congr_right fun _ => meaning point character))

/-- The per-point hypotheses used to select and compare offered characters. -/
structure PriorityAt {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r projection point eligible priority : M) : Prop where
  order : WellOrderCode E eligible priority
  eligibleOf : ∀ x a,
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block) →
    EdgeSpec E projection x a → E a eligible
  betterRespects : ∀ x y a b,
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block) →
    (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) →
    EdgeSpec E projection x a → EdgeSpec E projection y b →
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) point) y) better →
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) y) (offersPoint earlier block) ∧
      EdgeSpec E priority b a
  betterOf : ∀ x y a b,
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block) →
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) y) (offersPoint earlier block) →
    EdgeSpec E projection x a → EdgeSpec E projection y b → EdgeSpec E priority b a →
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) point) y) better

/-- Internal well-orders on candidate characters yield a single internal
owner graph on any supplied set of points each receiving an offer. -/
theorem exists_ownerGraph_from_wellorders {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r projection points : M)
    (projectionGraph : Realize E ![projection, s] (functionOn 0 1))
    (priorities : ∀ point, E point points → ∃ eligible priority,
      PriorityAt E earlier block better v s r projection point eligible priority)
    (hasOffer : ∀ point, E point points → ∃ x,
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) point) x) (offersPoint earlier block)) :
    ∃ owner, Realize E ![owner, points] (functionOn 0 1) ∧
      ∀ point character, EdgeSpec E owner point character ↔ E point points ∧
        ∃ proposal, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) proposal) point)
          (winning earlier block better) ∧ EdgeSpec E projection proposal character := by
  apply exists_ownerGraph E model earlier block better v s r projection points projectionGraph
  · intro point hp
    obtain ⟨eligible, priority, h⟩ := priorities point hp
    exact exists_winning_of_wellordered_candidates E model earlier block better v s r projection point
      eligible priority projectionGraph h.order h.eligibleOf h.betterRespects (hasOffer point hp)
  · intro point x y a b hp winX winY edgeX edgeY
    obtain ⟨eligible, priority, h⟩ := priorities point hp
    exact winning_characters_unique E earlier block better v s r projection point eligible priority x y a b
      h.order h.eligibleOf h.betterOf winX winY edgeX edgeY

end OAI.PartitionConsistency.InternalOwnerGraph
