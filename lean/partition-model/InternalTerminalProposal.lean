import InternalWinningOffers
import InternalOrdinalBounds

/-!
# Least unrejected ordinal-indexed proposal

Given a graph of proposals indexed by an internal ordinal, Separation and the
internal ordinal order locate the first unrejected proposal whenever one exists.
This supplies the leastness hypothesis of the terminal-block argument. It does
not prove that an unrejected proposal exists for every character.
-/

namespace OAI.PartitionConsistency.InternalTerminalProposal

open Formula SetLanguage InternalGraphs InternalAntichains InternalOrdinalOrder InternalOrdinalBounds
open InternalWinningOffers

variable {M : Type*} (E : M → M → Prop)

private def unrejectedIndex : Formula 4 :=
  (Formula.mem 3 2).conj (.ex ((edge 0 3 4).conj (Formula.mem 4 1).neg))

private theorem realize_unrejectedIndex (f r theta i : M) :
    Realize E (Fin.snoc ![f, r, theta] i) unrejectedIndex ↔
      E i theta ∧ ∃ x, EdgeSpec E f i x ∧ ¬ E x r := by
  simp [unrejectedIndex, Realize, realize_edge]

/-- The first index with an unrejected proposal exists inside any model of ZF,
and every earlier proposal is rejected. -/
theorem exists_first_unrejected (model : Models E ZF) {f r theta : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (existsUnrejected : ∃ i x, E i theta ∧ EdgeSpec E f i x ∧ ¬ E x r) :
    ∃ i x, E i theta ∧ EdgeSpec E f i x ∧ ¬ E x r ∧
      ∀ j y, E j i → EdgeSpec E f j y → E y r := by
  classical
  obtain ⟨i, x, hi, edge, notRejected⟩ := existsUnrejected
  have witness : ∃ i, Realize E ![i] (ordinal 0) ∧
      Realize E (Fin.snoc ![f, r, theta] i) unrejectedIndex :=
    ⟨i, ordinal_of_mem E model ordinalTheta hi,
      (realize_unrejectedIndex E f r theta i).mpr ⟨hi, x, edge, notRejected⟩⟩
  obtain ⟨first, ⟨ordFirst, firstCandidate, minimal⟩, _⟩ :=
    existsUnique_leastOrdinal E model unrejectedIndex ![f, r, theta] witness
  obtain ⟨firstIn, proposal, proposalEdge, proposalNotRejected⟩ :=
    (realize_unrejectedIndex E f r theta first).mp firstCandidate
  refine ⟨first, proposal, firstIn, proposalEdge, proposalNotRejected, ?_⟩
  intro j y before jy
  by_contra notJ
  have jTheta := ordinal_transitive E ordinalTheta firstIn before
  have ordJ := ordinal_of_mem E model ordFirst before
  have candidate := (realize_unrejectedIndex E f r theta j).mpr ⟨jTheta, y, jy, notJ⟩
  exact minimal j ordJ candidate before

/-- For an ordinal-indexed graph of proposals, the first unrejected proposal
wins an element and contains every element won by this character. The
assumptions identify the abstract earlier-proposal formula with the graph's
ordinal indexing. Existence of an unrejected proposal remains an assumption. -/
theorem terminal_block_of_unrejected {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r theta f : M)
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (function : Realize E ![f, theta] (functionOn 0 1))
    (proposalMember : ∀ i x, E i theta → EdgeSpec E f i x → E x s)
    (earlierSpec : ∀ i x y, E i theta → EdgeSpec E f i x →
      (Realize E (Fin.snoc (Fin.snoc v x) y) earlier ↔
        ∃ j, E j i ∧ EdgeSpec E f j y))
    (fixed : ∀ x, E x r ↔ E x s ∧
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
        ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
          Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better)
    (existsUnrejected : ∃ i x, E i theta ∧ EdgeSpec E f i x ∧ ¬ E x r) :
    ∃ i terminal, E i theta ∧ EdgeSpec E f i terminal ∧ ¬ E terminal r ∧
      (∃ c, Realize E (Fin.snoc (Fin.snoc v terminal) c) block ∧
        ∀ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) →
          ¬ Realize E (Fin.snoc (Fin.snoc (Fin.snoc v terminal) c) y) better) ∧
      ∀ y c, (∃ j, E j theta ∧ EdgeSpec E f j y) →
        Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) y) c)
          (winning earlier block better) →
        Realize E (Fin.snoc (Fin.snoc v terminal) c) block := by
  obtain ⟨i, terminal, hi, edge, notRejected, previous⟩ :=
    exists_first_unrejected E model ordinalTheta existsUnrejected
  have offered : E terminal s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v terminal) z) earlier → E z r := by
    refine ⟨proposalMember i terminal hi edge, ?_⟩
    intro z hz
    obtain ⟨j, hji, jz⟩ := (earlierSpec i terminal z hi edge).mp hz
    exact previous j z hji jz
  have winner := exists_winner_of_offered_not_rejected E earlier block better v s r terminal fixed offered notRejected
  refine ⟨i, terminal, hi, edge, notRejected, winner, ?_⟩
  intro y c same win
  let sameCharacter : M → M → Prop := fun y _ => ∃ j, E j theta ∧ EdgeSpec E f j y
  have previousRejected : ∀ y, sameCharacter y terminal →
      Realize E (Fin.snoc (Fin.snoc v terminal) y) earlier → E y r := by
    intro y _ hy
    obtain ⟨j, hji, jy⟩ := (earlierSpec i terminal y hi edge).mp hy
    exact previous j y hji jy
  have comparable : ∀ y, sameCharacter y terminal →
      Realize E (Fin.snoc (Fin.snoc v terminal) y) earlier ∨ y = terminal ∨
      Realize E (Fin.snoc (Fin.snoc v y) terminal) earlier := by
    intro y ⟨j, hj, jy⟩
    have ordI := ordinal_of_mem E model ordinalTheta hi
    have ordJ := ordinal_of_mem E model ordinalTheta hj
    rcases ordinal_trichotomy E model ordJ ordI with eq | before | after
    · subst j
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![f, theta] 0 1).mp function).2 i hi
      exact .inr (.inl ((unique y jy).trans (unique terminal edge).symm))
    · exact .inl ((earlierSpec i terminal y hi edge).mpr ⟨j, before, jy⟩)
    · exact .inr (.inr ((earlierSpec j y terminal hj jy).mpr ⟨i, after, edge⟩))
  exact winning_of_character_in_terminal_block E earlier block better v s r terminal sameCharacter
    fixed notRejected previousRejected comparable y c same win

end OAI.PartitionConsistency.InternalTerminalProposal
