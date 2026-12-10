import InternalWordMonoid
import InternalRewriteCongruence

/-!
# Evaluation respects internal cancellation

An internal fold whose letter actions undo each other at inverse letters
factors through reduction. This uses cancellation congruence for definable
relations and therefore applies to the model's own words of internal length.
-/

namespace OAI.PartitionConsistency.InternalWordEvaluationLaws

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalWordCodes InternalWordOperations InternalWordFold InternalWordFoldLaws
open InternalWordMonoid InternalRewriteCongruence InternalWordReduction

variable {M : Type*} (E : M → M → Prop)

/-- Two internal words have a common evaluation. -/
def sameWordFold {n : ℕ} (w alphabet op states initial x y : Fin n) : Formula n :=
  rename ![w, alphabet, op, states, initial, x, y]
    (.ex ((wordFold 0 1 2 3 4 5 7).conj (wordFold 0 1 2 3 4 6 7)) : Formula 7)

theorem realize_sameWordFold {n : ℕ} (v : Fin n → M) (w alphabet op states initial x y : Fin n) :
    Realize E v (sameWordFold w alphabet op states initial x y) ↔
      ∃ r, WordFold E (v w) (v alphabet) (v op) (v states) (v initial) (v x) r ∧
        WordFold E (v w) (v alphabet) (v op) (v states) (v initial) (v y) r := by
  simp [sameWordFold, Realize, realize_wordFold, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- A definable word evaluation for which inverse letters cancel has the
same value on any two words with equal reductions. -/
theorem wordFold_respects_reductionEqual (model : Models E ZF)
    {w alphabet words inverse product op states initial x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2)) (initialMem : E initial states)
    (undo : ∀ s a b t u, E s states → E a alphabet → E b alphabet → EdgeSpec E inverse a b →
      StepValue E op s a t → StepValue E op t b u → u = s)
    (related : ReductionEqual E w alphabet words inverse x y) :
    ∃ value, WordFold E w alphabet op states initial x value ∧
      WordFold E w alphabet op states initial y value := by
  let eval := WordFold E w alphabet op states initial
  have code := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have value (z : M) (hz : E z words) : ∃! t, eval z t := by
    obtain ⟨t, ⟨_, fold⟩, unique⟩ := existsUnique_wordFold E model omegaSpec cart maps initialMem ((code z).mp hz)
    have meaning (s : M) := realize_wordFold E ![w, alphabet, op, states, initial, z, s] 0 1 2 3 4 5 6
    exact ⟨t, (meaning t).mp fold, fun s h => unique s ⟨wordFold_mem E h, (meaning s).mpr h⟩⟩
  have move {z a out r s : M} (append : Realize E ![z, a, out] (wordAppend 0 1 2))
      (hPrior : eval z r) (hLater : eval out s) : StepValue E op r a s :=
    wordFold_append_value E model omegaSpec cart maps initialMem append hPrior hLater
  have member {z r : M} (he : eval z r) : E r states := wordFold_mem E he
  have unique {z r s : M} (hPrior : eval z r) (hLater : eval z s) : r = s := by
    have fold := hPrior
    obtain ⟨_, _, _, run, _, _⟩ := fold
    obtain ⟨n, f, _, hn, pair, word, _⟩ := run
    have hz := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec z).mpr
      ((realize_wordCode E ![w, alphabet, z] 0 1 2).mpr ⟨n, hn, f, word, pair⟩)
    obtain ⟨_, _, uniq⟩ := value z hz
    exact (uniq r hPrior).trans (uniq s hLater).symm
  let R (z z' : M) := ∃ r, eval z r ∧ eval z' r
  have closed : RewriteClosed E words alphabet inverse R := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨r, he, _⟩ := value z hz
      exact ⟨r, he, he⟩
    · rintro _ _ ⟨r, h, h'⟩
      exact ⟨r, h', h⟩
    · rintro _ _ _ ⟨r, h₁, h₂⟩ ⟨s, h₃, h₄⟩
      exact ⟨r, h₁, unique h₃ h₂ ▸ h₄⟩
    · rintro z z' a out out' hz hz' ha append append' ⟨r, he, he'⟩
      obtain ⟨s, hs, _⟩ := value out (wordAppend_mem E model omegaSpec wordsSpec hz ha append)
      obtain ⟨t, ht, _⟩ := value out' (wordAppend_mem E model omegaSpec wordsSpec hz' ha append')
      obtain ⟨_, _, uniq⟩ := existsUnique_stepValue E model cart maps (member he) ha
      have same := (uniq s ⟨member hs, move append he hs⟩).trans (uniq t ⟨member ht, move append' he' ht⟩).symm
      exact ⟨s, hs, same.symm ▸ ht⟩
    · intro z a b mid out hz ha hb opposite append append'
      obtain ⟨s, hs, _⟩ := value z hz
      have midMem := wordAppend_mem E model omegaSpec wordsSpec hz ha append
      obtain ⟨t, ht, _⟩ := value mid midMem
      obtain ⟨u, hu, _⟩ := value out (wordAppend_mem E model omegaSpec wordsSpec midMem hb append')
      exact ⟨s, hs, undo s a b t u (member hs) ha hb opposite (move append hs ht) (move append' ht hu) ▸ hu⟩
  let φ : Formula 7 := sameWordFold 0 1 2 3 4 5 6
  let params : Fin 5 → M := ![w, alphabet, op, states, initial]
  have meaning (a b : M) : R a b ↔ Realize E (Fin.snoc (Fin.snoc params a) b) φ :=
    (realize_sameWordFold E (Fin.snoc (Fin.snoc params a) b) 0 1 2 3 4 5 6).symm
  exact (meaning x y).mpr (rewriteClosed_contains_reductionEqual E model omegaSpec wordsSpec φ params
    (closed.congr E meaning) related)

end OAI.PartitionConsistency.InternalWordEvaluationLaws
