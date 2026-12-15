import InternalIndependentAdjoin
import InternalIndependentOrdinalStages
import InternalOrdinalRecursion

/-! Definable greedy stages for a well-ordered vector carrier. -/

namespace OAI.PartitionConsistency.InternalGreedyBasisRecursion

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalLinearSpan InternalOrdinalRecursion

variable {M : Type*} (E : M → M → Prop)

/-- The vector elements occurring in values of a history graph. -/
def Prior (history vectors prior : M) : Prop :=
  ∀ x, E x prior ↔ E x vectors ∧ ∃ i stage, EdgeSpec E history i stage ∧ E x stage

private def priorAt : Formula 2 := .ex (.ex ((edge 0 2 3).conj (Formula.mem 1 3)))

private theorem realize_priorAt (history x : M) :
    Realize E (Fin.snoc ![history] x) priorAt ↔
      ∃ i stage, EdgeSpec E history i stage ∧ E x stage := by
  simp only [priorAt, Realize, realize_edge]
  rfl

private def priorSet : Formula 3 :=
  .all ((Formula.mem 3 2).iff ((Formula.mem 3 1).conj
    (.ex (.ex ((edge 0 4 5).conj (Formula.mem 3 5))))))

private theorem realize_priorSet (history vectors prior : M) :
    Realize E ![history, vectors, prior] priorSet ↔ Prior E history vectors prior := by
  simp [priorSet, Prior, Realize, realize_edge, iff_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- One greedy stage adds the enumerated vector exactly when it is outside
the span of all earlier stage values. -/
def GreedyStep (w scalars vectors zero alphabet eval enumeration index history result : M) : Prop :=
  ∃ prior, Prior E history vectors prior ∧
    ∀ x, E x result ↔ E x prior ∨
      (E x vectors ∧ EdgeSpec E enumeration index x ∧
        ¬ Spanned E w scalars vectors prior zero alphabet eval x)

/-- First-order formula for `GreedyStep`, with seven fixed parameters followed
by the index, history and output. -/
def greedyStep : Formula 10 :=
  .ex ((rename ![8, 2, 10] priorSet).conj (.all
    ((Formula.mem 11 9).iff ((Formula.mem 11 10).disj
      ((Formula.mem 11 2).conj ((edge 6 7 11).conj
        (rename ![0, 1, 2, 10, 3, 4, 5, 11] spanned).neg))))))

theorem realize_greedyStep (w scalars vectors zero alphabet eval enumeration index history result : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc ![w, scalars, vectors, zero, alphabet, eval, enumeration]
      index) history) result) greedyStep ↔
      GreedyStep E w scalars vectors zero alphabet eval enumeration index history result := by
  have priorSem (prior : M) : Realize E
      (fun k => ![w, scalars, vectors, zero, alphabet, eval, enumeration, index, history, result, prior]
        (![8, 2, 10] k)) priorSet ↔ Prior E history vectors prior := by
    have env : (fun k => ![w, scalars, vectors, zero, alphabet, eval, enumeration, index, history, result, prior]
        (![8, 2, 10] k)) = ![history, vectors, prior] := by
      funext k
      fin_cases k <;> rfl
    rw [env]
    exact realize_priorSet E history vectors prior
  have spanSem (prior x : M) : Realize E
      (fun k => ![w, scalars, vectors, zero, alphabet, eval, enumeration, index, history, result, prior, x]
        (![0, 1, 2, 10, 3, 4, 5, 11] k)) spanned ↔
        Spanned E w scalars vectors prior zero alphabet eval x := by
    have env : (fun k => ![w, scalars, vectors, zero, alphabet, eval, enumeration, index, history, result, prior, x]
        (![0, 1, 2, 10, 3, 4, 5, 11] k)) = Fin.snoc ![w, scalars, vectors, prior, zero, alphabet, eval] x := by
      funext k
      fin_cases k <;> rfl
    rw [env]
    exact realize_spanned E w scalars vectors prior zero alphabet eval x
  simp [greedyStep, GreedyStep, Realize, realize_rename, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT, priorSem, spanSem, iff_def]

private def outputAt : Formula 10 :=
  (Formula.mem 9 0).disj ((edge 1 2 9).conj
    (rename ![3, 4, 5, 0, 6, 7, 8, 9] spanned).neg)

private theorem realize_outputAt (prior enumeration index w scalars vectors zero alphabet eval x : M) :
    Realize E (Fin.snoc ![prior, enumeration, index, w, scalars, vectors, zero, alphabet, eval] x)
      outputAt ↔ E x prior ∨ (EdgeSpec E enumeration index x ∧
        ¬ Spanned E w scalars vectors prior zero alphabet eval x) := by
  have env : (fun k => ![prior, enumeration, index, w, scalars, vectors, zero, alphabet, eval, x]
      (![3, 4, 5, 0, 6, 7, 8, 9] k)) = Fin.snoc ![w, scalars, vectors, prior, zero, alphabet, eval] x := by
    funext k
    fin_cases k <;> rfl
  have vectorEnv : ![w, scalars, vectors, prior, zero, alphabet, eval, x] =
      Fin.snoc ![w, scalars, vectors, prior, zero, alphabet, eval] x := by
    funext k
    fin_cases k <;> rfl
  have spanSem : Realize E ![w, scalars, vectors, prior, zero, alphabet, eval, x] spanned ↔
      Spanned E w scalars vectors prior zero alphabet eval x := by
    rw [vectorEnv]
    exact realize_spanned E w scalars vectors prior zero alphabet eval x
  simp [outputAt, Realize, realize_rename, realize_edge, Function.comp_def, env, spanSem]

/-- Separation makes the greedy step total and single-valued for every
history, including histories that are not valid recursion runs. -/
theorem greedyStep_total (model : Models E ZF)
    (w scalars vectors zero alphabet eval enumeration index history : M) :
    ∃! result, GreedyStep E w scalars vectors zero alphabet eval enumeration index history result := by
  obtain ⟨prior, priorRaw⟩ := (realize_separation E priorAt).mp
    (model _ (IsZFAxiom.separation priorAt)) ![history] vectors
  have priorSpec : Prior E history vectors prior := fun x =>
    (priorRaw x).trans (and_congr_right fun _ => realize_priorAt E history x)
  obtain ⟨result, resultRaw⟩ := (realize_separation E outputAt).mp
    (model _ (IsZFAxiom.separation outputAt))
      ![prior, enumeration, index, w, scalars, vectors, zero, alphabet, eval] vectors
  have resultSpec (x : M) : E x result ↔ E x prior ∨
      (E x vectors ∧ EdgeSpec E enumeration index x ∧
        ¬ Spanned E w scalars vectors prior zero alphabet eval x) := by
    rw [resultRaw x, realize_outputAt]
    constructor
    · rintro ⟨hx, old | ⟨edge, outside⟩⟩
      · exact .inl old
      · exact .inr ⟨hx, edge, outside⟩
    · rintro (old | ⟨hx, edge, outside⟩)
      · exact ⟨((priorSpec x).mp old).1, .inl old⟩
      · exact ⟨hx, .inr ⟨edge, outside⟩⟩
  refine ⟨result, ⟨prior, priorSpec, resultSpec⟩, ?_⟩
  intro other ⟨otherPrior, otherPriorSpec, otherSpec⟩
  have equalPrior : otherPrior = prior := model_extensionality E model fun x =>
    (otherPriorSpec x).trans (priorSpec x).symm
  subst otherPrior
  exact model_extensionality E model fun x => (otherSpec x).trans (resultSpec x).symm

/-- Replacement and ordinal recursion build the full internal graph of
greedy stage values for any ordinal bound. -/
theorem exists_greedy_recursion (model : Models E ZF)
    {w scalars vectors zero alphabet eval enumeration bound : M}
    (boundOrd : Realize E ![bound] (ordinal 0)) :
    ∃ graph, Run E greedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration] graph bound := by
  apply exists_ordinalRecursion E model greedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration] ?_ boundOrd
  intro index history
  obtain ⟨value, h, unique⟩ := greedyStep_total E model w scalars vectors zero alphabet eval enumeration index history
  exact ⟨value, (realize_greedyStep E w scalars vectors zero alphabet eval enumeration index history value).mpr h,
    fun other hOther => unique other ((realize_greedyStep E w scalars vectors zero alphabet eval enumeration index history other).mp hOther)⟩

end OAI.PartitionConsistency.InternalGreedyBasisRecursion
