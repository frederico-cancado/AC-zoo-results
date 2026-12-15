import InternalGreedyBasisRecursion

/-! Greedy recursion starting from an internal seed family. -/

namespace OAI.PartitionConsistency.InternalSeededGreedyRecursion

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalLinearSpan InternalOrdinalRecursion

variable {M : Type*} (E : M → M → Prop)

/-- Vector elements of the seed or of earlier stage values. -/
def SeededPrior (history vectors seed prior : M) : Prop :=
  ∀ x, E x prior ↔ E x vectors ∧
    (E x seed ∨ ∃ i stage, EdgeSpec E history i stage ∧ E x stage)

private def priorAt : Formula 3 :=
  (Formula.mem 2 1).disj (.ex (.ex ((edge 0 3 4).conj (Formula.mem 2 4))))

private theorem realize_priorAt (history seed x : M) :
    Realize E (Fin.snoc ![history, seed] x) priorAt ↔
      E x seed ∨ ∃ i stage, EdgeSpec E history i stage ∧ E x stage := by
  simp only [priorAt, Realize, realize_edge]
  rfl

private def priorSet : Formula 4 :=
  .all ((Formula.mem 4 3).iff ((Formula.mem 4 1).conj
    ((Formula.mem 4 2).disj (.ex (.ex ((edge 0 5 6).conj (Formula.mem 4 6)))))))

private theorem realize_priorSet (history vectors seed prior : M) :
    Realize E ![history, vectors, seed, prior] priorSet ↔ SeededPrior E history vectors seed prior := by
  simp [priorSet, SeededPrior, Realize, realize_edge, iff_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- One seeded greedy stage keeps the seed and earlier values, adjoining the
enumerated vector exactly when it is outside their span. -/
def SeededGreedyStep (w scalars vectors zero alphabet eval enumeration seed index history result : M) : Prop :=
  ∃ prior, SeededPrior E history vectors seed prior ∧
    ∀ x, E x result ↔ E x prior ∨
      (E x vectors ∧ EdgeSpec E enumeration index x ∧
        ¬ Spanned E w scalars vectors prior zero alphabet eval x)

/-- First-order formula for the seeded step. -/
def seededGreedyStep : Formula 11 :=
  .ex ((rename ![9, 2, 7, 11] priorSet).conj (.all
    ((Formula.mem 12 10).iff ((Formula.mem 12 11).disj
      ((Formula.mem 12 2).conj ((edge 6 8 12).conj
        (rename ![0, 1, 2, 11, 3, 4, 5, 12] spanned).neg))))))

theorem realize_seededGreedyStep
    (w scalars vectors zero alphabet eval enumeration seed index history result : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc ![w, scalars, vectors, zero, alphabet, eval, enumeration, seed]
      index) history) result) seededGreedyStep ↔
      SeededGreedyStep E w scalars vectors zero alphabet eval enumeration seed index history result := by
  have priorSem (prior : M) : Realize E
      (fun k => ![w, scalars, vectors, zero, alphabet, eval, enumeration, seed, index, history, result, prior]
        (![9, 2, 7, 11] k)) priorSet ↔ SeededPrior E history vectors seed prior := by
    have env : (fun k => ![w, scalars, vectors, zero, alphabet, eval, enumeration, seed, index, history, result, prior]
        (![9, 2, 7, 11] k)) = ![history, vectors, seed, prior] := by
      funext k
      fin_cases k <;> rfl
    rw [env]
    exact realize_priorSet E history vectors seed prior
  have spanSem (prior x : M) : Realize E
      (fun k => ![w, scalars, vectors, zero, alphabet, eval, enumeration, seed, index, history, result, prior, x]
        (![0, 1, 2, 11, 3, 4, 5, 12] k)) spanned ↔
        Spanned E w scalars vectors prior zero alphabet eval x := by
    have env : (fun k => ![w, scalars, vectors, zero, alphabet, eval, enumeration, seed, index, history, result, prior, x]
        (![0, 1, 2, 11, 3, 4, 5, 12] k)) = Fin.snoc ![w, scalars, vectors, prior, zero, alphabet, eval] x := by
      funext k
      fin_cases k <;> rfl
    rw [env]
    exact realize_spanned E w scalars vectors prior zero alphabet eval x
  simp [seededGreedyStep, SeededGreedyStep, Realize, realize_rename, realize_edge, Function.comp_def,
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

/-- Separation makes the seeded step total and single-valued for every history. -/
theorem seededGreedyStep_total (model : Models E ZF)
    (w scalars vectors zero alphabet eval enumeration seed index history : M) :
    ∃! result, SeededGreedyStep E w scalars vectors zero alphabet eval enumeration seed index history result := by
  obtain ⟨prior, priorRaw⟩ := (realize_separation E priorAt).mp
    (model _ (IsZFAxiom.separation priorAt)) ![history, seed] vectors
  have priorSpec : SeededPrior E history vectors seed prior := fun x =>
    (priorRaw x).trans (and_congr_right fun _ => realize_priorAt E history seed x)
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

/-- Ordinal recursion constructs the internal graph of seeded greedy stages. -/
theorem exists_seeded_greedy_recursion (model : Models E ZF)
    {w scalars vectors zero alphabet eval enumeration seed bound : M}
    (boundOrd : Realize E ![bound] (ordinal 0)) :
    ∃ graph, Run E seededGreedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration, seed] graph bound := by
  apply exists_ordinalRecursion E model seededGreedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration, seed] ?_ boundOrd
  intro index history
  obtain ⟨value, h, unique⟩ := seededGreedyStep_total E model w scalars vectors zero alphabet eval enumeration seed index history
  exact ⟨value, (realize_seededGreedyStep E w scalars vectors zero alphabet eval enumeration seed index history value).mpr h,
    fun other hOther => unique other ((realize_seededGreedyStep E w scalars vectors zero alphabet eval enumeration seed index history other).mp hOther)⟩

end OAI.PartitionConsistency.InternalSeededGreedyRecursion
