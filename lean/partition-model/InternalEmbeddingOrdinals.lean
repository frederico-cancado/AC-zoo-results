import InternalOrdinalOrder

/-!
# Least internal embedding ordinals

The pinned construction defines well-orderability by an internal injection
into an ordinal. Here Separation below a witness and internal ordinal
comparison give the definable least such ordinal. Replacement collects those
least ordinals on the well-orderable indices of an internal family of slices.
-/

namespace OAI.PartitionConsistency.InternalEmbeddingOrdinals

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

private theorem ordinal_normalize {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (ordinal a) ↔ Realize E ![v a] (ordinal 0) := by
  have env : v ∘ ![a] = ![v a] ∘ ![0] := by
    funext i
    fin_cases i
    rfl
  simp only [ordinal, transitiveSet, membershipLinear, membershipWellFounded,
    Realize, realize_rename, env]

theorem realize_wellorderable {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (wellorderable a) ↔
      ∃ o, Realize E ![o] (ordinal 0) ∧ ∃ g, Realize E ![g, v a, o] (injection 0 1 2) := by
  simp [wellorderable, wellorderableFormula, Realize, ordinal_normalize, injection_normalize,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- `a` embeds in the ordinal `o`, and does not embed in any smaller ordinal. -/
def leastEmbeddingOrdinal {n : ℕ} (a o : Fin n) : Formula n :=
  rename ![a, o] ((ordinal 1).conj ((embeds 0 1).conj
    (.all (((ordinal 2).conj (embeds 0 2)).imp (Formula.mem 2 1).neg))) : Formula 2)

theorem realize_leastEmbeddingOrdinal {n : ℕ} (v : Fin n → M) (a o : Fin n) :
    Realize E v (leastEmbeddingOrdinal a o) ↔
      Realize E ![v o] (ordinal 0) ∧
      (∃ g, Realize E ![g, v a, v o] (injection 0 1 2)) ∧
      ∀ b, Realize E ![b] (ordinal 0) →
        (∃ g, Realize E ![g, v a, b] (injection 0 1 2)) → ¬ E b (v o) := by
  simp [leastEmbeddingOrdinal, Realize, ordinal_normalize, realize_embeds,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, and_imp]

/-- Every internally well-orderable set has a unique least internal embedding ordinal. -/
theorem existsUnique_leastEmbeddingOrdinal (model : Models E ZF) (a : M)
    (wellordered : Realize E ![a] (wellorderable 0)) :
    ∃! o, Realize E ![a, o] (leastEmbeddingOrdinal 0 1) := by
  have embedsAt (o : M) : Realize E (Fin.snoc ![a] o) (embeds 0 1) ↔
      ∃ g, Realize E ![g, a, o] (injection 0 1 2) :=
    realize_embeds E (Fin.snoc ![a] o) 0 1
  have common (o : M) : Realize E ![a, o] (leastEmbeddingOrdinal 0 1) ↔
      Realize E ![o] (ordinal 0) ∧ Realize E (Fin.snoc ![a] o) (embeds 0 1) ∧
      ∀ b, Realize E ![b] (ordinal 0) → Realize E (Fin.snoc ![a] b) (embeds 0 1) → ¬ E b o := by
    simp only [realize_leastEmbeddingOrdinal, embedsAt]
    rfl
  obtain ⟨witness, hOrd, hEmbedding⟩ := (realize_wellorderable E ![a] 0).mp wellordered
  obtain ⟨o, ho, unique⟩ := existsUnique_leastOrdinal E model (embeds 0 1) ![a]
    ⟨witness, hOrd, (embedsAt witness).mpr hEmbedding⟩
  exact ⟨o, (common o).mpr ho, fun other hOther => unique other ((common other).mp hOther)⟩

private theorem leastEmbeddingOrdinal_normalize {n : ℕ} (v : Fin n → M) (a o : Fin n) :
    Realize E v (leastEmbeddingOrdinal a o) ↔
      Realize E ![v a, v o] (leastEmbeddingOrdinal 0 1) := by
  have env : v ∘ ![a, o] = ![v a, v o] ∘ ![0, 1] := by
    funext i
    fin_cases i <;> rfl
  simp only [leastEmbeddingOrdinal, realize_rename, env]

/-- The value of the slice family at `i` is well-orderable. -/
def wellorderableFiber {n : ℕ} (family i : Fin n) : Formula n :=
  rename ![family, i] (.ex ((edge 0 1 2).conj (wellorderable 2)) : Formula 2)

theorem realize_wellorderableFiber {n : ℕ} (v : Fin n → M) (family i : Fin n) :
    Realize E v (wellorderableFiber family i) ↔
      ∃ T, EdgeSpec E (v family) (v i) T ∧ Realize E ![T] (wellorderable 0) := by
  simp [wellorderableFiber, Realize, realize_edge, wellorderable_normalize,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- `o` is the least embedding ordinal of the value of `family` at `i`. -/
def leastOrdinalOfFiber {n : ℕ} (family i o : Fin n) : Formula n :=
  rename ![family, i, o] (.ex ((edge 0 1 3).conj (leastEmbeddingOrdinal 3 2)) : Formula 3)

theorem realize_leastOrdinalOfFiber {n : ℕ} (v : Fin n → M) (family i o : Fin n) :
    Realize E v (leastOrdinalOfFiber family i o) ↔
      ∃ T, EdgeSpec E (v family) (v i) T ∧ Realize E ![T, v o] (leastEmbeddingOrdinal 0 1) := by
  simp [leastOrdinalOfFiber, Realize, realize_edge, leastEmbeddingOrdinal_normalize,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Separation isolates the well-orderable slices and Replacement collects their least
embedding ordinals. The resulting graph and its domain are internal sets. -/
theorem exists_sliceOrdinalGraph (model : Models E ZF) (family domain : M)
    (hFamily : Realize E ![family, domain] (functionOn 0 1)) :
    ∃ good ordinals,
      (∀ i, E i good ↔ E i domain ∧ ∃ T, EdgeSpec E family i T ∧ Realize E ![T] (wellorderable 0)) ∧
      Realize E ![ordinals, good] (functionOn 0 1) ∧
      ∀ i o, EdgeSpec E ordinals i o ↔ E i good ∧
        ∃ T, EdgeSpec E family i T ∧ Realize E ![T, o] (leastEmbeddingOrdinal 0 1) := by
  let goodIndex : Formula 2 := wellorderableFiber 0 1
  let assignment : Formula 3 := leastOrdinalOfFiber 0 1 2
  obtain ⟨good, hGood⟩ := (realize_separation E goodIndex).mp
    (model _ (IsZFAxiom.separation goodIndex)) ![family] domain
  have inGood (i : M) : E i good ↔ E i domain ∧
      ∃ T, EdgeSpec E family i T ∧ Realize E ![T] (wellorderable 0) :=
    (hGood i).trans (and_congr_right fun _ => realize_wellorderableFiber E (Fin.snoc ![family] i) 0 1)
  have realizes (i o : M) : Realize E (Fin.snoc (Fin.snoc ![family] i) o) assignment ↔
      ∃ T, EdgeSpec E family i T ∧ Realize E ![T, o] (leastEmbeddingOrdinal 0 1) :=
    realize_leastOrdinalOfFiber E (Fin.snoc (Fin.snoc ![family] i) o) 0 1 2
  have uniqueOrdinal (i : M) (hi : E i good) :
      ∃! o, Realize E (Fin.snoc (Fin.snoc ![family] i) o) assignment := by
    obtain ⟨hiDomain, T, hT, hWellordered⟩ := (inGood i).mp hi
    obtain ⟨o, ho, oUnique⟩ := existsUnique_leastEmbeddingOrdinal E model T hWellordered
    refine ⟨o, (realizes i o).mpr ⟨T, hT, ho⟩, ?_⟩
    intro other hOther
    obtain ⟨T', hT', hOrd⟩ := (realizes i other).mp hOther
    obtain ⟨ref, _, sliceUnique⟩ := ((realize_functionOn E ![family, domain] 0 1).mp hFamily).2 i hiDomain
    have same := (sliceUnique T' hT').trans (sliceUnique T hT).symm
    exact oUnique other (same ▸ hOrd)
  obtain ⟨ordinals, hGraph, hEdges⟩ := exists_functionGraph E model assignment ![family] good uniqueOrdinal
  refine ⟨good, ordinals, inGood, hGraph, fun i o => ?_⟩
  exact (realize_edge E ![ordinals, i, o] 0 1 2).symm.trans
    ((hEdges i o).trans (and_congr_right fun _ => realizes i o))

end OAI.PartitionConsistency.InternalEmbeddingOrdinals
