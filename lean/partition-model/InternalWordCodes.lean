import InternalSetOperations

/-!
# Word codes inside an arbitrary model of ZF

An internal word is a Kuratowski pair of its length and a set function from
that length into the alphabet. The internal set of finite words uses the
model's own omega. This construction does not enumerate its lengths by
external Lean naturals and works for externally ill-founded models as well.
-/

namespace OAI.PartitionConsistency.InternalWordCodes

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- `z` codes a word over `alphabet` whose length belongs to `lengths`. -/
def wordCode {n : ℕ} (lengths alphabet z : Fin n) : Formula n :=
  rename ![lengths, alphabet, z] (.ex (.ex ((Formula.mem 3 0).conj
    ((mapsTo 4 3 1).conj (orderedPair 2 3 4)))) : Formula 3)

theorem realize_wordCode {n : ℕ} (v : Fin n → M) (lengths alphabet code : Fin n) :
    Realize E v (wordCode lengths alphabet code) ↔
      ∃ k, E k (v lengths) ∧ ∃ f, Realize E ![f, k, v alphabet] (mapsTo 0 1 2) ∧
        OrderedPairSpec E (v code) k f := by
  simp [wordCode, Realize, realize_mapsTo, realize_orderedPair, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- Every internal alphabet admits a set of all word codes of any prescribed internal lengths. -/
theorem exists_wordCodes (model : Models E ZF) (lengths alphabet : M) :
    ∃ words, ∀ z, E z words ↔ Realize E ![lengths, alphabet, z] (wordCode 0 1 2) := by
  obtain ⟨indices, hIndices⟩ := exists_union E model lengths
  obtain ⟨pairs, hPairs⟩ := exists_cartesian E model indices alphabet
  obtain ⟨graphs, hGraphs⟩ := exists_powerSet E model pairs
  obtain ⟨bound, hBound⟩ := exists_cartesian E model lengths graphs
  let φ : Formula 3 := wordCode 0 1 2
  let v : Fin 2 → M := ![lengths, alphabet]
  obtain ⟨words, hWords⟩ := (realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) v bound
  refine ⟨words, fun z => ?_⟩
  have env : Fin.snoc v z = ![lengths, alphabet, z] := by
    funext i
    fin_cases i <;> rfl
  have spec : E z words ↔ E z bound ∧ Realize E ![lengths, alphabet, z] (wordCode 0 1 2) := by
    simpa only [env, φ] using hWords z
  refine spec.trans ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  obtain ⟨n, hn, f, hf, hCode⟩ := (realize_wordCode E ![lengths, alphabet, z] 0 1 2).mp hz
  have form := (realize_mapsTo E ![f, n, alphabet] 0 1 2).mp hf
  have graph := ((realize_functionOn E ![f, n] 0 1).mp form.1).1
  have fBound : E f graphs := (hGraphs f).mpr fun pair hPair => by
    obtain ⟨i, hi, a, hOrdered⟩ := graph pair hPair
    have inIndices := (hIndices i).mpr ⟨n, hn, hi⟩
    have inAlphabet := form.2 i a hi ⟨pair, hPair, hOrdered⟩
    exact ((realize_cartesian E ![pairs, indices, alphabet] 0 1 2).mp hPairs pair).mpr
      ⟨i, a, inIndices, inAlphabet, hOrdered⟩
  exact ((realize_cartesian E ![bound, lengths, graphs] 0 1 2).mp hBound z).mpr
    ⟨n, f, hn, fBound, hCode⟩

/-- In every model of ZF, all words with internally finite length form an internal set. -/
theorem exists_finiteWordCodes (model : Models E ZF) (alphabet : M) :
    ∃ n words, Realize E ![n] (omega 0) ∧
      ∀ z, E z words ↔ Realize E ![n, alphabet, z] (wordCode 0 1 2) := by
  obtain ⟨n, hInd, hLeast⟩ := exists_omega E model
  obtain ⟨words, hWords⟩ := exists_wordCodes E model n alphabet
  exact ⟨n, words, (realize_omega E ![n] 0).mpr ⟨hInd, hLeast⟩, hWords⟩

/-- The internal set `words` contains exactly the indicated word codes. -/
def wordCodesSet {n : ℕ} (words lengths alphabet : Fin n) : Formula n :=
  rename ![words, lengths, alphabet] (.all ((Formula.mem 3 0).iff (wordCode 1 2 3)) : Formula 3)

/-- Every alphabet has a set of all words with internal natural-number lengths. -/
def finiteWordsExist : Sentence :=
  .all (.ex ((omega 1).conj (.ex (wordCodesSet 2 1 0))))

theorem realize_wordCodesSet {n : ℕ} (v : Fin n → M) (words lengths alphabet : Fin n) :
    Realize E v (wordCodesSet words lengths alphabet) ↔
      ∀ z, E z (v words) ↔ Realize E ![v lengths, v alphabet, z] (wordCode 0 1 2) := by
  rw [wordCodesSet, realize_rename]
  have env : v ∘ ![words, lengths, alphabet] = ![v words, v lengths, v alphabet] := by
    funext i
    fin_cases i <;> rfl
  rw [env]
  change (∀ z, (E z (v words) → Realize E (Fin.snoc ![v words, v lengths, v alphabet] z) (wordCode 1 2 3)) ∧
    (Realize E (Fin.snoc ![v words, v lengths, v alphabet] z) (wordCode 1 2 3) → E z (v words))) ↔ _
  have atZ (z : M) : Realize E (Fin.snoc ![v words, v lengths, v alphabet] z) (wordCode 1 2 3) ↔
      Realize E ![v lengths, v alphabet, z] (wordCode 0 1 2) := by
    rw [realize_wordCode, realize_wordCode]
    rfl
  simp only [atZ, iff_def]

/-- The existence of the entire finite-word set is true in every ZF model. -/
theorem realize_finiteWordsExist (model : Models E ZF) : Realize E Fin.elim0 finiteWordsExist := by
  intro alphabet
  obtain ⟨n, words, hOmega, hWords⟩ := exists_finiteWordCodes E model alphabet
  refine ⟨n, ?_, words, ?_⟩
  · exact (realize_omega E _ 1).mpr ((realize_omega E ![n] 0).mp hOmega)
  · exact (realize_wordCodesSet E _ 2 1 0).mpr hWords

/-- Countable-model completeness turns the arbitrary-model result into a finite ZF deduction. -/
theorem derives_finiteWordsExist : ∃ n, Derives (ZF.at n) (rename Fin.elim0 finiteWordsExist) := by
  classical
  let T : Theory := insert finiteWordsExist.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model finiteWordsExist.neg (Set.mem_insert _ _) (realize_finiteWordsExist member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalWordCodes
