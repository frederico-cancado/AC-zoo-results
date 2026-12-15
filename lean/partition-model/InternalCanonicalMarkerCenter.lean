import InternalInverseWords
import InternalOrdinalOrder
import InternalOmegaBounds

/-! A canonical candidate center for an internally symmetric marker word. -/

namespace OAI.PartitionConsistency.InternalCanonicalMarkerCenter

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordFold InternalWordReduction InternalWordConcatenation
  InternalInverseWords InternalOrdinalOrder InternalOrdinalBounds InternalOmegaBounds

variable {M : Type*} (E : M → M → Prop)

/-- A candidate is the length of a leftCode whose concatenation with a marker
and its inverse word gives the supplied code. -/
def markerCenterCandidate : Formula 8 :=
  .ex (.ex (.ex (.ex (.ex ((orderedPair 8 7 9).conj ((edge 3 8 10).conj
    ((wordAppend 4 5 11).conj ((wordConcatenation 0 1 2 8 11 12).conj
      (wordConcatenation 0 1 2 12 10 6)))))))))

theorem realize_markerCenterCandidate (w alphabet words inverseWords zero marker code center : M) :
    Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, code] center) markerCenterCandidate ↔
      ∃ leftCode prefixGraph reversed singleton middle, OrderedPairSpec E leftCode center prefixGraph ∧
        EdgeSpec E inverseWords leftCode reversed ∧ Realize E ![zero, marker, singleton] (wordAppend 0 1 2) ∧
        WordConcatenation E w alphabet words leftCode singleton middle ∧
        WordConcatenation E w alphabet words middle reversed code := by
  simp [markerCenterCandidate, Realize, realize_orderedPair, realize_edge, realize_wordAppend,
    realize_wordConcatenation]

private def leastFormula (p : Formula 8) : Formula 8 :=
  (ordinal 7).conj (p.conj
    (.all ((ordinal 8).imp ((rename ![0, 1, 2, 3, 4, 5, 6, 8] p).imp
      ((Formula.mem 8 7).neg)))))

private theorem realize_leastFormula (p : Formula 8) (params : Fin 7 → M) (center : M) :
    Realize E (Fin.snoc params center) (leastFormula p) ↔
      Realize E ![center] (ordinal 0) ∧ Realize E (Fin.snoc params center) p ∧
      ∀ earlier, Realize E ![earlier] (ordinal 0) → Realize E (Fin.snoc params earlier) p →
        ¬ E earlier center := by
  let env : Fin 8 → M := Fin.snoc params center
  have ordinalAt {n : ℕ} (v : Fin n → M) (i : Fin n) :
      Realize E v (ordinal i) ↔ Realize E ![v i] (ordinal 0) := by
    have same : v ∘ ![i] = ![v i] ∘ ![0] := by
      funext j
      fin_cases j
      rfl
    simp only [ordinal, transitiveSet, membershipLinear, membershipWellFounded, Realize, realize_rename, same]
  have envAt (earlier : M) : (Fin.snoc env earlier) ∘ ![0, 1, 2, 3, 4, 5, 6, 8] =
      Fin.snoc params earlier := by
    funext i
    fin_cases i <;> rfl
  simp only [leastFormula, Realize, realize_rename]
  constructor
  · rintro ⟨hOrd, hp, hall⟩
    refine ⟨by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using (ordinalAt (Fin.snoc params center) 7).mp hOrd, hp, ?_⟩
    intro earlier earlierOrd earlierP
    have earlierOrd' : Realize E (Fin.snoc env earlier) (ordinal 8) := by
      apply (ordinalAt (Fin.snoc env earlier) 8).mpr
      simpa [env, Fin.snoc, Fin.castPred, Fin.castLT] using earlierOrd
    have earlierP' : Realize E ((Fin.snoc env earlier) ∘ ![0, 1, 2, 3, 4, 5, 6, 8]) p := by
      rw [envAt earlier]
      exact earlierP
    simpa [env, Fin.snoc, Fin.castPred, Fin.castLT] using hall earlier earlierOrd' earlierP'
  · rintro ⟨hOrd, hp, hall⟩
    refine ⟨(ordinalAt (Fin.snoc params center) 7).mpr (by simpa [Fin.snoc, Fin.castPred, Fin.castLT] using hOrd), hp, ?_⟩
    intro earlier earlierOrd earlierP before
    have earlierOrd' : Realize E ![earlier] (ordinal 0) := by
      simpa [env, Fin.snoc, Fin.castPred, Fin.castLT] using (ordinalAt (Fin.snoc env earlier) 8).mp earlierOrd
    have earlierP' : Realize E (Fin.snoc params earlier) p := by
      rw [← envAt earlier]
      exact earlierP
    apply hall earlier earlierOrd' earlierP'
    simpa [env, Fin.snoc, Fin.castPred, Fin.castLT] using before


/-- A center is the least ordinal index admitting a symmetric marker split. -/
def leastMarkerCenter : Formula 8 := leastFormula markerCenterCandidate

theorem realize_leastMarkerCenter (w alphabet words inverseWords zero marker code center : M) :
    Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, code] center) leastMarkerCenter ↔
      Realize E ![center] (ordinal 0) ∧
      Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, code] center) markerCenterCandidate ∧
      ∀ earlier, Realize E ![earlier] (ordinal 0) →
        Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, code] earlier) markerCenterCandidate →
        ¬ E earlier center :=
  realize_leastFormula E markerCenterCandidate ![w, alphabet, words, inverseWords, zero, marker, code] center

/-- A symmetric marker split yields a uniquely definable least candidate
center in any ZF model. This theorem does not claim that the split exists for
every conjugate or that its center equals half the length. -/
theorem existsUnique_leastMarkerCenter (model : Models E ZF)
    {w alphabet words inverseWords zero marker code : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverseWords, words, words] (mapsTo 0 1 2))
    (split : ∃ center, Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, code] center)
      markerCenterCandidate) :
    ∃! center, Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, code] center)
      leastMarkerCenter := by
  obtain ⟨candidate, candidateSpec⟩ := split
  obtain ⟨leftCode, prefixGraph, reversed, singleton, middle, prefixPair, inverseEdge, _, _, _⟩ :=
    (realize_markerCenterCandidate E w alphabet words inverseWords zero marker code candidate).mp candidateSpec
  have inverseOn := ((realize_mapsTo E ![inverseWords, words, words] 0 1 2).mp inverseMap).1
  have prefixIn := InternalWordInduction.edge_mem_domain E inverseOn inverseEdge
  have prefixCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec leftCode).mp prefixIn
  obtain ⟨length, lengthIn, graph, _, pair⟩ := (realize_wordCode E ![w, alphabet, leftCode] 0 1 2).mp prefixCode
  have same := (orderedPair_injective E prefixPair pair).1
  have candidateIn : E candidate w := same.symm ▸ lengthIn
  have candidateOrd := ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) candidateIn
  obtain ⟨least, leastSpec, unique⟩ := existsUnique_leastOrdinal E model markerCenterCandidate
    ![w, alphabet, words, inverseWords, zero, marker, code] ⟨candidate, candidateOrd, candidateSpec⟩
  exact ⟨least, (realize_leastMarkerCenter E w alphabet words inverseWords zero marker code least).mpr leastSpec,
    fun other h => unique other ((realize_leastMarkerCenter E w alphabet words inverseWords zero marker code other).mp h)⟩

private def centerFromCodeFormula (p : Formula 8) : Formula 9 :=
  .ex ((edge 6 7 9).conj (rename ![0, 1, 2, 3, 4, 5, 9, 8] p))

private theorem realize_centerFromCodeFormula (p : Formula 8)
    (w alphabet words inverseWords zero marker codes block center : M) :
    Realize E (Fin.snoc (Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, codes] block) center)
      (centerFromCodeFormula p) ↔
      ∃ code, EdgeSpec E codes block code ∧
        Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, code] center) p := by
  have env (code : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, codes] block) center) code) ∘
        ![0, 1, 2, 3, 4, 5, 9, 8] =
      Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, code] center := by
    funext i
    fin_cases i <;> rfl
  simp only [centerFromCodeFormula, Realize, realize_edge, realize_rename, env]
  rfl

/-- Least candidate centers for an internally supplied family of symmetrically
split marker words form one internal graph. This assumes each code has a split. -/
theorem exists_uniformLeastMarkerCenters (model : Models E ZF)
    {w alphabet words inverseWords zero marker blocks codes : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverseWords, words, words] (mapsTo 0 1 2))
    (codesOn : Realize E ![codes, blocks] (functionOn 0 1))
    (split : ∀ block code, E block blocks → EdgeSpec E codes block code →
      ∃ center, Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, code] center)
        markerCenterCandidate) :
    ∃ centers, Realize E ![centers, blocks] (functionOn 0 1) ∧
      ∀ block center, EdgeSpec E centers block center ↔ E block blocks ∧
        ∃ code, EdgeSpec E codes block code ∧
          Realize E (Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, code] center) leastMarkerCenter := by
  let relation := centerFromCodeFormula leastMarkerCenter
  have total (block : M) (blockIn : E block blocks) : ∃! center,
      Realize E (Fin.snoc (Fin.snoc ![w, alphabet, words, inverseWords, zero, marker, codes] block) center) relation := by
    obtain ⟨code, codeEdge, codeUnique⟩ := ((realize_functionOn E ![codes, blocks] 0 1).mp codesOn).2 block blockIn
    obtain ⟨center, centerSpec, unique⟩ := existsUnique_leastMarkerCenter E model omegaSpec wordsSpec inverseMap
      (split block code blockIn codeEdge)
    refine ⟨center, (realize_centerFromCodeFormula E leastMarkerCenter w alphabet words inverseWords zero marker codes block center).mpr
      ⟨code, codeEdge, centerSpec⟩, ?_⟩
    intro other otherSpec
    obtain ⟨otherCode, otherEdge, otherCenter⟩ :=
      (realize_centerFromCodeFormula E leastMarkerCenter w alphabet words inverseWords zero marker codes block other).mp otherSpec
    have same := (codeUnique otherCode otherEdge).trans (codeUnique code codeEdge).symm
    subst otherCode
    exact unique other otherCenter
  obtain ⟨centers, centersOn, edges⟩ :=
    exists_functionGraph E model relation ![w, alphabet, words, inverseWords, zero, marker, codes] blocks total
  refine ⟨centers, centersOn, fun block center => ?_⟩
  exact (realize_edge E ![centers, block, center] 0 1 2).symm.trans
    ((edges block center).trans (and_congr_right fun _ =>
      realize_centerFromCodeFormula E leastMarkerCenter w alphabet words inverseWords zero marker codes block center))

end OAI.PartitionConsistency.InternalCanonicalMarkerCenter
