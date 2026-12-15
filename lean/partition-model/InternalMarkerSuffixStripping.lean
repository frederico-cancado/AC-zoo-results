import InternalMarkerOnlyWords
import InternalReducedTerminalMarker

/-! Removing an internally finite suffix of signed marker letters. -/

namespace OAI.PartitionConsistency.InternalMarkerSuffixStripping

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordReduction
  InternalWordMonoid InternalWordConcatenation InternalReducedWords InternalReducedProduct InternalGroupTable
  InternalGroupConjugation InternalEvaluationHomomorphism InternalMarkerOnlyWords InternalReducedTerminalMarker

variable {M : Type*} (E : M → M → Prop)

private def conjugatesAt {n : ℕ} (source op unit marker conjugator result : Fin n) : Formula n :=
  rename ![source, op, unit, marker, conjugator, result] conjugatesFormula

private theorem realize_conjugatesAt {n : ℕ} (v : Fin n → M) (source op unit marker conjugator result : Fin n) :
    Realize E v (conjugatesAt source op unit marker conjugator result) ↔
      Conjugates E (v source) (v op) (v unit) (v marker) (v conjugator) (v result) := by
  have env : (v ∘ ![source, op, unit, marker, conjugator, result]) =
      Fin.snoc (Fin.snoc ![v source, v op, v unit, v marker] (v conjugator)) (v result) := by
    funext i
    fin_cases i <;> rfl
  rw [conjugatesAt, realize_rename, env]
  exact realize_conjugatesFormula E _ _ _ _ _ _

private def onlyAt {n : ℕ} (positive negative code : Fin n) : Formula n :=
  rename ![positive, negative, code] markerOnly

private theorem realize_onlyAt {n : ℕ} (v : Fin n → M) (positive negative code : Fin n) :
    Realize E v (onlyAt positive negative code) ↔
      Realize E (Fin.snoc ![v positive, v negative] (v code)) markerOnly := by
  have env : v ∘ ![positive, negative, code] = Fin.snoc ![v positive, v negative] (v code) := by
    funext i
    fin_cases i <;> rfl
  rw [onlyAt, realize_rename, env]

/-- Removing an internally finite suffix of positive or negative markers from
a reduced word preserves its marker conjugate and its value under any group
homomorphism that sends the marker to identity. -/
theorem strip_markerOnly_suffix (model : Models E ZF)
    {w alphabet words inverse reduced sourceSquare sourceOp sourceOne positive negative marker
      target targetSquare targetOp targetOne hom suffix initial whole : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (symmetric : ∀ x y, EdgeSpec E inverse x y → EdgeSpec E inverse y x)
    (empty : EmptyWord E w alphabet sourceOne)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (sourceGroup : GroupTable E reduced sourceSquare sourceOp sourceOne)
    (sourceProduct : ∀ a b c, StepValue E sourceOp a b c → ReducedProduct E w alphabet words inverse a b c)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homSpec : GroupHomomorphism E reduced target sourceOp targetOp sourceOne targetOne hom)
    (markerIn : E marker reduced) (positiveIn : E positive alphabet) (negativeIn : E negative alphabet)
    (opposite : EdgeSpec E inverse positive negative)
    (positiveAppend : Realize E ![sourceOne, positive, marker] (wordAppend 0 1 2))
    (markerIdentity : EdgeSpec E hom marker targetOne)
    (suffixIn : E suffix words) (prefixIn : E initial reduced) (wholeIn : E whole reduced)
    (suffixOnly : Realize E (Fin.snoc ![positive, negative] suffix) markerOnly)
    (concat : WordConcatenation E w alphabet words initial suffix whole) :
    (∀ q, E q reduced → (Conjugates E reduced sourceOp sourceOne marker whole q ↔
      Conjugates E reduced sourceOp sourceOne marker initial q)) ∧
    ∀ value, EdgeSpec E hom whole value ↔ EdgeSpec E hom initial value := by
  let conjugateSame : Formula 14 := .all ((Formula.mem 14 4).imp
    ((conjugatesAt 4 5 6 9 13 14).iff (conjugatesAt 4 5 6 9 12 14)))
  let valueSame : Formula 14 := .all ((edge 10 13 14).iff (edge 10 12 14))
  let p : Formula 12 := (Formula.mem 11 2).conj (.all (.all
    ((Formula.mem 12 4).imp ((Formula.mem 13 4).imp ((onlyAt 7 8 11).imp
      ((wordConcatenation 0 1 2 12 11 13).imp (conjugateSame.conj valueSame)))))))
  let params : Fin 11 → M := ![w, alphabet, words, inverse, reduced, sourceOp, sourceOne, positive, negative, marker, hom]
  have meaning (s : M) : Realize E (Fin.snoc params s) p ↔ E s words ∧
      ∀ a b, E a reduced → E b reduced → Realize E (Fin.snoc ![positive, negative] s) markerOnly →
        WordConcatenation E w alphabet words a s b →
        (∀ q, E q reduced → (Conjugates E reduced sourceOp sourceOne marker b q ↔
          Conjugates E reduced sourceOp sourceOne marker a q)) ∧
        ∀ value, EdgeSpec E hom b value ↔ EdgeSpec E hom a value := by
    simp [p, conjugateSame, valueSame, params, Realize, realize_conjugatesAt, realize_onlyAt,
      realize_wordConcatenation, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred, iff_def]
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have zeroWords := (codes sourceOne).mpr (emptyWord_is_wordCode E empty)
  have all := word_induction E model omegaSpec p params (by
    intro n code graph hn hnEmpty pair maps
    have codeEmpty : EmptyWord E w alphabet code := ⟨n, graph, hn, hnEmpty, pair, maps⟩
    apply (meaning code).mpr
    refine ⟨(codes code).mpr (emptyWord_is_wordCode E codeEmpty), ?_⟩
    intro a b _ _ _ concatenation
    have same := wordConcatenation_empty_right_value E codeEmpty concatenation
    subst b
    exact ⟨fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩) (by
    intro before letter after letterIn appended ih
    obtain ⟨beforeWords, beforeProperty⟩ := (meaning before).mp ih
    have afterWords := append_mem_wordSet E model omegaSpec wordsSpec beforeWords letterIn appended
    apply (meaning after).mpr
    refine ⟨afterWords, ?_⟩
    intro a b aIn bIn afterOnly concatAfter
    obtain ⟨beforeOnly, letterShape⟩ := (markerOnly_append_iff E appended).mp afterOnly
    have aWords := (codes a).mpr (wordReduced_code E ((reducedMembers a).mp aIn))
    obtain ⟨middle, concatBefore, _⟩ := existsUnique_concatenation E model omegaSpec wordsSpec aWords beforeWords
    have middleAppend := wordConcatenation_append_step E model omegaSpec aWords appended concatBefore concatAfter
    have middleWords := wordConcatenation_mem E concatBefore
    have middleCode := (codes middle).mp middleWords
    have middleReduced := wordReduced_of_append E middleCode middleAppend ((reducedMembers b).mp bIn)
    have middleIn := (reducedMembers middle).mpr middleReduced
    obtain ⟨factor, _, factorAppend⟩ := exists_append_in_wordSet E model omegaSpec wordsSpec zeroWords letterIn
    have lastStep := reduced_append_signedMarker_preserves E model omegaSpec wordsSpec inverseMap symmetric empty
      reducedMembers sourceGroup sourceProduct targetGroup homSpec middleIn bIn markerIn positiveIn negativeIn
      opposite positiveAppend factorAppend middleAppend letterShape markerIdentity
    have earlier := beforeProperty a middle aIn middleIn beforeOnly concatBefore
    exact ⟨fun q qIn => (lastStep.1 q qIn).trans (earlier.1 q qIn),
      fun value => (lastStep.2 value).trans (earlier.2 value)⟩)
  exact ((meaning suffix).mp (all suffix ((codes suffix).mp suffixIn))).2 initial whole prefixIn wholeIn suffixOnly concat

end OAI.PartitionConsistency.InternalMarkerSuffixStripping
