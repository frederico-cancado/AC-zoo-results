import InternalWordInjectivity
import InternalZeroSuffix
import InternalFiniteRanges
import InternalFiniteOrdinalTypes

/-! Construct a finite word containing the letters added by padding. -/

namespace OAI.PartitionConsistency.InternalWordPadding

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordConcatenation
open InternalFiniteSets InternalFiniteRanges InternalFiniteOrdinalTypes InternalWordConcatenationRange
open InternalWordInjectivity InternalEnumerationReordering InternalFunctionVectorSpace InternalLinearBasis
open InternalZeroSuffix

variable {M : Type*} (E : M → M → Prop)

/-- The letters appearing in a finite word but not another form a finite,
injectively enumerated word inside the model. -/
theorem exists_wordDifference (model : Models E ZF)
    {w alphabet original padded : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (paddedInj : WordInjective E w alphabet padded) :
    ∃ suffix n f, WordInjective E w alphabet suffix ∧ OrderedPairSpec E suffix n f ∧
      Realize E ![f, n, alphabet] (injection 0 1 2) ∧
      ∀ letter, WordOccurs E suffix letter ↔ WordOccurs E padded letter ∧ ¬ WordOccurs E original letter := by
  obtain ⟨n, word, hn, inj, pair⟩ := paddedInj
  have info := (realize_injection E ![word, n, alphabet] 0 1 2).mp inj
  have map := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp info.1
  obtain ⟨range, rangeSpec⟩ := exists_image E model map.1 (fun _ h => h)
  have finite := finite_subrange E model omegaSpec hn map.1 (fun a ha => (rangeSpec a).mp ha)
  have rangeMeaning (a : M) : E a range ↔ WordOccurs E padded a := by
    rw [rangeSpec]
    constructor
    · rintro ⟨i, hi, edge⟩
      exact ⟨n, word, i, pair, hi, edge⟩
    · rintro ⟨n', word', i, pair', hi, edge⟩
      obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair' pair
      subst n'
      subst word'
      exact ⟨i, hi, edge⟩
  let p : Formula 2 := (wordOccurs 0 1).neg
  obtain ⟨difference, differenceRaw⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![original] range
  have differenceSpec (a : M) : E a difference ↔ E a range ∧ ¬ WordOccurs E original a := by
    simpa [p, Realize, realize_wordOccurs, Fin.snoc, Fin.castLT, Fin.castPred] using differenceRaw a
  have diffFinite := finite_of_subset E model finite (fun a ha => ((differenceSpec a).mp ha).1)
  obtain ⟨w', omega', m, hm, enumeration, enInj, enSurj⟩ := (realize_finiteFormula E difference).mp diffFinite
  have eqW := omega_unique E model omega' omegaSpec
  subst w'
  have enInfo := (realize_injection E ![enumeration, m, difference] 0 1 2).mp enInj
  have enMap := (realize_mapsTo E ![enumeration, m, difference] 0 1 2).mp enInfo.1
  have subAlphabet (a : M) (ha : E a difference) : E a alphabet := by
    obtain ⟨i, hi, edge⟩ := (rangeSpec a).mp ((differenceSpec a).mp ha).1
    exact map.2 i a hi edge
  have enAlphabet : Realize E ![enumeration, m, alphabet] (injection 0 1 2) :=
    (realize_injection E ![enumeration, m, alphabet] 0 1 2).mpr
      ⟨(realize_mapsTo E ![enumeration, m, alphabet] 0 1 2).mpr
        ⟨enMap.1, fun i a hi edge => subAlphabet a (enMap.2 i a hi edge)⟩, enInfo.2⟩
  obtain ⟨suffix, suffixPair⟩ := orderedPair_exists E model m enumeration
  have onto := (realize_surjection E ![enumeration, m, difference] 0 1 2).mp enSurj
  refine ⟨suffix, m, enumeration, ⟨m, enumeration, hm, enAlphabet, suffixPair⟩, suffixPair, enAlphabet, ?_⟩
  intro a
  have occurSuffix : WordOccurs E suffix a ↔ E a difference := by
    constructor
    · rintro ⟨k, f, i, pair', hi, edge⟩
      obtain ⟨ek, ef⟩ := orderedPair_injective E pair' suffixPair
      subst k
      subst f
      exact enMap.2 i a hi edge
    · intro ha
      obtain ⟨i, hi, edge⟩ := onto.2 a ha
      exact ⟨m, enumeration, i, suffixPair, hi, edge⟩
  exact occurSuffix.trans ((differenceSpec a).trans (and_congr_left fun _ => Iff.rfl) |>.trans
    (and_congr (rangeMeaning a) Iff.rfl))

/-- If an injective padded word retains every original letter and all
additional letters have coefficient zero, their combination folds agree. -/
theorem combinationFold_padding_invariant (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval original padded x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (originalInj : WordInjective E w alphabet original) (paddedInj : WordInjective E w alphabet padded)
    (retained : ∀ letter, WordOccurs E original letter → WordOccurs E padded letter)
    (addedZero : ∀ letter, WordOccurs E padded letter → ¬ WordOccurs E original letter →
      ∃ vector, E vector vectors ∧ OrderedPairSpec E letter scalarZero vector)
    (originalFold : WordFold E w alphabet eval vectors zero original x)
    (paddedFold : WordFold E w alphabet eval vectors zero padded y) : x = y := by
  classical
  obtain ⟨suffix, n, f, suffixInj, suffixPair, fInj, suffixRange⟩ :=
    exists_wordDifference E model omegaSpec paddedInj
  obtain ⟨words, wordSet⟩ := exists_wordCodes E model w alphabet
  have wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2) :=
    (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mpr wordSet
  have originalCode : Realize E ![w, alphabet, original] (wordCode 0 1 2) := by
    obtain ⟨n, word, hn, inj, pair⟩ := originalInj
    exact (realize_wordCode E ![w, alphabet, original] 0 1 2).mpr
      ⟨n, hn, word, ((realize_injection E ![word, n, alphabet] 0 1 2).mp inj).1, pair⟩
  have suffixCode : Realize E ![w, alphabet, suffix] (wordCode 0 1 2) := by
    obtain ⟨n, word, hn, inj, pair⟩ := suffixInj
    exact (realize_wordCode E ![w, alphabet, suffix] 0 1 2).mpr
      ⟨n, hn, word, ((realize_injection E ![word, n, alphabet] 0 1 2).mp inj).1, pair⟩
  have originalMem := (wordSet original).mpr originalCode
  have suffixMem := (wordSet suffix).mpr suffixCode
  obtain ⟨intermediate, ⟨_, concat⟩, _⟩ := existsUnique_wordConcatenation E model omegaSpec wordsSpec originalMem suffixMem
  have concat' := (realize_wordConcatenation E ![w, alphabet, words, original, suffix, intermediate] 0 1 2 3 4 5).mp concat
  have disjoint (letter : M) (left : WordOccurs E original letter) (right : WordOccurs E suffix letter) : False :=
    ((suffixRange letter).mp right).2 left
  have targetRange (letter : M) : WordOccurs E padded letter ↔
      WordOccurs E original letter ∨ WordOccurs E suffix letter := by
    constructor
    · intro occurs
      by_cases old : WordOccurs E original letter
      · exact .inl old
      · exact .inr ((suffixRange letter).mpr ⟨occurs, old⟩)
    · rintro (old | extra)
      · exact retained letter old
      · exact ((suffixRange letter).mp extra).1
  have reorder := wordConcatenation_reordering_of_range E model omegaSpec originalInj suffixInj paddedInj
    disjoint concat' targetRange
  have suffixOn := ((realize_mapsTo E ![f, n, alphabet] 0 1 2).mp
    ((realize_injection E ![f, n, alphabet] 0 1 2).mp fInj).1).1
  have zeroTerms (i letter : M) (edge : EdgeSpec E f i letter) :
      ∃ vector, E vector vectors ∧ OrderedPairSpec E letter scalarZero vector := by
    have hi := edge_mem_domain E suffixOn edge
    have occurs : WordOccurs E suffix letter := ⟨n, f, i, suffixPair, hi, edge⟩
    exact addedZero letter ((suffixRange letter).mp occurs).1 ((suffixRange letter).mp occurs).2
  exact combinationFold_reordered_zeroSuffix E model omegaSpec field space setup wordsSpec suffixPair zeroTerms
    concat' reorder originalFold paddedFold

#print axioms combinationFold_padding_invariant

#print axioms exists_wordDifference

end OAI.PartitionConsistency.InternalWordPadding
