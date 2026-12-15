import InternalSignedWordGroup
import InternalFiniteRanges

/-!
# Finite generator support of internal signed words

For an internally finite word whose letters are signed generators, collect
its generator coordinates into an internally finite set. No choice of
representatives is required.
-/

namespace OAI.PartitionConsistency.InternalSignedWordSupport

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalFiniteRanges

variable {M : Type*} (E : M → M → Prop)

def generatorAt : Formula 4 :=
  .ex (.ex ((edge 0 2 4).conj (orderedPair 4 5 3)))

theorem realize_generatorAt (word i generator : M) :
    Realize E (Fin.snoc (Fin.snoc ![word, word] i) generator) generatorAt ↔
      ∃ letter sign, EdgeSpec E word i letter ∧ OrderedPairSpec E letter sign generator := by
  simp [generatorAt, Realize, realize_edge, realize_orderedPair]

/-- The generators appearing in an internal finite signed word form an
internal finite set, with its membership characterized by the word graph. -/
theorem exists_signedWordGeneratorSupport (model : Models E ZF)
    {w signs generators alphabet code : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (alphabetCart : Realize E ![alphabet, signs, generators] (cartesian 0 1 2))
    (wordSpec : Realize E ![w, alphabet, code] (wordCode 0 1 2)) :
    ∃ length word support,
      E length w ∧ OrderedPairSpec E code length word ∧
      Realize E ![word, length, alphabet] (mapsTo 0 1 2) ∧
      Realize E ![support] finiteFormula ∧
      ∀ generator, E generator support ↔ E generator generators ∧
        ∃ i letter sign, E i length ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter sign generator := by
  obtain ⟨length, lengthIn, word, wordMap, pair⟩ := (realize_wordCode E ![w, alphabet, code] 0 1 2).mp wordSpec
  have wordInfo := (realize_mapsTo E ![word, length, alphabet] 0 1 2).mp wordMap
  have wordOn := (realize_functionOn E ![word, length] 0 1).mp wordInfo.1
  have alphabetInfo := (realize_cartesian E ![alphabet, signs, generators] 0 1 2).mp alphabetCart
  have total (i : M) (hi : E i length) :
      ∃! generator, Realize E (Fin.snoc (Fin.snoc ![word, word] i) generator) generatorAt := by
    obtain ⟨letter, letterEdge, uniqueLetter⟩ := wordOn.2 i hi
    obtain ⟨sign, generator, _, _, ordered⟩ := (alphabetInfo letter).mp (wordInfo.2 i letter hi letterEdge)
    refine ⟨generator, (realize_generatorAt E word i generator).mpr ⟨letter, sign, letterEdge, ordered⟩, ?_⟩
    intro other h
    obtain ⟨letter', sign', edge', ordered'⟩ := (realize_generatorAt E word i other).mp h
    have letterEq := (uniqueLetter letter' edge').trans (uniqueLetter letter letterEdge).symm
    subst letter'
    exact (orderedPair_injective E ordered' ordered).2
  obtain ⟨projection, on, edges⟩ := exists_functionGraph E model generatorAt ![word, word] length total
  have projectionSpec (i generator : M) : EdgeSpec E projection i generator ↔ E i length ∧
      ∃ letter sign, EdgeSpec E word i letter ∧ OrderedPairSpec E letter sign generator :=
    (realize_edge E ![projection, i, generator] 0 1 2).symm.trans
      ((edges i generator).trans (and_congr_right fun _ => realize_generatorAt E word i generator))
  obtain ⟨support, supportSpec⟩ := exists_image E model on (fun _ h => h)
  have finite : Realize E ![support] finiteFormula := finite_subrange E model omegaSpec lengthIn on
    (fun g hg => (supportSpec g).mp hg)
  refine ⟨length, word, support, lengthIn, pair, wordMap, finite, ?_⟩
  intro generator
  rw [supportSpec generator]
  constructor
  · rintro ⟨i, hi, edge⟩
    obtain ⟨_, letter, sign, letterEdge, ordered⟩ := (projectionSpec i generator).mp edge
    obtain ⟨sign', generator', _, inGenerators, ordered'⟩ :=
      (alphabetInfo letter).mp (wordInfo.2 i letter hi letterEdge)
    have same := orderedPair_injective E ordered ordered'
    exact ⟨same.2.symm ▸ inGenerators, i, letter, sign, hi, letterEdge, ordered⟩
  · rintro ⟨_, i, letter, sign, hi, letterEdge, ordered⟩
    exact ⟨i, hi, (projectionSpec i generator).mpr ⟨hi, letter, sign, letterEdge, ordered⟩⟩

end OAI.PartitionConsistency.InternalSignedWordSupport
