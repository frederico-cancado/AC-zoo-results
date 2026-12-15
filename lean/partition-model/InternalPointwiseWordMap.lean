import InternalWordCodes
import InternalGraphOperations
import InternalWordOperations

/-! Internal pointwise mapping of all finite words. -/
namespace OAI.PartitionConsistency.InternalPointwiseWordMap

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalWordCodes InternalWordOperations

variable {M : Type*} (E : M → M → Prop)

/-- The result applies the supplied letter map at each position. -/
def PointwiseWordMap (w alphabet target values source result : M) : Prop :=
  ∃ len sourceGraph resultGraph, E len w ∧ OrderedPairSpec E source len sourceGraph ∧
    OrderedPairSpec E result len resultGraph ∧
    Realize E ![sourceGraph, len, alphabet] (mapsTo 0 1 2) ∧
    Realize E ![resultGraph, len, target] (mapsTo 0 1 2) ∧
    ∀ i value, EdgeSpec E resultGraph i value ↔ E i len ∧
      ∃ letter, EdgeSpec E sourceGraph i letter ∧ EdgeSpec E values letter value

def graphComposition {n : ℕ} (source values len result : Fin n) : Formula n :=
  rename ![source, values, len, result] (.all (.all ((edge 3 4 5).iff
    ((Formula.mem 4 2).conj (rename ![0, 1, 4, 5] composition)))) : Formula 4)

theorem realize_graphComposition {n : ℕ} (v : Fin n → M) (source values len result : Fin n) :
    Realize E v (graphComposition source values len result) ↔
      ∀ i value, EdgeSpec E (v result) i value ↔ E i (v len) ∧
        ∃ letter, EdgeSpec E (v source) i letter ∧ EdgeSpec E (v values) letter value := by
  simp [graphComposition, composition, Realize, realize_rename, realize_edge,
    Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred, iff_def, and_imp]

def pointwiseWordMap : Formula 6 :=
  .ex (.ex (.ex ((Formula.mem 6 0).conj ((orderedPair 4 6 7).conj
    ((orderedPair 5 6 8).conj ((mapsTo 7 6 1).conj ((mapsTo 8 6 2).conj
      (graphComposition 7 3 6 8))))))))

theorem realize_pointwiseWordMap (w alphabet target values source result : M) :
    Realize E (Fin.snoc ![w, alphabet, target, values, source] result) pointwiseWordMap ↔
      PointwiseWordMap E w alphabet target values source result := by
  simp only [pointwiseWordMap, PointwiseWordMap, Realize, realize_orderedPair, realize_mapsTo, realize_graphComposition]
  rfl

/-- A letter map produces one uniquely determined mapped word of the same length. -/
theorem existsUnique_pointwiseWordMap (model : Models E ZF)
    {w alphabet target values source : M}
    (valuesMap : Realize E ![values, alphabet, target] (mapsTo 0 1 2))
    (sourceCode : Realize E ![w, alphabet, source] (wordCode 0 1 2)) :
    ∃! result, PointwiseWordMap E w alphabet target values source result := by
  obtain ⟨len, lenIn, sourceGraph, sourceMaps, sourcePair⟩ :=
    (realize_wordCode E ![w, alphabet, source] 0 1 2).mp sourceCode
  obtain ⟨resultGraph, resultMaps, resultEdges⟩ := exists_composition E model sourceMaps valuesMap
  obtain ⟨result, resultPair⟩ := orderedPair_exists E model len resultGraph
  refine ⟨result, ⟨len, sourceGraph, resultGraph, lenIn, sourcePair, resultPair, sourceMaps, resultMaps, resultEdges⟩, ?_⟩
  intro other otherSpec
  obtain ⟨otherLen, otherSource, otherResult, _, otherPair, otherResultPair, _, otherMaps, otherEdges⟩ := otherSpec
  obtain ⟨sameLen, sameSource⟩ := orderedPair_injective E otherPair sourcePair
  subst otherLen
  subst otherSource
  have resultGraphEq : otherResult = resultGraph := functionGraph_ext E model
    ((realize_mapsTo E ![otherResult, len, target] 0 1 2).mp otherMaps).1
    ((realize_mapsTo E ![resultGraph, len, target] 0 1 2).mp resultMaps).1
    (fun i value => (otherEdges i value).trans (resultEdges i value).symm)
  subst otherResult
  exact orderedPair_unique E model otherResultPair resultPair

set_option maxHeartbeats 1200000 in
/-- Replacement simultaneously maps every internal word over the alphabet. -/
theorem exists_pointwiseWordMapGraph (model : Models E ZF)
    {w alphabet target values words targetWords : M}
    (valuesMap : Realize E ![values, alphabet, target] (mapsTo 0 1 2))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (targetWordsSpec : Realize E ![targetWords, w, target] (wordCodesSet 0 1 2)) :
    ∃ graph, Realize E ![graph, words, targetWords] (mapsTo 0 1 2) ∧
      ∀ source result, EdgeSpec E graph source result ↔ E source words ∧
        PointwiseWordMap E w alphabet target values source result := by
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have targetCodes := (realize_wordCodesSet E ![targetWords, w, target] 0 1 2).mp targetWordsSpec
  have meaning (source result : M) :
      Realize E (Fin.snoc (Fin.snoc ![w, alphabet, target, values] source) result) pointwiseWordMap ↔
        PointwiseWordMap E w alphabet target values source result := by
    have env : (Fin.snoc (Fin.snoc (![w, alphabet, target, values] : Fin 4 → M) source) result : Fin 6 → M) =
        (Fin.snoc (![w, alphabet, target, values, source] : Fin 5 → M) result : Fin 6 → M) := by
      funext i
      fin_cases i <;> rfl
    rw [env]
    exact realize_pointwiseWordMap E w alphabet target values source result
  have total (source : M) (sourceIn : E source words) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![w, alphabet, target, values] source) result) pointwiseWordMap := by
    obtain ⟨result, resultSpec, unique⟩ := existsUnique_pointwiseWordMap E model valuesMap ((codes source).mp sourceIn)
    exact ⟨result, (meaning source result).mpr resultSpec,
      fun other otherSpec => unique other ((meaning source other).mp otherSpec)⟩
  obtain ⟨graph, graphOn, edges⟩ := exists_functionGraph E model pointwiseWordMap ![w, alphabet, target, values] words total
  have edgeSpec (source result : M) : EdgeSpec E graph source result ↔ E source words ∧
      PointwiseWordMap E w alphabet target values source result :=
    (realize_edge E ![graph, source, result] 0 1 2).symm.trans
      ((edges source result).trans (and_congr_right fun _ => meaning source result))
  refine ⟨graph, (realize_mapsTo E ![graph, words, targetWords] 0 1 2).mpr ⟨graphOn, ?_⟩, edgeSpec⟩
  intro source result sourceIn resultEdge
  obtain ⟨len, _, resultGraph, lenIn, _, resultPair, _, resultMaps, _⟩ := (edgeSpec source result).mp resultEdge |>.2
  exact (targetCodes result).mpr ((realize_wordCode E ![w, target, result] 0 1 2).mpr
    ⟨len, lenIn, resultGraph, resultMaps, resultPair⟩)

end OAI.PartitionConsistency.InternalPointwiseWordMap
