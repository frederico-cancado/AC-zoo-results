import InternalMappedGroupFold
import InternalFiniteIndexedFold

/-! Zero extension of internally finite indexed sums. -/

namespace OAI.PartitionConsistency.InternalFiniteIndexedPadding

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalWordInduction InternalGroupTable InternalFiniteSets
open InternalWordInjectivity InternalWordConcatenationRange InternalGroupWordEvaluation
open InternalFiniteIndexedFold InternalMappedGroupFold

variable {M : Type*} (E : M → M → Prop)

/-- Enumerating indices and folding their assigned values can be represented
by a fold of the index labels themselves. -/
theorem indexedFold_as_labelFold (model : Models E ZF)
    {w carrier square op zero indexSet alphabet values product action result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E carrier square op zero)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (cart : Realize E ![product, carrier, alphabet] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v result)
    (subset : ∀ i, E i indexSet → E i alphabet)
    (fold : FiniteIndexedFold E w carrier op zero indexSet values result) :
    ∃ code, WordInjective E w alphabet code ∧
      (∀ i, WordOccurs E code i ↔ E i indexSet) ∧
      WordFold E w alphabet action carrier zero code result := by
  obtain ⟨n, en, letters, valueCode, hn, enInj, enSurj, lettersMap, edges, valuePair, valueFold⟩ := fold
  have info := (realize_injection E ![en, n, indexSet] 0 1 2).mp enInj
  have map := (realize_mapsTo E ![en, n, indexSet] 0 1 2).mp info.1
  have enAlphabet : Realize E ![en, n, alphabet] (injection 0 1 2) :=
    (realize_injection E ![en, n, alphabet] 0 1 2).mpr
      ⟨(realize_mapsTo E ![en, n, alphabet] 0 1 2).mpr
        ⟨map.1, fun i a hi edge => subset a (map.2 i a hi edge)⟩, info.2⟩
  obtain ⟨code, pair⟩ := orderedPair_exists E model n en
  have codeSpec : Realize E ![w, alphabet, code] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr
      ⟨n, hn, en, ((realize_injection E ![en, n, alphabet] 0 1 2).mp enAlphabet).1, pair⟩
  obtain ⟨out, ⟨_, outFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart actionMap group.1 codeSpec
  have outFold' := (realize_wordFold E ![w, alphabet, action, carrier, zero, code, out] 0 1 2 3 4 5 6).mp outFold
  have aligned (i letter value : M) (hi : E i n) (el : EdgeSpec E en i letter)
      (ev : EdgeSpec E letters i value) : EdgeSpec E values letter value := by
    obtain ⟨_, other, eo, valueEdge⟩ := (edges i value).mp ev
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![en, n] 0 1).mp map.1).2 i hi
    have eq := (unique other eo).trans (unique letter el).symm
    exact eq ▸ valueEdge
  have same := mappedFold_eq_groupFold E model omegaSpec group valuesMap actionStep pair valuePair aligned outFold' valueFold
  refine ⟨code, ⟨n, en, hn, enAlphabet, pair⟩, ?_, same ▸ outFold'⟩
  intro i
  constructor
  · rintro ⟨m, f, j, otherPair, hj, edge⟩
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E otherPair pair
    exact map.2 j i hj edge
  · intro hi
    obtain ⟨j, hj, edge⟩ := ((realize_surjection E ![en, n, indexSet] 0 1 2).mp enSurj).2 i hi
    exact ⟨n, en, j, pair, hj, edge⟩

/-- Extending an internally finite index set by zero-valued indices leaves
its commutative group fold unchanged. -/
theorem finiteIndexedFold_zero_extension (model : Models E ZF)
    {w carrier square op zero small large values x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (valuesMap : Realize E ![values, large, carrier] (mapsTo 0 1 2))
    (subset : ∀ i, E i small → E i large)
    (addedZero : ∀ i value, E i large → ¬ E i small → EdgeSpec E values i value → value = zero)
    (smallFold : FiniteIndexedFold E w carrier op zero small values x)
    (largeFold : FiniteIndexedFold E w carrier op zero large values y) : x = y := by
  obtain ⟨product, action, cart, actionMap, actionStep⟩ := exists_groupLetterAction E model group valuesMap
  obtain ⟨left, leftInj, leftRange, leftFold⟩ := indexedFold_as_labelFold E model omegaSpec group valuesMap cart actionMap actionStep subset smallFold
  obtain ⟨right, rightInj, rightRange, rightFold⟩ := indexedFold_as_labelFold E model omegaSpec group valuesMap cart actionMap actionStep (fun _ h => h) largeFold
  apply mappedFold_padding_invariant E model omegaSpec group comm valuesMap cart actionMap actionStep leftInj rightInj
  · intro i hi
    exact (rightRange i).mpr (subset i ((leftRange i).mp hi))
  · intro i value hi notLeft edge
    exact addedZero i value ((rightRange i).mp hi) (fun h => notLeft ((leftRange i).mpr h)) edge
  · exact leftFold
  · exact rightFold

#print axioms indexedFold_as_labelFold
#print axioms finiteIndexedFold_zero_extension

end OAI.PartitionConsistency.InternalFiniteIndexedPadding
