import InternalGroupWordEvaluation
import InternalAlignedWordFolds
import InternalTranspositionInduction
import InternalGroupEvaluationProduct
import InternalWordPadding

/-! Reordering folds whose letters map into a commutative group. -/

namespace OAI.PartitionConsistency.InternalMappedGroupFold

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalZeroWordFold
open InternalWordConcatenationRange InternalWordPadding InternalWordInjectivity InternalWordConcatenation InternalWordMonoid InternalGroupEvaluationProduct InternalGroupTable InternalAlignedWordFolds InternalEnumerationReordering InternalTranspositionInduction

variable {M : Type*} (E : M → M → Prop)

/-- A word fold using a letter-value map agrees with the group fold of its
pointwise images. -/
theorem mappedFold_eq_groupFold (model : Models E ZF)
    {w alphabet values carrier square op zero action n word mapped code mappedCode x y : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v result)
    (pair : OrderedPairSpec E code n word) (mappedPair : OrderedPairSpec E mappedCode n mapped)
    (aligned : ∀ i letter value, E i n → EdgeSpec E word i letter → EdgeSpec E mapped i value →
      EdgeSpec E values letter value)
    (fold : WordFold E w alphabet action carrier zero code x)
    (mappedFold : WordFold E w carrier op carrier zero mappedCode y) : x = y := by
  let identity : Formula 2 := Formula.equal 0 1
  obtain ⟨idGraph, _, idEdges⟩ := exists_functionGraph E model identity Fin.elim0 carrier (by
    intro x _
    exact ⟨x, rfl, fun y h => h.symm⟩)
  have idSpec (a b : M) : EdgeSpec E idGraph a b ↔ E a carrier ∧ a = b := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 a) b) identity ↔ a = b := by rfl
    exact (realize_edge E ![idGraph, a, b] 0 1 2).symm.trans
      ((idEdges a b).trans (and_congr_right fun _ => meaning))
  have related := wordFold_simulate_aligned E model omegaSpec pair mappedPair fold mappedFold
    (EdgeSpec E values) aligned ((idSpec zero zero).mpr ⟨group.1, rfl⟩) (by
      intro a b letter value a' b' ha hb hl hv image hab stepA stepB
      have eq := ((idSpec a b).mp hab).2
      subst b
      obtain ⟨_, _, value', image', addition⟩ := (actionStep a letter a').mp stepA
      -- Both letter images agree because the mapped fold fixes the same value.
      -- The operation result is then uniquely determined by its graph.
      have valueEq : value' = value := by
        have valuesInfo := (realize_mapsTo E ![values, alphabet, carrier] 0 1 2).mp valuesMap
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![values, alphabet] 0 1).mp valuesInfo.1).2 letter hl
        exact (unique value' image').trans (unique value image).symm
      subst value'
      obtain ⟨p, pp, ep⟩ := addition
      obtain ⟨q, qq, eq⟩ := stepB
      have samePair := orderedPair_unique E model qq pp
      subst q
      have opInfo := (realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1
      have pIn := edge_mem_domain E opInfo.1 ep
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![op, square] 0 1).mp opInfo.1).2 p pIn
      have resultEq := (unique a' ep).trans (unique b' eq).symm
      have a'In := opInfo.2 p a' pIn ep
      exact (idSpec a' b').mpr ⟨a'In, resultEq⟩)
  exact ((idSpec x y).mp related).2

/-- Evaluating mapped letters gives the same fold as evaluating their images. -/
theorem exists_mappedWordFold (model : Models E ZF)
    {w alphabet values carrier square op zero action n word code value : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (group : GroupTable E carrier square op zero)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v result)
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (fold : WordFold E w alphabet action carrier zero code value) :
    ∃ mapped mappedCode, Realize E ![mapped, n, carrier] (mapsTo 0 1 2) ∧
      OrderedPairSpec E mappedCode n mapped ∧
      (∀ i result, EdgeSpec E mapped i result ↔ E i n ∧
        ∃ letter, EdgeSpec E word i letter ∧ EdgeSpec E values letter result) ∧
      WordFold E w carrier op carrier zero mappedCode value := by
  obtain ⟨mapped, mappedMap, mappedEdges⟩ := exists_composition E model wordMap valuesMap
  obtain ⟨mappedCode, mappedPair⟩ := orderedPair_exists E model n mapped
  have codeSpec : Realize E ![w, carrier, mappedCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, mappedCode] 0 1 2).mpr ⟨n, hn, mapped, mappedMap, mappedPair⟩
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  obtain ⟨out, ⟨_, outFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeSpec
  have outFold' := (realize_wordFold E ![w, carrier, op, carrier, zero, mappedCode, out] 0 1 2 3 4 5 6).mp outFold
  have wordInfo := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
  have aligned (i letter result : M) (hi : E i n) (el : EdgeSpec E word i letter)
      (er : EdgeSpec E mapped i result) : EdgeSpec E values letter result := by
    obtain ⟨_, other, eo, mapEdge⟩ := (mappedEdges i result).mp er
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordInfo.1).2 i hi
    have eq := (unique other eo).trans (unique letter el).symm
    exact eq ▸ mapEdge
  have same := mappedFold_eq_groupFold E model omegaSpec group valuesMap actionStep
    pair mappedPair aligned fold outFold'
  exact ⟨mapped, mappedCode, mappedMap, mappedPair, mappedEdges, same.symm ▸ outFold'⟩

/-- Reordering letters preserves the fold of their values in a commutative group. -/
theorem mappedFold_reordering_invariant (model : Models E ZF)
    {w alphabet values carrier square op zero action left right x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v result)
    (reorder : WordReordering E w alphabet left right)
    (leftFold : WordFold E w alphabet action carrier zero left x)
    (rightFold : WordFold E w alphabet action carrier zero right y) : x = y := by
  obtain ⟨n, m, f, g, reindex, hn, hm, pairL, pairR, fMap, gMap, reInj, reSurj, matchTags⟩ := reorder
  obtain ⟨fMapped, leftMapped, fMappedMap, leftMappedPair, fEdges, fa⟩ :=
    exists_mappedWordFold E model omegaSpec hn group valuesMap actionStep fMap pairL leftFold
  obtain ⟨gMapped, rightMapped, gMappedMap, rightMappedPair, gEdges, gb⟩ :=
    exists_mappedWordFold E model omegaSpec hm group valuesMap actionStep gMap pairR rightFold
  have reMap := (realize_mapsTo E ![reindex, n, m] 0 1 2).mp
    ((realize_injection E ![reindex, n, m] 0 1 2).mp reInj).1
  have mappedReorder : WordReordering E w carrier leftMapped rightMapped := by
    refine ⟨n, m, fMapped, gMapped, reindex, hn, hm, leftMappedPair, rightMappedPair,
      fMappedMap, gMappedMap, reInj, reSurj, ?_⟩
    intro i j value re fv
    have hi := edge_mem_domain E reMap.1 re
    have hj := reMap.2 i j hi re
    obtain ⟨_, letter, fl, lv⟩ := (fEdges i value).mp fv
    exact (gEdges j value).mpr ⟨hj, letter, matchTags i j letter re fl, lv⟩
  exact wordFold_reordering_invariant E model omegaSpec group comm
    leftMapped rightMapped x y mappedReorder fa gb

/-- A word whose letter values are all the group identity folds to the identity. -/
theorem mappedFold_all_zero (model : Models E ZF)
    {w alphabet values carrier square op zero action n word code result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (group : GroupTable E carrier square op zero)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v result)
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (allZero : ∀ i letter value, EdgeSpec E word i letter → EdgeSpec E values letter value → value = zero)
    (fold : WordFold E w alphabet action carrier zero code result) : result = zero := by
  obtain ⟨mapped, mappedCode, mappedMap, mappedPair, edges, mappedFold⟩ :=
    exists_mappedWordFold E model omegaSpec hn group valuesMap actionStep wordMap pair fold
  have codeSpec : Realize E ![w, carrier, mappedCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, mappedCode] 0 1 2).mpr ⟨n, hn, mapped, mappedMap, mappedPair⟩
  have zeroSpec : Realize E (Fin.snoc ![zero] mappedCode) zeroWord :=
    (realize_zeroWord E zero mappedCode).mpr ⟨n, mapped, mappedPair, by
      intro i value edge
      obtain ⟨_, letter, le, ve⟩ := (edges i value).mp edge
      exact allZero i letter value le ve⟩
  have zeroFold := wordFold_zeroLetters E model omegaSpec group codeSpec zeroSpec
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  obtain ⟨_, _, unique⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeSpec
  exact (unique result ⟨wordFold_mem E mappedFold, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr mappedFold⟩).trans
    (unique zero ⟨group.1, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr zeroFold⟩).symm

/-- Appending letters whose values are the identity preserves the fold. -/
theorem mappedFold_zero_suffix (model : Models E ZF)
    {w alphabet words values carrier square op zero product action left right result x v y n word : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (group : GroupTable E carrier square op zero)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (cart : Realize E ![product, carrier, alphabet] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v result)
    (leftMem : E left words) (rightMem : E right words)
    (hn : E n w) (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E right n word)
    (allZero : ∀ i letter value, EdgeSpec E word i letter → EdgeSpec E values letter value → value = zero)
    (leftFold : WordFold E w alphabet action carrier zero left x)
    (rightFold : WordFold E w alphabet action carrier zero right v)
    (concat : WordConcatenation E w alphabet words left right result)
    (resultFold : WordFold E w alphabet action carrier zero result y) : x = y := by
  have vz := mappedFold_all_zero E model omegaSpec hn group valuesMap actionStep wordMap pair allZero rightFold
  subst v
  have step := wordFold_group_concat E model omegaSpec wordsSpec group valuesMap cart actionMap actionStep
    leftMem rightMem leftFold concat rightFold resultFold
  have identity := (group.2.2.2.2.1 x (wordFold_mem E leftFold)).2
  obtain ⟨p, pp, ep⟩ := identity
  obtain ⟨q, qq, eq⟩ := step
  have pq := orderedPair_unique E model qq pp
  subst q
  have opOn := ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1).1
  have hp := edge_mem_domain E opOn ep
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![op, square] 0 1).mp opOn).2 p hp
  exact (unique x ep).trans (unique y eq).symm

/-- An injective word can be padded with distinct identity-valued letters. -/
theorem mappedFold_padding_invariant (model : Models E ZF)
    {w alphabet values carrier square op zero product action original padded x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E carrier square op zero)
    (comm : ∀ a b ab ba, E a carrier → E b carrier → StepValue E op a b ab → StepValue E op b a ba → ab = ba)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (cart : Realize E ![product, carrier, alphabet] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, carrier] (mapsTo 0 1 2))
    (actionStep : ∀ state letter result, StepValue E action state letter result ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v result)
    (originalInj : WordInjective E w alphabet original) (paddedInj : WordInjective E w alphabet padded)
    (retained : ∀ letter, WordOccurs E original letter → WordOccurs E padded letter)
    (addedZero : ∀ letter value, WordOccurs E padded letter → ¬ WordOccurs E original letter →
      EdgeSpec E values letter value → value = zero)
    (originalFold : WordFold E w alphabet action carrier zero original x)
    (paddedFold : WordFold E w alphabet action carrier zero padded y) : x = y := by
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
  obtain ⟨intermediate, ⟨intermediateMem, concat⟩, _⟩ := existsUnique_wordConcatenation E model omegaSpec wordsSpec originalMem suffixMem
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
  have fMap := ((realize_injection E ![f, n, alphabet] 0 1 2).mp fInj).1
  have suffixOn := ((realize_mapsTo E ![f, n, alphabet] 0 1 2).mp fMap).1
  have hn : E n w := by
    obtain ⟨m, g, hm, _, pair⟩ := suffixInj
    have eq := orderedPair_injective E pair suffixPair
    exact eq.1 ▸ hm
  have zeroTerms (i letter value : M) (edge : EdgeSpec E f i letter) (ve : EdgeSpec E values letter value) : value = zero := by
    have hi := edge_mem_domain E suffixOn edge
    have occurs : WordOccurs E suffix letter := ⟨n, f, i, suffixPair, hi, edge⟩
    exact addedZero letter value ((suffixRange letter).mp occurs).1 ((suffixRange letter).mp occurs).2 ve
  obtain ⟨v, ⟨_, vFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart actionMap group.1 suffixCode
  obtain ⟨z, ⟨_, zFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart actionMap group.1 ((wordSet intermediate).mp intermediateMem)
  have vf := (realize_wordFold E ![w, alphabet, action, carrier, zero, suffix, v] 0 1 2 3 4 5 6).mp vFold
  have zf := (realize_wordFold E ![w, alphabet, action, carrier, zero, intermediate, z] 0 1 2 3 4 5 6).mp zFold
  have first := mappedFold_zero_suffix E model omegaSpec wordsSpec group valuesMap cart actionMap actionStep
    originalMem suffixMem hn fMap suffixPair zeroTerms originalFold vf concat' zf
  exact first.trans (mappedFold_reordering_invariant E model omegaSpec group comm valuesMap actionStep reorder zf paddedFold)

#print axioms mappedFold_padding_invariant
#print axioms mappedFold_zero_suffix
#print axioms mappedFold_all_zero
#print axioms mappedFold_eq_groupFold
#print axioms exists_mappedWordFold
#print axioms mappedFold_reordering_invariant

end OAI.PartitionConsistency.InternalMappedGroupFold
