import InternalWordFoldLaws
import InternalGroupTable
import InternalFields

/-!
# Zero-valued internal word folds

An internally finite word whose letters are all the additive identity folds
to that identity. This is an ingredient for proving locality of weighted
block sums; it does not yet establish permutation invariance or construct a
sum indexed by an unordered finite set.
-/

namespace OAI.PartitionConsistency.InternalZeroWordFold

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws
open InternalGroupTable
open InternalFields InternalFunctionSpaces

variable {M : Type*} (E : M → M → Prop)

def zeroWord : Formula 2 := .ex (.ex ((orderedPair 1 2 3).conj
  (.all (.all ((edge 3 4 5).imp (Formula.equal 5 0))))))

theorem realize_zeroWord (zero code : M) :
    Realize E (Fin.snoc ![zero] code) zeroWord ↔
      ∃ n word, OrderedPairSpec E code n word ∧ ∀ i a, EdgeSpec E word i a → a = zero := by
  simp [zeroWord, Realize, realize_orderedPair, realize_edge]

private def zeroFoldClaim : Formula 5 := (wordCode 0 1 4).conj
  ((rename ![3, 4] zeroWord).imp (wordFold 0 1 2 1 3 4 3))

private theorem realize_zeroFoldClaim (w carrier op zero code : M) :
    Realize E (Fin.snoc ![w, carrier, op, zero] code) zeroFoldClaim ↔
      Realize E ![w, carrier, code] (wordCode 0 1 2) ∧
      (Realize E (Fin.snoc ![zero] code) zeroWord → WordFold E w carrier op carrier zero code zero) := by
  let env : Fin 5 → M := Fin.snoc ![w, carrier, op, zero] code
  have zenv : env ∘ ![3, 4] = Fin.snoc ![zero] code := by
    funext i; fin_cases i <;> rfl
  have codeEq : Realize E env (wordCode 0 1 4) ↔ Realize E ![w, carrier, code] (wordCode 0 1 2) := by
    simpa [env] using (realize_wordCode E env 0 1 4).trans (realize_wordCode E ![w, carrier, code] 0 1 2).symm
  have foldEq : Realize E env (wordFold 0 1 2 1 3 4 3) ↔ WordFold E w carrier op carrier zero code zero := by
    simpa [env] using realize_wordFold E env 0 1 2 1 3 4 3
  change (Realize E env (wordCode 0 1 4) ∧
    (Realize E env (rename ![3, 4] zeroWord) → Realize E env (wordFold 0 1 2 1 3 4 3))) ↔ _
  rw [realize_rename, zenv, codeEq, foldEq]


/-- A word of additive zeros has zero fold in every ZF model. -/
theorem wordFold_zeroLetters (model : Models E ZF) {w carrier square op zero code : M}
    (hOmega : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (hCode : Realize E ![w, carrier, code] (wordCode 0 1 2))
    (allZero : Realize E (Fin.snoc ![zero] code) zeroWord) :
    WordFold E w carrier op carrier zero code zero := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  let params : Fin 4 → M := ![w, carrier, op, zero]
  have claim := word_induction E model hOmega zeroFoldClaim params (by
    intro len wordCodeValue graph hn empty pair maps
    apply (realize_zeroFoldClaim E w carrier op zero wordCodeValue).mpr
    have codeSpec := (realize_wordCode E ![w, carrier, wordCodeValue] 0 1 2).mpr ⟨len, hn, graph, maps, pair⟩
    refine ⟨codeSpec, fun _ => ?_⟩
    obtain ⟨result, ⟨_, fold⟩, _⟩ := existsUnique_wordFold E model hOmega cart group.2.2.1 group.1 codeSpec
    have fold' : WordFold E w carrier op carrier zero wordCodeValue result := by
      simpa using (realize_wordFold E ![w, carrier, op, carrier, zero, wordCodeValue, result] 0 1 2 3 4 5 6).mp fold
    have equal := wordFold_empty_value E empty pair fold'
    exact equal ▸ fold') (by
    intro before letter after letterIn appended ih
    obtain ⟨beforeCode, beforeZeroFold⟩ := (realize_zeroFoldClaim E w carrier op zero before).mp ih
    obtain ⟨n, f, k, g, canonical, beforePair, hn, fMap, next, hk, afterPair, gMap, canonicalCode, gEdges⟩ :=
      append_wordCode E model hOmega beforeCode letterIn
    have canonicalAppend : Realize E ![before, letter, canonical] (wordAppend 0 1 2) :=
      (realize_wordAppend E ![before, letter, canonical] 0 1 2).mpr
        ⟨n, f, k, g, beforePair, next, afterPair, ((realize_mapsTo E ![g, k, carrier] 0 1 2).mp gMap).1, gEdges⟩
    obtain ⟨u, _, uniqueAppend⟩ := existsUnique_wordAppend E model hOmega beforeCode letterIn
    have same : after = canonical := (uniqueAppend after appended).trans (uniqueAppend canonical canonicalAppend).symm
    have afterCode : Realize E ![w, carrier, after] (wordCode 0 1 2) := same.symm ▸ canonicalCode
    refine (realize_zeroFoldClaim E w carrier op zero after).mpr ⟨afterCode, ?_⟩
    intro afterZeros
    obtain ⟨len, word, next, later, beforePair, succ, afterPair, _, edges⟩ :=
      (realize_wordAppend E ![before, letter, after] 0 1 2).mp appended
    obtain ⟨len', later', zerosPair, zeros⟩ := (realize_zeroWord E zero after).mp afterZeros
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E afterPair zerosPair
    have letterZero : letter = zero := zeros len letter ((edges len letter).mpr (.inr ⟨rfl, rfl⟩))
    obtain ⟨beforeLen, beforeLenIn, beforeGraph, beforeMaps, beforeCodePair⟩ :=
      (realize_wordCode E ![w, carrier, before] 0 1 2).mp beforeCode
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E beforePair beforeCodePair
    have beforeGraph := ((realize_mapsTo E ![word, len, carrier] 0 1 2).mp beforeMaps).1
    have beforeZeros : Realize E (Fin.snoc ![zero] before) zeroWord :=
      (realize_zeroWord E zero before).mpr ⟨len, word, beforePair, fun i a edge =>
        zeros i a ((edges i a).mpr (.inl ⟨edge_mem_domain E beforeGraph edge, edge⟩))⟩
    have beforeFold := beforeZeroFold beforeZeros
    obtain ⟨result, ⟨resultIn, afterFold⟩, _⟩ := existsUnique_wordFold E model hOmega cart group.2.2.1 group.1 afterCode
    have afterFold' : WordFold E w carrier op carrier zero after result := by
      simpa using (realize_wordFold E ![w, carrier, op, carrier, zero, after, result] 0 1 2 3 4 5 6).mp afterFold
    have nextStep := wordFold_append_value E model hOmega cart group.2.2.1 group.1 appended beforeFold afterFold'
    have zeroStep : StepValue E op zero zero zero := (group.2.2.2.2.1 zero group.1).1
    obtain ⟨out, ⟨_, _⟩, unique⟩ := existsUnique_stepValue E model cart group.2.2.1 group.1 group.1
    subst letter
    have equal : result = zero := (unique result ⟨resultIn, nextStep⟩).trans (unique zero ⟨group.1, zeroStep⟩).symm
    exact equal ▸ afterFold')
  exact ((realize_zeroFoldClaim E w carrier op zero code).mp (claim code hCode)).2 allZero

/-- Every value of an internal word fold belongs to its state set. -/
theorem wordFold_result_mem {w alphabet op states initial code result : M}
    (fold : WordFold E w alphabet op states initial code result) : E result states := by
  obtain ⟨n, word, trace, ⟨_, _, d, _, _, _, _, traceMap, _, _⟩, _, edge⟩ := fold
  have maps := (realize_mapsTo E ![trace, d, states] 0 1 2).mp traceMap
  exact maps.2 n result (edge_mem_domain E maps.1 edge) edge

/-- If a weighted finite word has nonzero sum, one of its block coordinates
belongs to the source support. The word may enumerate the block in any order;
permutation invariance of nonzero sums is not claimed here. -/
theorem weightedFold_nonzero_meetsSupport (model : Models E ZF)
    {w scalars square add mul zero one domain block source support weights n enumeration word code result : M}
    (hOmega : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (hn : E n w)
    (wordMap : Realize E ![word, n, scalars] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (weightMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (supportSpec : SupportSpec E domain zero source support)
    (terms : ∀ i, E i n → ∃ c coefficient weight term,
      E c domain ∧ E c block ∧ EdgeSpec E enumeration i c ∧ EdgeSpec E source c coefficient ∧
      EdgeSpec E weights c weight ∧ EdgeSpec E word i term ∧ StepValue E mul weight coefficient term)
    (fold : WordFold E w scalars add scalars zero code result)
    (nonzero : result ≠ zero) : ∃ c, E c block ∧ E c support := by
  classical
  by_contra noMeet
  have wordGraph := ((realize_mapsTo E ![word, n, scalars] 0 1 2).mp wordMap).1
  have weight := (realize_mapsTo E ![weights, domain, scalars] 0 1 2).mp weightMap
  have scalarCart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have zeros : Realize E (Fin.snoc ![zero] code) zeroWord := by
    apply (realize_zeroWord E zero code).mpr
    refine ⟨n, word, pair, ?_⟩
    intro i a edge
    have hi := edge_mem_domain E wordGraph edge
    obtain ⟨c, coefficient, weightValue, term, cIn, cBlock, enum, sourceEdge, weightEdge, wordEdge, product⟩ := terms i hi
    have coefficientZero : coefficient = zero := by
      by_contra h
      exact noMeet ⟨c, cBlock, (supportSpec c).mpr ⟨cIn, coefficient, sourceEdge, h⟩⟩
    subst coefficient
    have weightIn := weight.2 c weightValue cIn weightEdge
    have termIn := ((realize_mapsTo E ![word, n, scalars] 0 1 2).mp wordMap).2 i term hi wordEdge
    obtain ⟨_, _, uniqueWord⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordGraph).2 i hi
    have sameWord := (uniqueWord a edge).trans (uniqueWord term wordEdge).symm
    obtain ⟨out, _, uniqueMul⟩ := existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap weightIn field.scalarLaws.addGroup.1
    have termZero := (uniqueMul term ⟨termIn, product⟩).trans
      (uniqueMul zero ⟨field.scalarLaws.addGroup.1, field.scalarLaws.zeroAbsorbs weightValue weightIn⟩).symm
    exact sameWord.trans termZero
  have hCode := (realize_wordCode E ![w, scalars, code] 0 1 2).mpr ⟨n, hn, word, wordMap, pair⟩
  have zeroFold := wordFold_zeroLetters E model hOmega field.scalarLaws.addGroup hCode zeros
  obtain ⟨out, _, unique⟩ := existsUnique_wordFold E model hOmega scalarCart
    field.scalarLaws.addGroup.2.2.1 field.scalarLaws.addGroup.1 hCode
  have eq := (unique result ⟨wordFold_result_mem E fold,
    (realize_wordFold E ![w, scalars, add, scalars, zero, code, result] 0 1 2 3 4 5 6).mpr fold⟩).trans
    (unique zero ⟨field.scalarLaws.addGroup.1,
      (realize_wordFold E ![w, scalars, add, scalars, zero, code, zero] 0 1 2 3 4 5 6).mpr zeroFold⟩).symm
  exact nonzero eq

end OAI.PartitionConsistency.InternalZeroWordFold
