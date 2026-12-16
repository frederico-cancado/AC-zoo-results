module

public import ACZoo.Part01

@[expose] public section

/- InternalWordConcatenation · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Concatenation of internal finite words

The transition on a word and a letter is the existing internal append
operation. Replacement gives its graph. Running this transition along the
right word, from the left word as initial state, gives concatenation.
-/

namespace OAI.PartitionConsistency.InternalWordConcatenation

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalSetOperations InternalWordCodes InternalWordOperations
open InternalWordInduction InternalWordFold

variable {M : Type*} (E : M → M → Prop)

def AppendTransition (pair result : M) : Prop :=
  ∃ code letter, OrderedPairSpec E pair code letter ∧
    Realize E ![code, letter, result] (wordAppend 0 1 2)

def appendTransition {n : ℕ} (pair result : Fin n) : Formula n :=
  rename ![pair, result] (.ex (.ex ((orderedPair 0 2 3).conj (wordAppend 2 3 1))) : Formula 2)

theorem realize_appendTransition {n : ℕ} (v : Fin n → M) (pair result : Fin n) :
    Realize E v (appendTransition pair result) ↔ AppendTransition E (v pair) (v result) := by
  simp [appendTransition, AppendTransition, Realize, realize_orderedPair, realize_wordAppend,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def AppendingGraph (words alphabet product op : M) : Prop :=
  Realize E ![product, words, alphabet] (cartesian 0 1 2) ∧
    Realize E ![op, product, words] (mapsTo 0 1 2) ∧
    ∀ pair result, EdgeSpec E op pair result ↔ E pair product ∧ AppendTransition E pair result

def appendingGraph {n : ℕ} (words alphabet product op : Fin n) : Formula n :=
  let exactEdges : Formula 4 := .all (.all ((edge 3 4 5).iff ((Formula.mem 4 2).conj (appendTransition 4 5))))
  rename ![words, alphabet, product, op] ((cartesian 2 0 1).conj ((mapsTo 3 2 0).conj exactEdges))

theorem realize_appendingGraph {n : ℕ} (v : Fin n → M) (words alphabet product op : Fin n) :
    Realize E v (appendingGraph words alphabet product op) ↔
      AppendingGraph E (v words) (v alphabet) (v product) (v op) := by
  simp [appendingGraph, AppendingGraph, Realize, realize_cartesian, realize_mapsTo, realize_edge,
    realize_appendTransition, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]
  simp only [iff_def, and_imp, imp_true_iff]

theorem appendingGraph_exists (model : Models E ZF) {w alphabet words : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    ∃ product op, AppendingGraph E words alphabet product op := by
  obtain ⟨product, hProduct⟩ := exists_cartesian E model words alphabet
  have cart := (realize_cartesian E ![product, words, alphabet] 0 1 2).mp hProduct
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  let p : Formula 2 := appendTransition 0 1
  have cal (pair result : M) :
      Realize E (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) pair) result) p ↔
        AppendTransition E pair result := by
    simp [p, realize_appendTransition, Fin.snoc, Fin.castLT]
  have total (pair : M) (hp : E pair product) :
      ∃! result, E result words ∧ AppendTransition E pair result := by
    obtain ⟨code, letter, hCode, hLetter, hPair⟩ := (cart pair).mp hp
    have hCode := (codes code).mp hCode
    obtain ⟨n, f, k, g, c, hSource, _, _, hk, _, hTarget, hMaps, hc, hEdges⟩ :=
      append_wordCode E model hOmega hCode hLetter
    have hAppend : Realize E ![code, letter, c] (wordAppend 0 1 2) :=
      (realize_wordAppend E ![code, letter, c] 0 1 2).mpr
        ⟨n, f, k, g, hSource, hk, hTarget, ((realize_mapsTo E ![g, k, alphabet] 0 1 2).mp hMaps).1, hEdges⟩
    refine ⟨c, ⟨(codes c).mpr hc, code, letter, hPair, hAppend⟩, ?_⟩
    rintro other ⟨_, code', letter', hPair', hOther⟩
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hPair'
    obtain ⟨output, _, unique⟩ := existsUnique_wordAppend E model hOmega hCode hLetter
    exact (unique other hOther).trans (unique c hAppend).symm
  have functional (pair : M) (hp : E pair product) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) pair) result) p := by
    obtain ⟨code, letter, hCode, hLetter, hPair⟩ := (cart pair).mp hp
    have hCode := (codes code).mp hCode
    obtain ⟨c, hAppend, unique⟩ := existsUnique_wordAppend E model hOmega hCode hLetter
    refine ⟨c, (cal pair c).mpr ⟨code, letter, hPair, hAppend⟩, ?_⟩
    intro other hOther
    obtain ⟨code', letter', hPair', hAppend'⟩ := (cal pair other).mp hOther
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hPair'
    exact unique other hAppend'
  obtain ⟨op, hOn, hGraph⟩ := exists_functionGraph E model p Fin.elim0 product functional
  have edges (pair result : M) : EdgeSpec E op pair result ↔
      E pair product ∧ AppendTransition E pair result :=
    ((realize_edge E ![op, pair, result] 0 1 2).symm.trans (hGraph pair result)).trans
      (and_congr_right fun _ => cal pair result)
  refine ⟨product, op, hProduct, (realize_mapsTo E ![op, product, words] 0 1 2).mpr ⟨hOn, ?_⟩, edges⟩
  intro pair result hp he
  obtain ⟨output, ⟨hOutput, hAppend⟩, _⟩ := total pair hp
  obtain ⟨c, _, unique⟩ := functional pair hp
  have outputEq := unique output ((cal pair output).mpr hAppend)
  have resultEq := unique result ((cal pair result).mpr ((edges pair result).mp he).2)
  exact (resultEq.trans outputEq.symm).symm ▸ hOutput

theorem appendingGraph_unique (model : Models E ZF) {words alphabet product op product' op' : M}
    (h : AppendingGraph E words alphabet product op) (h' : AppendingGraph E words alphabet product' op') :
    product = product' ∧ op = op' := by
  have cart := (realize_cartesian E ![product, words, alphabet] 0 1 2).mp h.1
  have cart' := (realize_cartesian E ![product', words, alphabet] 0 1 2).mp h'.1
  have eq : product = product' := model_extensionality E model (fun p => (cart p).trans (cart' p).symm)
  subst product'
  refine ⟨rfl, functionGraph_ext E model
    ((realize_mapsTo E ![op, product, words] 0 1 2).mp h.2.1).1
    ((realize_mapsTo E ![op', product, words] 0 1 2).mp h'.2.1).1
    (fun pair result => (h.2.2 pair result).trans (h'.2.2 pair result).symm)⟩

def WordConcatenation (w alphabet words left right result : M) : Prop :=
  ∃ product op, AppendingGraph E words alphabet product op ∧ WordFold E w alphabet op words left right result

def wordConcatenation {n : ℕ} (w alphabet words left right result : Fin n) : Formula n :=
  rename ![w, alphabet, words, left, right, result]
    (.ex (.ex ((appendingGraph 2 1 6 7).conj (wordFold 0 1 7 2 3 4 5))) : Formula 6)

theorem realize_wordConcatenation {n : ℕ} (v : Fin n → M) (w alphabet words left right result : Fin n) :
    Realize E v (wordConcatenation w alphabet words left right result) ↔
      WordConcatenation E (v w) (v alphabet) (v words) (v left) (v right) (v result) := by
  simp [wordConcatenation, WordConcatenation, Realize, realize_appendingGraph, realize_wordFold,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Concatenation is a total single-valued internal operation on word codes. -/
theorem existsUnique_wordConcatenation (model : Models E ZF) {w alphabet words left right : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hLeft : E left words) (hRight : E right words) :
    ∃! result, E result words ∧ Realize E ![w, alphabet, words, left, right, result] (wordConcatenation 0 1 2 3 4 5) := by
  have hCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords right).mp hRight
  obtain ⟨product, op, hOp⟩ := appendingGraph_exists E model hOmega hWords
  obtain ⟨result, ⟨hResult, hFold⟩, unique⟩ := existsUnique_wordFold E model hOmega hOp.1 hOp.2.1 hLeft hCode
  refine ⟨result, ⟨hResult, (realize_wordConcatenation E ![w, alphabet, words, left, right, result] 0 1 2 3 4 5).mpr
    ⟨product, op, hOp, (realize_wordFold E ![w, alphabet, op, words, left, right, result] 0 1 2 3 4 5 6).mp hFold⟩⟩, ?_⟩
  rintro other ⟨hOther, hConcat⟩
  obtain ⟨product', op', hOp', hFold'⟩ :=
    (realize_wordConcatenation E ![w, alphabet, words, left, right, other] 0 1 2 3 4 5).mp hConcat
  obtain ⟨rfl, rfl⟩ := appendingGraph_unique E model hOp hOp'
  exact unique other ⟨hOther,
    (realize_wordFold E ![w, alphabet, op, words, left, right, other] 0 1 2 3 4 5 6).mpr hFold'⟩



end OAI.PartitionConsistency.InternalWordConcatenation

end

/- InternalWordConcatenationRange · Frederico Cançado, CC BY 4.0. -/
section

/-! Track the letters occurring in internally finite word concatenations. -/

namespace OAI.PartitionConsistency.InternalWordConcatenationRange

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordConcatenation
open InternalOrdinalBounds InternalOrdinalOrder InternalOmegaBounds InternalIndexedChainInvariant

variable {M : Type*} (E : M → M → Prop)

def WordOccurs (code letter : M) : Prop := ∃ n word i, OrderedPairSpec E code n word ∧ E i n ∧ EdgeSpec E word i letter

def wordOccurs {n : ℕ} (code letter : Fin n) : Formula n :=
  rename ![code, letter] (.ex (.ex (.ex ((orderedPair 0 2 3).conj ((Formula.mem 4 2).conj (edge 3 4 1))))) : Formula 2)

theorem realize_wordOccurs {n : ℕ} (v : Fin n → M) (code letter : Fin n) :
    Realize E v (wordOccurs code letter) ↔ WordOccurs E (v code) (v letter) := by
  simp [wordOccurs, WordOccurs, Realize, realize_orderedPair, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred]

/-- A letter occurs in an appended word exactly when it was already present
or is the appended letter. -/
theorem wordAppend_occurs {before letter after target : M}
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2)) :
    WordOccurs E after target ↔ WordOccurs E before target ∨ target = letter := by
  obtain ⟨n, f, k, g, pair, succ, pair', on, edges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp append
  constructor
  · rintro ⟨m, h, i, pairH, _, edge⟩
    obtain ⟨em, eh⟩ := orderedPair_injective E pairH pair'
    subst m
    subst h
    rcases (edges i target).mp edge with ⟨inN, oldEdge⟩ | ⟨_, eq⟩
    · exact .inl ⟨n, f, i, pair, inN, oldEdge⟩
    · exact .inr eq
  · rintro (⟨m, h, i, pairH, inN, edge⟩ | eq)
    · obtain ⟨em, eh⟩ := orderedPair_injective E pairH pair
      subst m
      subst h
      exact ⟨k, g, i, pair', (succ i).mpr (.inl inN), (edges i target).mpr (.inl ⟨inN, edge⟩)⟩
    · subst target
      exact ⟨k, g, n, pair', (succ n).mpr (.inr rfl), (edges n letter).mpr (.inr ⟨rfl, rfl⟩)⟩

/-- The set of letters appearing in a concatenation is the union of the
sets of letters in its two inputs. -/
theorem wordConcatenation_occurs (model : Models E ZF)
    {w alphabet words left right result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (concat : WordConcatenation E w alphabet words left right result) (target : M) :
    WordOccurs E result target ↔ WordOccurs E left target ∨ WordOccurs E right target := by
  obtain ⟨product, op, appendSpec, fold⟩ := concat
  obtain ⟨n, f, trace, run, rightPair, endEdge⟩ := fold
  obtain ⟨n', f', domain, hn, pair, wordMap, runOn⟩ := run
  obtain ⟨eqN, eqF⟩ := orderedPair_injective E pair rightPair
  subst n'
  subst f'
  obtain ⟨domain', domainIn, successor⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
  have eqDomain := successor_unique E model runOn.1 successor
  subst domain'
  obtain ⟨empty, _, emptySpec⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.1
  have traceInfo := (realize_mapsTo E ![trace, domain, words] 0 1 2).mp runOn.2.1
  have wordInfo := (realize_mapsTo E ![f, n, alphabet] 0 1 2).mp wordMap
  have ordN := ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) hn
  let params : Fin 3 → M := ![left, f, target]
  let p : Formula 5 := (wordOccurs 4 2).iff
    ((wordOccurs 0 2).disj (.ex ((Formula.mem 5 3).conj (edge 1 5 2))))
  have meaning (i code : M) : Realize E (Fin.snoc (Fin.snoc params i) code) p ↔
      (WordOccurs E code target ↔ WordOccurs E left target ∨ ∃ j, E j i ∧ EdgeSpec E f j target) := by
    simp [p, params, Realize, realize_wordOccurs, realize_edge, iff_def, Fin.snoc, Fin.castLT, Fin.castPred]
  have initial : Realize E (Fin.snoc (Fin.snoc params empty) left) p := by
    apply (meaning empty left).mpr
    constructor
    · intro h; exact .inl h
    · rintro (h | ⟨j, hj, _⟩)
      · exact h
      · exact (emptySpec j hj).elim
  have preserved := finiteChain_indexedInvariant E model omegaSpec emptySpec domainIn traceInfo.1
    (fun _ => runOn.2.2.1 empty emptySpec) p params initial (by
      intro i j old new hi hj next oldEdge newEdge oldProp
      have iInJ : E i j := (next i).mpr (.inr rfl)
      have iInN : E i n := by
        rcases (runOn.1 j).mp hj with jIn | eq
        · exact ordinal_transitive E ordN jIn iInJ
        · exact eq ▸ iInJ
      obtain ⟨letter, letterEdge, unique⟩ := ((realize_functionOn E ![f, n] 0 1).mp wordInfo.1).2 i iInN
      have step := runOn.2.2.2 i j old letter new iInN next oldEdge letterEdge newEdge
      obtain ⟨pair, pairSpec, edge⟩ := step
      obtain ⟨_, old', letter', pair', append⟩ := (appendSpec.2.2 pair new).mp edge
      obtain ⟨eo, el⟩ := orderedPair_injective E pair' pairSpec
      subst old'
      subst letter'
      have added := wordAppend_occurs E append (target := target)
      have oldMeaning := (meaning i old).mp oldProp
      apply (meaning j new).mpr
      constructor
      · intro occurs
        rcases added.mp occurs with oldOccurs | eq
        · rcases oldMeaning.mp oldOccurs with leftOccurs | ⟨k, ki, kl⟩
          · exact .inl leftOccurs
          · exact .inr ⟨k, (next k).mpr (.inl ki), kl⟩
        · subst target
          exact .inr ⟨i, iInJ, letterEdge⟩
      · rintro (leftOccurs | ⟨k, kj, kl⟩)
        · exact added.mpr (.inl (oldMeaning.mpr (.inl leftOccurs)))
        · rcases (next k).mp kj with ki | eq
          · exact added.mpr (.inl (oldMeaning.mpr (.inr ⟨k, ki, kl⟩)))
          · subst k
            have same := (unique target kl).trans (unique letter letterEdge).symm
            exact added.mpr (.inr same))
  have nIn := (runOn.1 n).mpr (.inr rfl)
  have final := (meaning n result).mp (preserved n nIn result endEdge)
  have rightMeaning : WordOccurs E right target ↔ ∃ j, E j n ∧ EdgeSpec E f j target := by
    constructor
    · rintro ⟨m, g, j, pg, hj, edge⟩
      obtain ⟨em, eg⟩ := orderedPair_injective E pg rightPair
      subst m
      subst g
      exact ⟨j, hj, edge⟩
    · rintro ⟨j, hj, edge⟩
      exact ⟨n, f, j, rightPair, hj, edge⟩
  exact final.trans (or_congr Iff.rfl rightMeaning.symm)



end OAI.PartitionConsistency.InternalWordConcatenationRange

end

/- InternalEnumerationReordering · Frederico Cançado, CC BY 4.0. -/
section

/-! Bijections between internal enumerations with the same range. The
construction uses Replacement in the model and does not choose from an
infinite family of fibers. -/

namespace OAI.PartitionConsistency.InternalEnumerationReordering

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes

variable {M : Type*} (E : M → M → Prop)

def matchingValue : Formula 4 := .ex ((edge 0 2 4).conj (edge 1 3 4))

theorem realize_matchingValue (f g x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, g] x) y) matchingValue ↔
      ∃ a, EdgeSpec E f x a ∧ EdgeSpec E g y a := by
  simp [matchingValue, Realize, realize_edge]

/-- Two injective internal enumerations with the same range determine an
internal bijection of their index sets, matching corresponding values. -/
theorem exists_matchingBijection (model : Models E ZF) {alphabet leftIndex rightIndex leftGraph rightGraph : M}
    (leftInj : Realize E ![leftGraph, leftIndex, alphabet] (injection 0 1 2))
    (rightInj : Realize E ![rightGraph, rightIndex, alphabet] (injection 0 1 2))
    (sameRange : ∀ a, (∃ i, E i leftIndex ∧ EdgeSpec E leftGraph i a) ↔
      (∃ j, E j rightIndex ∧ EdgeSpec E rightGraph j a)) :
    ∃ reindex, Realize E ![reindex, leftIndex, rightIndex] (injection 0 1 2) ∧
      Realize E ![reindex, leftIndex, rightIndex] (surjection 0 1 2) ∧
      ∀ i j, EdgeSpec E reindex i j ↔ E i leftIndex ∧
        ∃ a, EdgeSpec E leftGraph i a ∧ EdgeSpec E rightGraph j a := by
  have li := (realize_injection E ![leftGraph, leftIndex, alphabet] 0 1 2).mp leftInj
  have ri := (realize_injection E ![rightGraph, rightIndex, alphabet] 0 1 2).mp rightInj
  have lm := (realize_mapsTo E ![leftGraph, leftIndex, alphabet] 0 1 2).mp li.1
  have rm := (realize_mapsTo E ![rightGraph, rightIndex, alphabet] 0 1 2).mp ri.1
  have lt := ((realize_functionOn E ![leftGraph, leftIndex] 0 1).mp lm.1).2
  have rt := ((realize_functionOn E ![rightGraph, rightIndex] 0 1).mp rm.1).2
  have domR {j a : M} (h : EdgeSpec E rightGraph j a) : E j rightIndex :=
    InternalWordInduction.edge_mem_domain E rm.1 h
  have domL {i a : M} (h : EdgeSpec E leftGraph i a) : E i leftIndex :=
    InternalWordInduction.edge_mem_domain E lm.1 h
  have total (i : M) (hi : E i leftIndex) :
      ∃! j, Realize E (Fin.snoc (Fin.snoc ![leftGraph, rightGraph] i) j) matchingValue := by
    obtain ⟨a, ea, ua⟩ := lt i hi
    obtain ⟨j, hj, ej⟩ := (sameRange a).mp ⟨i, hi, ea⟩
    refine ⟨j, (realize_matchingValue E leftGraph rightGraph i j).mpr ⟨a, ea, ej⟩, ?_⟩
    intro k hk
    obtain ⟨b, eb, ek⟩ := (realize_matchingValue E leftGraph rightGraph i k).mp hk
    have same := (ua b eb).trans (ua a ea).symm
    exact ri.2 k j a (domR ek) hj (same ▸ ek) ej
  obtain ⟨reindex, graph, hEdge⟩ := exists_functionGraph E model matchingValue ![leftGraph, rightGraph] leftIndex total
  have edge (i j : M) : EdgeSpec E reindex i j ↔ E i leftIndex ∧
      ∃ a, EdgeSpec E leftGraph i a ∧ EdgeSpec E rightGraph j a :=
    (realize_edge E ![reindex, i, j] 0 1 2).symm.trans
      ((hEdge i j).trans (and_congr_right fun _ => realize_matchingValue E leftGraph rightGraph i j))
  have maps : Realize E ![reindex, leftIndex, rightIndex] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![reindex, leftIndex, rightIndex] 0 1 2).mpr
      ⟨graph, fun i j _ h => by obtain ⟨_, a, _, ej⟩ := (edge i j).mp h; exact domR ej⟩
  refine ⟨reindex, (realize_injection E ![reindex, leftIndex, rightIndex] 0 1 2).mpr ⟨maps, ?_⟩,
    (realize_surjection E ![reindex, leftIndex, rightIndex] 0 1 2).mpr ⟨maps, ?_⟩, edge⟩
  · intro i k j hi hk eij ekj
    obtain ⟨_, a, eia, eja⟩ := (edge i j).mp eij
    obtain ⟨_, b, ekb, ejb⟩ := (edge k j).mp ekj
    obtain ⟨v, _, unique⟩ := rt j (domR eja)
    have same := (unique a eja).trans (unique b ejb).symm
    exact li.2 i k a hi hk eia (same.symm ▸ ekb)
  · intro j hj
    obtain ⟨a, ej, _⟩ := rt j hj
    obtain ⟨i, hi, ei⟩ := (sameRange a).mpr ⟨j, hj, ej⟩
    exact ⟨i, hi, (edge i j).mpr ⟨hi, a, ei, ej⟩⟩

/-- A reordering carries each position of the first word to a unique position
of the second word with the same letter. -/
def WordReordering (w alphabet left right : M) : Prop :=
  ∃ n m f g reindex, E n w ∧ E m w ∧ OrderedPairSpec E left n f ∧
    OrderedPairSpec E right m g ∧ Realize E ![f, n, alphabet] (mapsTo 0 1 2) ∧
    Realize E ![g, m, alphabet] (mapsTo 0 1 2) ∧
    Realize E ![reindex, n, m] (injection 0 1 2) ∧
    Realize E ![reindex, n, m] (surjection 0 1 2) ∧
    ∀ i j a, EdgeSpec E reindex i j → EdgeSpec E f i a → EdgeSpec E g j a

def wordReordering {n : ℕ} (w alphabet left right : Fin n) : Formula n :=
  let correspond : Formula 12 := (edge 8 9 10).imp ((edge 6 9 11).imp (edge 7 10 11))
  let body : Formula 9 := (mem 4 0).conj ((mem 5 0).conj
    ((orderedPair 2 4 6).conj ((orderedPair 3 5 7).conj
    ((mapsTo 6 4 1).conj ((mapsTo 7 5 1).conj
    ((injection 8 4 5).conj ((surjection 8 4 5).conj
      (.all (.all (.all correspond))))))))))
  rename ![w, alphabet, left, right] (.ex (.ex (.ex (.ex (.ex body)))))

theorem realize_wordReordering {n : ℕ} (v : Fin n → M) (w alphabet left right : Fin n) :
    Realize E v (wordReordering w alphabet left right) ↔
      WordReordering E (v w) (v alphabet) (v left) (v right) := by
  simp [wordReordering, WordReordering, Realize, realize_edge, realize_orderedPair, realize_mapsTo,
    realize_injection, realize_surjection, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Injective words with the same range have a first-order reordering witness. -/
theorem wordReordering_of_sameRange (model : Models E ZF)
    {w alphabet left right n m f g : M}
    (hn : E n w) (hm : E m w) (leftPair : OrderedPairSpec E left n f)
    (rightPair : OrderedPairSpec E right m g)
    (leftInj : Realize E ![f, n, alphabet] (injection 0 1 2))
    (rightInj : Realize E ![g, m, alphabet] (injection 0 1 2))
    (sameRange : ∀ a, (∃ i, E i n ∧ EdgeSpec E f i a) ↔
      (∃ j, E j m ∧ EdgeSpec E g j a)) :
    WordReordering E w alphabet left right := by
  obtain ⟨p, hpInj, hpSurj, hp⟩ := exists_matchingBijection E model leftInj rightInj sameRange
  refine ⟨n, m, f, g, p, hn, hm, leftPair, rightPair,
    ((realize_injection E ![f, n, alphabet] 0 1 2).mp leftInj).1,
    ((realize_injection E ![g, m, alphabet] 0 1 2).mp rightInj).1, hpInj, hpSurj, ?_⟩
  intro i j a edgeP edgeF
  obtain ⟨hi, b, edgeFB, edgeGB⟩ := (hp i j).mp edgeP
  have maps := (realize_mapsTo E ![f, n, alphabet] 0 1 2).mp
    ((realize_injection E ![f, n, alphabet] 0 1 2).mp leftInj).1
  obtain ⟨value, _, unique⟩ := ((realize_functionOn E ![f, n] 0 1).mp maps.1).2 i hi
  have same := (unique a edgeF).trans (unique b edgeFB).symm
  exact same.symm ▸ edgeGB

/-- Every internal finite word is a reordering of itself. -/
theorem wordReordering_refl (model : Models E ZF) {w alphabet word : M}
    (code : Realize E ![w, alphabet, word] (wordCode 0 1 2)) :
    WordReordering E w alphabet word word := by
  obtain ⟨n, hn, f, fMap, pair⟩ := (realize_wordCode E ![w, alphabet, word] 0 1 2).mp code
  let identity : Formula 2 := Formula.equal 0 1
  obtain ⟨p, graph, edges⟩ := exists_functionGraph E model identity Fin.elim0 n (by
    intro x _
    exact ⟨x, rfl, fun y h => h.symm⟩)
  have edge (x y : M) : EdgeSpec E p x y ↔ E x n ∧ x = y := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) identity ↔ x = y := by rfl
    exact (realize_edge E ![p, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => meaning))
  have maps : Realize E ![p, n, n] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![p, n, n] 0 1 2).mpr ⟨graph, fun x y _ ex => ((edge x y).mp ex).2 ▸ ((edge x y).mp ex).1⟩
  have inj : Realize E ![p, n, n] (injection 0 1 2) :=
    (realize_injection E ![p, n, n] 0 1 2).mpr ⟨maps, fun x y z _ _ ex ey =>
      ((edge x z).mp ex).2.trans ((edge y z).mp ey).2.symm⟩
  have surj : Realize E ![p, n, n] (surjection 0 1 2) :=
    (realize_surjection E ![p, n, n] 0 1 2).mpr ⟨maps, fun x hx => ⟨x, hx, (edge x x).mpr ⟨hx, rfl⟩⟩⟩
  refine ⟨n, n, f, f, p, hn, hn, pair, pair, fMap, fMap, inj, surj, ?_⟩
  intro i j a ep ef
  exact ((edge i j).mp ep).2 ▸ ef

/-- Reordering is symmetric, including words with repeated letters. -/
theorem WordReordering.symm (model : Models E ZF) {w alphabet left right : M}
    (h : WordReordering E w alphabet left right) : WordReordering E w alphabet right left := by
  obtain ⟨n, m, f, g, p, hn, hm, leftPair, rightPair, fMap, gMap, pInj, pSurj, correspondence⟩ := h
  obtain ⟨inv, invInj, invSurj, invEdge⟩ := exists_inverse_bijection E model pInj pSurj
  refine ⟨m, n, g, f, inv, hm, hn, rightPair, leftPair, gMap, fMap, invInj, invSurj, ?_⟩
  intro j i a invJI gJA
  obtain ⟨_, hi, pIJ⟩ := (invEdge j i).mp invJI
  have function := ((realize_functionOn E ![f, n] 0 1).mp
    ((realize_mapsTo E ![f, n, alphabet] 0 1 2).mp fMap).1).2
  obtain ⟨b, fIB, _⟩ := function i hi
  have gJB := correspondence i j b pIJ fIB
  have gFunction := ((realize_functionOn E ![g, m] 0 1).mp
    ((realize_mapsTo E ![g, m, alphabet] 0 1 2).mp gMap).1).2
  obtain ⟨c, _, unique⟩ := gFunction j ((invEdge j i).mp invJI).1
  have same := (unique a gJA).trans (unique b gJB).symm
  exact same.symm ▸ fIB

/-- Reorderings compose by composing their internal index bijections. -/
theorem WordReordering.trans (model : Models E ZF) {w alphabet left middle right : M}
    (h : WordReordering E w alphabet left middle) (k : WordReordering E w alphabet middle right) :
    WordReordering E w alphabet left right := by
  obtain ⟨n, m, f, g, p, hn, hm, leftPair, midPair, fMap, gMap, pInj, pSurj, pmatch⟩ := h
  obtain ⟨m', r, g', h', q, _, hr, midPair', rightPair, g'Map, hMap, qInj, qSurj, qmatch⟩ := k
  obtain ⟨lengthEq, graphEq⟩ := orderedPair_injective E midPair' midPair
  subst m'
  subst g'
  have pMap := ((realize_injection E ![p, n, m] 0 1 2).mp pInj).1
  have qMap := ((realize_injection E ![q, m, r] 0 1 2).mp qInj).1
  obtain ⟨comp, compMap, compEdge⟩ := exists_composition E model pMap qMap
  have pinj := (realize_injection E ![p, n, m] 0 1 2).mp pInj
  have qinj := (realize_injection E ![q, m, r] 0 1 2).mp qInj
  have pmap := (realize_mapsTo E ![p, n, m] 0 1 2).mp pMap
  have compInj : Realize E ![comp, n, r] (injection 0 1 2) :=
    (realize_injection E ![comp, n, r] 0 1 2).mpr ⟨compMap, by
      intro x y z hx hy ex ey
      obtain ⟨_, u, px, qu⟩ := (compEdge x z).mp ex
      obtain ⟨_, v, py, qv⟩ := (compEdge y z).mp ey
      have same := qinj.2 u v z (pmap.2 x u hx px) (pmap.2 y v hy py) qu qv
      exact pinj.2 x y u hx hy px (same.symm ▸ py)⟩
  have psurj := (realize_surjection E ![p, n, m] 0 1 2).mp pSurj
  have qsurj := (realize_surjection E ![q, m, r] 0 1 2).mp qSurj
  have compSurj : Realize E ![comp, n, r] (surjection 0 1 2) :=
    (realize_surjection E ![comp, n, r] 0 1 2).mpr ⟨compMap, by
      intro z hz
      obtain ⟨y, hy, ey⟩ := qsurj.2 z hz
      obtain ⟨x, hx, ex⟩ := psurj.2 y hy
      exact ⟨x, hx, (compEdge x z).mpr ⟨hx, y, ex, ey⟩⟩⟩
  refine ⟨n, r, f, h', comp, hn, hr, leftPair, rightPair, fMap, hMap, compInj, compSurj, ?_⟩
  intro i j a ec ef
  obtain ⟨_, k, ep, eq⟩ := (compEdge i j).mp ec
  exact qmatch k j a eq (pmatch i k a ep ef)









end OAI.PartitionConsistency.InternalEnumerationReordering

end

/- InternalWordInjectivity · Frederico Cançado, CC BY 4.0. -/
section

/-! Injective internal words and appending a fresh letter. -/

namespace OAI.PartitionConsistency.InternalWordInjectivity

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordConcatenation
open InternalFiniteSets InternalWordConcatenationRange InternalIndexedChainInvariant InternalEnumerationReordering
open InternalOrdinalBounds InternalOrdinalOrder InternalOmegaBounds

variable {M : Type*} (E : M → M → Prop)

def WordInjective (w alphabet code : M) : Prop :=
  ∃ n word, E n w ∧ Realize E ![word, n, alphabet] (injection 0 1 2) ∧ OrderedPairSpec E code n word

def wordInjective {n : ℕ} (w alphabet code : Fin n) : Formula n :=
  rename ![w, alphabet, code] (.ex (.ex ((Formula.mem 3 0).conj
    ((injection 4 3 1).conj (orderedPair 2 3 4)))) : Formula 3)

theorem realize_wordInjective {n : ℕ} (v : Fin n → M) (w alphabet code : Fin n) :
    Realize E v (wordInjective w alphabet code) ↔ WordInjective E (v w) (v alphabet) (v code) := by
  simp [wordInjective, WordInjective, Realize, realize_injection, realize_orderedPair,
    Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

/-- Appending a fresh letter to an injective internal word keeps it injective. -/
theorem wordAppend_injective (model : Models E ZF) {w alphabet before letter after : M}
    (omegaSpec : Realize E ![w] (omega 0)) (oldInj : WordInjective E w alphabet before)
    (letterIn : E letter alphabet) (fresh : ¬ WordOccurs E before letter)
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2)) :
    WordInjective E w alphabet after := by
  obtain ⟨n, f, hn, fInj, pair⟩ := oldInj
  obtain ⟨n', f', k, g, pair', succ, pairAfter, on, edges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp append
  obtain ⟨en, ef⟩ := orderedPair_injective E pair' pair
  subst n'
  subst f'
  obtain ⟨k', hk, succ'⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
  have eq := successor_unique E model succ succ'
  subst k'
  have info := (realize_injection E ![f, n, alphabet] 0 1 2).mp fInj
  have map := (realize_mapsTo E ![f, n, alphabet] 0 1 2).mp info.1
  have newMap : Realize E ![g, k, alphabet] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![g, k, alphabet] 0 1 2).mpr ⟨on, ?_⟩
    intro i a hi edge
    rcases (edges i a).mp edge with ⟨old, oldEdge⟩ | ⟨_, eq⟩
    · exact map.2 i a old oldEdge
    · exact eq.symm ▸ letterIn
  have injective : Realize E ![g, k, alphabet] (injection 0 1 2) := by
    refine (realize_injection E ![g, k, alphabet] 0 1 2).mpr ⟨newMap, ?_⟩
    intro i j a hi hj ei ej
    rcases (edges i a).mp ei with ⟨inI, oldI⟩ | ⟨eqI, eqA⟩
    · rcases (edges j a).mp ej with ⟨inJ, oldJ⟩ | ⟨eqJ, eqA⟩
      · exact info.2 i j a inI inJ oldI oldJ
      · subst a
        exact (fresh ⟨n, f, i, pair, inI, oldI⟩).elim
    · rcases (edges j a).mp ej with ⟨inJ, oldJ⟩ | ⟨eqJ, _⟩
      · subst a
        exact (fresh ⟨n, f, j, pair, inJ, oldJ⟩).elim
      · exact eqI.trans eqJ.symm
  exact ⟨k, g, hk, injective, pairAfter⟩

/-- Concatenation of two injective internal words with disjoint letter
ranges is injective. -/
theorem wordConcatenation_injective (model : Models E ZF)
    {w alphabet words left right result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (leftInj : WordInjective E w alphabet left) (rightInj : WordInjective E w alphabet right)
    (disjoint : ∀ letter, WordOccurs E left letter → WordOccurs E right letter → False)
    (concat : WordConcatenation E w alphabet words left right result) : WordInjective E w alphabet result := by
  obtain ⟨product, op, appendSpec, fold⟩ := concat
  obtain ⟨n, f, trace, run, rightPair, endEdge⟩ := fold
  obtain ⟨n', f', domain, hn, pair, wordMap, runOn⟩ := run
  obtain ⟨eqN, eqF⟩ := orderedPair_injective E pair rightPair
  subst n'
  subst f'
  obtain ⟨rightN, rightF, _, rightInfo, rightPair'⟩ := rightInj
  obtain ⟨eqN, eqF⟩ := orderedPair_injective E rightPair' rightPair
  subst rightN
  subst rightF
  have rightInfo := (realize_injection E ![f, n, alphabet] 0 1 2).mp rightInfo
  obtain ⟨domain', domainIn, successor⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
  have eqDomain := successor_unique E model runOn.1 successor
  subst domain'
  obtain ⟨empty, _, emptySpec⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.1
  have traceInfo := (realize_mapsTo E ![trace, domain, words] 0 1 2).mp runOn.2.1
  have wordInfo := (realize_mapsTo E ![f, n, alphabet] 0 1 2).mp wordMap
  have ordN := ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) hn
  let params : Fin 4 → M := ![w, alphabet, left, f]
  let p : Formula 6 := (wordInjective 0 1 5).conj (.all ((wordOccurs 5 6).iff
    ((wordOccurs 2 6).disj (.ex ((Formula.mem 7 4).conj (edge 3 7 6))))))
  have meaning (i code : M) : Realize E (Fin.snoc (Fin.snoc params i) code) p ↔
      WordInjective E w alphabet code ∧ ∀ a, (WordOccurs E code a ↔
        WordOccurs E left a ∨ ∃ j, E j i ∧ EdgeSpec E f j a) := by
    simp [p, params, Realize, realize_wordInjective, realize_wordOccurs, realize_edge, iff_def,
      Fin.snoc, Fin.castLT, Fin.castPred]
  have initial : Realize E (Fin.snoc (Fin.snoc params empty) left) p := by
    apply (meaning empty left).mpr
    refine ⟨leftInj, ?_⟩
    intro a
    constructor
    · intro h; exact .inl h
    · rintro (h | ⟨j, hj, _⟩)
      · exact h
      · exact (emptySpec j hj).elim
  have preserved := finiteChain_indexedInvariant E model omegaSpec emptySpec domainIn traceInfo.1
    (fun _ => runOn.2.2.1 empty emptySpec) p params initial (by
      intro i j old new hi hj next oldEdge newEdge oldProp
      have iInJ : E i j := (next i).mpr (.inr rfl)
      have iInN : E i n := by
        rcases (runOn.1 j).mp hj with jIn | eq
        · exact ordinal_transitive E ordN jIn iInJ
        · exact eq ▸ iInJ
      obtain ⟨letter, letterEdge, unique⟩ := ((realize_functionOn E ![f, n] 0 1).mp wordInfo.1).2 i iInN
      have letterIn := wordInfo.2 i letter iInN letterEdge
      have step := runOn.2.2.2 i j old letter new iInN next oldEdge letterEdge newEdge
      obtain ⟨pair, pairSpec, edge⟩ := step
      obtain ⟨_, old', letter', pair', append⟩ := (appendSpec.2.2 pair new).mp edge
      obtain ⟨eo, el⟩ := orderedPair_injective E pair' pairSpec
      subst old'
      subst letter'
      obtain ⟨oldInj, oldRange⟩ := (meaning i old).mp oldProp
      have fresh : ¬ WordOccurs E old letter := by
        intro oldOccurs
        rcases (oldRange letter).mp oldOccurs with leftOccurs | ⟨k, ki, kl⟩
        · exact disjoint letter leftOccurs ⟨n, f, i, rightPair, iInN, letterEdge⟩
        · have kInN := ordinal_transitive E ordN iInN ki
          have same := rightInfo.2 k i letter kInN iInN kl letterEdge
          subst k
          exact mem_irrefl E model i ki
      apply (meaning j new).mpr
      refine ⟨wordAppend_injective E model omegaSpec oldInj letterIn fresh append, ?_⟩
      intro a
      have added := wordAppend_occurs E append (target := a)
      constructor
      · intro occurs
        rcases added.mp occurs with oldOccurs | eq
        · rcases (oldRange a).mp oldOccurs with leftOccurs | ⟨k, ki, kl⟩
          · exact .inl leftOccurs
          · exact .inr ⟨k, (next k).mpr (.inl ki), kl⟩
        · subst a
          exact .inr ⟨i, iInJ, letterEdge⟩
      · rintro (leftOccurs | ⟨k, kj, kl⟩)
        · exact added.mpr (.inl ((oldRange a).mpr (.inl leftOccurs)))
        · rcases (next k).mp kj with ki | eq
          · exact added.mpr (.inl ((oldRange a).mpr (.inr ⟨k, ki, kl⟩)))
          · subst k
            have same := (unique a kl).trans (unique letter letterEdge).symm
            exact added.mpr (.inr same))
  have nIn := (runOn.1 n).mpr (.inr rfl)
  exact ((meaning n result).mp (preserved n nIn result endEdge)).1

/-- An injective target word whose letters are exactly the union of two
disjoint injective input ranges is a reordering of their concatenation. -/
theorem wordConcatenation_reordering_of_range (model : Models E ZF)
    {w alphabet words left right result target : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (leftInj : WordInjective E w alphabet left) (rightInj : WordInjective E w alphabet right)
    (targetInj : WordInjective E w alphabet target)
    (disjoint : ∀ letter, WordOccurs E left letter → WordOccurs E right letter → False)
    (concat : WordConcatenation E w alphabet words left right result)
    (targetRange : ∀ letter, WordOccurs E target letter ↔ WordOccurs E left letter ∨ WordOccurs E right letter) :
    WordReordering E w alphabet result target := by
  have resultInj := wordConcatenation_injective E model omegaSpec leftInj rightInj disjoint concat
  obtain ⟨n, f, hn, fInj, resultPair⟩ := resultInj
  obtain ⟨m, g, hm, gInj, targetPair⟩ := targetInj
  have occursResult (letter : M) : WordOccurs E result letter ↔ ∃ i, E i n ∧ EdgeSpec E f i letter := by
    constructor
    · rintro ⟨n', f', i, p, hi, edge⟩
      obtain ⟨en, ef⟩ := orderedPair_injective E p resultPair
      subst n'
      subst f'
      exact ⟨i, hi, edge⟩
    · rintro ⟨i, hi, edge⟩
      exact ⟨n, f, i, resultPair, hi, edge⟩
  have occursTarget (letter : M) : WordOccurs E target letter ↔ ∃ i, E i m ∧ EdgeSpec E g i letter := by
    constructor
    · rintro ⟨m', g', i, p, hi, edge⟩
      obtain ⟨em, eg⟩ := orderedPair_injective E p targetPair
      subst m'
      subst g'
      exact ⟨i, hi, edge⟩
    · rintro ⟨i, hi, edge⟩
      exact ⟨m, g, i, targetPair, hi, edge⟩
  apply wordReordering_of_sameRange E model hn hm resultPair targetPair fInj gInj
  intro letter
  exact (occursResult letter).symm.trans
    ((wordConcatenation_occurs E model omegaSpec concat letter).trans
      ((targetRange letter).symm.trans (occursTarget letter)))







end OAI.PartitionConsistency.InternalWordInjectivity

end

/- InternalFiniteRanges · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Finite subranges of internal functions

Induction over the model's internal omega proves that every subset of the
range of an internal function on a finite ordinal is internally finite.
The result applies to finite domains and in particular to finite subsets
and finite images.
-/

namespace OAI.PartitionConsistency.InternalFiniteRanges

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalGraphOperations InternalFiniteSets InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

def rangeAt {n : ℕ} (f d x : Fin n) : Formula n :=
  rename ![f, d, x] (.ex ((Formula.mem 3 1).conj (edge 0 3 2)) : Formula 3)

def RangeAt (f d x : M) : Prop := ∃ i, E i d ∧ EdgeSpec E f i x

theorem realize_rangeAt {n : ℕ} (v : Fin n → M) (f d x : Fin n) :
    Realize E v (rangeAt f d x) ↔ RangeAt E (v f) (v d) (v x) := by
  simp [rangeAt, RangeAt, Realize, realize_edge, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Removing the last argument leaves the old image and one distinguished value. -/
theorem exists_succRangeRestriction (model : Models E ZF) {f d d' : M}
    (graph : Realize E ![f, d'] (functionOn 0 1)) (succ : SuccessorSpec E d' d) :
    ∃ g a, Realize E ![g, d] (functionOn 0 1) ∧
      ∀ x, RangeAt E f d' x ↔ RangeAt E g d x ∨ x = a := by
  have sub (i : M) (hi : E i d) : E i d' := (succ i).mpr (.inl hi)
  have lastIn := (succ d).mpr (.inr rfl)
  have total := ((realize_functionOn E ![f, d'] 0 1).mp graph).2
  obtain ⟨a, val, unique⟩ := total d lastIn
  obtain ⟨g, graphG, edges⟩ := exists_graphRestriction E model graph sub
  refine ⟨g, a, graphG, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨i, hi, hx⟩
    rcases (succ i).mp hi with h | rfl
    · exact .inl ⟨i, h, (edges i x).mpr ⟨h, hx⟩⟩
    · exact .inr (unique x hx)
  · rintro (⟨i, hi, hx⟩ | rfl)
    · exact ⟨i, sub i hi, ((edges i x).mp hx).2⟩
    · exact ⟨d, lastIn, val⟩

def subsetOfRange {n : ℕ} (f d s : Fin n) : Formula n :=
  rename ![f, d, s] (.all ((Formula.mem 3 2).imp (rangeAt 0 1 3)) : Formula 3)

theorem realize_subsetOfRange {n : ℕ} (v : Fin n → M) (f d s : Fin n) :
    Realize E v (subsetOfRange f d s) ↔ ∀ x, E x (v s) → RangeAt E (v f) (v d) x := by
  simp [subsetOfRange, Realize, realize_rangeAt, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def finiteSubrange : Formula 1 :=
  .all ((functionOn 1 0).imp (.all ((subsetOfRange 1 0 2).imp (finiteSet 2))))

theorem realize_finiteSubrange (d : M) : Realize E (Fin.snoc Fin.elim0 d) finiteSubrange ↔
    ∀ f, Realize E ![f, d] (functionOn 0 1) → ∀ s,
      (∀ x, E x s → RangeAt E f d x) → Realize E ![s] finiteFormula := by
  simp only [finiteSubrange, Realize, realize_subsetOfRange, realize_finiteSet, realize_functionOn]
  rfl

theorem finite_subrange (model : Models E ZF) {w d f s : M}
    (hW : Realize E ![w] (omega 0)) (hD : E d w)
    (hF : Realize E ![f, d] (functionOn 0 1)) (sub : ∀ x, E x s → RangeAt E f d x) :
    Realize E ![s] finiteFormula := by
  classical
  have claim := omega_induction E model hW finiteSubrange Fin.elim0 (by
    intro z _ empty
    exact (realize_finiteSubrange E z).mpr fun _ _ t hT =>
      empty_is_finite E model (a := t) fun x hx => by
        obtain ⟨i, hi, _⟩ := hT x hx
        exact empty i hi) (by
    intro i j _ _ succ ih
    apply (realize_finiteSubrange E j).mpr
    intro f' graph t subT
    obtain ⟨g, a, graphG, added⟩ := exists_succRangeRestriction E model graph succ
    let p : Formula 2 := (Formula.equal 1 0).neg
    obtain ⟨old, spec⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![a] t
    have oldSpec (x : M) : E x old ↔ E x t ∧ x ≠ a := spec x
    have oldFinite := (realize_finiteSubrange E i).mp ih g graphG old (fun x hx => by
      obtain ⟨hxT, ne⟩ := (oldSpec x).mp hx
      exact ((added x).mp (subT x hxT)).resolve_right ne)
    by_cases hA : E a t
    · apply adjoin_is_finite E model oldFinite (fun h => ((oldSpec a).mp h).2 rfl)
      intro x
      refine ⟨fun hx => ?_, ?_⟩
      · by_cases eq : x = a
        · exact .inr eq
        · exact .inl ((oldSpec x).mpr ⟨hx, eq⟩)
      · rintro (hx | rfl)
        · exact ((oldSpec x).mp hx).1
        · exact hA
    · have equal : old = t := model_extensionality E model fun x =>
        ⟨fun h => ((oldSpec x).mp h).1,
          fun h => (oldSpec x).mpr ⟨h, fun eq => hA (eq ▸ h)⟩⟩
      exact equal ▸ oldFinite)
  exact (realize_finiteSubrange E d).mp (claim d hD) f hF s sub

theorem finite_of_subset (model : Models E ZF) {a b : M}
    (finite : Realize E ![b] finiteFormula) (sub : ∀ x, E x a → E x b) :
    Realize E ![a] finiteFormula := by
  obtain ⟨w, hw, n, hn, f, _, surj⟩ := (realize_finiteFormula E b).mp finite
  have onto := (realize_surjection E ![f, n, b] 0 1 2).mp surj
  have graph := ((realize_mapsTo E ![f, n, b] 0 1 2).mp onto.1).1
  exact finite_subrange E model hw hn graph (fun x hx => onto.2 x (sub x hx))

theorem finite_image_of_finite_domain (model : Models E ZF) {f d r : M}
    (graph : Realize E ![f, d] (functionOn 0 1)) (finite : Realize E ![d] finiteFormula)
    (range : ∀ y, E y r ↔ RangeAt E f d y) : Realize E ![r] finiteFormula := by
  obtain ⟨w, hw, n, hn, g, _, surj⟩ := (realize_finiteFormula E d).mp finite
  have onto := (realize_surjection E ![g, n, d] 0 1 2).mp surj
  have maps : Realize E ![f, d, r] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![f, d, r] 0 1 2).mpr ⟨graph, fun x y hx hy => (range y).mpr ⟨x, hx, hy⟩⟩
  obtain ⟨composition, hComp, compEdge⟩ := exists_composition E model onto.1 maps
  have hGraph := ((realize_mapsTo E ![composition, n, r] 0 1 2).mp hComp).1
  apply finite_subrange E model hw hn hGraph
  intro y hy
  obtain ⟨x, hx, hy⟩ := (range y).mp hy
  obtain ⟨i, hi, hxEdge⟩ := onto.2 x hx
  exact ⟨i, hi, (compEdge i y).mpr ⟨hi, x, hxEdge, hy⟩⟩

end OAI.PartitionConsistency.InternalFiniteRanges

end

/- InternalFiniteTranspositions · Frederico Cançado, CC BY 4.0. -/
section

/-! Definable transpositions and cancellation of successor bijections. -/

namespace OAI.PartitionConsistency.InternalFiniteTranspositions

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteRanges InternalOmegaInduction InternalEnumerationReordering

variable {M : Type*} (E : M → M → Prop)

def SwapValue (a b x y : M) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ x ≠ a ∧ y = a) ∨ (x ≠ a ∧ x ≠ b ∧ y = x)

def swapValue : Formula 4 :=
  (((Formula.equal 2 0).conj (Formula.equal 3 1)).disj
    (((Formula.equal 2 1).conj (((Formula.equal 2 0).neg).conj (Formula.equal 3 0))).disj
    (((Formula.equal 2 0).neg).conj (((Formula.equal 2 1).neg).conj (Formula.equal 3 2)))))

theorem realize_swapValue (a b x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![a, b] x) y) swapValue ↔ SwapValue a b x y := by
  simp [swapValue, SwapValue, Realize]

theorem swapValue_symm {a b x y : M} (h : SwapValue a b x y) : SwapValue a b y x := by
  classical
  rcases h with ⟨xa, yb⟩ | ⟨xb, ne, ya⟩ | ⟨neA, neB, yx⟩
  · by_cases eq : a = b
    · exact .inl ⟨yb.trans eq.symm, xa.trans eq⟩
    · exact .inr (.inl ⟨yb, fun h => eq (h.symm.trans yb), xa⟩)
  · exact .inl ⟨ya, xb⟩
  · exact .inr (.inr ⟨fun h => neA (yx.symm.trans h), fun h => neB (yx.symm.trans h), yx.symm⟩)

theorem swapValue_unique {a b x y z : M} (hy : SwapValue a b x y) (hz : SwapValue a b x z) : y = z := by
  classical
  rcases hy with ⟨xa, yb⟩ | ⟨xb, na, ya⟩ | ⟨na, nb, yx⟩ <;>
    rcases hz with ⟨xa', zb⟩ | ⟨xb', na', za⟩ | ⟨na', nb', zx⟩
  all_goals first | exact yb.trans zb.symm | exact (na' xa).elim | exact (na xa').elim |
    exact (nb' xb).elim | exact (nb xb').elim | exact ya.trans za.symm | exact yx.trans zx.symm

/-- Swapping two members of an internal set is an internal involutive
bijection, including when the two members coincide. -/
theorem exists_transposition (model : Models E ZF) {domain a b : M}
    (ha : E a domain) (hb : E b domain) :
    ∃ swap, Realize E ![swap, domain, domain] (injection 0 1 2) ∧
      Realize E ![swap, domain, domain] (surjection 0 1 2) ∧
      ∀ x y, EdgeSpec E swap x y ↔ E x domain ∧ SwapValue a b x y := by
  classical
  have total (x : M) (_ : E x domain) : ∃! y,
      Realize E (Fin.snoc (Fin.snoc ![a, b] x) y) swapValue := by
    by_cases xa : x = a
    · refine ⟨b, (realize_swapValue E a b x b).mpr (.inl ⟨xa, rfl⟩), ?_⟩
      intro y hy
      exact swapValue_unique ((realize_swapValue E a b x y).mp hy) (.inl ⟨xa, rfl⟩)
    · by_cases xb : x = b
      · refine ⟨a, (realize_swapValue E a b x a).mpr (.inr (.inl ⟨xb, xa, rfl⟩)), ?_⟩
        intro y hy
        exact swapValue_unique ((realize_swapValue E a b x y).mp hy) (.inr (.inl ⟨xb, xa, rfl⟩))
      · refine ⟨x, (realize_swapValue E a b x x).mpr (.inr (.inr ⟨xa, xb, rfl⟩)), ?_⟩
        intro y hy
        exact swapValue_unique ((realize_swapValue E a b x y).mp hy) (.inr (.inr ⟨xa, xb, rfl⟩))
  obtain ⟨swap, graph, edges⟩ := exists_functionGraph E model swapValue ![a, b] domain total
  have edge (x y : M) : EdgeSpec E swap x y ↔ E x domain ∧ SwapValue a b x y :=
    (realize_edge E ![swap, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_swapValue E a b x y))
  have maps : Realize E ![swap, domain, domain] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![swap, domain, domain] 0 1 2).mpr ⟨graph, ?_⟩
    intro x y hx h
    rcases ((edge x y).mp h).2 with ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨_, _, eq⟩
    · exact eq.symm ▸ hb
    · exact eq.symm ▸ ha
    · exact eq.symm ▸ hx
  refine ⟨swap, (realize_injection E ![swap, domain, domain] 0 1 2).mpr ⟨maps, ?_⟩,
    (realize_surjection E ![swap, domain, domain] 0 1 2).mpr ⟨maps, ?_⟩, edge⟩
  · intro x y z _ _ ex ey
    exact swapValue_unique (swapValue_symm ((edge x z).mp ex).2) (swapValue_symm ((edge y z).mp ey).2)
  · intro y hy
    obtain ⟨x, hx, _⟩ := ((realize_functionOn E ![swap, domain] 0 1).mp graph).2 y hy
    have xIn := ((realize_mapsTo E ![swap, domain, domain] 0 1 2).mp maps).2 y x hy hx
    exact ⟨x, xIn, (edge x y).mpr ⟨xIn, swapValue_symm ((edge y x).mp hx).2⟩⟩

/-- Cancel the last element from a bijection between two successor sets.
The proof uses a definable transposition and Foundation, and works for
internally finite or nonstandard successor indices alike. -/
theorem successor_bijection_restrict (model : Models E ZF) {n nSucc m mSucc f : M}
    (succN : SuccessorSpec E nSucc n) (succM : SuccessorSpec E mSucc m)
    (finj : Realize E ![f, nSucc, mSucc] (injection 0 1 2))
    (fsurj : Realize E ![f, nSucc, mSucc] (surjection 0 1 2)) :
    ∃ g, Realize E ![g, n, m] (injection 0 1 2) ∧
      Realize E ![g, n, m] (surjection 0 1 2) := by
  have fi := (realize_injection E ![f, nSucc, mSucc] 0 1 2).mp finj
  have fs := (realize_surjection E ![f, nSucc, mSucc] 0 1 2).mp fsurj
  have fm := (realize_mapsTo E ![f, nSucc, mSucc] 0 1 2).mp fi.1
  have nIn : E n nSucc := (succN n).mpr (.inr rfl)
  have mIn : E m mSucc := (succM m).mpr (.inr rfl)
  obtain ⟨last, lastEdge, _⟩ := ((realize_functionOn E ![f, nSucc] 0 1).mp fm.1).2 n nIn
  have lastIn := fm.2 n last nIn lastEdge
  obtain ⟨swap, swapInj, swapSurj, swapEdges⟩ := exists_transposition E model lastIn mIn
  have si := (realize_injection E ![swap, mSucc, mSucc] 0 1 2).mp swapInj
  have ss := (realize_surjection E ![swap, mSucc, mSucc] 0 1 2).mp swapSurj
  have sm := (realize_mapsTo E ![swap, mSucc, mSucc] 0 1 2).mp si.1
  obtain ⟨h, hMap, hEdges⟩ := exists_composition E model fi.1 si.1
  have hm := (realize_mapsTo E ![h, nSucc, mSucc] 0 1 2).mp hMap
  have hInj (x y z : M) (hx : E x nSucc) (hy : E y nSucc)
      (ex : EdgeSpec E h x z) (ey : EdgeSpec E h y z) : x = y := by
    obtain ⟨_, a, fa, sa⟩ := (hEdges x z).mp ex
    obtain ⟨_, b, fb, sb⟩ := (hEdges y z).mp ey
    have equal := si.2 a b z (fm.2 x a hx fa) (fm.2 y b hy fb) sa sb
    exact fi.2 x y a hx hy fa (equal.symm ▸ fb)
  have hSurj (y : M) (hy : E y mSucc) : ∃ x, E x nSucc ∧ EdgeSpec E h x y := by
    obtain ⟨z, hz, sz⟩ := ss.2 y hy
    obtain ⟨x, hx, fx⟩ := fs.2 z hz
    exact ⟨x, hx, (hEdges x y).mpr ⟨hx, z, fx, sz⟩⟩
  have lastToLast : EdgeSpec E h n m := (hEdges n m).mpr
    ⟨nIn, last, lastEdge, (swapEdges last m).mpr ⟨lastIn, .inl ⟨rfl, rfl⟩⟩⟩
  have sub (x : M) (hx : E x n) : E x nSucc := (succN x).mpr (.inl hx)
  obtain ⟨g, graph, edges⟩ := exists_graphRestriction E model hm.1 sub
  have maps : Realize E ![g, n, m] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![g, n, m] 0 1 2).mpr ⟨graph, ?_⟩
    intro x y hx edge
    have hy := hm.2 x y (sub x hx) ((edges x y).mp edge).2
    rcases (succM y).mp hy with old | eq
    · exact old
    · have xEq : x = n := hInj x n m (sub x hx) nIn (eq ▸ ((edges x y).mp edge).2) lastToLast
      exact (mem_irrefl E model n (xEq ▸ hx)).elim
  refine ⟨g, (realize_injection E ![g, n, m] 0 1 2).mpr ⟨maps, ?_⟩,
    (realize_surjection E ![g, n, m] 0 1 2).mpr ⟨maps, ?_⟩⟩
  · intro x y z hx hy ex ey
    exact hInj x y z (sub x hx) (sub y hy) ((edges x z).mp ex).2 ((edges y z).mp ey).2
  · intro y hy
    obtain ⟨x, hx, edge⟩ := hSurj y ((succM y).mpr (.inl hy))
    rcases (succN x).mp hx with old | eq
    · exact ⟨x, old, (edges x y).mpr ⟨old, edge⟩⟩
    · have hnEdge : EdgeSpec E h n y := eq ▸ edge
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![h, nSucc] 0 1).mp hm.1).2 n nIn
      have same := (unique y hnEdge).trans (unique m lastToLast).symm
      exact (mem_irrefl E model m (same ▸ hy)).elim

def finiteBijectionRigid : Formula 2 :=
  .all ((mem 2 0).imp (.all ((injection 3 1 2).imp
    ((surjection 3 1 2).imp (Formula.equal 1 2)))))

theorem realize_finiteBijectionRigid (w n : M) : Realize E ![w, n] finiteBijectionRigid ↔
    ∀ m, E m w → ∀ f, Realize E ![f, n, m] (injection 0 1 2) →
      Realize E ![f, n, m] (surjection 0 1 2) → n = m := by
  change (∀ m, E m w → ∀ f,
    Realize E (Fin.snoc (Fin.snoc ![w, n] m) f) (injection 3 1 2) →
    Realize E (Fin.snoc (Fin.snoc ![w, n] m) f) (surjection 3 1 2) → n = m) ↔ _
  apply forall_congr' fun m => imp_congr_right fun _ => forall_congr' fun f => ?_
  exact imp_congr (injection_normalize E _ 3 1 2)
    (imp_congr (surjection_normalize E _ 3 1 2) Iff.rfl)

attribute [irreducible] finiteBijectionRigid

set_option maxHeartbeats 300000 in
/-- Internal natural ordinals connected by an internal bijection are equal. -/
theorem omega_bijection_eq (model : Models E ZF) {w n m f : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w) (hm : E m w)
    (inj : Realize E ![f, n, m] (injection 0 1 2))
    (surj : Realize E ![f, n, m] (surjection 0 1 2)) : n = m := by
  have envEq (i : M) : (Fin.snoc (![w] : Fin 1 → M) i : Fin 2 → M) = ![w, i] := by
    funext j
    fin_cases j <;> rfl
  have base (z : M) (_ : E z w) (empty : EmptySpec E z) :
      Realize E (Fin.snoc ![w] z) finiteBijectionRigid := by
    rw [envEq]
    apply (realize_finiteBijectionRigid E w z).mpr
    intro target _ map _ onto
    have ontoInfo := (realize_surjection E ![map, z, target] 0 1 2).mp onto
    apply model_extensionality E model
    intro x
    constructor
    · intro hx
      exact (empty x hx).elim
    · intro hx
      obtain ⟨i, hi, _⟩ := ontoInfo.2 x hx
      exact (empty i hi).elim
  have step (before next : M) (_ : E before w) (_ : E next w) (successor : SuccessorSpec E next before)
      (ih : Realize E (Fin.snoc ![w] before) finiteBijectionRigid) :
      Realize E (Fin.snoc ![w] next) finiteBijectionRigid := by
    rw [envEq] at ih ⊢
    apply (realize_finiteBijectionRigid E w next).mpr
    intro target hTarget map injective onto
    rcases omega_zero_or_successor E model omegaSpec hTarget with empty | ⟨pred, predIn, succTarget⟩
    · have nextIn : E before next := (successor before).mpr (.inr rfl)
      have maps := (realize_mapsTo E ![map, next, target] 0 1 2).mp
        ((realize_injection E ![map, next, target] 0 1 2).mp injective).1
      obtain ⟨value, edge, _⟩ := ((realize_functionOn E ![map, next] 0 1).mp maps.1).2 before nextIn
      exact (empty value (maps.2 before value nextIn edge)).elim
    · obtain ⟨restricted, restrictedInj, restrictedSurj⟩ :=
        successor_bijection_restrict E model successor succTarget injective onto
      have predEq := (realize_finiteBijectionRigid E w before).mp ih pred predIn restricted restrictedInj restrictedSurj
      apply model_extensionality E model
      intro x
      exact (successor x).trans ((or_congr (by rw [predEq]) (by rw [predEq])).trans (succTarget x).symm)
  have claim := omega_induction E (n := 1) model omegaSpec finiteBijectionRigid ![w] base step
  have atN := claim n hn
  rw [envEq] at atN
  exact (realize_finiteBijectionRigid E w n).mp atN m hm f inj surj

/-- Reordered internal words have the same internal length. -/
theorem wordReordering_same_length (model : Models E ZF) {w alphabet left right n m f g : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (reordering : WordReordering E w alphabet left right)
    (leftPair : OrderedPairSpec E left n f) (rightPair : OrderedPairSpec E right m g) : n = m := by
  obtain ⟨n', m', f', g', p, hn, hm, leftPair', rightPair', _, _, inj, surj, _⟩ := reordering
  obtain ⟨eqN, _⟩ := orderedPair_injective E leftPair' leftPair
  obtain ⟨eqM, _⟩ := orderedPair_injective E rightPair' rightPair
  subst n'
  subst m'
  exact omega_bijection_eq E model omegaSpec hn hm inj surj









end OAI.PartitionConsistency.InternalFiniteTranspositions

end

/- InternalAlignedReordering · Frederico Cançado, CC BY 4.0. -/
section

/-! Reorderings with aligned final positions restrict to their prefixes. -/

namespace OAI.PartitionConsistency.InternalAlignedReordering

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteTranspositions InternalEnumerationReordering
open InternalWordCodes InternalWordOperations InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

/-- A successor-indexed bijection that fixes the last positions restricts to
a bijection of the predecessor domains with its other edges unchanged. -/
theorem restrict_last_aligned_bijection (model : Models E ZF) {n ns m ms p : M}
    (succN : SuccessorSpec E ns n) (succM : SuccessorSpec E ms m)
    (inj : Realize E ![p, ns, ms] (injection 0 1 2))
    (surj : Realize E ![p, ns, ms] (surjection 0 1 2))
    (lastEdge : EdgeSpec E p n m) :
    ∃ q, Realize E ![q, n, m] (injection 0 1 2) ∧
      Realize E ![q, n, m] (surjection 0 1 2) ∧
      ∀ i j, EdgeSpec E q i j ↔ E i n ∧ EdgeSpec E p i j := by
  have pi := (realize_injection E ![p, ns, ms] 0 1 2).mp inj
  have ps := (realize_surjection E ![p, ns, ms] 0 1 2).mp surj
  have pm := (realize_mapsTo E ![p, ns, ms] 0 1 2).mp pi.1
  have nIn : E n ns := (succN n).mpr (.inr rfl)
  have sub (x : M) (hx : E x n) : E x ns := (succN x).mpr (.inl hx)
  obtain ⟨q, graph, edges⟩ := exists_graphRestriction E model pm.1 sub
  have maps : Realize E ![q, n, m] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![q, n, m] 0 1 2).mpr ⟨graph, ?_⟩
    intro x y hx h
    have py := ((edges x y).mp h).2
    rcases (succM y).mp (pm.2 x y (sub x hx) py) with old | eq
    · exact old
    · have eqX : x = n := pi.2 x n m (sub x hx) nIn (eq ▸ py) lastEdge
      exact (mem_irrefl E model n (eqX ▸ hx)).elim
  refine ⟨q, (realize_injection E ![q, n, m] 0 1 2).mpr ⟨maps, ?_⟩,
    (realize_surjection E ![q, n, m] 0 1 2).mpr ⟨maps, ?_⟩, edges⟩
  · intro x y z hx hy ex ey
    exact pi.2 x y z (sub x hx) (sub y hy) ((edges x z).mp ex).2 ((edges y z).mp ey).2
  · intro y hy
    obtain ⟨x, hx, pxy⟩ := ps.2 y ((succM y).mpr (.inl hy))
    rcases (succN x).mp hx with old | eq
    · exact ⟨x, old, (edges x y).mpr ⟨old, pxy⟩⟩
    · have pny : EdgeSpec E p n y := eq ▸ pxy
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![p, ns] 0 1).mp pm.1).2 n nIn
      have eqY := (unique y pny).trans (unique m lastEdge).symm
      exact (mem_irrefl E model m (eqY ▸ hy)).elim

/-- Appended words whose reindexing matches their last positions have equal
last letters and reordered prefixes. -/
theorem aligned_appends_cancel (model : Models E ZF)
    {w alphabet left right beforeLeft beforeRight a b n ns m ms f g leftGraph rightGraph p : M}
    (hn : E n w) (hm : E m w)
    (leftAppend : Realize E ![beforeLeft, a, left] (wordAppend 0 1 2))
    (rightAppend : Realize E ![beforeRight, b, right] (wordAppend 0 1 2))
    (leftBefore : OrderedPairSpec E beforeLeft n f) (rightBefore : OrderedPairSpec E beforeRight m g)
    (succN : SuccessorSpec E ns n) (succM : SuccessorSpec E ms m)
    (leftPair : OrderedPairSpec E left ns leftGraph) (rightPair : OrderedPairSpec E right ms rightGraph)
    (leftMap : Realize E ![f, n, alphabet] (mapsTo 0 1 2))
    (rightMap : Realize E ![g, m, alphabet] (mapsTo 0 1 2))
    (pinj : Realize E ![p, ns, ms] (injection 0 1 2))
    (psurj : Realize E ![p, ns, ms] (surjection 0 1 2))
    (lastEdge : EdgeSpec E p n m)
    (matching : ∀ i j value, EdgeSpec E p i j → EdgeSpec E leftGraph i value → EdgeSpec E rightGraph j value) :
    a = b ∧ WordReordering E w alphabet beforeLeft beforeRight := by
  obtain ⟨n', f', ns', leftGraph', beforeL, sn, pairL, _, edgesL⟩ :=
    (realize_wordAppend E ![beforeLeft, a, left] 0 1 2).mp leftAppend
  obtain ⟨m', g', ms', rightGraph', beforeR, sm, pairR, _, edgesR⟩ :=
    (realize_wordAppend E ![beforeRight, b, right] 0 1 2).mp rightAppend
  obtain ⟨eqN, eqF⟩ := orderedPair_injective E beforeL leftBefore
  obtain ⟨eqM, eqG⟩ := orderedPair_injective E beforeR rightBefore
  subst n'; subst f'; subst m'; subst g'
  obtain ⟨eqNS, eqLG⟩ := orderedPair_injective E pairL leftPair
  obtain ⟨eqMS, eqRG⟩ := orderedPair_injective E pairR rightPair
  subst ns'; subst leftGraph'; subst ms'; subst rightGraph'
  have leftLast := (edgesL n a).mpr (.inr ⟨rfl, rfl⟩)
  have rightMatch := matching n m a lastEdge leftLast
  have rightLast := (edgesR m a).mp rightMatch
  have same : a = b := rightLast.elim (fun h => (mem_irrefl E model m h.1).elim) And.right
  obtain ⟨q, qinj, qsurj, qEdges⟩ := restrict_last_aligned_bijection E model succN succM pinj psurj lastEdge
  refine ⟨same, n, m, f, g, q, hn, hm, leftBefore, rightBefore, leftMap, rightMap, qinj, qsurj, ?_⟩
  intro i j value eq ef
  have hi := ((qEdges i j).mp eq).1
  have pj := ((qEdges i j).mp eq).2
  have hj : E j m := ((realize_mapsTo E ![q, n, m] 0 1 2).mp
    ((realize_injection E ![q, n, m] 0 1 2).mp qinj).1).2 i j hi eq
  have leftValue := (edgesL i value).mpr (.inl ⟨hi, ef⟩)
  rcases (edgesR j value).mp (matching i j value pj leftValue) with old | last
  · exact old.2
  · exact (mem_irrefl E model m (last.1 ▸ hj)).elim

/-- Any finite-word reindexing can be adjusted so its last position is
fixed, by transposing two positions in the right-hand word. -/
theorem exists_last_aligned_reordering (model : Models E ZF)
    {w alphabet left right ns n f g p : M}
    (hn : E ns w) (succN : SuccessorSpec E ns n)
    (leftPair : OrderedPairSpec E left ns f) (rightPair : OrderedPairSpec E right ns g)
    (leftMap : Realize E ![f, ns, alphabet] (mapsTo 0 1 2))
    (rightMap : Realize E ![g, ns, alphabet] (mapsTo 0 1 2))
    (pinj : Realize E ![p, ns, ns] (injection 0 1 2))
    (psurj : Realize E ![p, ns, ns] (surjection 0 1 2))
    (matching : ∀ i j value, EdgeSpec E p i j → EdgeSpec E f i value → EdgeSpec E g j value) :
    ∃ right' g' q j, E j ns ∧ OrderedPairSpec E right' ns g' ∧
      Realize E ![g', ns, alphabet] (mapsTo 0 1 2) ∧
      Realize E ![q, ns, ns] (injection 0 1 2) ∧
      Realize E ![q, ns, ns] (surjection 0 1 2) ∧ EdgeSpec E q n n ∧
      (∀ i k value, EdgeSpec E q i k → EdgeSpec E f i value → EdgeSpec E g' k value) ∧
      WordReordering E w alphabet left right' ∧ WordReordering E w alphabet right right' ∧
      ∀ i value, EdgeSpec E g' i value ↔ E i ns ∧
        ∃ k, SwapValue j n i k ∧ EdgeSpec E g k value := by
  have pi := (realize_injection E ![p, ns, ns] 0 1 2).mp pinj
  have ps := (realize_surjection E ![p, ns, ns] 0 1 2).mp psurj
  have pm := (realize_mapsTo E ![p, ns, ns] 0 1 2).mp pi.1
  have lastIn : E n ns := (succN n).mpr (.inr rfl)
  obtain ⟨j, pLast, _⟩ := ((realize_functionOn E ![p, ns] 0 1).mp pm.1).2 n lastIn
  have jIn := pm.2 n j lastIn pLast
  obtain ⟨swap, swapInj, swapSurj, swapEdges⟩ := exists_transposition E model jIn lastIn
  have si := (realize_injection E ![swap, ns, ns] 0 1 2).mp swapInj
  have ss := (realize_surjection E ![swap, ns, ns] 0 1 2).mp swapSurj
  have sm := (realize_mapsTo E ![swap, ns, ns] 0 1 2).mp si.1
  obtain ⟨g', g'Map, g'Edges⟩ := exists_composition E model si.1 rightMap
  obtain ⟨q, qMap, qEdges⟩ := exists_composition E model pi.1 si.1
  have qInj : Realize E ![q, ns, ns] (injection 0 1 2) := by
    refine (realize_injection E ![q, ns, ns] 0 1 2).mpr ⟨qMap, ?_⟩
    intro x y z hx hy ex ey
    obtain ⟨_, a, pa, sa⟩ := (qEdges x z).mp ex
    obtain ⟨_, b, pb, sb⟩ := (qEdges y z).mp ey
    have same := si.2 a b z (pm.2 x a hx pa) (pm.2 y b hy pb) sa sb
    exact pi.2 x y a hx hy pa (same.symm ▸ pb)
  have qSurj : Realize E ![q, ns, ns] (surjection 0 1 2) := by
    refine (realize_surjection E ![q, ns, ns] 0 1 2).mpr ⟨qMap, ?_⟩
    intro y hy
    obtain ⟨z, hz, sz⟩ := ss.2 y hy
    obtain ⟨x, hx, px⟩ := ps.2 z hz
    exact ⟨x, hx, (qEdges x y).mpr ⟨hx, z, px, sz⟩⟩
  have qLast : EdgeSpec E q n n := (qEdges n n).mpr
    ⟨lastIn, j, pLast, (swapEdges j n).mpr ⟨jIn, .inl ⟨rfl, rfl⟩⟩⟩
  obtain ⟨right', rightPair'⟩ := orderedPair_exists E model ns g'
  have qMatching (i k value : M) (hq : EdgeSpec E q i k) (hf : EdgeSpec E f i value) : EdgeSpec E g' k value := by
    obtain ⟨_, x, px, sx⟩ := (qEdges i k).mp hq
    have hG := matching i x value px hf
    have xIn := (swapEdges x k).mp sx |>.1
    have kIn := sm.2 x k xIn sx
    have back : EdgeSpec E swap k x := (swapEdges k x).mpr
      ⟨kIn, swapValue_symm ((swapEdges x k).mp sx).2⟩
    exact (g'Edges k value).mpr ⟨kIn, x, back, hG⟩
  have reordering : WordReordering E w alphabet left right' :=
    ⟨ns, ns, f, g', q, hn, hn, leftPair, rightPair', leftMap, g'Map, qInj, qSurj, qMatching⟩
  have swapped : WordReordering E w alphabet right right' := by
    refine ⟨ns, ns, g, g', swap, hn, hn, rightPair, rightPair', rightMap, g'Map, swapInj, swapSurj, ?_⟩
    intro i k value hs hg
    have iIn := (swapEdges i k).mp hs |>.1
    have kIn := sm.2 i k iIn hs
    have back := (swapEdges k i).mpr ⟨kIn, swapValue_symm ((swapEdges i k).mp hs).2⟩
    exact (g'Edges k value).mpr ⟨kIn, i, back, hg⟩
  refine ⟨right', g', q, j, jIn, rightPair', g'Map, qInj, qSurj, qLast, qMatching, reordering, swapped, ?_⟩
  intro i value
  rw [g'Edges i value]
  constructor
  · rintro ⟨hi, k, swapEdge, edge⟩
    exact ⟨hi, k, ((swapEdges i k).mp swapEdge).2, edge⟩
  · rintro ⟨hi, k, swapValue, edge⟩
    exact ⟨hi, k, (swapEdges i k).mpr ⟨hi, swapValue⟩, edge⟩






end OAI.PartitionConsistency.InternalAlignedReordering

end

/- InternalWordFoldLaws · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Computation laws for internal word folds

The run on a word extended by one letter restricts to the run on the
original word. The last transition of the longer run is the fold step.
-/

namespace OAI.PartitionConsistency.InternalWordFoldLaws

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold

variable {M : Type*} (E : M → M → Prop)

theorem wordFold_empty_value {w alphabet op states initial code result n word : M}
    (hn : EmptySpec E n) (hPair : OrderedPairSpec E code n word)
    (hFold : WordFold E w alphabet op states initial code result) : result = initial := by
  obtain ⟨len, f, trace, run, pair, edgeResult⟩ := hFold
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair pair
  obtain ⟨len, f, k, _, pair, _, hRun⟩ := run
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair pair
  have hnK := (hRun.1 n).mpr (.inr rfl)
  have hMap := (realize_mapsTo E ![trace, k, states] 0 1 2).mp hRun.2.1
  obtain ⟨x, _, unique⟩ := ((realize_functionOn E ![trace, k] 0 1).mp hMap.1).2 n hnK
  exact (unique result edgeResult).trans (unique initial (hRun.2.2.1 n hn)).symm

/-- Appending a letter makes the fold advance by exactly one operation edge. -/
theorem wordFold_append_value (model : Models E ZF)
    {w alphabet product op states initial before letter after x y : M}
    (hOmega : Realize E ![w] (omega 0))
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2))
    (hInitial : E initial states)
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (hBefore : WordFold E w alphabet op states initial before x)
    (hAfter : WordFold E w alphabet op states initial after y) :
    StepValue E op x letter y := by
  obtain ⟨n, f, k, g, pairBefore, next, pairAfter, _, wordEdges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp hAppend
  obtain ⟨n', f', trace, run, pair, hX⟩ := hBefore
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairBefore pair
  obtain ⟨n', f', d, hn, pair, hWord, hRun⟩ := run
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairBefore pair
  obtain rfl := successor_unique E model next hRun.1
  obtain ⟨k', g', later, future, pair, hY⟩ := hAfter
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairAfter pair
  obtain ⟨k', g', l, _, pair, _, hLater⟩ := future
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairAfter pair
  have sub (i : M) (hi : E i k) : E i l := (hLater.1 i).mpr (.inl hi)
  have largerMap := (realize_mapsTo E ![later, l, states] 0 1 2).mp hLater.2.1
  have priorMap := (realize_mapsTo E ![trace, k, states] 0 1 2).mp hRun.2.1
  obtain ⟨restricted, hPrefix, prefixEdges⟩ := exists_graphRestriction E model largerMap.1 sub
  have prefixMap : Realize E ![restricted, k, states] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![restricted, k, states] 0 1 2).mpr ⟨hPrefix, fun i a hi he =>
      largerMap.2 i a (sub i hi) ((prefixEdges i a).mp he).2⟩
  have prefixRun : RunOn E op states initial n f k restricted := by
    refine ⟨next, prefixMap, ?_, ?_⟩
    · intro zero hz
      have hzK := edge_mem_domain E priorMap.1 (hRun.2.2.1 zero hz)
      exact (prefixEdges zero initial).mpr ⟨hzK, hLater.2.2.1 zero hz⟩
    · intro i j a b c hi hj ha hb hc
      exact hLater.2.2.2 i j a b c ((next i).mpr (.inl hi)) hj ((prefixEdges i a).mp ha).2
        ((wordEdges i b).mpr (.inl ⟨hi, hb⟩)) ((prefixEdges j c).mp hc).2
  have hCode : Realize E ![w, alphabet, before] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, before] 0 1 2).mpr ⟨n, hn, f, hWord, pairBefore⟩
  obtain ⟨canonical, _, unique⟩ := existsUnique_wordRun E model hOmega cart maps hInitial hCode
  have eq : trace = restricted :=
    (unique trace ⟨n, f, k, hn, pairBefore, hWord, hRun⟩).trans
      (unique restricted ⟨n, f, k, hn, pairBefore, hWord, prefixRun⟩).symm
  have hXLater := ((prefixEdges n x).mp (eq ▸ hX)).2
  exact hLater.2.2.2 n k x letter y ((next n).mpr (.inr rfl)) next hXLater
    ((wordEdges n letter).mpr (.inr ⟨rfl, rfl⟩)) hY



end OAI.PartitionConsistency.InternalWordFoldLaws

end

/- InternalWordReduction · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal signed-word reduction

The cancellation transition removes the last letter of the current word if
its supplied inverse is the incoming letter. Otherwise the transition
appends the incoming letter. The transition and the reduction run are
first-order and internal to an arbitrary membership model of ZF.
-/

namespace OAI.PartitionConsistency.InternalWordReduction

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalSetOperations InternalWordCodes InternalWordOperations
open InternalWordInduction InternalWordFold InternalWordConcatenation
open InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)

private theorem not_mem_cycle (model : Models E ZF) {x y : M} (hxy : E x y) (hyx : E y x) : False := by
  obtain ⟨p, hp⟩ := unorderedPair_exists E model x y
  have hx := (hp x).mpr (.inl rfl)
  have hy := (hp y).mpr (.inr rfl)
  obtain ⟨m, hm, hMin⟩ := foundation_minimal E model ⟨x, hx⟩
  exact ((hp m).mp hm).elim
    (fun eq => hMin y hy (eq.symm ▸ hyx)) (fun eq => hMin x hx (eq.symm ▸ hxy))

private theorem successor_injective (model : Models E ZF) {n n' k : M}
    (h : SuccessorSpec E k n) (h' : SuccessorSpec E k n') : n = n' := by
  rcases (h' n).mp ((h n).mpr (.inr rfl)) with hm | eq
  · rcases (h n').mp ((h' n').mpr (.inr rfl)) with hm' | eq
    · exact (not_mem_cycle E model hm hm').elim
    · exact eq.symm
  · exact eq

/-- A word has at most one decomposition as an internal word followed by one letter. -/
theorem last_append_unique (model : Models E ZF) {w alphabet old before before' letter letter' : M}
    (hBefore : Realize E ![w, alphabet, before] (wordCode 0 1 2))
    (hBefore' : Realize E ![w, alphabet, before'] (wordCode 0 1 2))
    (hAppend : Realize E ![before, letter, old] (wordAppend 0 1 2))
    (hAppend' : Realize E ![before', letter', old] (wordAppend 0 1 2)) :
    before = before' ∧ letter = letter' := by
  obtain ⟨n, f, k, g, hPair, hNext, hOld, _, edges⟩ :=
    (realize_wordAppend E ![before, letter, old] 0 1 2).mp hAppend
  obtain ⟨n', f', k', g', hPair', hNext', hOld', _, edges'⟩ :=
    (realize_wordAppend E ![before', letter', old] 0 1 2).mp hAppend'
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hOld hOld'
  obtain rfl := successor_injective E model hNext hNext'
  have hLast := (edges n letter).mpr (.inr ⟨rfl, rfl⟩)
  have letterEq : letter = letter' :=
    ((edges' n letter).mp hLast).elim (fun h => (mem_irrefl E model n h.1).elim) And.right
  obtain ⟨m, _, graph, hMap, hCode⟩ := (realize_wordCode E ![w, alphabet, before] 0 1 2).mp hBefore
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hCode
  obtain ⟨m', _, graph', hMap', hCode'⟩ := (realize_wordCode E ![w, alphabet, before'] 0 1 2).mp hBefore'
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair' hCode'
  have fOn := ((realize_mapsTo E ![f, n, alphabet] 0 1 2).mp hMap).1
  have fOn' := ((realize_mapsTo E ![f', n, alphabet] 0 1 2).mp hMap').1
  have graphEq : f = f' := functionGraph_ext E model fOn fOn' fun i a => by
    constructor
    · intro he
      have hi := edge_mem_domain E fOn he
      have hg := (edges i a).mpr (.inl ⟨hi, he⟩)
      exact ((edges' i a).mp hg).elim And.right (fun h => (mem_irrefl E model n (h.1 ▸ hi)).elim)
    · intro he
      have hi := edge_mem_domain E fOn' he
      have hg := (edges' i a).mpr (.inl ⟨hi, he⟩)
      exact ((edges i a).mp hg).elim And.right (fun h => (mem_irrefl E model n (h.1 ▸ hi)).elim)
  exact ⟨orderedPair_unique E model hPair (graphEq.symm ▸ hPair'), letterEq⟩

/-- Cancelling at the end of a word leaves its prefix before the last letter. -/
def CancelAt (words alphabet inverse old letter before : M) : Prop :=
  E before words ∧ ∃ last, E last alphabet ∧
    Realize E ![before, last, old] (wordAppend 0 1 2) ∧ EdgeSpec E inverse last letter

def cancelAt {n : ℕ} (words alphabet inverse old letter before : Fin n) : Formula n :=
  rename ![words, alphabet, inverse, old, letter, before]
    ((Formula.mem 5 0).conj (.ex ((Formula.mem 6 1).conj ((wordAppend 5 6 3).conj (edge 2 6 4)))) : Formula 6)

theorem realize_cancelAt {n : ℕ} (v : Fin n → M) (words alphabet inverse old letter before : Fin n) :
    Realize E v (cancelAt words alphabet inverse old letter before) ↔
      CancelAt E (v words) (v alphabet) (v inverse) (v old) (v letter) (v before) := by
  simp [cancelAt, CancelAt, Realize, realize_wordAppend, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

def CancellationStep (words alphabet inverse old letter result : M) : Prop :=
  E result words ∧ (CancelAt E words alphabet inverse old letter result ∨
    ((¬ ∃ before, CancelAt E words alphabet inverse old letter before) ∧
      Realize E ![old, letter, result] (wordAppend 0 1 2)))

def cancellationStep {n : ℕ} (words alphabet inverse old letter result : Fin n) : Formula n :=
  let existsCancel : Formula 6 := .ex (cancelAt 0 1 2 3 4 6)
  rename ![words, alphabet, inverse, old, letter, result]
    ((Formula.mem 5 0).conj ((cancelAt 0 1 2 3 4 5).disj (existsCancel.neg.conj (wordAppend 3 4 5))))

theorem realize_cancellationStep {n : ℕ} (v : Fin n → M) (words alphabet inverse old letter result : Fin n) :
    Realize E v (cancellationStep words alphabet inverse old letter result) ↔
      CancellationStep E (v words) (v alphabet) (v inverse) (v old) (v letter) (v result) := by
  simp [cancellationStep, CancellationStep, Realize, realize_cancelAt, realize_wordAppend,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- One step of signed-word reduction is total and single-valued on the internal words. -/
theorem existsUnique_cancellationStep (model : Models E ZF) {w alphabet words inverse old letter : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hOld : E old words) (hLetter : E letter alphabet) :
    ∃! result, CancellationStep E words alphabet inverse old letter result := by
  classical
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  by_cases possible : ∃ before, CancelAt E words alphabet inverse old letter before
  · obtain ⟨before, hBefore, last, hLast, hAppend, hInv⟩ := possible
    have hCancel : CancelAt E words alphabet inverse old letter before :=
      ⟨hBefore, last, hLast, hAppend, hInv⟩
    refine ⟨before, ⟨hBefore, .inl hCancel⟩, ?_⟩
    rintro other ⟨_, hOther | ⟨hNone, _⟩⟩
    · obtain ⟨hMember, last', _, hAppend', _⟩ := hOther
      exact (last_append_unique E model ((codes other).mp hMember) ((codes before).mp hBefore) hAppend' hAppend).1
    · exact (hNone ⟨before, hCancel⟩).elim
  · have hCode := (codes old).mp hOld
    obtain ⟨n, f, k, g, c, hSource, _, _, hk, _, hTarget, hMaps, hc, hEdges⟩ :=
      append_wordCode E model hOmega hCode hLetter
    have hAppend : Realize E ![old, letter, c] (wordAppend 0 1 2) :=
      (realize_wordAppend E ![old, letter, c] 0 1 2).mpr
        ⟨n, f, k, g, hSource, hk, hTarget, ((realize_mapsTo E ![g, k, alphabet] 0 1 2).mp hMaps).1, hEdges⟩
    refine ⟨c, ⟨(codes c).mpr hc, .inr ⟨possible, hAppend⟩⟩, ?_⟩
    rintro other ⟨_, hOther | ⟨_, hAppend'⟩⟩
    · exact (possible ⟨other, hOther⟩).elim
    · obtain ⟨output, _, unique⟩ := existsUnique_wordAppend E model hOmega hCode hLetter
      exact (unique other hAppend').trans (unique c hAppend).symm

def ReductionTransition (words alphabet inverse pair result : M) : Prop :=
  ∃ old letter, OrderedPairSpec E pair old letter ∧
    CancellationStep E words alphabet inverse old letter result

def reductionTransition {n : ℕ} (words alphabet inverse pair result : Fin n) : Formula n :=
  rename ![words, alphabet, inverse, pair, result]
    (.ex (.ex ((orderedPair 3 5 6).conj (cancellationStep 0 1 2 5 6 4))) : Formula 5)

theorem realize_reductionTransition {n : ℕ} (v : Fin n → M) (words alphabet inverse pair result : Fin n) :
    Realize E v (reductionTransition words alphabet inverse pair result) ↔
      ReductionTransition E (v words) (v alphabet) (v inverse) (v pair) (v result) := by
  simp [reductionTransition, ReductionTransition, Realize, realize_orderedPair, realize_cancellationStep,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def ReductionGraph (words alphabet inverse product op : M) : Prop :=
  Realize E ![product, words, alphabet] (cartesian 0 1 2) ∧
    Realize E ![op, product, words] (mapsTo 0 1 2) ∧
    ∀ pair result, EdgeSpec E op pair result ↔ E pair product ∧ ReductionTransition E words alphabet inverse pair result

def reductionGraph {n : ℕ} (words alphabet inverse product op : Fin n) : Formula n :=
  let exactEdges : Formula 5 := .all (.all ((edge 4 5 6).iff
    ((Formula.mem 5 3).conj (reductionTransition 0 1 2 5 6))))
  rename ![words, alphabet, inverse, product, op] ((cartesian 3 0 1).conj ((mapsTo 4 3 0).conj exactEdges))

theorem realize_reductionGraph {n : ℕ} (v : Fin n → M) (words alphabet inverse product op : Fin n) :
    Realize E v (reductionGraph words alphabet inverse product op) ↔
      ReductionGraph E (v words) (v alphabet) (v inverse) (v product) (v op) := by
  simp [reductionGraph, ReductionGraph, Realize, realize_cartesian, realize_mapsTo, realize_edge,
    realize_reductionTransition, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]
  simp only [iff_def, and_imp, imp_true_iff]

theorem reductionGraph_exists (model : Models E ZF) {w alphabet words inverse : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    ∃ product op, ReductionGraph E words alphabet inverse product op := by
  obtain ⟨product, hProduct⟩ := exists_cartesian E model words alphabet
  have cart := (realize_cartesian E ![product, words, alphabet] 0 1 2).mp hProduct
  let p : Formula 5 := reductionTransition 0 1 2 3 4
  let params : Fin 3 → M := ![words, alphabet, inverse]
  have cal (pair result : M) :
      Realize E (Fin.snoc (Fin.snoc params pair) result) p ↔
        ReductionTransition E words alphabet inverse pair result := by
    simp [p, params, realize_reductionTransition]
  obtain ⟨op, on, graph⟩ := exists_functionGraph E model p params product (by
    intro pair hPair
    obtain ⟨old, letter, hOld, hLetter, ordered⟩ := (cart pair).mp hPair
    obtain ⟨result, transition, unique⟩ := existsUnique_cancellationStep (inverse := inverse)
      E model hOmega hWords hOld hLetter
    refine ⟨result, (cal pair result).mpr ⟨old, letter, ordered, transition⟩, ?_⟩
    intro other hOther
    obtain ⟨old', letter', ordered', step⟩ := (cal pair other).mp hOther
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered'
    exact unique other step)
  have graphEdges (pair result : M) : EdgeSpec E op pair result ↔
      E pair product ∧ ReductionTransition E words alphabet inverse pair result :=
    ((realize_edge E ![op, pair, result] 0 1 2).symm.trans (graph pair result)).trans
      (and_congr_right fun _ => cal pair result)
  refine ⟨product, op, hProduct, (realize_mapsTo E ![op, product, words] 0 1 2).mpr ⟨on, ?_⟩, graphEdges⟩
  intro pair result _ hEdge
  obtain ⟨_, _, _, _, hStep⟩ := (graphEdges pair result).mp hEdge
  exact hStep.1

theorem reductionGraph_unique (model : Models E ZF) {words alphabet inverse product op product' op' : M}
    (h : ReductionGraph E words alphabet inverse product op)
    (h' : ReductionGraph E words alphabet inverse product' op') :
    product = product' ∧ op = op' := by
  have cart := (realize_cartesian E ![product, words, alphabet] 0 1 2).mp h.1
  have cart' := (realize_cartesian E ![product', words, alphabet] 0 1 2).mp h'.1
  have eq : product = product' := model_extensionality E model (fun p => (cart p).trans (cart' p).symm)
  subst product'
  exact ⟨rfl, functionGraph_ext E model
    ((realize_mapsTo E ![op, product, words] 0 1 2).mp h.2.1).1
    ((realize_mapsTo E ![op', product, words] 0 1 2).mp h'.2.1).1
    (fun pair result => (h.2.2 pair result).trans (h'.2.2 pair result).symm)⟩

def EmptyWord (w alphabet code : M) : Prop :=
  ∃ n f, E n w ∧ EmptySpec E n ∧ OrderedPairSpec E code n f ∧
    Realize E ![f, n, alphabet] (mapsTo 0 1 2)

def emptyWord {n : ℕ} (w alphabet code : Fin n) : Formula n :=
  rename ![w, alphabet, code] (.ex (.ex ((Formula.mem 3 0).conj
    ((empty 3).conj ((orderedPair 2 3 4).conj (mapsTo 4 3 1))))) : Formula 3)

theorem realize_emptyWord {n : ℕ} (v : Fin n → M) (w alphabet code : Fin n) :
    Realize E v (emptyWord w alphabet code) ↔ EmptyWord E (v w) (v alphabet) (v code) := by
  simp [emptyWord, EmptyWord, Realize, realize_empty, realize_orderedPair, realize_mapsTo,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

theorem emptyWord_is_wordCode {w alphabet code : M} (he : EmptyWord E w alphabet code) :
    Realize E ![w, alphabet, code] (wordCode 0 1 2) := by
  obtain ⟨n, f, hn, _, hPair, hGraph⟩ := he
  exact (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨n, hn, f, hGraph, hPair⟩

theorem existsUnique_emptyWord (model : Models E ZF) {w alphabet : M}
    (hOmega : Realize E ![w] (omega 0)) : ∃! code, EmptyWord E w alphabet code := by
  obtain ⟨n, hn, hEmpty⟩ := ((realize_omega E ![w] 0).mp hOmega).1.1
  obtain ⟨f, hf⟩ := model emptySet IsZFAxiom.emptySet
  have hEmptyGraph := (realize_empty E ![f] 0).mp hf
  have hOn : Realize E ![f, n] (functionOn 0 1) :=
    (realize_functionOn E ![f, n] 0 1).mpr
      ⟨fun pair hp => (hEmptyGraph pair hp).elim, fun i hi => (hEmpty i hi).elim⟩
  have hMap : Realize E ![f, n, alphabet] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![f, n, alphabet] 0 1 2).mpr ⟨hOn, fun i _ hi _ => (hEmpty i hi).elim⟩
  obtain ⟨code, hPair⟩ := orderedPair_exists E model n f
  refine ⟨code, ⟨n, f, hn, hEmpty, hPair, hMap⟩, ?_⟩
  rintro other ⟨n', f', _, hEmpty', hPair', hMap'⟩
  have eq : n = n' := model_extensionality E model fun x => ⟨fun h => (hEmpty x h).elim, fun h => (hEmpty' x h).elim⟩
  subst n'
  have fOn' := ((realize_mapsTo E ![f', n, alphabet] 0 1 2).mp hMap').1
  have fEq := functionGraph_ext E model hOn fOn' fun i _ =>
    ⟨fun he => (hEmpty i (edge_mem_domain E hOn he)).elim,
      fun he => (hEmpty i (edge_mem_domain E fOn' he)).elim⟩
  exact orderedPair_unique E model (fEq.symm ▸ hPair') hPair

def WordReduction (w alphabet words inverse code result : M) : Prop :=
  ∃ zero product op, EmptyWord E w alphabet zero ∧ ReductionGraph E words alphabet inverse product op ∧
    WordFold E w alphabet op words zero code result

def wordReduction {n : ℕ} (w alphabet words inverse code result : Fin n) : Formula n :=
  rename ![w, alphabet, words, inverse, code, result]
    (.ex (.ex (.ex ((emptyWord 0 1 6).conj ((reductionGraph 2 1 3 7 8).conj
      (wordFold 0 1 8 2 6 4 5))))) : Formula 6)

theorem realize_wordReduction {n : ℕ} (v : Fin n → M) (w alphabet words inverse code result : Fin n) :
    Realize E v (wordReduction w alphabet words inverse code result) ↔
      WordReduction E (v w) (v alphabet) (v words) (v inverse) (v code) (v result) := by
  simp [wordReduction, WordReduction, Realize, realize_emptyWord, realize_reductionGraph, realize_wordFold,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Scanning an internal signed word from the empty word gives a unique cancellation result. -/
theorem existsUnique_wordReduction (model : Models E ZF) {w alphabet words inverse code : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hCode : E code words) :
    ∃! result, E result words ∧ Realize E ![w, alphabet, words, inverse, code, result] (wordReduction 0 1 2 3 4 5) := by
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  obtain ⟨zero, hZero, zeroUnique⟩ := existsUnique_emptyWord (alphabet := alphabet) E model hOmega
  have hInitial := (codes zero).mpr (emptyWord_is_wordCode E hZero)
  obtain ⟨product, op, hGraph⟩ := reductionGraph_exists (inverse := inverse) E model hOmega hWords
  obtain ⟨result, ⟨hr, hFold⟩, unique⟩ :=
    existsUnique_wordFold E model hOmega hGraph.1 hGraph.2.1 hInitial ((codes code).mp hCode)
  refine ⟨result, ⟨hr, (realize_wordReduction E ![w, alphabet, words, inverse, code, result] 0 1 2 3 4 5).mpr
    ⟨zero, product, op, hZero, hGraph, (realize_wordFold E ![w, alphabet, op, words, zero, code, result] 0 1 2 3 4 5 6).mp hFold⟩⟩, ?_⟩
  rintro other ⟨ho, hOther⟩
  obtain ⟨zero', product', op', hZero', hGraph', hFold'⟩ :=
    (realize_wordReduction E ![w, alphabet, words, inverse, code, other] 0 1 2 3 4 5).mp hOther
  have eq := zeroUnique zero' hZero'
  subst zero'
  obtain ⟨rfl, rfl⟩ := reductionGraph_unique E model hGraph hGraph'
  exact unique other ⟨ho,
    (realize_wordFold E ![w, alphabet, op, words, zero, code, other] 0 1 2 3 4 5 6).mpr hFold'⟩




end OAI.PartitionConsistency.InternalWordReduction

end

/- InternalWordMonoid · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The monoid laws of internal word concatenation

Concatenation follows the append recurrence of the internal fold. The two
identity laws and associativity hold for the model's own finite words, by
induction on internal word codes.
-/

namespace OAI.PartitionConsistency.InternalWordMonoid

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold
open InternalWordFoldLaws InternalWordConcatenation InternalWordReduction

variable {M : Type*} (E : M → M → Prop)

theorem wordFold_mem {w alphabet op states initial code result : M}
    (h : WordFold E w alphabet op states initial code result) : E result states := by
  obtain ⟨n, graph, trace, existsRun, pair, edge⟩ := h
  obtain ⟨m, letters, domain, _, otherPair, _, run⟩ := existsRun
  obtain ⟨sameLength, sameGraph⟩ := orderedPair_injective E otherPair pair
  subst m
  subst letters
  exact ((realize_mapsTo E ![trace, domain, states] 0 1 2).mp run.2.1).2 n result
    ((run.1 n).mpr (.inr rfl)) edge

theorem wordConcatenation_mem {w alphabet words left right result : M}
    (h : WordConcatenation E w alphabet words left right result) : E result words := by
  obtain ⟨_, _, _, fold⟩ := h
  exact wordFold_mem E fold

theorem existsUnique_concatenation (model : Models E ZF) {w alphabet words left right : M}
    (hW : Realize E ![w] (omega 0)) (codes : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hl : E left words) (hr : E right words) : ∃! result, WordConcatenation E w alphabet words left right result := by
  obtain ⟨result, ⟨_, spec⟩, unique⟩ := existsUnique_wordConcatenation E model hW codes hl hr
  have atResult (r : M) := realize_wordConcatenation E ![w, alphabet, words, left, right, r] 0 1 2 3 4 5
  exact ⟨result, (atResult result).mp spec, fun s h =>
    unique s ⟨wordConcatenation_mem E h, (atResult s).mpr h⟩⟩

theorem exists_append_in_wordSet (model : Models E ZF) {w alphabet words code letter : M}
    (hW : Realize E ![w] (omega 0)) (codes : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hc : E code words) (ha : E letter alphabet) : ∃ result, E result words ∧
      Realize E ![code, letter, result] (wordAppend 0 1 2) := by
  have inWords := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp codes
  obtain ⟨n, f, k, g, result, pair, _, _, next, _, pair', maps, member, edges⟩ :=
    append_wordCode E model hW ((inWords code).mp hc) ha
  exact ⟨result, (inWords result).mpr member, (realize_wordAppend E ![code, letter, result] 0 1 2).mpr
    ⟨n, f, k, g, pair, next, pair', ((realize_mapsTo E ![g, k, alphabet] 0 1 2).mp maps).1, edges⟩⟩

theorem append_mem_wordSet (model : Models E ZF) {w alphabet words code letter result : M}
    (hW : Realize E ![w] (omega 0)) (codes : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hc : E code words) (ha : E letter alphabet) (h : Realize E ![code, letter, result] (wordAppend 0 1 2)) :
    E result words := by
  obtain ⟨expected, he, hExpected⟩ := exists_append_in_wordSet E model hW codes hc ha
  have hCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp codes code).mp hc
  obtain ⟨_, _, unique⟩ := existsUnique_wordAppend E model hW hCode ha
  have same := (unique expected hExpected).trans (unique result h).symm
  exact same ▸ he

theorem wordConcatenation_append_step (model : Models E ZF) {w alphabet words left before letter after x y : M}
    (hW : Realize E ![w] (omega 0)) (hLeft : E left words)
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (hBefore : WordConcatenation E w alphabet words left before x)
    (hAfter : WordConcatenation E w alphabet words left after y) :
    Realize E ![x, letter, y] (wordAppend 0 1 2) := by
  obtain ⟨p, op, graph, fold⟩ := hBefore
  obtain ⟨p', op', graph', fold'⟩ := hAfter
  obtain ⟨rfl, rfl⟩ := appendingGraph_unique E model graph graph'
  obtain ⟨pair, hPair, edge⟩ := wordFold_append_value E model hW graph.1 graph.2.1 hLeft hAppend fold fold'
  obtain ⟨u, a, pair', append⟩ := ((graph.2.2 pair y).mp edge).2
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' hPair
  exact append

theorem wordConcatenation_append (model : Models E ZF) {w alphabet words left before letter after x y : M}
    (hW : Realize E ![w] (omega 0)) (codes : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hLeft : E left words) (hBefore : E before words) (hLetter : E letter alphabet)
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (hConcat : WordConcatenation E w alphabet words left before x)
    (hExpected : Realize E ![x, letter, y] (wordAppend 0 1 2)) :
    WordConcatenation E w alphabet words left after y := by
  have hAfter := append_mem_wordSet E model hW codes hBefore hLetter hAppend
  obtain ⟨v, concat, _⟩ := existsUnique_concatenation E model hW codes hLeft hAfter
  have next := wordConcatenation_append_step E model hW hLeft hAppend hConcat concat
  have code := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp codes x).mp
    (wordConcatenation_mem E hConcat)
  obtain ⟨_, _, unique⟩ := existsUnique_wordAppend E model hW code hLetter
  exact ((unique v next).trans (unique y hExpected).symm) ▸ concat

theorem wordConcatenation_empty_right_value {w alphabet words left zero y : M}
    (hZero : EmptyWord E w alphabet zero) (h : WordConcatenation E w alphabet words left zero y) : y = left := by
  obtain ⟨n, f, _, hN, pair, _⟩ := hZero
  obtain ⟨_, _, _, fold⟩ := h
  exact wordFold_empty_value E hN pair fold

theorem wordConcatenation_empty_right (model : Models E ZF) {w alphabet words left zero : M}
    (hW : Realize E ![w] (omega 0)) (codes : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hLeft : E left words) (hZero : EmptyWord E w alphabet zero) :
    WordConcatenation E w alphabet words left zero left := by
  have hz := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp codes zero).mpr (emptyWord_is_wordCode E hZero)
  obtain ⟨v, concat, _⟩ := existsUnique_concatenation E model hW codes hLeft hz
  exact (wordConcatenation_empty_right_value E hZero concat) ▸ concat

theorem wordConcatenation_empty_left (model : Models E ZF) {w alphabet words zero right : M}
    (hW : Realize E ![w] (omega 0)) (codes : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hZero : EmptyWord E w alphabet zero) (hRight : E right words) :
    WordConcatenation E w alphabet words zero right right := by
  let p : Formula 5 := (Formula.mem 4 2).conj (wordConcatenation 0 1 2 3 4 4)
  let v : Fin 4 → M := ![w, alphabet, words, zero]
  have spec (t : M) : Realize E (Fin.snoc v t) p ↔
      E t words ∧ WordConcatenation E w alphabet words zero t t := by
    simp only [p, v, Realize, realize_wordConcatenation]
    rfl
  have members := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp codes
  have hz := (members zero).mpr (emptyWord_is_wordCode E hZero)
  have all := word_induction E model hW p v (by
    intro n code f hn empty pair maps
    apply (spec code).mpr
    obtain ⟨expected, uniqueWord, unique⟩ := existsUnique_emptyWord (alphabet := alphabet) E model hW
    have eq : code = zero := (unique code ⟨n, f, hn, empty, pair, maps⟩).trans (unique zero hZero).symm
    subst code
    exact ⟨hz, wordConcatenation_empty_right E model hW codes hz hZero⟩) (by
    intro before letter code ha append ih
    obtain ⟨hb, prev⟩ := (spec before).mp ih
    exact (spec code).mpr ⟨append_mem_wordSet E model hW codes hb ha append,
      wordConcatenation_append E model hW codes hz hb ha append prev append⟩)
  exact ((spec right).mp (all right ((members right).mp hRight))).2

/-- Internal concatenation is associative. Both bracketings are expressed by
actual word codes and the existing first-order concatenation relation. -/
theorem wordConcatenation_assoc (model : Models E ZF) {w alphabet words u v uv t x y z : M}
    (hW : Realize E ![w] (omega 0)) (codes : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hu : E u words) (hv : E v words) (ht : E t words)
    (first : WordConcatenation E w alphabet words u v uv)
    (left : WordConcatenation E w alphabet words uv t x)
    (right : WordConcatenation E w alphabet words v t y)
    (outer : WordConcatenation E w alphabet words u y z) : x = z := by
  let body : Formula 10 := (wordConcatenation 0 1 2 5 6 7).imp
    ((wordConcatenation 0 1 2 4 6 8).imp ((wordConcatenation 0 1 2 3 8 9).imp (Formula.equal 7 9)))
  let p : Formula 7 := (Formula.mem 6 2).conj (.all (.all (.all body)))
  let env : Fin 6 → M := ![w, alphabet, words, u, v, uv]
  have spec (r : M) : Realize E (Fin.snoc env r) p ↔ E r words ∧
      ∀ x y z, WordConcatenation E w alphabet words uv r x → WordConcatenation E w alphabet words v r y →
        WordConcatenation E w alphabet words u y z → x = z := by
    simp only [p, body, env, Realize, realize_wordConcatenation]
    rfl
  have inWords := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp codes
  have huv := wordConcatenation_mem E first
  have all := word_induction E model hW p env (by
    intro n code f hn empty pair maps
    apply (spec code).mpr
    have hEmpty : EmptyWord E w alphabet code := ⟨n, f, hn, empty, pair, maps⟩
    refine ⟨(inWords code).mpr (emptyWord_is_wordCode E hEmpty), ?_⟩
    intro x y z hLeft hRight hOuter
    have yEq := wordConcatenation_empty_right_value E hEmpty hRight
    subst y
    obtain ⟨r, _, unique⟩ := existsUnique_concatenation E model hW codes hu hv
    have zEq := (unique z hOuter).trans (unique uv first).symm
    exact (wordConcatenation_empty_right_value E hEmpty hLeft).trans zEq.symm) (by
    intro before letter after hLetter hAppend ih
    apply (spec after).mpr
    obtain ⟨hBefore, compare⟩ := (spec before).mp ih
    refine ⟨append_mem_wordSet E model hW codes hBefore hLetter hAppend, ?_⟩
    intro x y z hLeft hRight hOuter
    obtain ⟨x', priorLeft, _⟩ := existsUnique_concatenation E model hW codes huv hBefore
    obtain ⟨y', priorRight, _⟩ := existsUnique_concatenation E model hW codes hv hBefore
    have hy' := wordConcatenation_mem E priorRight
    obtain ⟨z', priorOuter, _⟩ := existsUnique_concatenation E model hW codes hu hy'
    have same := compare x' y' z' priorLeft priorRight priorOuter
    subst z'
    have xStep := wordConcatenation_append_step E model hW huv hAppend priorLeft hLeft
    have yStep := wordConcatenation_append_step E model hW hv hAppend priorRight hRight
    have zStep := wordConcatenation_append_step E model hW hu yStep priorOuter hOuter
    have code := (inWords x').mp (wordConcatenation_mem E priorLeft)
    obtain ⟨_, _, unique⟩ := existsUnique_wordAppend E model hW code hLetter
    exact (unique x xStep).trans (unique z zStep).symm)
  exact ((spec t).mp (all t ((inWords t).mp ht))).2 x y z left right outer

end OAI.PartitionConsistency.InternalWordMonoid

end

/- InternalReducedWords · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Reduced internal words

An internal word is reduced if successive positions never carry inverse
letters. The cancellation transition preserves this property and the
first-order word induction applies it to the entire reduction run.
-/

namespace OAI.PartitionConsistency.InternalReducedWords

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalOrdinalBounds InternalOrdinalOrder InternalOmegaBounds
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold
open InternalWordFoldLaws InternalWordReduction

variable {M : Type*} (E : M → M → Prop)

def AdjacentReduced (inverse len graph : M) : Prop :=
  ∀ i j a b, E i len → E j len → SuccessorSpec E j i →
    EdgeSpec E graph i a → EdgeSpec E graph j b → ¬ EdgeSpec E inverse a b

def adjacentReduced {n : ℕ} (inverse len graph : Fin n) : Formula n :=
  let bad : Formula 7 := (Formula.mem 3 1).conj ((Formula.mem 4 1).conj ((successor 4 3).conj
    ((edge 2 3 5).conj ((edge 2 4 6).conj (edge 0 5 6)))))
  rename ![inverse, len, graph] (.all (.all (.all (.all bad.neg))) : Formula 3)

theorem realize_adjacentReduced {n : ℕ} (v : Fin n → M) (inverse len graph : Fin n) :
    Realize E v (adjacentReduced inverse len graph) ↔ AdjacentReduced E (v inverse) (v len) (v graph) := by
  simp [adjacentReduced, AdjacentReduced, Realize, realize_successor, realize_edge,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def WordReduced (w alphabet inverse code : M) : Prop :=
  ∃ len graph, E len w ∧ OrderedPairSpec E code len graph ∧
    Realize E ![graph, len, alphabet] (mapsTo 0 1 2) ∧ AdjacentReduced E inverse len graph

def wordReduced {n : ℕ} (w alphabet inverse code : Fin n) : Formula n :=
  rename ![w, alphabet, inverse, code] (.ex (.ex ((Formula.mem 4 0).conj
    ((orderedPair 3 4 5).conj ((mapsTo 5 4 1).conj (adjacentReduced 2 4 5))))) : Formula 4)

theorem realize_wordReduced {n : ℕ} (v : Fin n → M) (w alphabet inverse code : Fin n) :
    Realize E v (wordReduced w alphabet inverse code) ↔ WordReduced E (v w) (v alphabet) (v inverse) (v code) := by
  simp [wordReduced, WordReduced, Realize, realize_orderedPair, realize_mapsTo, realize_adjacentReduced,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

theorem emptyWord_reduced {w alphabet inverse code : M} (h : EmptyWord E w alphabet code) :
    WordReduced E w alphabet inverse code := by
  obtain ⟨n, f, hn, empty, pair, maps⟩ := h
  exact ⟨n, f, hn, pair, maps, fun i _ _ _ hi => (empty i hi).elim⟩

theorem wordReduced_code {w alphabet inverse code : M} (h : WordReduced E w alphabet inverse code) :
    Realize E ![w, alphabet, code] (wordCode 0 1 2) := by
  obtain ⟨n, f, hn, pair, maps, _⟩ := h
  exact (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨n, hn, f, maps, pair⟩

/-- Removing a last letter preserves reducedness. -/
theorem wordReduced_of_append {w alphabet inverse before letter after : M}
    (hBefore : Realize E ![w, alphabet, before] (wordCode 0 1 2))
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (hAfter : WordReduced E w alphabet inverse after) : WordReduced E w alphabet inverse before := by
  obtain ⟨n, f, k, g, hPair, next, afterPair, _, edges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp hAppend
  obtain ⟨k', g', _, afterPair', _, reduced⟩ := hAfter
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E afterPair afterPair'
  obtain ⟨n', hn, f', maps, hPair'⟩ := (realize_wordCode E ![w, alphabet, before] 0 1 2).mp hBefore
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hPair'
  exact ⟨n, f, hn, hPair, maps, fun i j a b hi hj hSucc ha hb =>
    reduced i j a b ((next i).mpr (.inl hi)) ((next j).mpr (.inl hj)) hSucc
      ((edges i a).mpr (.inl ⟨hi, ha⟩)) ((edges j b).mpr (.inl ⟨hj, hb⟩))⟩

/-- The only new adjacent pair made by append is the pair tested by the pop branch. -/
theorem wordReduced_append_of_no_cancel (model : Models E ZF) {w alphabet words inverse before letter after : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hBefore : WordReduced E w alphabet inverse before) (hAfter : E after words)
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (hNone : ¬ ∃ earlier, CancelAt E words alphabet inverse before letter earlier) :
    WordReduced E w alphabet inverse after := by
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  obtain ⟨n, f, hn, beforePair, beforeMap, prevReduced⟩ := hBefore
  obtain ⟨k, hk, g, afterMap, afterPair⟩ := (realize_wordCode E ![w, alphabet, after] 0 1 2).mp ((codes after).mp hAfter)
  obtain ⟨n', f', k', g', beforePair', next, afterPair', _, edges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp hAppend
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E beforePair beforePair'
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E afterPair afterPair'
  have ordW := omega_is_ordinal E model hOmega
  have ordN := ordinal_of_mem E model ordW hn
  have oldEdge (i a : M) (hi : E i n) (he : EdgeSpec E g i a) : EdgeSpec E f i a :=
    ((edges i a).mp he).elim And.right (fun hb => (mem_irrefl E model n (hb.1 ▸ hi)).elim)
  refine ⟨k, g, hk, afterPair, afterMap, ?_⟩
  intro i j a b _ hj hSucc ha hb hInv
  rcases (next j).mp hj with hjN | eq
  · have hiN := ordinal_transitive E ordN hjN ((hSucc i).mpr (.inr rfl))
    exact prevReduced i j a b hiN hjN hSucc (oldEdge i a hiN ha) (oldEdge j b hjN hb) hInv
  · subst j
    have hiN := (hSucc i).mpr (.inr rfl)
    have hbEq : b = letter := ((edges n b).mp hb).elim
      (fun old => (mem_irrefl E model n old.1).elim) And.right
    obtain ⟨earlier, earlierGraph, last, earlierPair, earlierMap, hLast, earlierAppend⟩ :=
      decompose_successor_word E model hSucc beforePair beforeMap
    obtain ⟨u, uGraph, v, vGraph, hU, _, hV, _, earlierEdges⟩ :=
      (realize_wordAppend E ![earlier, last, before] 0 1 2).mp earlierAppend
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E earlierPair hU
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E beforePair hV
    have hLastEq : a = last := ((earlierEdges i a).mp (oldEdge i a hiN ha)).elim
      (fun old => (mem_irrefl E model i old.1).elim) And.right
    have hiW := ordinal_transitive E ordW hn hiN
    have hEarlier : E earlier words := (codes earlier).mpr
      ((realize_wordCode E ![w, alphabet, earlier] 0 1 2).mpr ⟨i, hiW, earlierGraph, earlierMap, earlierPair⟩)
    exact hNone ⟨earlier, hEarlier, last, hLast, earlierAppend, hLastEq ▸ hbEq ▸ hInv⟩

theorem cancellationStep_preserves_reduced (model : Models E ZF) {w alphabet words inverse before letter after : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hBefore : WordReduced E w alphabet inverse before)
    (hStep : CancellationStep E words alphabet inverse before letter after) : WordReduced E w alphabet inverse after := by
  obtain ⟨hAfter, step⟩ := hStep
  rcases step with ⟨_, last, _, hAppend, _⟩ | ⟨hNone, hAppend⟩
  · have hCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords after).mp hAfter
    exact wordReduced_of_append E hCode hAppend hBefore
  · exact wordReduced_append_of_no_cancel E model hOmega hWords hBefore hAfter hAppend hNone

/-- The reduction of an extended word is obtained by one cancellation step. -/
theorem wordReduction_append_step (model : Models E ZF)
    {w alphabet words inverse before letter after x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2))
    (hBefore : WordReduction E w alphabet words inverse before x)
    (hAfter : WordReduction E w alphabet words inverse after y) :
    CancellationStep E words alphabet inverse x letter y := by
  obtain ⟨zero, product, op, hZero, hGraph, hBeforeFold⟩ := hBefore
  obtain ⟨zero', product', op', hZero', hGraph', hAfterFold⟩ := hAfter
  obtain ⟨canonical, _, unique⟩ := existsUnique_emptyWord (alphabet := alphabet) E model hOmega
  have zeroEq : zero = zero' := (unique zero hZero).trans (unique zero' hZero').symm
  subst zero'
  obtain ⟨rfl, rfl⟩ := reductionGraph_unique E model hGraph hGraph'
  have hInitial := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords zero).mpr
    (emptyWord_is_wordCode E hZero)
  obtain ⟨pair, hPair, hEdge⟩ := wordFold_append_value E model hOmega hGraph.1 hGraph.2.1 hInitial
    hAppend hBeforeFold hAfterFold
  obtain ⟨old, a, hPair', step⟩ := ((hGraph.2.2 pair y).mp hEdge).2
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hPair'
  exact step

private theorem append_mem (model : Models E ZF) {w alphabet words before letter after : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hBefore : E before words) (hLetter : E letter alphabet)
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2)) : E after words := by
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  have beforeCode := (codes before).mp hBefore
  obtain ⟨n, f, k, g, c, hSource, _, _, hk, _, hTarget, hMaps, hc, hEdges⟩ :=
    append_wordCode E model hOmega beforeCode hLetter
  have hCanonical : Realize E ![before, letter, c] (wordAppend 0 1 2) :=
    (realize_wordAppend E ![before, letter, c] 0 1 2).mpr
      ⟨n, f, k, g, hSource, hk, hTarget, ((realize_mapsTo E ![g, k, alphabet] 0 1 2).mp hMaps).1, hEdges⟩
  obtain ⟨v, _, unique⟩ := existsUnique_wordAppend E model hOmega beforeCode hLetter
  have eq : c = after := (unique c hCanonical).trans (unique after hAppend).symm
  exact eq ▸ (codes c).mpr hc

/-- Every result of the internal cancellation fold has no adjacent inverse letters. -/
theorem wordReduction_output_reduced (model : Models E ZF) {w alphabet words inverse code result : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hCode : E code words) (hReduction : WordReduction E w alphabet words inverse code result) :
    WordReduced E w alphabet inverse result := by
  let p : Formula 5 := (Formula.mem 4 2).conj (.all ((wordReduction 0 1 2 3 4 5).imp (wordReduced 0 1 3 5)))
  let params : Fin 4 → M := ![w, alphabet, words, inverse]
  have cal (c : M) : Realize E (Fin.snoc params c) p ↔
      E c words ∧ ∀ r, WordReduction E w alphabet words inverse c r → WordReduced E w alphabet inverse r := by
    simp [p, params, Realize, realize_wordReduction, realize_wordReduced, Fin.snoc, Fin.castPred, Fin.castLT]
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  have hAll := word_induction E model hOmega p params (by
    intro n c f hn hEmpty hPair hMap
    apply (cal c).mpr
    refine ⟨(codes c).mpr ((realize_wordCode E ![w, alphabet, c] 0 1 2).mpr ⟨n, hn, f, hMap, hPair⟩), ?_⟩
    rintro r ⟨zero, product, op, hz, hGraph, hFold⟩
    have eq : r = zero := wordFold_empty_value E hEmpty hPair hFold
    exact eq.symm ▸ emptyWord_reduced E hz) (by
    intro before letter after hLetter hAppend ih
    obtain ⟨hBefore, previousReduced⟩ := (cal before).mp ih
    apply (cal after).mpr
    refine ⟨append_mem E model hOmega hWords hBefore hLetter hAppend, ?_⟩
    intro r hAfter
    obtain ⟨previous, ⟨_, hPrev⟩, _⟩ := existsUnique_wordReduction (inverse := inverse) E model hOmega hWords hBefore
    have previousReduction :=
      (realize_wordReduction E ![w, alphabet, words, inverse, before, previous] 0 1 2 3 4 5).mp hPrev
    exact cancellationStep_preserves_reduced E model hOmega hWords (previousReduced previous previousReduction)
      (wordReduction_append_step E model hOmega hWords hAppend previousReduction hAfter))
  exact ((cal code).mp (hAll code ((codes code).mp hCode))).2 result hReduction




end OAI.PartitionConsistency.InternalReducedWords

end

/- InternalReductionInvariance · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Inverse-pair cancellation on internal word codes

On a reduced word, the two cancellation transitions for a letter and its
inverse restore the starting word. The word-fold computation law therefore
identifies the reduction of a word with that of its extension by an
inverse pair.
-/

namespace OAI.PartitionConsistency.InternalReductionInvariance

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices
open InternalWordCodes InternalWordOperations InternalWordReduction InternalReducedWords

variable {M : Type*} (E : M → M → Prop)

theorem no_cancel_of_reduced_append {w alphabet words inverse before letter after : M}
    (hAfter : WordReduced E w alphabet inverse after)
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2)) :
    ¬ ∃ earlier, CancelAt E words alphabet inverse before letter earlier := by
  rintro ⟨earlier, _, last, _, hEarlier, hInverse⟩
  obtain ⟨n, f, k, g, beforePair, next, afterPair, _, edges⟩ :=
    (realize_wordAppend E ![before, letter, after] 0 1 2).mp hAppend
  obtain ⟨i, older, n', f', _, prev, beforePair', _, prevEdges⟩ :=
    (realize_wordAppend E ![earlier, last, before] 0 1 2).mp hEarlier
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E beforePair beforePair'
  obtain ⟨k', g', _, afterPair', _, adj⟩ := hAfter
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E afterPair afterPair'
  have hi := (prev i).mpr (.inr rfl)
  have hLast := (prevEdges i last).mpr (.inr ⟨rfl, rfl⟩)
  exact adj i n last letter ((next i).mpr (.inl hi)) ((next n).mpr (.inr rfl)) prev
    ((edges i last).mpr (.inl ⟨hi, hLast⟩)) ((edges n letter).mpr (.inr ⟨rfl, rfl⟩)) hInverse

/-- Processing a letter and its inverse restores any reduced stack. -/
theorem cancellationStep_inverse_pair (model : Models E ZF)
    {w alphabet words inverse before a b middle after : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ x y, EdgeSpec E inverse x y → EdgeSpec E inverse y x)
    (ha : E a alphabet) (hb : E b alphabet) (hab : EdgeSpec E inverse a b)
    (hReduced : WordReduced E w alphabet inverse before)
    (hFirst : CancellationStep E words alphabet inverse before a middle)
    (hSecond : CancellationStep E words alphabet inverse middle b after) : after = before := by
  have hBefore := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords before).mpr
    (wordReduced_code E hReduced)
  obtain ⟨hMiddle, step⟩ := hFirst
  obtain ⟨result, _, unique⟩ := existsUnique_cancellationStep (inverse := inverse)
    E model hOmega hWords hMiddle hb
  have returns : CancellationStep E words alphabet inverse middle b before := by
    rcases step with ⟨_, last, _, hAppend, hInv⟩ | ⟨_, hAppend⟩
    · have total := ((realize_functionOn E ![inverse, alphabet] 0 1).mp
        ((realize_mapsTo E ![inverse, alphabet, alphabet] 0 1 2).mp hMap).1).2
      obtain ⟨c, _, hUnique⟩ := total a ha
      have eq : last = b := (hUnique last (hSymm last a hInv)).trans (hUnique b hab).symm
      subst last
      exact ⟨hBefore, .inr ⟨no_cancel_of_reduced_append E hReduced hAppend, hAppend⟩⟩
    · exact ⟨hBefore, .inl ⟨hBefore, a, ha, hAppend, hab⟩⟩
  exact (unique after hSecond).trans (unique before returns).symm

/-- An appended inverse pair leaves the whole-word reduction unchanged. -/
theorem wordReduction_delete_terminal_inverse_pair (model : Models E ZF)
    {w alphabet words inverse before a b middle after x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l)
    (ha : E a alphabet) (hb : E b alphabet) (hab : EdgeSpec E inverse a b)
    (hBefore : E before words) (hMiddle : E middle words)
    (firstAppend : Realize E ![before, a, middle] (wordAppend 0 1 2))
    (secondAppend : Realize E ![middle, b, after] (wordAppend 0 1 2))
    (hX : WordReduction E w alphabet words inverse before x)
    (hY : WordReduction E w alphabet words inverse after y) : y = x := by
  obtain ⟨z, ⟨_, hz⟩, _⟩ := existsUnique_wordReduction (inverse := inverse) E model hOmega hWords hMiddle
  have middleReduction :=
    (realize_wordReduction E ![w, alphabet, words, inverse, middle, z] 0 1 2 3 4 5).mp hz
  have step₁ := wordReduction_append_step E model hOmega hWords firstAppend hX middleReduction
  have step₂ := wordReduction_append_step E model hOmega hWords secondAppend middleReduction hY
  exact cancellationStep_inverse_pair E model hOmega hWords hMap hSymm ha hb hab
    (wordReduction_output_reduced E model hOmega hWords hBefore hX) step₁ step₂



end OAI.PartitionConsistency.InternalReductionInvariance

end

/- InternalReducedProduct · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The internal product of reduced words

Separation gives the reduced-word set. Its operation is concatenation
followed by internal reduction, collected as a function graph by Replacement.
Reduced words are fixed by the reduction.
-/

namespace OAI.PartitionConsistency.InternalReducedProduct

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalSetOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFoldLaws
open InternalWordConcatenation InternalWordReduction InternalReducedWords InternalReductionInvariance
open InternalWordMonoid

variable {M : Type*} (E : M → M → Prop)

theorem wordReduction_fixes_reduced (model : Models E ZF) {w alphabet words inverse code result : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (reduced : WordReduced E w alphabet inverse code) (normalized : WordReduction E w alphabet words inverse code result) :
    result = code := by
  let p : Formula 5 := (Formula.mem 4 2).conj ((wordReduced 0 1 3 4).imp
    (.all ((wordReduction 0 1 2 3 4 5).imp (Formula.equal 5 4))))
  let env : Fin 4 → M := ![w, alphabet, words, inverse]
  have meaning (c : M) : Realize E (Fin.snoc env c) p ↔ E c words ∧
      (WordReduced E w alphabet inverse c → ∀ r, WordReduction E w alphabet words inverse c r → r = c) := by
    simp only [p, env, Realize, realize_wordReduced, realize_wordReduction]
    rfl
  have codeSet := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  have all := word_induction E model hW p env (by
    intro n c f hn empty pair maps
    apply (meaning c).mpr
    have hCode := (realize_wordCode E ![w, alphabet, c] 0 1 2).mpr ⟨n, hn, f, maps, pair⟩
    refine ⟨(codeSet c).mpr hCode, fun _ out normalization => ?_⟩
    obtain ⟨zero, _, _, hz, _, fold⟩ := normalization
    have rel := wordFold_empty_value E empty pair fold
    obtain ⟨expected, _, unique⟩ := existsUnique_emptyWord (alphabet := alphabet) E model hW
    have eq := (unique zero hz).trans (unique c ⟨n, f, hn, empty, pair, maps⟩).symm
    exact rel.trans eq) (by
    intro before letter after hLetter append ih
    obtain ⟨hBefore, fixed⟩ := (meaning before).mp ih
    have hAfter := append_mem_wordSet E model hW hWords hBefore hLetter append
    refine (meaning after).mpr ⟨hAfter, fun red out hOut => ?_⟩
    have beforeReduced := wordReduced_of_append E ((codeSet before).mp hBefore) append red
    obtain ⟨previous, ⟨_, hPrevious⟩, _⟩ := existsUnique_wordReduction (inverse := inverse) E model hW hWords hBefore
    have prev := (realize_wordReduction E ![w, alphabet, words, inverse, before, previous] 0 1 2 3 4 5).mp hPrevious
    have eq := fixed beforeReduced previous prev
    subst previous
    have cancels := wordReduction_append_step E model hW hWords append prev hOut
    obtain ⟨x, _, unique⟩ := existsUnique_cancellationStep (inverse := inverse) E model hW hWords hBefore hLetter
    have expected : CancellationStep E words alphabet inverse before letter after :=
      ⟨hAfter, .inr ⟨no_cancel_of_reduced_append E red append, append⟩⟩
    exact (unique out cancels).trans (unique after expected).symm)
  exact ((meaning code).mp (all code (wordReduced_code E reduced))).2 reduced result normalized

theorem exists_reducedWordSet (model : Models E ZF) {w alphabet words inverse : M}
    (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    ∃ reduced, ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x := by
  let φ : Formula 4 := wordReduced 0 1 2 3
  obtain ⟨R, hR⟩ := (realize_separation E φ).mp (model _ (IsZFAxiom.separation φ)) ![w, alphabet, inverse] words
  refine ⟨R, fun x => ?_⟩
  have meaning : Realize E (Fin.snoc ![w, alphabet, inverse] x) φ ↔ WordReduced E w alphabet inverse x :=
    realize_wordReduced E (Fin.snoc ![w, alphabet, inverse] x) 0 1 2 3
  have reducedInWords (hx : WordReduced E w alphabet inverse x) : E x words :=
    ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords x).mpr (wordReduced_code E hx)
  exact (hR x).trans ⟨fun h => meaning.mp h.2, fun h => ⟨reducedInWords h, meaning.mpr h⟩⟩

def ReducedProduct (w alphabet words inverse left right value : M) : Prop :=
  ∃ raw, WordConcatenation E w alphabet words left right raw ∧ WordReduction E w alphabet words inverse raw value

def reducedProduct {n : ℕ} (w alphabet words inverse left right value : Fin n) : Formula n :=
  rename ![w, alphabet, words, inverse, left, right, value]
    (.ex ((wordConcatenation 0 1 2 4 5 7).conj (wordReduction 0 1 2 3 7 6)) : Formula 7)

theorem realize_reducedProduct {n : ℕ} (v : Fin n → M) (w alphabet words inverse left right value : Fin n) :
    Realize E v (reducedProduct w alphabet words inverse left right value) ↔
      ReducedProduct E (v w) (v alphabet) (v words) (v inverse) (v left) (v right) (v value) := by
  simp [reducedProduct, ReducedProduct, Realize, realize_wordReduction, realize_wordConcatenation,
    Function.comp_def, Fin.snoc, Fin.castLT]

theorem existsUnique_reducedProduct (model : Models E ZF) {w alphabet words inverse left right : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hl : E left words) (hr : E right words) : ∃! y, WordReduced E w alphabet inverse y ∧
      ReducedProduct E w alphabet words inverse left right y := by
  obtain ⟨raw, concat, cUnique⟩ := existsUnique_concatenation E model hW hWords hl hr
  have rawIn := wordConcatenation_mem E concat
  obtain ⟨value, ⟨_, red⟩, rUnique⟩ := existsUnique_wordReduction (inverse := inverse) E model hW hWords rawIn
  have redAt (x : M) := realize_wordReduction E ![w, alphabet, words, inverse, raw, x] 0 1 2 3 4 5
  have hRed := (redAt value).mp red
  refine ⟨value, ⟨wordReduction_output_reduced E model hW hWords rawIn hRed, raw, concat, hRed⟩, ?_⟩
  rintro other ⟨hReduced, raw', conc', red'⟩
  have same := cUnique raw' conc'
  subst raw'
  exact rUnique other ⟨((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords other).mpr
    (wordReduced_code E hReduced), (redAt other).mpr red'⟩

def reducedProductAtPair {n : ℕ} (w alphabet words inverse pair result : Fin n) : Formula n :=
  rename ![w, alphabet, words, inverse, pair, result]
    (.ex (.ex ((orderedPair 4 6 7).conj (reducedProduct 0 1 2 3 6 7 5))) : Formula 6)

theorem realize_reducedProductAtPair {n : ℕ} (v : Fin n → M)
    (w alphabet words inverse pair result : Fin n) :
    Realize E v (reducedProductAtPair w alphabet words inverse pair result) ↔
      ∃ left right, OrderedPairSpec E (v pair) left right ∧
        ReducedProduct E (v w) (v alphabet) (v words) (v inverse) left right (v result) := by
  simp [reducedProductAtPair, Realize, realize_orderedPair, realize_reducedProduct,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- A multiplication graph on the actual model set of reduced words. -/
theorem exists_reducedProductGraph (model : Models E ZF) {w alphabet words inverse : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    ∃ reduced product op,
      (∀ x, E x reduced ↔ WordReduced E w alphabet inverse x) ∧
      Realize E ![product, reduced, reduced] (cartesian 0 1 2) ∧
      Realize E ![op, product, reduced] (mapsTo 0 1 2) ∧
      ∀ pair left right result, OrderedPairSpec E pair left right →
        (EdgeSpec E op pair result ↔ E left reduced ∧ E right reduced ∧
          ReducedProduct E w alphabet words inverse left right result) := by
  obtain ⟨reduced, members⟩ := exists_reducedWordSet (inverse := inverse) E model hWords
  obtain ⟨product, hProduct⟩ := exists_cartesian E model reduced reduced
  have cart := (realize_cartesian E ![product, reduced, reduced] 0 1 2).mp hProduct
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  have inWords (x : M) (hx : E x reduced) : E x words :=
    (codes x).mpr (wordReduced_code E ((members x).mp hx))
  let p : Formula 6 := reducedProductAtPair 0 1 2 3 4 5
  let env : Fin 4 → M := ![w, alphabet, words, inverse]
  have meaning (pair result : M) : Realize E (Fin.snoc (Fin.snoc env pair) result) p ↔
      ∃ left right, OrderedPairSpec E pair left right ∧
        ReducedProduct E w alphabet words inverse left right result :=
    realize_reducedProductAtPair E (Fin.snoc (Fin.snoc env pair) result) 0 1 2 3 4 5
  have output (x y r : M) (h : ReducedProduct E w alphabet words inverse x y r) :
      WordReduced E w alphabet inverse r := by
    obtain ⟨raw, concat, normalize⟩ := h
    exact wordReduction_output_reduced E model hW hWords (wordConcatenation_mem E concat) normalize
  obtain ⟨op, func, graph⟩ := exists_functionGraph E model p env product (by
    intro pair hp
    obtain ⟨left, right, hl, hr, ordered⟩ := (cart pair).mp hp
    obtain ⟨r, ⟨_, hrp⟩, unique⟩ := existsUnique_reducedProduct (inverse := inverse) E model hW hWords
      (inWords left hl) (inWords right hr)
    refine ⟨r, (meaning pair r).mpr ⟨left, right, ordered, hrp⟩, ?_⟩
    intro other hOther
    obtain ⟨left', right', ordered', value⟩ := (meaning pair other).mp hOther
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered'
    exact unique other ⟨output left right other value, value⟩)
  have edges (pair result : M) : EdgeSpec E op pair result ↔ E pair product ∧
      ∃ left right, OrderedPairSpec E pair left right ∧
        ReducedProduct E w alphabet words inverse left right result :=
    ((realize_edge E ![op, pair, result] 0 1 2).symm.trans (graph pair result)).trans
      (and_congr_right fun _ => meaning pair result)
  refine ⟨reduced, product, op, members, hProduct, ?_, ?_⟩
  · apply (realize_mapsTo E ![op, product, reduced] 0 1 2).mpr
    refine ⟨func, fun pair result hp edge => ?_⟩
    obtain ⟨left, right, _, _, ordered⟩ := (cart pair).mp hp
    obtain ⟨_, left', right', ordered', value⟩ := (edges pair result).mp edge
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered'
    exact (members result).mpr (output left right result value)
  · intro pair left right result ordered
    constructor
    · rintro edge
      obtain ⟨hp, l, r, ordered', value⟩ := (edges pair result).mp edge
      obtain ⟨x, y, hx, hy, ordered''⟩ := (cart pair).mp hp
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered'
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered''
      exact ⟨hx, hy, value⟩
    · rintro ⟨hl, hr, value⟩
      exact (edges pair result).mpr ⟨(cart pair).mpr ⟨left, right, hl, hr, ordered⟩,
        left, right, ordered, value⟩

theorem reducedProduct_empty (model : Models E ZF) {w alphabet words inverse zero x : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hZero : EmptyWord E w alphabet zero) (hx : WordReduced E w alphabet inverse x) :
    ReducedProduct E w alphabet words inverse zero x x ∧
      ReducedProduct E w alphabet words inverse x zero x := by
  have hm := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords x).mpr (wordReduced_code E hx)
  obtain ⟨r, ⟨_, h⟩, _⟩ := existsUnique_wordReduction (inverse := inverse) E model hW hWords hm
  have hRed : WordReduction E w alphabet words inverse x r :=
    (realize_wordReduction E ![w, alphabet, words, inverse, x, r] 0 1 2 3 4 5).mp h
  have eq : r = x := wordReduction_fixes_reduced E model hW hWords hx hRed
  rw [eq] at hRed
  exact ⟨⟨x, wordConcatenation_empty_left E model hW hWords hZero hm, hRed⟩,
    x, wordConcatenation_empty_right E model hW hWords hm hZero, hRed⟩

end OAI.PartitionConsistency.InternalReducedProduct

end

/- InternalRewriteCongruence · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The internal word rewrite congruence

Equality of reductions is the least first-order equivalence on words closed
under appending a common letter and deleting a terminal inverse pair. The
reverse inclusion follows by internal word induction: every word rewrites
to its reduction.
-/

namespace OAI.PartitionConsistency.InternalRewriteCongruence

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold
open InternalWordConcatenation InternalWordReduction InternalReducedWords InternalWordFoldLaws
open InternalReductionInvariance

variable {M : Type*} (E : M → M → Prop)

theorem wordAppend_mem (model : Models E ZF) {w alphabet words before letter after : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hBefore : E before words) (hLetter : E letter alphabet)
    (hAppend : Realize E ![before, letter, after] (wordAppend 0 1 2)) : E after words := by
  obtain ⟨product, op, hOp⟩ := appendingGraph_exists E model hOmega hWords
  obtain ⟨pair, hPair⟩ := orderedPair_exists E model before letter
  have hp := ((realize_cartesian E ![product, words, alphabet] 0 1 2).mp hOp.1 pair).mpr
    ⟨before, letter, hBefore, hLetter, hPair⟩
  have he := (hOp.2.2 pair after).mpr ⟨hp, before, letter, hPair, hAppend⟩
  exact ((realize_mapsTo E ![op, product, words] 0 1 2).mp hOp.2.1).2 pair after hp he

theorem exists_wordAppend (model : Models E ZF) {w alphabet words before letter : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hBefore : E before words) (hLetter : E letter alphabet) :
    ∃ after, E after words ∧ Realize E ![before, letter, after] (wordAppend 0 1 2) := by
  have hCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords before).mp hBefore
  obtain ⟨after, append, _⟩ := existsUnique_wordAppend E model hOmega hCode hLetter
  exact ⟨after, wordAppend_mem E model hOmega hWords hBefore hLetter append, append⟩

theorem wordReduction_result_mem {w alphabet words inverse code result : M}
    (h : WordReduction E w alphabet words inverse code result) : E result words := by
  obtain ⟨zero, product, op, hZero, hGraph, len, f, trace, run, hPair, he⟩ := h
  obtain ⟨n, graph, k, _, pair, _, hRun⟩ := run
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair pair
  have hIndex := (hRun.1 len).mpr (.inr rfl)
  exact ((realize_mapsTo E ![trace, k, words] 0 1 2).mp hRun.2.1).2 len result hIndex he

theorem exists_wordReduction (model : Models E ZF) {w alphabet words inverse code : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hCode : E code words) :
    ∃ result, E result words ∧ WordReduction E w alphabet words inverse code result := by
  obtain ⟨r, ⟨hr, h⟩, _⟩ := existsUnique_wordReduction (inverse := inverse) E model hOmega hWords hCode
  exact ⟨r, hr, (realize_wordReduction E ![w, alphabet, words, inverse, code, r] 0 1 2 3 4 5).mp h⟩

theorem wordReduction_functional (model : Models E ZF) {w alphabet words inverse code x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hCode : E code words)
    (hx : WordReduction E w alphabet words inverse code x)
    (hy : WordReduction E w alphabet words inverse code y) : x = y := by
  obtain ⟨r, _, unique⟩ := existsUnique_wordReduction (inverse := inverse) E model hOmega hWords hCode
  have eq (result : M) (hResult : WordReduction E w alphabet words inverse code result) : result = r :=
    unique result ⟨wordReduction_result_mem E hResult,
      (realize_wordReduction E ![w, alphabet, words, inverse, code, result] 0 1 2 3 4 5).mpr hResult⟩
  exact (eq x hx).trans (eq y hy).symm

def ReductionEqual (w alphabet words inverse x y : M) : Prop :=
  E x words ∧ E y words ∧ ∃ r, WordReduction E w alphabet words inverse x r ∧ WordReduction E w alphabet words inverse y r

def reductionEqual {n : ℕ} (w alphabet words inverse x y : Fin n) : Formula n :=
  rename ![w, alphabet, words, inverse, x, y] ((Formula.mem 4 2).conj ((Formula.mem 5 2).conj
    (.ex ((wordReduction 0 1 2 3 4 6).conj (wordReduction 0 1 2 3 5 6)))) : Formula 6)

theorem realize_reductionEqual {n : ℕ} (v : Fin n → M) (w alphabet words inverse x y : Fin n) :
    Realize E v (reductionEqual w alphabet words inverse x y) ↔
      ReductionEqual E (v w) (v alphabet) (v words) (v inverse) (v x) (v y) := by
  simp [reductionEqual, ReductionEqual, Realize, realize_wordReduction, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

theorem reductionEqual_refl (model : Models E ZF) {w alphabet words inverse x : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hx : E x words) : ReductionEqual E w alphabet words inverse x x := by
  obtain ⟨r, _, h⟩ := exists_wordReduction (inverse := inverse) E model hOmega hWords hx
  exact ⟨hx, hx, r, h, h⟩

theorem ReductionEqual.symm {w alphabet words inverse x y : M}
    (h : ReductionEqual E w alphabet words inverse x y) : ReductionEqual E w alphabet words inverse y x := by
  obtain ⟨hx, hy, r, hrx, hry⟩ := h
  exact ⟨hy, hx, r, hry, hrx⟩

theorem reductionEqual_trans (model : Models E ZF) {w alphabet words inverse x y z : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hxy : ReductionEqual E w alphabet words inverse x y) (hyz : ReductionEqual E w alphabet words inverse y z) :
    ReductionEqual E w alphabet words inverse x z := by
  obtain ⟨hx, hy, r, hxr, hyr⟩ := hxy
  obtain ⟨_, hz, s, hys, hzs⟩ := hyz
  have eq := wordReduction_functional E model hOmega hWords hy hyr hys
  exact ⟨hx, hz, r, hxr, eq.symm ▸ hzs⟩

theorem reductionEqual_append (model : Models E ZF) {w alphabet words inverse x y a u v : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (ha : E a alphabet) (hX : Realize E ![x, a, u] (wordAppend 0 1 2))
    (hY : Realize E ![y, a, v] (wordAppend 0 1 2))
    (h : ReductionEqual E w alphabet words inverse x y) : ReductionEqual E w alphabet words inverse u v := by
  obtain ⟨hx, hy, r, hrx, hry⟩ := h
  have hu := wordAppend_mem E model hOmega hWords hx ha hX
  have hv := wordAppend_mem E model hOmega hWords hy ha hY
  obtain ⟨s, _, hs⟩ := exists_wordReduction (inverse := inverse) E model hOmega hWords hu
  obtain ⟨t, _, ht⟩ := exists_wordReduction (inverse := inverse) E model hOmega hWords hv
  have stepX := wordReduction_append_step E model hOmega hWords hX hrx hs
  have stepY := wordReduction_append_step E model hOmega hWords hY hry ht
  obtain ⟨result, _, unique⟩ := existsUnique_cancellationStep (inverse := inverse)
    E model hOmega hWords (wordReduction_result_mem E hrx) ha
  have eq := (unique s stepX).trans (unique t stepY).symm
  exact ⟨hu, hv, s, hs, eq.symm ▸ ht⟩

theorem reductionEqual_inverse_pair (model : Models E ZF) {w alphabet words inverse x a b y z : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l)
    (hx : E x words) (ha : E a alphabet) (hb : E b alphabet) (hab : EdgeSpec E inverse a b)
    (hy : Realize E ![x, a, y] (wordAppend 0 1 2)) (hz : Realize E ![y, b, z] (wordAppend 0 1 2)) :
    ReductionEqual E w alphabet words inverse x z := by
  have hY := wordAppend_mem E model hOmega hWords hx ha hy
  have hZ := wordAppend_mem E model hOmega hWords hY hb hz
  obtain ⟨r, _, hr⟩ := exists_wordReduction (inverse := inverse) E model hOmega hWords hx
  obtain ⟨s, _, hs⟩ := exists_wordReduction (inverse := inverse) E model hOmega hWords hZ
  have eq := wordReduction_delete_terminal_inverse_pair E model hOmega hWords hInv hSymm ha hb hab hx hY hy hz hr hs
  exact ⟨hx, hZ, r, hr, eq ▸ hs⟩

/-- Equivalence on the word domain with the generators and right-append closure of cancellation. -/
structure RewriteClosed (words alphabet inverse : M) (rel : M → M → Prop) : Prop where
  refl : ∀ {x}, E x words → rel x x
  symm : ∀ {x y}, rel x y → rel y x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  append : ∀ {x y a u v}, E x words → E y words → E a alphabet →
    Realize E ![x, a, u] (wordAppend 0 1 2) → Realize E ![y, a, v] (wordAppend 0 1 2) →
    rel x y → rel u v
  inversePair : ∀ {x a b y z}, E x words → E a alphabet → E b alphabet → EdgeSpec E inverse a b →
    Realize E ![x, a, y] (wordAppend 0 1 2) → Realize E ![y, b, z] (wordAppend 0 1 2) → rel x z

theorem RewriteClosed.congr {words alphabet inverse : M} {r s : M → M → Prop}
    (closed : RewriteClosed E words alphabet inverse r) (atPair : ∀ x y, r x y ↔ s x y) :
    RewriteClosed E words alphabet inverse s where
  refl := fun hx => (atPair _ _).mp (closed.refl hx)
  symm := fun h => (atPair _ _).mp (closed.symm ((atPair _ _).mpr h))
  trans := fun hxy hyz => (atPair _ _).mp (closed.trans ((atPair _ _).mpr hxy) ((atPair _ _).mpr hyz))
  append := fun hx hy ha hX hY h => (atPair _ _).mp (closed.append hx hy ha hX hY ((atPair _ _).mpr h))
  inversePair := fun hx ha hb hab hY hZ => (atPair _ _).mp (closed.inversePair hx ha hb hab hY hZ)

theorem reductionEqual_rewriteClosed (model : Models E ZF) {w alphabet words inverse : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l) :
    RewriteClosed E words alphabet inverse (ReductionEqual E w alphabet words inverse) where
  refl := reductionEqual_refl E model hOmega hWords
  symm := ReductionEqual.symm E
  trans := reductionEqual_trans E model hOmega hWords
  append := fun _ _ => reductionEqual_append E model hOmega hWords
  inversePair := reductionEqual_inverse_pair E model hOmega hWords hInv hSymm

private def reductionRelated {n : ℕ} (relationFormula : Formula (n + 2)) : Formula (n + 5) :=
  let w : Fin (n + 6) := (Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc
  let alphabet : Fin (n + 6) := (Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc
  let words : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let inverse : Fin (n + 6) := (Fin.last (n + 3)).castSucc.castSucc
  let code : Fin (n + 6) := (Fin.last (n + 4)).castSucc
  let result : Fin (n + 6) := Fin.last (n + 5)
  (Formula.mem (Fin.last (n + 4)) words).conj
    (.all ((wordReduction w alphabet words.castSucc inverse code result).imp
      (relation relationFormula (fun i => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) code result)))

private theorem realize_reductionRelated {n : ℕ} (relationFormula : Formula (n + 2)) (params : Fin n → M)
    (w alphabet words inverse code : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params w) alphabet) words) inverse) code)
      (reductionRelated relationFormula) ↔
      E code words ∧ ∀ result, WordReduction E w alphabet words inverse code result →
        Realize E (Fin.snoc (Fin.snoc params code) result) relationFormula := by
  have env (r : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params w) alphabet) words) inverse) code) r ∘
        (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc) = params := by
    funext i
    simp
  simp only [reductionRelated, Realize, realize_wordReduction, realize_relation, Fin.snoc_last, Fin.snoc_castSucc, env]

/-- Every definable cancellation congruence relates each word to its own reduction. -/
theorem rewriteClosed_word_reduction {n : ℕ} (model : Models E ZF)
    {w alphabet words inverse code result : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (relationFormula : Formula (n + 2)) (params : Fin n → M)
    (closed : RewriteClosed E words alphabet inverse
      (fun x y => Realize E (Fin.snoc (Fin.snoc params x) y) relationFormula))
    (hCode : E code words) (hResult : WordReduction E w alphabet words inverse code result) :
    Realize E (Fin.snoc (Fin.snoc params code) result) relationFormula := by
  let env : Fin (n + 4) → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params w) alphabet) words) inverse
  have cal := realize_reductionRelated E relationFormula params w alphabet words inverse
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  have all := word_induction E model hOmega (reductionRelated relationFormula) env (by
    intro len c f hLen hEmpty hPair hMap
    have hC := (codes c).mpr ((realize_wordCode E ![w, alphabet, c] 0 1 2).mpr ⟨len, hLen, f, hMap, hPair⟩)
    apply (cal c).mpr
    refine ⟨hC, ?_⟩
    rintro r ⟨zero, product, op, hZero, hGraph, hFold⟩
    obtain ⟨canonical, _, unique⟩ := existsUnique_emptyWord (alphabet := alphabet) E model hOmega
    have same : zero = c := (unique zero hZero).trans (unique c ⟨len, f, hLen, hEmpty, hPair, hMap⟩).symm
    have eq := (wordFold_empty_value E hEmpty hPair hFold).trans same
    exact eq.symm ▸ closed.refl hC) (by
    intro before a c ha hAppend ih
    obtain ⟨hBefore, previous⟩ := (cal before).mp ih
    apply (cal c).mpr
    refine ⟨wordAppend_mem E model hOmega hWords hBefore ha hAppend, ?_⟩
    intro r hReduction
    obtain ⟨red, hRed, hReduces⟩ := exists_wordReduction (inverse := inverse) E model hOmega hWords hBefore
    obtain ⟨app, hApp, hAppends⟩ := exists_wordAppend E model hOmega hWords hRed ha
    have related := closed.append hBefore hRed ha hAppend hAppends (previous red hReduces)
    obtain ⟨hr, step⟩ := wordReduction_append_step E model hOmega hWords hAppend hReduces hReduction
    rcases step with ⟨_, last, hLast, hPop, hInv⟩ | ⟨_, hPush⟩
    · exact closed.trans related (closed.symm (closed.inversePair hr hLast ha hInv hPop hAppends))
    · obtain ⟨canonical, _, unique⟩ := existsUnique_wordAppend E model hOmega ((codes red).mp hRed) ha
      have eq : app = r := (unique app hAppends).trans (unique r hPush).symm
      exact eq ▸ related)
  exact ((cal code).mp (all code ((codes code).mp hCode))).2 result hResult

/-- Equality of reductions is contained in every definable cancellation congruence. -/
theorem rewriteClosed_contains_reductionEqual {n : ℕ} (model : Models E ZF)
    {w alphabet words inverse x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (relationFormula : Formula (n + 2)) (params : Fin n → M)
    (closed : RewriteClosed E words alphabet inverse
      (fun a b => Realize E (Fin.snoc (Fin.snoc params a) b) relationFormula))
    (h : ReductionEqual E w alphabet words inverse x y) :
    Realize E (Fin.snoc (Fin.snoc params x) y) relationFormula := by
  obtain ⟨hx, hy, r, hxr, hyr⟩ := h
  exact closed.trans (rewriteClosed_word_reduction E model hOmega hWords relationFormula params closed hx hxr)
    (closed.symm (rewriteClosed_word_reduction E model hOmega hWords relationFormula params closed hy hyr))

private theorem reductionEqual_cal (w alphabet words inverse x y : M) :
    Realize E (Fin.snoc (Fin.snoc (![w, alphabet, words, inverse] : Fin 4 → M) x) y)
      (reductionEqual 0 1 2 3 4 5) ↔ ReductionEqual E w alphabet words inverse x y := by
  simp [realize_reductionEqual]

/-- Normalizing one word preserves its cancellation class. -/
theorem reductionEqual_word_reduction (model : Models E ZF) {w alphabet words inverse code result : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l)
    (hCode : E code words) (hResult : WordReduction E w alphabet words inverse code result) :
    ReductionEqual E w alphabet words inverse code result := by
  have closed := reductionEqual_rewriteClosed E model hOmega hWords hInv hSymm
  have cal := reductionEqual_cal E w alphabet words inverse
  exact (cal code result).mp
    (rewriteClosed_word_reduction E model hOmega hWords (reductionEqual 0 1 2 3 4 5)
      ![w, alphabet, words, inverse] (closed.congr E fun x y => (cal x y).symm) hCode hResult)

/-- Two normalizing runs have equal values exactly when their inputs are cancellation equivalent. -/
theorem reductionEqual_iff_results_equal (model : Models E ZF) {w alphabet words inverse a b x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (ha : E a words) (hb : E b words)
    (hx : WordReduction E w alphabet words inverse a x) (hy : WordReduction E w alphabet words inverse b y) :
    ReductionEqual E w alphabet words inverse a b ↔ x = y := by
  constructor
  · rintro ⟨_, _, r, hrx, hry⟩
    exact (wordReduction_functional E model hOmega hWords ha hx hrx).trans
      (wordReduction_functional E model hOmega hWords hb hry hy)
  · intro eq
    exact ⟨ha, hb, x, hx, eq.symm ▸ hy⟩

/-- The least definable cancellation congruence agrees exactly with reduction equality. -/
theorem reductionEqual_iff_all_rewriteClosed (model : Models E ZF) {w alphabet words inverse x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l) :
    ReductionEqual E w alphabet words inverse x y ↔
      ∀ (n : ℕ) (relationFormula : Formula (n + 2)) (params : Fin n → M),
        RewriteClosed E words alphabet inverse
          (fun a b => Realize E (Fin.snoc (Fin.snoc params a) b) relationFormula) →
        Realize E (Fin.snoc (Fin.snoc params x) y) relationFormula := by
  refine ⟨fun h _ p params closed => rewriteClosed_contains_reductionEqual E model hOmega hWords p params closed h, ?_⟩
  intro h
  have cal := reductionEqual_cal E w alphabet words inverse
  have closed := reductionEqual_rewriteClosed E model hOmega hWords hInv hSymm
  exact (cal x y).mp (h 4 (reductionEqual 0 1 2 3 4 5) ![w, alphabet, words, inverse]
    (closed.congr E fun a b => (cal a b).symm))





end OAI.PartitionConsistency.InternalRewriteCongruence

end
