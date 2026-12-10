import InternalWordInduction
import InternalOmegaBounds

/-!
# Internal finite-word folds in ZF

An internal operation graph takes a state and a letter to the next state. A
fold run is a function on the internal successor of a word's length, starting
at a specified state and advancing along the word one letter at a time.
Word induction and extension of internal function graphs construct the run.
-/

namespace OAI.PartitionConsistency.InternalWordFold

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds
open InternalWordCodes InternalWordOperations InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

/-- The result of applying an internal function graph to the pair `(state, letter)`. -/
def StepValue (op state letter result : M) : Prop :=
  ∃ pair, OrderedPairSpec E pair state letter ∧ EdgeSpec E op pair result

def stepValue {n : ℕ} (op state letter result : Fin n) : Formula n :=
  rename ![op, state, letter, result]
    (.ex ((orderedPair 4 1 2).conj (edge 0 4 3)) : Formula 4)

theorem realize_stepValue {n : ℕ} (v : Fin n → M) (op state letter result : Fin n) :
    Realize E v (stepValue op state letter result) ↔ StepValue E (v op) (v state) (v letter) (v result) := by
  simp [stepValue, StepValue, Realize, realize_orderedPair, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

theorem existsUnique_stepValue (model : Models E ZF) {product states alphabet op x a : M}
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2)) (hx : E x states) (ha : E a alphabet) :
    ∃! result, E result states ∧ StepValue E op x a result := by
  obtain ⟨pair, specPair⟩ := orderedPair_exists E model x a
  have hPair : E pair product := ((realize_cartesian E ![product, states, alphabet] 0 1 2).mp cart pair).mpr
    ⟨x, a, hx, ha, specPair⟩
  have opMap := (realize_mapsTo E ![op, product, states] 0 1 2).mp maps
  obtain ⟨result, hResult, resultUnique⟩ := ((realize_functionOn E ![op, product] 0 1).mp opMap.1).2 pair hPair
  refine ⟨result, ⟨opMap.2 pair result hPair hResult, pair, specPair, hResult⟩, ?_⟩
  intro other hOther
  obtain ⟨pair', specPair', edge⟩ := hOther.2
  have eq := orderedPair_unique E model specPair' specPair
  rw [eq] at edge
  exact resultUnique other edge

/-- The graph of a finite fold run, with its successor-length index domain supplied. -/
def RunOn (op states initial n word domain trace : M) : Prop :=
  SuccessorSpec E domain n ∧ Realize E ![trace, domain, states] (mapsTo 0 1 2) ∧
    (∀ zero, EmptySpec E zero → EdgeSpec E trace zero initial) ∧
    ∀ i j x a y, E i n → SuccessorSpec E j i → EdgeSpec E trace i x →
      EdgeSpec E word i a → EdgeSpec E trace j y → StepValue E op x a y

def runOn {n : ℕ} (op states initial length word domain trace : Fin n) : Formula n :=
  let base : Formula 7 := .all ((empty 7).imp (edge 6 7 2))
  let advance : Formula 12 := (Formula.mem 7 3).imp ((successor 8 7).imp ((edge 6 7 9).imp
    ((edge 4 7 10).imp ((edge 6 8 11).imp (stepValue 0 9 10 11)))))
  let step : Formula 7 := .all (.all (.all (.all (.all advance))))
  rename ![op, states, initial, length, word, domain, trace]
    ((successor 5 3).conj ((mapsTo 6 5 1).conj (base.conj step)) : Formula 7)

theorem realize_runOn {n : ℕ} (v : Fin n → M) (op states initial length word domain trace : Fin n) :
    Realize E v (runOn op states initial length word domain trace) ↔
      RunOn E (v op) (v states) (v initial) (v length) (v word) (v domain) (v trace) := by
  simp [runOn, RunOn, Realize, realize_successor, realize_mapsTo, realize_empty, realize_edge,
    realize_stepValue, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Run for a word given by a word code rather than separate length and letter graph. -/
def WordRun (w alphabet op states initial code trace : M) : Prop :=
  ∃ n f k, E n w ∧ OrderedPairSpec E code n f ∧ Realize E ![f, n, alphabet] (mapsTo 0 1 2) ∧
    RunOn E op states initial n f k trace

def wordRun {n : ℕ} (w alphabet op states initial code trace : Fin n) : Formula n :=
  let body : Formula 10 := (Formula.mem 7 0).conj ((orderedPair 5 7 8).conj
    ((mapsTo 8 7 1).conj (runOn 2 3 4 7 8 9 6)))
  rename ![w, alphabet, op, states, initial, code, trace] (.ex (.ex (.ex body)) : Formula 7)

theorem realize_wordRun {n : ℕ} (v : Fin n → M) (w alphabet op states initial code trace : Fin n) :
    Realize E v (wordRun w alphabet op states initial code trace) ↔
      WordRun E (v w) (v alphabet) (v op) (v states) (v initial) (v code) (v trace) := by
  simp [wordRun, WordRun, Realize, realize_orderedPair, realize_mapsTo, realize_runOn,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

private theorem empty_eq (model : Models E ZF) {a b : M} (ha : EmptySpec E a) (hb : EmptySpec E b) : a = b :=
  model_extensionality E model fun x => ⟨fun h => (ha x h).elim, fun h => (hb x h).elim⟩

private theorem succ_inside_succ {w i n j k : M} (model : Models E ZF)
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w) (hi : E i n)
    (hj : SuccessorSpec E j i) (hk : SuccessorSpec E k n) : E j k := by
  have ordW := omega_is_ordinal E model hOmega
  have ordN := ordinal_of_mem E model ordW hn
  have hiW := ordinal_transitive E ordW hn hi
  obtain ⟨j', hj'W, hj'⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 i hiW
  have hjEq := successor_unique E model hj hj'
  have ordJ : Realize E ![j] (ordinal 0) := hjEq.symm ▸ ordinal_of_mem E model ordW hj'W
  have sub (x : M) (hx : E x j) : E x n := ((hj x).mp hx).elim
    (ordinal_transitive E ordN hi) (fun eq => eq.symm ▸ hi)
  exact (hk j).mpr ((ordinal_eq_or_mem_of_subset E model ordJ ordN sub).elim Or.inr Or.inl)

private theorem exists_empty_run (model : Models E ZF) {op states initial n word : M}
    (hn : EmptySpec E n) (hInitial : E initial states) : ∃ k trace, RunOn E op states initial n word k trace := by
  obtain ⟨k, hk⟩ := exists_adjoin E model n n
  obtain ⟨zeroGraph, hZeroGraph⟩ := model emptySet IsZFAxiom.emptySet
  have zeroGraphEmpty := (realize_empty E _ 0).mp hZeroGraph
  have fOn : Realize E ![zeroGraph, n] (functionOn 0 1) :=
    (realize_functionOn E ![zeroGraph, n] 0 1).mpr
      ⟨fun p hp => (zeroGraphEmpty p hp).elim, fun x hx => (hn x hx).elim⟩
  obtain ⟨trace, traceOn, traceEdges⟩ := exists_extendedGraph E model (b := initial) fOn (hn n) hk
  have traceMap : Realize E ![trace, k, states] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![trace, k, states] 0 1 2).mpr ⟨traceOn, fun i x _ edge => by
      rcases (traceEdges i x).mp edge with ⟨_, rfl⟩ | ⟨bad, _⟩
      · exact hInitial
      · exact (hn i bad).elim⟩
  exact ⟨k, trace, hk, traceMap, fun z hz => (traceEdges z initial).mpr
    (.inl ⟨empty_eq E model hz hn, rfl⟩), fun i _ _ _ _ hi => (hn i hi).elim⟩

private theorem exists_extended_run (model : Models E ZF)
    {w alphabet product op states initial n word k trace letter nextWord : M}
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w)
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2))
    (old : RunOn E op states initial n word k trace) (hLetter : E letter alphabet)
    (wordEdges : ∀ i a, EdgeSpec E nextWord i a ↔ (E i n ∧ EdgeSpec E word i a) ∨ (i = n ∧ a = letter)) :
    ∃ l nextTrace, RunOn E op states initial k nextWord l nextTrace := by
  obtain ⟨hk, hMap, hBase, hAdvance⟩ := old
  have traceMap := (realize_mapsTo E ![trace, k, states] 0 1 2).mp hMap
  have traceTotal := ((realize_functionOn E ![trace, k] 0 1).mp traceMap.1).2
  have hnK := (hk n).mpr (.inr rfl)
  obtain ⟨previous, hPrevious, previousUnique⟩ := traceTotal n hnK
  obtain ⟨next, ⟨hNext, hStep⟩, _⟩ :=
    existsUnique_stepValue E model cart maps (traceMap.2 n previous hnK hPrevious) hLetter
  obtain ⟨l, hl⟩ := exists_adjoin E model k k
  obtain ⟨nextTrace, nextFn, nextEdges⟩ :=
    exists_extendedGraph E model (b := next) traceMap.1 (mem_irrefl E model k) hl
  have nextMap : Realize E ![nextTrace, l, states] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![nextTrace, l, states] 0 1 2).mpr ⟨nextFn, fun i x _ he => by
      rcases (nextEdges i x).mp he with ⟨_, rfl⟩ | ⟨hi, he⟩
      · exact hNext
      · exact traceMap.2 i x hi he⟩
  have fromOld (i x : M) (hi : E i k) (he : EdgeSpec E nextTrace i x) : EdgeSpec E trace i x := by
    rcases (nextEdges i x).mp he with ⟨eq, _⟩ | ⟨_, he⟩
    · exact (mem_irrefl E model k (eq ▸ hi)).elim
    · exact he
  refine ⟨l, nextTrace, hl, nextMap, ?_, ?_⟩
  · intro zero hz
    have he := hBase zero hz
    exact (nextEdges zero initial).mpr (.inr ⟨edge_mem_domain E traceMap.1 he, he⟩)
  · intro i j x a y hi hj hx ha hy
    rcases (hk i).mp hi with hiN | iEq
    · apply hAdvance i j x a y hiN hj (fromOld i x hi hx) _ (fromOld j y
        (succ_inside_succ E model hOmega hn hiN hj hk) hy)
      rcases (wordEdges i a).mp ha with ⟨_, he⟩ | ⟨eq, _⟩
      · exact he
      · exact (mem_irrefl E model n (eq ▸ hiN)).elim
    · subst i
      have jEq := successor_unique E model hj hk
      subst j
      have hxEq := previousUnique x (fromOld n x hnK hx)
      have haEq : a = letter := by
        rcases (wordEdges n a).mp ha with ⟨back, _⟩ | ⟨_, eq⟩
        · exact (mem_irrefl E model n back).elim
        · exact eq
      have hyEq : y = next := by
        rcases (nextEdges k y).mp hy with ⟨_, eq⟩ | ⟨back, _⟩
        · exact eq
        · exact (mem_irrefl E model k back).elim
      subst x
      subst a
      subst y
      exact hStep

/-- Each internal finite word has a run under a supplied internal state transition. -/
theorem exists_wordRun (model : Models E ZF) {w alphabet product op states initial code : M}
    (hOmega : Realize E ![w] (omega 0))
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2)) (hInitial : E initial states)
    (hCode : Realize E ![w, alphabet, code] (wordCode 0 1 2)) :
    ∃ trace, WordRun E w alphabet op states initial code trace := by
  let p : Formula 6 := .ex (wordRun 0 1 2 3 4 5 6)
  have calibrated (c : M) : Realize E (Fin.snoc (![w, alphabet, op, states, initial] : Fin 5 → M) c) p ↔
      ∃ trace, WordRun E w alphabet op states initial c trace := by
    change (∃ trace, Realize E (Fin.snoc (Fin.snoc _ c) trace) (wordRun 0 1 2 3 4 5 6)) ↔ _
    refine exists_congr fun trace => ?_
    simpa [Fin.snoc, Fin.castPred, Fin.castLT] using
      realize_wordRun E (Fin.snoc (Fin.snoc (![w, alphabet, op, states, initial] : Fin 5 → M) c) trace)
        0 1 2 3 4 5 6
  apply (calibrated code).mp
  apply word_induction E model hOmega p ![w, alphabet, op, states, initial] _ _ code hCode
  · intro len c f hLen hEmpty hPair hWordMap
    obtain ⟨k, trace, hRun⟩ := exists_empty_run E model (op := op) (word := f) hEmpty hInitial
    exact (calibrated c).mpr ⟨trace, len, f, k, hLen, hPair, hWordMap, hRun⟩
  · intro before letter c hLetter hAppend ih
    obtain ⟨trace, len, f, k, hLen, hPair, hWordMap, hRun⟩ := (calibrated before).mp ih
    obtain ⟨len', f', k', g, hPair', hNext, hCodePair, hFn, hEdges⟩ :=
      (realize_wordAppend E ![before, letter, c] 0 1 2).mp hAppend
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hPair'
    obtain rfl := successor_unique E model hRun.1 hNext
    obtain ⟨j, hj, hSucc⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 len hLen
    have hK : E k w := (successor_unique E model hRun.1 hSucc).symm ▸ hj
    have hMaps : Realize E ![g, k, alphabet] (mapsTo 0 1 2) := by
      have oldMaps := (realize_mapsTo E ![f, len, alphabet] 0 1 2).mp hWordMap
      refine (realize_mapsTo E ![g, k, alphabet] 0 1 2).mpr ⟨hFn, fun i a _ he => ?_⟩
      rcases (hEdges i a).mp he with ⟨hi, he⟩ | ⟨_, rfl⟩
      · exact oldMaps.2 i a hi he
      · exact hLetter
    obtain ⟨l, nextTrace, hNewRun⟩ :=
      exists_extended_run E model hOmega hLen cart maps hRun hLetter hEdges
    exact (calibrated c).mpr ⟨nextTrace, k, g, l, hK, hCodePair, hMaps, hNewRun⟩

private theorem wordRuns_agree (model : Models E ZF)
    {w alphabet product op states initial n word k f g : M}
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w)
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2))
    (hWord : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (hF : RunOn E op states initial n word k f) (hG : RunOn E op states initial n word k g) :
    ∀ i, E i k → ∀ x y, EdgeSpec E f i x → EdgeSpec E g i y → x = y := by
  obtain ⟨j, hj, hSucc⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 n hn
  have hk : E k w := (successor_unique E model hF.1 hSucc).symm ▸ hj
  have ordW := omega_is_ordinal E model hOmega
  have ordK := ordinal_of_mem E model ordW hk
  have wordMap := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp hWord
  have wordTotal := ((realize_functionOn E ![word, n] 0 1).mp wordMap.1).2
  have fMap := (realize_mapsTo E ![f, k, states] 0 1 2).mp hF.2.1
  have gMap := (realize_mapsTo E ![g, k, states] 0 1 2).mp hG.2.1
  have fTotal := ((realize_functionOn E ![f, k] 0 1).mp fMap.1).2
  have gTotal := ((realize_functionOn E ![g, k] 0 1).mp gMap.1).2
  let agree : Formula 4 :=
    .all (.all ((Formula.mem 3 0).imp ((edge 1 3 4).imp ((edge 2 3 5).imp (Formula.equal 4 5)))))
  have calibrated (i : M) : Realize E (Fin.snoc (![k, f, g] : Fin 3 → M) i) agree ↔
      ∀ x y, E i k → EdgeSpec E f i x → EdgeSpec E g i y → x = y := by
    simp [agree, Realize, realize_edge, Fin.snoc, Fin.castPred, Fin.castLT]
  have all := omega_induction E model hOmega agree ![k, f, g] (by
    intro i _ hi
    apply (calibrated i).mpr
    intro x y hiK hx hy
    obtain ⟨u, _, hu⟩ := fTotal i hiK
    obtain ⟨v, _, hv⟩ := gTotal i hiK
    exact (hu x hx).trans ((hu initial (hF.2.2.1 i hi)).symm.trans
      ((hv initial (hG.2.2.1 i hi)).trans (hv y hy).symm))) (by
    intro i j _ _ hNext ih
    apply (calibrated j).mpr
    intro x y hjK hx hy
    have hiK := ordinal_transitive E ordK hjK ((hNext i).mpr (.inr rfl))
    have hiN : E i n := ((hF.1 i).mp hiK).elim id (fun eq => by
      subst n
      have eq := successor_unique E model hNext hF.1
      exact (mem_irrefl E model k (eq ▸ hjK)).elim)
    obtain ⟨u, hu, _⟩ := fTotal i hiK
    obtain ⟨v, hv, _⟩ := gTotal i hiK
    obtain ⟨letter, hl, _⟩ := wordTotal i hiN
    have huv := (calibrated i).mp ih u v hiK hu hv
    subst v
    have hX := hF.2.2.2 i j u letter x hiN hNext hu hl hx
    have hY := hG.2.2.2 i j u letter y hiN hNext hv hl hy
    obtain ⟨result, _, unique⟩ :=
      existsUnique_stepValue E model cart maps (fMap.2 i u hiK hu) (wordMap.2 i letter hiN hl)
    exact (unique x ⟨fMap.2 j x hjK hx, hX⟩).trans (unique y ⟨gMap.2 j y hjK hy, hY⟩).symm)
  intro i hi x y hx hy
  exact (calibrated i).mp (all i (ordinal_transitive E ordW hk hi)) x y hi hx hy

/-- The internal run graph is determined by the word and initial state. -/
theorem existsUnique_wordRun (model : Models E ZF) {w alphabet product op states initial code : M}
    (hOmega : Realize E ![w] (omega 0))
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2)) (hInitial : E initial states)
    (hCode : Realize E ![w, alphabet, code] (wordCode 0 1 2)) :
    ∃! trace, WordRun E w alphabet op states initial code trace := by
  obtain ⟨f, hf⟩ := exists_wordRun E model hOmega cart maps hInitial hCode
  refine ⟨f, hf, ?_⟩
  intro g hg
  obtain ⟨n, word, k, hn, hPair, hWord, hF⟩ := hf
  obtain ⟨n', word', k', _, hPair', _, hG⟩ := hg
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hPair'
  obtain rfl := successor_unique E model hF.1 hG.1
  have fOn := ((realize_mapsTo E ![f, k, states] 0 1 2).mp hF.2.1).1
  have gOn := ((realize_mapsTo E ![g, k, states] 0 1 2).mp hG.2.1).1
  have fTotal := ((realize_functionOn E ![f, k] 0 1).mp fOn).2
  have gTotal := ((realize_functionOn E ![g, k] 0 1).mp gOn).2
  have agree := wordRuns_agree E model hOmega hn cart maps hWord hF hG
  apply functionGraph_ext E model gOn fOn
  intro i x
  constructor
  · intro hx
    have hi := edge_mem_domain E gOn hx
    obtain ⟨y, hy, _⟩ := fTotal i hi
    exact agree i hi y x hy hx ▸ hy
  · intro hx
    have hi := edge_mem_domain E fOn hx
    obtain ⟨y, hy, _⟩ := gTotal i hi
    exact (agree i hi x y hx hy).symm ▸ hy

/-- The fold value is the last state of an internal run. -/
def WordFold (w alphabet op states initial code result : M) : Prop :=
  ∃ n f trace, WordRun E w alphabet op states initial code trace ∧
    OrderedPairSpec E code n f ∧ EdgeSpec E trace n result

def wordFold {n : ℕ} (w alphabet op states initial code result : Fin n) : Formula n :=
  let body : Formula 10 := (wordRun 0 1 2 3 4 5 9).conj ((orderedPair 5 7 8).conj (edge 9 7 6))
  rename ![w, alphabet, op, states, initial, code, result] (.ex (.ex (.ex body)) : Formula 7)

theorem realize_wordFold {n : ℕ} (v : Fin n → M) (w alphabet op states initial code result : Fin n) :
    Realize E v (wordFold w alphabet op states initial code result) ↔
      WordFold E (v w) (v alphabet) (v op) (v states) (v initial) (v code) (v result) := by
  simp [wordFold, WordFold, Realize, realize_wordRun, realize_orderedPair, realize_edge,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Folding an internal word is a total single-valued first-order operation. -/
theorem existsUnique_wordFold (model : Models E ZF) {w alphabet product op states initial code : M}
    (hOmega : Realize E ![w] (omega 0))
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2)) (hInitial : E initial states)
    (hCode : Realize E ![w, alphabet, code] (wordCode 0 1 2)) :
    ∃! result, E result states ∧ Realize E ![w, alphabet, op, states, initial, code, result]
      (wordFold 0 1 2 3 4 5 6) := by
  obtain ⟨trace, hTrace, traceUnique⟩ := existsUnique_wordRun E model hOmega cart maps hInitial hCode
  obtain ⟨n, f, k, hnW, hPair, hWord, hRun⟩ := hTrace
  have traceMap := (realize_mapsTo E ![trace, k, states] 0 1 2).mp hRun.2.1
  have hn := (hRun.1 n).mpr (.inr rfl)
  obtain ⟨result, hResult, resultUnique⟩ := ((realize_functionOn E ![trace, k] 0 1).mp traceMap.1).2 n hn
  refine ⟨result, ⟨traceMap.2 n result hn hResult,
    (realize_wordFold E ![w, alphabet, op, states, initial, code, result] 0 1 2 3 4 5 6).mpr
      ⟨n, f, trace, ⟨n, f, k, hnW, hPair, hWord, hRun⟩, hPair, hResult⟩⟩, ?_⟩
  rintro other ⟨_, hOther⟩
  obtain ⟨n', f', trace', hRun', hPair', hOther⟩ :=
    (realize_wordFold E ![w, alphabet, op, states, initial, code, other] 0 1 2 3 4 5 6).mp hOther
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hPair'
  have eq := traceUnique trace' hRun'
  exact resultUnique other (eq ▸ hOther)

/-- Replacement collects the fold values into a function on the internal word set. -/
theorem exists_wordFoldGraph (model : Models E ZF) {w alphabet product op states initial words : M}
    (hOmega : Realize E ![w] (omega 0))
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2)) (hInitial : E initial states)
    (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    ∃ graph, Realize E ![graph, words, states] (mapsTo 0 1 2) ∧
      ∀ code result, EdgeSpec E graph code result ↔
        E code words ∧ E result states ∧ WordFold E w alphabet op states initial code result := by
  let p : Formula 7 := (Formula.mem 6 3).conj (wordFold 0 1 2 3 4 5 6)
  let params : Fin 5 → M := ![w, alphabet, op, states, initial]
  have calibrated (code result : M) : Realize E (Fin.snoc (Fin.snoc params code) result) p ↔
      E result states ∧ WordFold E w alphabet op states initial code result := by
    simp [p, params, Realize, realize_wordFold, Fin.snoc, Fin.castPred, Fin.castLT]
  have total (code : M) (hc : E code words) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc params code) result) p := by
    have hCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords code).mp hc
    obtain ⟨result, ⟨hMember, hFold⟩, unique⟩ :=
      existsUnique_wordFold E model hOmega cart maps hInitial hCode
    refine ⟨result, (calibrated code result).mpr
      ⟨hMember, (realize_wordFold E ![w, alphabet, op, states, initial, code, result] 0 1 2 3 4 5 6).mp hFold⟩, ?_⟩
    intro other hOther
    obtain ⟨hMember, hFold⟩ := (calibrated code other).mp hOther
    exact unique other ⟨hMember,
      (realize_wordFold E ![w, alphabet, op, states, initial, code, other] 0 1 2 3 4 5 6).mpr hFold⟩
  obtain ⟨graph, graphOn, hGraph⟩ := exists_functionGraph E model p params words total
  have graphEdges (code result : M) : EdgeSpec E graph code result ↔
      E code words ∧ E result states ∧ WordFold E w alphabet op states initial code result :=
    ((realize_edge E ![graph, code, result] 0 1 2).symm.trans (hGraph code result)).trans
      (and_congr_right fun _ => calibrated code result)
  exact ⟨graph, (realize_mapsTo E ![graph, words, states] 0 1 2).mpr
    ⟨graphOn, fun code result _ he => ((graphEdges code result).mp he).2.1⟩, graphEdges⟩

#print axioms existsUnique_wordFold
#print axioms exists_wordFoldGraph

end OAI.PartitionConsistency.InternalWordFold
