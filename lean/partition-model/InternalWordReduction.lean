import InternalWordConcatenation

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

#print axioms existsUnique_cancellationStep
#print axioms existsUnique_wordReduction

end OAI.PartitionConsistency.InternalWordReduction
