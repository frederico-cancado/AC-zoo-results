import InternalWordFold
import InternalSetOperations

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

#print axioms existsUnique_wordConcatenation

end OAI.PartitionConsistency.InternalWordConcatenation
