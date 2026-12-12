import InternalLinearSortedSupportInjection
import InternalFiniteHistoryCoding

/-! Encoding sorted finite supports as histories of ordinal subsets. -/

namespace OAI.PartitionConsistency.InternalEncodedSortedHistories

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteLinearOrder InternalFiniteLinearSortedSupports InternalSortedFiniteSubsets
open InternalWordInduction InternalPointwiseOperations InternalPartialEnumeration

variable {M : Type*} (E : M → M → Prop)

/-- A history is the increasing enumeration of a finite support, followed
pointwise by an injection of its carrier into the target. -/
def EncodedSortedHistory (w relation embedding target support history : M) : Prop :=
  ∃ code n inverse, SortedCode E w relation support code ∧ OrderedPairSpec E code n inverse ∧
    Realize E ![history, n, target] (mapsTo 0 1 2) ∧
    ∀ i value, EdgeSpec E history i value ↔ ∃ x, EdgeSpec E inverse i x ∧ EdgeSpec E embedding x value

private def historyFor : Formula 6 :=
  .ex (.ex (.ex ((rename ![0, 1, 4, 6] sortedCode).conj ((orderedPair 6 7 8).conj
    ((mapsTo 5 7 3).conj (.all (.all ((edge 5 9 10).iff (.ex ((edge 8 9 11).conj (edge 2 11 10)))))))))))

private theorem realize_historyFor (w relation embedding target support history : M) :
    Realize E ![w, relation, embedding, target, support, history] historyFor ↔
      EncodedSortedHistory E w relation embedding target support history := by
  have env (code n inverse : M) :
      Fin.snoc (Fin.snoc (Fin.snoc ![w, relation, embedding, target, support, history] code) n) inverse ∘
        ![0, 1, 4, 6] = Fin.snoc (Fin.snoc ![w, relation] support) code := by
    funext i; fin_cases i <;> rfl
  simp only [historyFor, EncodedSortedHistory, Realize, realize_rename, env, realize_sortedCode,
    realize_orderedPair, realize_mapsTo, realize_edge]
  simp [Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- Each finite support has one encoded sorted history. The history is itself
an injection of an internally finite ordinal into the target. -/
theorem existsUnique_encodedSortedHistory (model : Models E ZF)
    {w carrier relation target embedding support : M}
    (omegaSpec : Realize E ![w] (omega 0)) (linear : LinearOn E relation carrier)
    (finite : Realize E ![support] finiteFormula) (sub : ∀ x, E x support → E x carrier)
    (embeddingInj : Realize E ![embedding, carrier, target] (injection 0 1 2)) :
    ∃ history, EncodedSortedHistory E w relation embedding target support history ∧
      (∃ n, E n w ∧ Realize E ![history, n, target] (injection 0 1 2)) ∧
      ∀ other, EncodedSortedHistory E w relation embedding target support other → other = history := by
  obtain ⟨code, codeSpec, codeUnique⟩ := exists_unique_linearSortedCode E model omegaSpec linear finite sub
  have sortedCopy := codeSpec
  obtain ⟨n, forward, inverse, hn, presentation, inverseInj, _, _, pair⟩ := codeSpec
  have invInfo := (realize_injection E ![inverse, n, support] 0 1 2).mp inverseInj
  have invMap := (realize_mapsTo E ![inverse, n, support] 0 1 2).mp invInfo.1
  have invCarrier : Realize E ![inverse, n, carrier] (injection 0 1 2) :=
    (realize_injection E ![inverse, n, carrier] 0 1 2).mpr
      ⟨(realize_mapsTo E ![inverse, n, carrier] 0 1 2).mpr
        ⟨invMap.1, fun i x hi edge => sub x (invMap.2 i x hi edge)⟩, invInfo.2⟩
  have embInfo := (realize_injection E ![embedding, carrier, target] 0 1 2).mp embeddingInj
  obtain ⟨history, historyMap, historyEdges⟩ := exists_composition E model
    ((realize_injection E ![inverse, n, carrier] 0 1 2).mp invCarrier).1 embInfo.1
  have injective : Realize E ![history, n, target] (injection 0 1 2) := by
    refine (realize_injection E ![history, n, target] 0 1 2).mpr ⟨historyMap, ?_⟩
    intro i j value hi hj ei ej
    obtain ⟨_, x, ix, xv⟩ := (historyEdges i value).mp ei
    obtain ⟨_, y, jy, yv⟩ := (historyEdges j value).mp ej
    have xin := sub x (invMap.2 i x hi ix)
    have yin := sub y (invMap.2 j y hj jy)
    have eq := embInfo.2 x y value xin yin xv yv
    subst y
    exact invInfo.2 i j x hi hj ix jy
  have actualSpec : EncodedSortedHistory E w relation embedding target support history :=
    ⟨code, n, inverse, sortedCopy, pair,
      historyMap, fun i value => by
        rw [historyEdges]
        constructor
        · rintro ⟨_, x, ix, xv⟩; exact ⟨x, ix, xv⟩
        · rintro ⟨x, ix, xv⟩; exact ⟨edge_mem_domain E invMap.1 ix, x, ix, xv⟩⟩
  refine ⟨history, actualSpec, ⟨n, hn, injective⟩, ?_⟩
  intro other ⟨otherCode, otherN, otherInverse, otherSorted, otherPair, otherMap, otherEdges⟩
  have sameCode := codeUnique otherCode otherSorted
  subst otherCode
  obtain ⟨sameN, sameInverse⟩ := orderedPair_injective E otherPair pair
  subst otherN; subst otherInverse
  apply graph_eq_of_edges E model ((realize_mapsTo E ![other, n, target] 0 1 2).mp otherMap).1
    ((realize_mapsTo E ![history, n, target] 0 1 2).mp historyMap).1
  intro i value
  change EdgeSpec E other i value ↔ EdgeSpec E history i value
  rw [otherEdges i value, historyEdges i value]
  constructor
  · rintro ⟨x, ix, xv⟩
    exact ⟨edge_mem_domain E invMap.1 ix, x, ix, xv⟩
  · rintro ⟨_, x, ix, xv⟩
    exact ⟨x, ix, xv⟩

/-- Replacement collects the encoded histories for a whole internal family
of finite supports, without choosing separate enumerations. -/
theorem exists_encodedSortedHistoryMap (model : Models E ZF)
    {w carrier relation target embedding supports : M}
    (omegaSpec : Realize E ![w] (omega 0)) (linear : LinearOn E relation carrier)
    (familySpec : ∀ s, E s supports → Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x carrier)
    (embeddingInj : Realize E ![embedding, carrier, target] (injection 0 1 2)) :
    ∃ histories, Realize E ![histories, supports] (functionOn 0 1) ∧
      (∀ s history, EdgeSpec E histories s history ↔ E s supports ∧
        EncodedSortedHistory E w relation embedding target s history) ∧
      ∀ s history, EdgeSpec E histories s history → ∃ n, E n w ∧
        Realize E ![history, n, target] (injection 0 1 2) := by
  have env (s history : M) : Fin.snoc (Fin.snoc ![w, relation, embedding, target] s) history =
      ![w, relation, embedding, target, s, history] := by funext i; fin_cases i <;> rfl
  have total (s : M) (hs : E s supports) :
      ∃! history, Realize E (Fin.snoc (Fin.snoc ![w, relation, embedding, target] s) history) historyFor := by
    obtain ⟨history, spec, _, unique⟩ := existsUnique_encodedSortedHistory E model omegaSpec linear
      (familySpec s hs).1 (familySpec s hs).2 embeddingInj
    refine ⟨history, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![w, relation, embedding, target] s) history) historyFor
      rw [env]
      exact (realize_historyFor E w relation embedding target s history).mpr spec
    · intro other h
      rw [env] at h
      exact unique other ((realize_historyFor E w relation embedding target s other).mp h)
  obtain ⟨histories, on, raw⟩ := exists_functionGraph E model historyFor ![w, relation, embedding, target] supports total
  have edges (s history : M) : EdgeSpec E histories s history ↔ E s supports ∧
      EncodedSortedHistory E w relation embedding target s history := by
    have h := raw s history
    rw [env] at h
    exact (realize_edge E ![histories, s, history] 0 1 2).symm.trans
      (h.trans (and_congr_right fun _ => realize_historyFor E w relation embedding target s history))
  refine ⟨histories, on, edges, ?_⟩
  intro s history edge
  obtain ⟨hs, spec⟩ := (edges s history).mp edge
  obtain ⟨canonical, _, canonicalInj, unique⟩ := existsUnique_encodedSortedHistory E model omegaSpec linear
    (familySpec s hs).1 (familySpec s hs).2 embeddingInj
  have same := unique history spec
  exact same.symm ▸ canonicalInj

/-- Equal encoded sorted histories have equal support sets. -/
theorem encodedSortedHistory_support_unique (model : Models E ZF)
    {w carrier relation target embedding left right history : M}
    (embeddingInj : Realize E ![embedding, carrier, target] (injection 0 1 2))
    (leftSub : ∀ x, E x left → E x carrier) (rightSub : ∀ x, E x right → E x carrier)
    (leftSpec : EncodedSortedHistory E w relation embedding target left history)
    (rightSpec : EncodedSortedHistory E w relation embedding target right history) : left = right := by
  obtain ⟨lc, ln, li, leftSorted, leftPair, leftMap, leftEdges⟩ := leftSpec
  obtain ⟨rc, rn, ri, rightSorted, rightPair, rightMap, rightEdges⟩ := rightSpec
  obtain ⟨ln', lf, li', _, _, _, leftSurj, _, lp⟩ := leftSorted
  obtain ⟨rn', rf, ri', _, _, _, rightSurj, _, rp⟩ := rightSorted
  obtain ⟨lnEq, liEq⟩ := orderedPair_injective E leftPair lp
  obtain ⟨rnEq, riEq⟩ := orderedPair_injective E rightPair rp
  subst ln'; subst li'; subst rn'; subst ri'
  have leftOn := ((realize_mapsTo E ![history, ln, target] 0 1 2).mp leftMap).1
  have rightOn := ((realize_mapsTo E ![history, rn, target] 0 1 2).mp rightMap).1
  have nEq : ln = rn := graph_domain_unique E model leftOn rightOn
  subst rn
  have lsur := (realize_surjection E ![li, ln, left] 0 1 2).mp leftSurj
  have rsur := (realize_surjection E ![ri, ln, right] 0 1 2).mp rightSurj
  have lm := (realize_mapsTo E ![li, ln, left] 0 1 2).mp lsur.1
  have rm := (realize_mapsTo E ![ri, ln, right] 0 1 2).mp rsur.1
  have emb := (realize_injection E ![embedding, carrier, target] 0 1 2).mp embeddingInj
  have em := (realize_mapsTo E ![embedding, carrier, target] 0 1 2).mp emb.1
  apply model_extensionality E model
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi, ix⟩ := lsur.2 x hx
    obtain ⟨v, xv, _⟩ := ((realize_functionOn E ![embedding, carrier] 0 1).mp em.1).2 x (leftSub x hx)
    have hist := (leftEdges i v).mpr ⟨x, ix, xv⟩
    obtain ⟨y, iy, yv⟩ := (rightEdges i v).mp hist
    have hy := rm.2 i y hi iy
    have eq := emb.2 x y v (leftSub x hx) (rightSub y hy) xv yv
    exact eq.symm ▸ hy
  · intro hx
    obtain ⟨i, hi, ix⟩ := rsur.2 x hx
    obtain ⟨v, xv, _⟩ := ((realize_functionOn E ![embedding, carrier] 0 1).mp em.1).2 x (rightSub x hx)
    have hist := (rightEdges i v).mpr ⟨x, ix, xv⟩
    obtain ⟨y, iy, yv⟩ := (leftEdges i v).mp hist
    have hy := lm.2 i y hi iy
    have eq := emb.2 x y v (rightSub x hx) (leftSub y hy) xv yv
    exact eq.symm ▸ hy

/-- The uniformly collected encoded histories inject the family of finite
supports into their range, and every history has finite injective length. -/
theorem exists_encodedSortedHistoryInjection (model : Models E ZF)
    {w carrier relation target embedding supports : M}
    (omegaSpec : Realize E ![w] (omega 0)) (linear : LinearOn E relation carrier)
    (familySpec : ∀ s, E s supports → Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x carrier)
    (embeddingInj : Realize E ![embedding, carrier, target] (injection 0 1 2)) :
    ∃ histories historyRange, Realize E ![histories, supports, historyRange] (injection 0 1 2) ∧
      (∀ s history, EdgeSpec E histories s history ↔ E s supports ∧
        EncodedSortedHistory E w relation embedding target s history) ∧
      ∀ history, E history historyRange → ∃ n, E n w ∧
        Realize E ![history, n, target] (injection 0 1 2) := by
  obtain ⟨histories, on, edges, finiteLength⟩ :=
    exists_encodedSortedHistoryMap E model omegaSpec linear familySpec embeddingInj
  obtain ⟨historyRange, rangeSpec⟩ := exists_image E model on (fun _ h => h)
  have maps : Realize E ![histories, supports, historyRange] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![histories, supports, historyRange] 0 1 2).mpr
      ⟨on, fun s history hs edge => (rangeSpec history).mpr ⟨s, hs, edge⟩⟩
  have inj : Realize E ![histories, supports, historyRange] (injection 0 1 2) := by
    refine (realize_injection E ![histories, supports, historyRange] 0 1 2).mpr ⟨maps, ?_⟩
    intro s t history hs ht sh th
    exact encodedSortedHistory_support_unique E model embeddingInj (familySpec s hs).2 (familySpec t ht).2
      ((edges s history).mp sh).2 ((edges t history).mp th).2
  refine ⟨histories, historyRange, inj, edges, ?_⟩
  intro history h
  obtain ⟨s, _, edge⟩ := (rangeSpec history).mp h
  exact finiteLength s history edge

#print axioms exists_encodedSortedHistoryInjection

#print axioms encodedSortedHistory_support_unique

#print axioms exists_encodedSortedHistoryMap

#print axioms existsUnique_encodedSortedHistory

end OAI.PartitionConsistency.InternalEncodedSortedHistories
