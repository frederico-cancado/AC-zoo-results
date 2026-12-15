import InternalBooleanBridge
import InternalWordFoldInvariant
import InternalIndexedFoldInvariant

/-!
# Definable splitting outside an internal Boolean ideal

This constructs the deterministic splitting graph needed to build finite
Boolean decision conditions inside a model of ZF.
-/

namespace OAI.PartitionConsistency.InternalBooleanSplitting

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
  InternalWordCodes InternalWordInduction InternalWordFold InternalWordFoldInvariant InternalIndexedFoldInvariant InternalBooleanTables InternalBooleanIdeals InternalBooleanBridge

variable {M : Type*} (E : M → M → Prop) (model : Models E ZF)
variable {carrier square compl meet join zero one ideal : M}
variable (table : BooleanTable E carrier square compl meet join zero one)

noncomputable def splitOp (a b : Carrier E (carrier := carrier)) : Carrier E (carrier := carrier) := by
  classical
  exact if E (infOp E model table a b) ideal then
    infOp E model table a (complOp E table b) else infOp E model table a b

/-- A deterministic binary split stays outside any given ideal when its input does. -/
theorem splitOp_outside (hi : TableIdeal E carrier meet join zero one ideal)
    (a b : Carrier E (carrier := carrier)) (ha : ¬ E a ideal) :
    ¬ E (splitOp E model table (ideal := ideal) a b) ideal := by
  classical
  let := booleanStructure E model table
  have h := outside_ideal_split E model table hi a b ha
  change ¬ E (infOp E model table a b) ideal ∨
    ¬ E (infOp E model table a (complOp E table b)) ideal at h
  by_cases hAB : E (infOp E model table a b) ideal
  · simpa [splitOp, hAB] using h.resolve_left (not_not_intro hAB)
  · simp [splitOp, hAB]

/-- Each split refines its input and decides the given Boolean element. -/
theorem splitOp_refines (a b : Carrier E (carrier := carrier)) :
    letI := booleanStructure E model table
    splitOp E model table (ideal := ideal) a b ≤ a ∧
      (splitOp E model table (ideal := ideal) a b ≤ b ∨
       splitOp E model table (ideal := ideal) a b ≤ bᶜ) := by
  classical
  let := booleanStructure E model table
  by_cases hAB : E (infOp E model table a b) ideal
  · simp only [splitOp, hAB, ↓reduceIte]
    exact ⟨inf_le_left, Or.inr inf_le_right⟩
  · simp only [splitOp, hAB, ↓reduceIte]
    exact ⟨inf_le_left, Or.inl inf_le_right⟩

def splitFormula : Formula 5 :=
  .ex (.ex (.ex (.ex
    ((orderedPair 3 5 6).conj ((stepValue 0 5 6 7).conj ((edge 1 6 8).conj
      (((Formula.mem 7 2).neg.conj (Formula.equal 4 7)).disj
       ((Formula.mem 7 2).conj (stepValue 0 5 8 4)))))))))

theorem realize_splitFormula (meet compl ideal pair result : M) :
    Realize E ![meet, compl, ideal, pair, result] splitFormula ↔
      ∃ a b t c, OrderedPairSpec E pair a b ∧ StepValue E meet a b t ∧
        EdgeSpec E compl b c ∧ ((¬ E t ideal ∧ result = t) ∨
          (E t ideal ∧ StepValue E meet a c result)) := by
  simp [splitFormula, Realize, realize_orderedPair, realize_stepValue, realize_edge,
    Fin.snoc, Fin.castLT, Fin.castPred]

include table in
theorem step_result_mem {a b c : M} (ha : E a carrier) (hb : E b carrier)
    (step : StepValue E meet a b c) : E c carrier := by
  obtain ⟨pair, spec, edge⟩ := step
  have pairIn := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp table.cart pair).mpr
    ⟨a, b, ha, hb, spec⟩
  exact ((realize_mapsTo E ![meet, square, carrier] 0 1 2).mp table.meetMap).2 pair c pairIn edge

theorem meet_result_eq (a b : Carrier E (carrier := carrier)) {c : M}
    (step : StepValue E meet a b c) : c = infOp E model table a b := by
  have hc := step_result_mem E table a.property b.property step
  exact (congrArg Subtype.val (op_eq E model table meet table.meetMap a b ⟨c, hc⟩ step)).symm

theorem complement_result_eq (b : Carrier E (carrier := carrier)) {c : M}
    (edge : EdgeSpec E compl b c) : c = complOp E table b := by
  have on := ((realize_mapsTo E ![compl, carrier, carrier] 0 1 2).mp table.complMap).1
  obtain ⟨value, _, unique⟩ := ((realize_functionOn E ![compl, carrier] 0 1).mp on).2 b b.property
  exact (unique c edge).trans (unique (complOp E table b) (compl_spec E table b)).symm

/-- The set-language formula computes the deterministic split on each pair. -/
theorem splitFormula_spec (a b : Carrier E (carrier := carrier)) {pair result : M}
    (ordered : OrderedPairSpec E pair a b) :
    Realize E ![meet, compl, ideal, pair, result] splitFormula ↔
      result = splitOp E model table (ideal := ideal) a b := by
  classical
  rw [realize_splitFormula]
  constructor
  · rintro ⟨a', b', t, c, ordered', step, edge, branches⟩
    obtain ⟨eqA, eqB⟩ := orderedPair_injective E ordered' ordered
    subst a'
    subst b'
    have ht := meet_result_eq E model table a b step
    have hc := complement_result_eq E table b edge
    rcases branches with ⟨notIn, eq⟩ | ⟨inI, finalStep⟩
    · have hnot : ¬ E (infOp E model table a b) ideal := ht ▸ notIn
      simpa [splitOp, hnot] using eq.trans ht
    · have hin : E (infOp E model table a b) ideal := ht ▸ inI
      have finalEq := meet_result_eq E model table a (complOp E table b) (by simpa [hc] using finalStep)
      simpa [splitOp, hin] using finalEq
  · intro eq
    refine ⟨a, b, infOp E model table a b, complOp E table b, ordered,
      op_spec E model table meet table.meetMap a b, compl_spec E table b, ?_⟩
    by_cases h : E (infOp E model table a b) ideal
    · right
      refine ⟨h, ?_⟩
      have heq : result = infOp E model table a (complOp E table b) := by simpa [splitOp, h] using eq
      rw [heq]
      exact op_spec E model table meet table.meetMap a (complOp E table b)
    · left
      exact ⟨h, by simpa [splitOp, h] using eq⟩

/-- Every ZF model contains a graph for deterministic Boolean splitting. -/
theorem exists_splitGraph :
    ∃ graph, Realize E ![graph, square, carrier] (mapsTo 0 1 2) ∧
      ∀ a b : Carrier E (carrier := carrier),
        StepValue E graph a b (splitOp E model table (ideal := ideal) a b) := by
  classical
  have env (p r : M) : Fin.snoc (Fin.snoc ![meet, compl, ideal] p) r = ![meet, compl, ideal, p, r] := by
    funext i
    fin_cases i <;> rfl
  have cartSpec := (realize_cartesian E ![square, carrier, carrier] 0 1 2).mp table.cart
  have total (p : M) (hp : E p square) :
      ∃! r, Realize E (Fin.snoc (Fin.snoc ![meet, compl, ideal] p) r) splitFormula := by
    obtain ⟨a, b, ha, hb, ordered⟩ := cartSpec p |>.mp hp
    let aa : Carrier E (carrier := carrier) := ⟨a, ha⟩
    let bb : Carrier E (carrier := carrier) := ⟨b, hb⟩
    refine ⟨splitOp E model table (ideal := ideal) aa bb, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![meet, compl, ideal] p)
        (splitOp E model table (ideal := ideal) aa bb)) splitFormula
      rw [env]
      exact (splitFormula_spec E model table aa bb ordered).mpr rfl
    · intro other h
      rw [env] at h
      exact (splitFormula_spec E model table aa bb ordered).mp h
  obtain ⟨graph, graphOn, edges⟩ := exists_functionGraph E model splitFormula ![meet, compl, ideal] square total
  have edgeSpec (p r : M) : EdgeSpec E graph p r ↔ E p square ∧
      Realize E ![meet, compl, ideal, p, r] splitFormula := by
    have h := edges p r
    rw [env] at h
    exact (realize_edge E ![graph, p, r] 0 1 2).symm.trans h
  have maps : Realize E ![graph, square, carrier] (mapsTo 0 1 2) := by
    apply (realize_mapsTo E ![graph, square, carrier] 0 1 2).mpr
    refine ⟨graphOn, ?_⟩
    intro p r hp edge
    obtain ⟨a, b, ha, hb, ordered⟩ := cartSpec p |>.mp hp
    let aa : Carrier E (carrier := carrier) := ⟨a, ha⟩
    let bb : Carrier E (carrier := carrier) := ⟨b, hb⟩
    have h := (splitFormula_spec E model table aa bb ordered).mp ((edgeSpec p r).mp edge).2
    exact h.symm ▸ (splitOp E model table (ideal := ideal) aa bb).property
  refine ⟨graph, maps, ?_⟩
  intro a b
  obtain ⟨p, ordered⟩ := orderedPair_exists E model a b
  have hp := (cartSpec p).mpr ⟨a, b, a.property, b.property, ordered⟩
  exact ⟨p, ordered, (edgeSpec p _).mpr ⟨hp,
    (splitFormula_spec E model table a b ordered).mpr rfl⟩⟩

include model table in
/-- Folding the internal splitting table over any internally finite word
produces an element outside the ideal that lies below the starting element.
The finiteness here is the model's own finiteness, not external finiteness. -/
theorem finite_splits_preserve_positive (hi : TableIdeal E carrier meet join zero one ideal)
    {w code initial : M} (omegaSpec : Realize E ![w] (omega 0))
    (wordCodeSpec : Realize E ![w, carrier, code] (wordCode 0 1 2))
    (initialIn : E initial carrier) (initialPositive : ¬ E initial ideal) :
    ∃ graph result, Realize E ![graph, square, carrier] (mapsTo 0 1 2) ∧
      (∀ a b : Carrier E (carrier := carrier),
        StepValue E graph a b (splitOp E model table (ideal := ideal) a b)) ∧
      E result carrier ∧ ¬ E result ideal ∧ StepValue E meet result initial result ∧
      WordFold E w carrier graph carrier initial code result := by
  classical
  let := booleanStructure E model table
  obtain ⟨graph, maps, eval⟩ := exists_splitGraph E model table (ideal := ideal)
  obtain ⟨result, ⟨resultIn, rawFold⟩, _⟩ :=
    existsUnique_wordFold E model omegaSpec table.cart maps initialIn wordCodeSpec
  have fold := (realize_wordFold E ![w, carrier, graph, carrier, initial, code, result] 0 1 2 3 4 5 6).mp rawFold
  obtain ⟨len, _, word, wordMaps, pair⟩ := (realize_wordCode E ![w, carrier, code] 0 1 2).mp wordCodeSpec
  let property : Formula 4 := (Formula.mem 3 0).neg.conj (stepValue 1 3 2 3)
  have propSpec (state : M) : Realize E (Fin.snoc ![ideal, meet, initial] state) property ↔
      ¬ E state ideal ∧ StepValue E meet state initial state := by
    simp [property, Realize, realize_stepValue, Fin.snoc, Fin.castLT]
  let start : Carrier E (carrier := carrier) := ⟨initial, initialIn⟩
  have base : Realize E (Fin.snoc ![ideal, meet, initial] initial) property := by
    apply (propSpec initial).mpr
    exact ⟨initialPositive, (meet_spec E model table start start start).mpr (inf_idem start)⟩
  have final := wordFold_preserves_formula E model property ![ideal, meet, initial] omegaSpec pair fold base (by
    intro i state letter next hiIndex stateIn letterEdge stateProperty step
    have letterIn := ((realize_mapsTo E ![word, len, carrier] 0 1 2).mp wordMaps).2 i letter hiIndex letterEdge
    let state' : Carrier E (carrier := carrier) := ⟨state, stateIn⟩
    let letter' : Carrier E (carrier := carrier) := ⟨letter, letterIn⟩
    let answer := splitOp E model table (ideal := ideal) state' letter'
    obtain ⟨pair', spec', edge'⟩ := step
    have pairIn := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp table.cart pair').mpr
      ⟨state, letter, stateIn, letterIn, spec'⟩
    have nextIn := ((realize_mapsTo E ![graph, square, carrier] 0 1 2).mp maps).2 pair' next pairIn edge'
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model table.cart maps stateIn letterIn
    have nextEq : next = answer := (unique next ⟨nextIn, ⟨pair', spec', edge'⟩⟩).trans
      (unique answer ⟨answer.property, eval state' letter'⟩).symm
    have old := (propSpec state).mp stateProperty
    have positive := splitOp_outside E model table hi state' letter' old.1
    have oldLe : state' ≤ start := inf_eq_left.mp ((meet_spec E model table state' start state').mp old.2)
    have answerLe := (splitOp_refines E model table (ideal := ideal) state' letter').1
    have leStart : answer ≤ start := answerLe.trans oldLe
    have answerStep : StepValue E meet answer start answer :=
      (meet_spec E model table answer start answer).mpr (inf_eq_left.mpr leStart)
    apply (propSpec next).mpr
    exact ⟨nextEq.symm ▸ positive, nextEq.symm ▸ answerStep⟩)
  obtain ⟨positive, leStart⟩ := (propSpec result).mp final
  exact ⟨graph, result, maps, eval, resultIn, positive, leStart, fold⟩

private def decidesPrefix : Formula 5 :=
  .all (.all ((Formula.mem 5 3).imp ((edge 2 5 6).imp
    ((stepValue 0 4 6 4).disj (.ex ((edge 1 6 7).conj (stepValue 0 4 7 4)))))))

private theorem realize_decidesPrefix (meet compl word index state : M) :
    Realize E (Fin.snoc (Fin.snoc ![meet, compl, word] index) state) decidesPrefix ↔
      ∀ i b, E i index → EdgeSpec E word i b →
        StepValue E meet state b state ∨ ∃ c, EdgeSpec E compl b c ∧ StepValue E meet state c state := by
  simp [decidesPrefix, Realize, realize_edge, realize_stepValue, Fin.snoc, Fin.castLT, Fin.castPred]

include model table in
/-- The result of splitting along an internally finite word decides every
letter of that word while remaining outside the ideal. -/
theorem finite_splits_decide_word (hi : TableIdeal E carrier meet join zero one ideal)
    {w code initial : M} (omegaSpec : Realize E ![w] (omega 0))
    (wordCodeSpec : Realize E ![w, carrier, code] (wordCode 0 1 2))
    (initialIn : E initial carrier) (initialPositive : ¬ E initial ideal) :
    ∃ graph result len word, Realize E ![graph, square, carrier] (mapsTo 0 1 2) ∧
      E result carrier ∧ ¬ E result ideal ∧ StepValue E meet result initial result ∧
      WordFold E w carrier graph carrier initial code result ∧ OrderedPairSpec E code len word ∧
      Realize E ![word, len, carrier] (mapsTo 0 1 2) ∧
      ∀ i b, E i len → EdgeSpec E word i b →
        StepValue E meet result b result ∨ ∃ c, EdgeSpec E compl b c ∧ StepValue E meet result c result := by
  classical
  let := booleanStructure E model table
  obtain ⟨graph, result, maps, eval, resultIn, positive, belowStart, fold⟩ :=
    finite_splits_preserve_positive E model table hi omegaSpec wordCodeSpec initialIn initialPositive
  obtain ⟨len, _, word, wordMaps, pair⟩ := (realize_wordCode E ![w, carrier, code] 0 1 2).mp wordCodeSpec
  have foldValue (state letter next : M) (hs : E state carrier) (hl : E letter carrier)
      (step : StepValue E graph state letter next) :
      next = splitOp E model table (ideal := ideal) ⟨state, hs⟩ ⟨letter, hl⟩ := by
    obtain ⟨p, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp table.cart p).mpr
      ⟨state, letter, hs, hl, ordered⟩
    have nextIn := ((realize_mapsTo E ![graph, square, carrier] 0 1 2).mp maps).2 p next hp edge
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model table.cart maps hs hl
    let answer := splitOp E model table (ideal := ideal) ⟨state, hs⟩ ⟨letter, hl⟩
    exact (unique next ⟨nextIn, ⟨p, ordered, edge⟩⟩).trans
      (unique answer ⟨answer.property, eval ⟨state, hs⟩ ⟨letter, hl⟩⟩).symm
  have decided := wordFold_preserves_indexedFormula E model decidesPrefix ![meet, compl, word]
    omegaSpec pair fold (by
      intro z empty
      apply (realize_decidesPrefix E meet compl word z initial).mpr
      intro i b hiIndex _
      exact (empty i hiIndex).elim) (by
      intro i j state letter next hiIndex succ stateIn letterEdge oldProperty step
      have letterIn := ((realize_mapsTo E ![word, len, carrier] 0 1 2).mp wordMaps).2
        i letter hiIndex letterEdge
      let state' : Carrier E (carrier := carrier) := ⟨state, stateIn⟩
      let letter' : Carrier E (carrier := carrier) := ⟨letter, letterIn⟩
      let answer := splitOp E model table (ideal := ideal) state' letter'
      have nextEq := foldValue state letter next stateIn letterIn step
      have answerLe := (splitOp_refines E model table (ideal := ideal) state' letter').1
      have split := (splitOp_refines E model table (ideal := ideal) state' letter').2
      apply (realize_decidesPrefix E meet compl word j next).mpr
      intro k b hk edgeB
      rcases (succ k).mp hk with old | same
      · have prior := (realize_decidesPrefix E meet compl word i state).mp oldProperty k b old edgeB
        have onWord := ((realize_mapsTo E ![word, len, carrier] 0 1 2).mp wordMaps).1
        have kIn : E k len := edge_mem_domain E onWord edgeB
        have bIn := ((realize_mapsTo E ![word, len, carrier] 0 1 2).mp wordMaps).2
          k b kIn edgeB
        let b' : Carrier E (carrier := carrier) := ⟨b, bIn⟩
        rcases prior with hb | ⟨c, hc, hbelow⟩
        · have oldLe : state' ≤ b' := inf_eq_left.mp ((meet_spec E model table state' b' state').mp hb)
          have answerLeB : answer ≤ b' := answerLe.trans oldLe
          left
          have ansStep := (meet_spec E model table answer b' answer).mpr (inf_eq_left.mpr answerLeB)
          exact nextEq.symm ▸ ansStep
        · have cIn := ((realize_mapsTo E ![compl, carrier, carrier] 0 1 2).mp table.complMap).2
            b c bIn hc
          let c' : Carrier E (carrier := carrier) := ⟨c, cIn⟩
          have oldLe : state' ≤ c' := inf_eq_left.mp ((meet_spec E model table state' c' state').mp hbelow)
          have answerLeC : answer ≤ c' := answerLe.trans oldLe
          right
          refine ⟨c, hc, ?_⟩
          have ansStep := (meet_spec E model table answer c' answer).mpr (inf_eq_left.mpr answerLeC)
          exact nextEq.symm ▸ ansStep
      · subst k
        have on := ((realize_mapsTo E ![word, len, carrier] 0 1 2).mp wordMaps).1
        obtain ⟨v, _, unique⟩ := ((realize_functionOn E ![word, len] 0 1).mp on).2 i hiIndex
        have sameLetter : b = letter := (unique b edgeB).trans (unique letter letterEdge).symm
        subst b
        rcases split with h | h
        · left
          have ansStep := (meet_spec E model table answer letter' answer).mpr (inf_eq_left.mpr h)
          exact nextEq.symm ▸ ansStep
        · right
          refine ⟨complOp E table letter', compl_spec E table letter', ?_⟩
          have ansStep := (meet_spec E model table answer (complOp E table letter') answer).mpr
            (inf_eq_left.mpr h)
          exact nextEq.symm ▸ ansStep)
  exact ⟨graph, result, len, word, maps, resultIn, positive, belowStart, fold, pair, wordMaps,
    (realize_decidesPrefix E meet compl word len result).mp decided⟩

end OAI.PartitionConsistency.InternalBooleanSplitting
