import InternalConcreteBasisBridge

/-! Correspondence between concrete internal word folds and ordinary finite
left folds. This is a metatheoretic result about the concrete `ZFSet` model. -/
open OAI.PartitionConsistency
open Formula SetLanguage InternalGraphs InternalSlices InternalWordFold InternalAntichains InternalWordCodes
namespace OAI.PartitionConsistency.InternalConcreteBasisBridge

/-- The set representing `n + 1` is the internal successor of the set representing `n`. -/
theorem numeral_succ_spec (n : ℕ) :
    SuccessorSpec E (ZFSet.mk (PSet.ofNat (n+1))) (ZFSet.mk (PSet.ofNat n)) := by
  intro x
  change x ∈ insert (ZFSet.mk (PSet.ofNat n)) (ZFSet.mk (PSet.ofNat n)) ↔ _
  simp [E, or_comm]

/-- Each transition of a concrete internal run is a transition between the
corresponding ordinary finite-indexed decoded values. -/
theorem runOn_decoded_step {op states initial word trace alphabet : ZFSet.{0}} (n : ℕ)
    (wordMap : Realize E ![word, ZFSet.mk (PSet.ofNat n), alphabet] (mapsTo 0 1 2))
    (run : RunOn E op states initial (ZFSet.mk (PSet.ofNat n)) word
      (ZFSet.mk (PSet.ofNat (n+1))) trace) (i : Fin n) :
    StepValue E op
      (decodeFiniteGraph trace states (n+1) run.2.1 i.castSucc)
      (decodeFiniteGraph word alphabet n wordMap i)
      (decodeFiniteGraph trace states (n+1) run.2.1 i.succ) := by
  apply run.2.2.2 (ZFSet.mk (PSet.ofNat i.val)) (ZFSet.mk (PSet.ofNat (i.val+1)))
  · exact (numeral_mem_iff _ n).mpr ⟨i.val, i.isLt, rfl⟩
  · exact numeral_succ_spec i.val
  · exact decodeFiniteGraph_edge trace states (n+1) run.2.1 i.castSucc
  · exact decodeFiniteGraph_edge word alphabet n wordMap i
  · exact decodeFiniteGraph_edge trace states (n+1) run.2.1 i.succ


/-- The first decoded run state is the internal initial state. -/
theorem runOn_decoded_zero {op states initial word trace : ZFSet.{0}} (n : ℕ)
    (run : RunOn E op states initial (ZFSet.mk (PSet.ofNat n)) word
      (ZFSet.mk (PSet.ofNat (n+1))) trace) :
    (decodeFiniteGraph trace states (n+1) run.2.1 (0 : Fin (n+1))).val = initial := by
  have empty : EmptySpec E (ZFSet.mk (PSet.ofNat 0)) := by
    intro x
    change x ∉ (∅ : ZFSet.{0})
    exact ZFSet.notMem_empty x
  have inDomain : ZFSet.mk (PSet.ofNat 0) ∈ ZFSet.mk (PSet.ofNat (n+1)) :=
    (numeral_mem_iff _ (n+1)).mpr ⟨0, Nat.zero_lt_succ n, rfl⟩
  have map := (realize_mapsTo E ![trace, ZFSet.mk (PSet.ofNat (n+1)), states] 0 1 2).mp run.2.1
  obtain ⟨x, _, unique⟩ :=
    ((realize_functionOn E ![trace, ZFSet.mk (PSet.ofNat (n+1))] 0 1).mp map.1).2 _ inDomain
  have decEdge := decodeFiniteGraph_edge trace states (n+1) run.2.1 (0 : Fin (n+1))
  have first := run.2.2.1 (ZFSet.mk (PSet.ofNat 0)) empty
  exact (unique _ decEdge).trans (unique _ first).symm


/-- A finite trace satisfying its initial value and each transition evaluates
to the ordinary left fold. -/
theorem finite_trace_eq_fold {S A : Type*} (update : S → A → S) :
    ∀ n (trace : Fin (n+1) → S) (letters : Fin n → A) (initial : S),
      trace 0 = initial →
      (∀ i : Fin n, trace i.succ = update (trace i.castSucc) (letters i)) →
      trace (Fin.last n) = Fin.foldl n (fun state i => update state (letters i)) initial := by
  intro n
  induction n with
  | zero =>
    intro trace letters initial hzero _
    simpa using hzero
  | succ n ih =>
    intro trace letters initial hzero hstep
    rw [Fin.foldl_succ_last]
    have prior := ih (fun i => trace i.castSucc) (fun i => letters i.castSucc) initial
      (by simpa using hzero) (by intro i; simpa using hstep i.castSucc)
    have lastStep := hstep (Fin.last n)
    simpa [prior] using lastStep


/-- In the concrete model, a decoded internal run computes the ordinary
finite left fold of its decoded letters. -/
theorem runOn_decoded_fold {op states initial word trace alphabet product : ZFSet.{0}} (n : ℕ)
    (wordMap : Realize E ![word, ZFSet.mk (PSet.ofNat n), alphabet] (mapsTo 0 1 2))
    (run : RunOn E op states initial (ZFSet.mk (PSet.ofNat n)) word
      (ZFSet.mk (PSet.ofNat (n+1))) trace)
    (initialIn : initial ∈ states)
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2))
    (update : {x : ZFSet.{0} // x ∈ states} → {x : ZFSet.{0} // x ∈ alphabet} →
      {x : ZFSet.{0} // x ∈ states})
    (updateSpec : ∀ (x : {x : ZFSet.{0} // x ∈ states})
      (a : {x : ZFSet.{0} // x ∈ alphabet}), StepValue E op x a (update x a)) :
    decodeFiniteGraph trace states (n+1) run.2.1 (Fin.last n) =
      Fin.foldl n (fun state i => update state (decodeFiniteGraph word alphabet n wordMap i))
        ⟨initial, initialIn⟩ := by
  apply finite_trace_eq_fold update n _ _ ⟨initial, initialIn⟩
  · apply Subtype.ext
    exact runOn_decoded_zero n run
  · intro i
    apply Subtype.ext
    let prior := decodeFiniteGraph trace states (n+1) run.2.1 i.castSucc
    let letter := decodeFiniteGraph word alphabet n wordMap i
    let next := decodeFiniteGraph trace states (n+1) run.2.1 i.succ
    obtain ⟨r, _, unique⟩ := existsUnique_stepValue E ZFUniverse.models_ZF cart maps
      prior.property letter.property
    have actual : StepValue E op prior letter next := runOn_decoded_step n wordMap run i
    exact (unique next ⟨next.property, actual⟩).trans
      (unique (update prior letter) ⟨(update prior letter).property, updateSpec prior letter⟩).symm


/-- A concrete internal `WordFold` has a standard length and agrees with the
ordinary finite fold of its decoded word. -/
theorem wordFold_decoded {w alphabet op states initial code result product : ZFSet.{0}}
    (hw : Realize E ![w] (omega 0))
    (fold : WordFold E w alphabet op states initial code result)
    (initialIn : initial ∈ states)
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2))
    (update : {x : ZFSet.{0} // x ∈ states} → {x : ZFSet.{0} // x ∈ alphabet} →
      {x : ZFSet.{0} // x ∈ states})
    (updateSpec : ∀ (x : {x : ZFSet.{0} // x ∈ states})
      (a : {x : ZFSet.{0} // x ∈ alphabet}), StepValue E op x a (update x a)) :
    ∃ (n : ℕ) (word : ZFSet.{0})
      (wordMap : Realize E ![word, ZFSet.mk (PSet.ofNat n), alphabet] (mapsTo 0 1 2)),
      OrderedPairSpec E code (ZFSet.mk (PSet.ofNat n)) word ∧
      result = (Fin.foldl n (fun state i =>
        update state (decodeFiniteGraph word alphabet n wordMap i)) ⟨initial, initialIn⟩).val := by
  obtain ⟨len, word, trace, runWord, codePair, finalEdge⟩ := fold
  obtain ⟨len', word', domain, lenIn, pair', wordMap, run⟩ := runWord
  obtain ⟨sameLen, sameWord⟩ := orderedPair_injective E codePair pair'
  subst len'
  subst word'
  obtain ⟨n, eqNum⟩ := internal_omega_mem_standard hw lenIn
  subst len
  have domainEq : domain = ZFSet.mk (PSet.ofNat (n+1)) := by
    apply ZFSet.ext
    intro x
    exact (run.1 x).trans (numeral_succ_spec n x).symm
  subst domain
  have lenInDomain : ZFSet.mk (PSet.ofNat n) ∈ ZFSet.mk (PSet.ofNat (n+1)) :=
    (numeral_mem_iff _ (n+1)).mpr ⟨n, Nat.lt_succ_self n, rfl⟩
  have traceMap := (realize_mapsTo E ![trace, ZFSet.mk (PSet.ofNat (n+1)), states] 0 1 2).mp run.2.1
  obtain ⟨v, _, unique⟩ := ((realize_functionOn E
    ![trace, ZFSet.mk (PSet.ofNat (n+1))] 0 1).mp traceMap.1).2 _ lenInDomain
  have lastEdge := decodeFiniteGraph_edge trace states (n+1) run.2.1 (Fin.last n)
  have valueEq : result = (decodeFiniteGraph trace states (n+1) run.2.1 (Fin.last n)).val :=
    (unique result finalEdge).trans (unique _ lastEdge).symm
  refine ⟨n, word, wordMap, codePair, ?_⟩
  exact valueEq.trans (congrArg Subtype.val
    (runOn_decoded_fold n wordMap run initialIn cart maps update updateSpec))


/-- Every standard numeral belongs to the concrete model's internal omega. -/
theorem numeral_mem_internal_omega {w : ZFSet.{0}} (hw : Realize E ![w] (omega 0)) (n : ℕ) :
    ZFSet.mk (PSet.ofNat n) ∈ w := by
  have ind := ((realize_omega E ![w] 0).mp hw).1
  induction n with
  | zero =>
    obtain ⟨z, hz, empty⟩ := ind.1
    have zEq : z = (∅ : ZFSet.{0}) := (ZFSet.eq_empty z).mpr empty
    change (∅ : ZFSet.{0}) ∈ w
    simpa [zEq] using hz
  | succ n ih =>
    obtain ⟨next, nextIn, nextSpec⟩ := ind.2 (ZFSet.mk (PSet.ofNat n)) ih
    have eq : next = ZFSet.mk (PSet.ofNat (n+1)) := by
      apply ZFSet.ext
      intro x
      exact (nextSpec x).trans (numeral_succ_spec n x).symm
    simpa [eq] using nextIn


/-- An ordinary finite word and its fold can be represented by an internal
word code and internal fold in the concrete model. -/
theorem wordFold_encoded {w alphabet op states initial product : ZFSet.{0}}
    (hw : Realize E ![w] (omega 0)) (initialIn : initial ∈ states)
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2))
    (update : {x : ZFSet.{0} // x ∈ states} → {x : ZFSet.{0} // x ∈ alphabet} →
      {x : ZFSet.{0} // x ∈ states})
    (updateSpec : ∀ (x : {x : ZFSet.{0} // x ∈ states})
      (a : {x : ZFSet.{0} // x ∈ alphabet}), StepValue E op x a (update x a))
    (n : ℕ) (letters : Fin n → {x : ZFSet.{0} // x ∈ alphabet}) :
    ∃ result, WordFold E w alphabet op states initial
      (ZFSet.pair (ZFSet.mk (PSet.ofNat n))
        (encodeFiniteGraph n (fun i => (letters i).val))) result ∧
      result = (Fin.foldl n (fun state i => update state (letters i)) ⟨initial, initialIn⟩).val := by
  let graph := encodeFiniteGraph n (fun i => (letters i).val)
  let code := ZFSet.pair (ZFSet.mk (PSet.ofNat n)) graph
  have wordMap := encodeFiniteGraph_maps alphabet n (fun i => (letters i).val) (fun i => (letters i).property)
  have codePair : OrderedPairSpec E code (ZFSet.mk (PSet.ofNat n)) graph :=
    (InternalF2Witness.pair_spec _ _ _).mpr rfl
  have codeOK : Realize E ![w, alphabet, code] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr
      ⟨_, numeral_mem_internal_omega hw n, graph, wordMap, codePair⟩
  obtain ⟨result, ⟨_, foldRealize⟩, _⟩ :=
    existsUnique_wordFold E ZFUniverse.models_ZF hw cart maps initialIn codeOK
  have fold : WordFold E w alphabet op states initial code result :=
    (realize_wordFold E ![w, alphabet, op, states, initial, code, result] 0 1 2 3 4 5 6).mp foldRealize
  obtain ⟨m, word, wordMap', pair', resultEq⟩ :=
    wordFold_decoded hw fold initialIn cart maps update updateSpec
  obtain ⟨numEq, graphEq⟩ := orderedPair_injective E pair' codePair
  have mEq : m = n := numeral_injective numEq
  subst m
  subst word
  have decodeEq : decodeFiniteGraph graph alphabet n wordMap' = letters := by
    simpa [graph] using decode_encode_finiteGraph alphabet n letters
  rw [decodeEq] at resultEq
  exact ⟨result, fold, resultEq⟩

end OAI.PartitionConsistency.InternalConcreteBasisBridge
#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.runOn_decoded_step

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.runOn_decoded_zero

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.finite_trace_eq_fold

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.runOn_decoded_fold

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.wordFold_decoded

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.numeral_mem_internal_omega

#print axioms OAI.PartitionConsistency.InternalConcreteBasisBridge.wordFold_encoded
