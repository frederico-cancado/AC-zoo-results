import InternalWordFoldInvariant

/-! Position-dependent first-order invariants for internal finite runs. -/

namespace OAI.PartitionConsistency.InternalIndexedFoldInvariant

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold
open InternalFunctionVectorSpace InternalFields InternalScalarActionLaws InternalPointwiseLaws
open InternalSubspaceCosets InternalPivotEliminationOperation
open InternalFiniteLinearOrder InternalCanonicalPivotCoordinates InternalWordFoldInvariant

variable {M : Type*} (E : M → M → Prop)

private def indexedTraceInvariant {n : ℕ} (p : Formula (n + 2)) : Formula (n + 3) :=
  let k : Fin (n + 4) := (Fin.last n).castSucc.castSucc.castSucc
  let trace : Fin (n + 4) := (Fin.last (n + 1)).castSucc.castSucc
  let index : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let state : Fin (n + 4) := Fin.last (n + 3)
  let env : Fin (n + 2) → Fin (n + 4) :=
    Fin.snoc (Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc) index) state
  .all (((Formula.mem index k).conj (edge trace index state)).imp (rename env p))

private theorem realize_indexedTraceInvariant {n : ℕ} (p : Formula (n + 2)) (params : Fin n → M)
    (k trace index : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc params k) trace) index) (indexedTraceInvariant p) ↔
      ∀ state, E index k → EdgeSpec E trace index state → Realize E (Fin.snoc (Fin.snoc params index) state) p := by
  have env (state : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params k) trace) index) state) ∘
        Fin.snoc (Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc)
          ((Fin.last (n + 2)).castSucc)) (Fin.last (n + 3)) = Fin.snoc (Fin.snoc params index) state := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  simp only [indexedTraceInvariant, Realize, realize_rename, realize_edge, Fin.snoc_castSucc, Fin.snoc_last, env]
  exact forall_congr' fun _ => and_imp

/-- An invariant may refer to both the current internal position and state. -/
theorem wordRun_preserves_indexedFormula {n : ℕ} (model : Models E ZF)
    (p : Formula (n + 2)) (params : Fin n → M)
    {w alphabet op states initial length word k trace : M}
    (hOmega : Realize E ![w] (omega 0)) (lengthIn : E length w)
    (wordMap : Realize E ![word, length, alphabet] (mapsTo 0 1 2))
    (run : RunOn E op states initial length word k trace)
    (base : ∀ z, EmptySpec E z → Realize E (Fin.snoc (Fin.snoc params z) initial) p)
    (step : ∀ i j state letter next, E i length → SuccessorSpec E j i → E state states →
      EdgeSpec E word i letter → Realize E (Fin.snoc (Fin.snoc params i) state) p →
      StepValue E op state letter next → Realize E (Fin.snoc (Fin.snoc params j) next) p) :
    ∀ i, E i k → ∀ state, EdgeSpec E trace i state → Realize E (Fin.snoc (Fin.snoc params i) state) p := by
  obtain ⟨k', hk', nextK⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 length lengthIn
  have kIn : E k w := (successor_unique E model run.1 nextK).symm ▸ hk'
  have ordW := omega_is_ordinal E model hOmega
  have ordK := ordinal_of_mem E model ordW kIn
  have wordInfo := (realize_mapsTo E ![word, length, alphabet] 0 1 2).mp wordMap
  have traceInfo := (realize_mapsTo E ![trace, k, states] 0 1 2).mp run.2.1
  let invariantParams : Fin (n + 2) → M := Fin.snoc (Fin.snoc params k) trace
  have all := omega_induction E model hOmega (indexedTraceInvariant p) invariantParams (by
    intro i _ empty
    apply (realize_indexedTraceInvariant E p params k trace i).mpr
    intro state hi edge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![trace, k] 0 1).mp traceInfo.1).2 i hi
    have same := (unique state edge).trans (unique initial (run.2.2.1 i empty)).symm
    exact same.symm ▸ base i empty) (by
    intro i j _ _ successor ih
    apply (realize_indexedTraceInvariant E p params k trace j).mpr
    intro next hj edgeNext
    have hiK := ordinal_transitive E ordK hj ((successor i).mpr (.inr rfl))
    have hiLength : E i length := ((run.1 i).mp hiK).elim id (fun eq => by
      subst length
      have same := successor_unique E model successor run.1
      exact (mem_irrefl E model k (same ▸ hj)).elim)
    obtain ⟨state, stateEdge, _⟩ := ((realize_functionOn E ![trace, k] 0 1).mp traceInfo.1).2 i hiK
    obtain ⟨letter, letterEdge, _⟩ := ((realize_functionOn E ![word, length] 0 1).mp wordInfo.1).2 i hiLength
    have old := (realize_indexedTraceInvariant E p params k trace i).mp ih state hiK stateEdge
    exact step i j state letter next hiLength successor (traceInfo.2 i state hiK stateEdge) letterEdge old
      (run.2.2.2 i j state letter next hiLength successor stateEdge letterEdge edgeNext))
  intro i hi state edge
  exact (realize_indexedTraceInvariant E p params k trace i).mp
    (all i (ordinal_transitive E ordW kIn hi)) state hi edge

/-- The final state of a fold satisfies the position-dependent invariant at
the word's internal length. -/
theorem wordFold_preserves_indexedFormula {n : ℕ} (model : Models E ZF)
    (p : Formula (n + 2)) (params : Fin n → M)
    {w alphabet op states initial code result length word : M}
    (hOmega : Realize E ![w] (omega 0))
    (pair : OrderedPairSpec E code length word)
    (fold : WordFold E w alphabet op states initial code result)
    (base : ∀ z, EmptySpec E z → Realize E (Fin.snoc (Fin.snoc params z) initial) p)
    (step : ∀ i j state letter next, E i length → SuccessorSpec E j i → E state states →
      EdgeSpec E word i letter → Realize E (Fin.snoc (Fin.snoc params i) state) p →
      StepValue E op state letter next → Realize E (Fin.snoc (Fin.snoc params j) next) p) :
    Realize E (Fin.snoc (Fin.snoc params length) result) p := by
  obtain ⟨n', word', trace, wordRun, pair', finalEdge⟩ := fold
  obtain ⟨sameN, sameWord⟩ := orderedPair_injective E pair' pair
  subst n'
  subst word'
  obtain ⟨n', word', k, hn, pair', wordMap, run⟩ := wordRun
  obtain ⟨sameN, sameWord⟩ := orderedPair_injective E pair' pair
  subst n'
  subst word'
  exact wordRun_preserves_indexedFormula E model p params hOmega hn wordMap run base step
    length ((run.1 length).mpr (.inr rfl)) result finalEdge

private def clearedPrefix : Formula 5 :=
  (Formula.mem 4 0).conj (.all (.all ((Formula.mem 5 3).imp ((edge 1 5 6).imp (edge 4 6 2)))))

private theorem realize_clearedPrefix (subspace tags zero index state : M) :
    Realize E (Fin.snoc (Fin.snoc ![subspace, tags, zero] index) state) clearedPrefix ↔
      E state subspace ∧ ∀ i pivot, E i index → EdgeSpec E tags i pivot → EdgeSpec E state pivot zero := by
  simp [clearedPrefix, Realize, realize_edge]

/-- Clearing pivots in increasing order preserves all previously cleared
entries. Thus every pivot in the finite list is zero in the final vector. -/
theorem increasingPivotClearFold_clears_all (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd zeroVector action
      alphabet operation subspace relation initial code result length word tags : M}
    (hOmega : Realize E ![w] (omega 0)) (lengthIn : E length w)
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (operationSpec : ∀ vector letter pivot row result, E vector vectors → E pivot domain → E row vectors →
      OrderedPairSpec E letter pivot row → (StepValue E operation vector letter result ↔
        PivotClear E scalars add zero action vectorAdd vector pivot row result))
    (pair : OrderedPairSpec E code length word)
    (fold : WordFold E w alphabet operation vectors initial code result)
    (initialSub : E initial subspace)
    (tagsMap : Realize E ![tags, length, domain] (mapsTo 0 1 2))
    (increasing : ∀ i j p q, E i length → E j length → E i j →
      EdgeSpec E tags i p → EdgeSpec E tags j q → EdgeSpec E relation p q)
    (letters : ∀ i letter, E i length → EdgeSpec E word i letter →
      ∃ pivot row, EdgeSpec E tags i pivot ∧ E row subspace ∧ OrderedPairSpec E letter pivot row ∧
        EdgeSpec E row pivot one ∧ ∀ earlier, E earlier domain → EdgeSpec E relation earlier pivot →
          EdgeSpec E row earlier zero) :
    E result subspace ∧ ∀ i pivot, E i length → EdgeSpec E tags i pivot → EdgeSpec E result pivot zero := by
  apply (realize_clearedPrefix E subspace tags zero length result).mp
  apply wordFold_preserves_indexedFormula E model clearedPrefix ![subspace, tags, zero] hOmega pair fold
  · intro z empty
    apply (realize_clearedPrefix E subspace tags zero z initial).mpr
    exact ⟨initialSub, fun i _ hi _ => (empty i hi).elim⟩
  · intro i j state letter next hi successor stateIn wordEdge invariant operationStep
    obtain ⟨stateSub, cleared⟩ := (realize_clearedPrefix E subspace tags zero i state).mp invariant
    obtain ⟨pivot, row, tag, rowSub, letterPair, rowOne, earlierZero⟩ := letters i letter hi wordEdge
    have tagInfo := (realize_mapsTo E ![tags, length, domain] 0 1 2).mp tagsMap
    have pivotIn := tagInfo.2 i pivot hi tag
    have clear := (operationSpec state letter pivot row next stateIn pivotIn (sub.subset row rowSub) letterPair).mp operationStep
    obtain ⟨nextSub, nextPivot, preserve⟩ :=
      pivotClear_normalized_properties E model field actionSpec pointwise sub pivotIn stateSub rowSub rowOne clear
    apply (realize_clearedPrefix E subspace tags zero j next).mpr
    refine ⟨nextSub, fun k p hk kp => ?_⟩
    rcases (successor k).mp hk with before | equal
    · have ordLength := ordinal_of_mem E model (omega_is_ordinal E model hOmega) lengthIn
      have hkLength := ordinal_transitive E ordLength hi before
      have pIn := tagInfo.2 k p hkLength kp
      have rowZero := earlierZero p pIn (increasing k i p pivot hkLength hi before kp tag)
      exact preserve p zero pIn rowZero (cleared k p before kp)
    · subst k
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, length] 0 1).mp tagInfo.1).2 i hi
      have same := (unique p kp).trans (unique pivot tag).symm
      exact same.symm ▸ nextPivot

/-- A leading-normalized row becomes fully normalized when a fold clears all
later pivots in increasing order. The ordered word and its completeness are
explicit inputs; their construction is separate. -/
theorem laterPivotClearFold_normalizes_row (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd zeroVector action
      alphabet operation subspace relation pivots pivot initial code result length word tags : M}
    (hOmega : Realize E ![w] (omega 0)) (lengthIn : E length w)
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (linear : LinearOn E relation domain) (pivotsSub : ∀ p, E p pivots → E p domain)
    (pivotIn : E pivot pivots)
    (operationSpec : ∀ vector letter p row output, E vector vectors → E p domain → E row vectors →
      OrderedPairSpec E letter p row → (StepValue E operation vector letter output ↔
        PivotClear E scalars add zero action vectorAdd vector p row output))
    (pair : OrderedPairSpec E code length word)
    (fold : WordFold E w alphabet operation vectors initial code result)
    (initialSub : E initial subspace) (initialOne : EdgeSpec E initial pivot one)
    (initialEarlier : ∀ q, E q domain → EdgeSpec E relation q pivot → EdgeSpec E initial q zero)
    (tagsMap : Realize E ![tags, length, domain] (mapsTo 0 1 2))
    (increasing : ∀ i j p q, E i length → E j length → E i j →
      EdgeSpec E tags i p → EdgeSpec E tags j q → EdgeSpec E relation p q)
    (laterComplete : ∀ q, E q pivots → EdgeSpec E relation pivot q →
      ∃ i, E i length ∧ EdgeSpec E tags i q)
    (letters : ∀ i letter, E i length → EdgeSpec E word i letter →
      ∃ p row, EdgeSpec E tags i p ∧ E row subspace ∧ OrderedPairSpec E letter p row ∧
        EdgeSpec E relation pivot p ∧ EdgeSpec E row p one ∧
        ∀ earlier, E earlier domain → EdgeSpec E relation earlier p → EdgeSpec E row earlier zero) :
    NormalizedPivotRow E subspace pivots zero one pivot result := by
  have pivotDomain := pivotsSub pivot pivotIn
  have simpleLetters (i letter : M) (hi : E i length) (edge : EdgeSpec E word i letter) :
      ∃ p row, EdgeSpec E tags i p ∧ E row subspace ∧ OrderedPairSpec E letter p row ∧
        EdgeSpec E row p one ∧ ∀ earlier, E earlier domain → EdgeSpec E relation earlier p →
          EdgeSpec E row earlier zero := by
    obtain ⟨p, row, tag, rowSub, letterPair, _, rowOne, earlier⟩ := letters i letter hi edge
    exact ⟨p, row, tag, rowSub, letterPair, rowOne, earlier⟩
  obtain ⟨resultSub, cleared⟩ := increasingPivotClearFold_clears_all E model hOmega lengthIn field
    actionSpec pointwise sub operationSpec pair fold initialSub tagsMap increasing simpleLetters
  have preserveBefore (q a : M) (qIn : E q domain) (qBefore : q = pivot ∨ EdgeSpec E relation q pivot)
      (initialEdge : EdgeSpec E initial q a) : EdgeSpec E result q a := by
    have everyRow (i letter : M) (hi : E i length) (edge : EdgeSpec E word i letter) :
        ∃ p row, E p domain ∧ E row subspace ∧ OrderedPairSpec E letter p row ∧
          EdgeSpec E row p one ∧ EdgeSpec E row q zero := by
      obtain ⟨p, row, tag, rowSub, letterPair, later, rowOne, earlier⟩ := letters i letter hi edge
      have tagInfo := (realize_mapsTo E ![tags, length, domain] 0 1 2).mp tagsMap
      have pIn := tagInfo.2 i p hi tag
      have qBeforeP : EdgeSpec E relation q p := by
        rcases qBefore with equal | before
        · exact equal.symm ▸ later
        · exact linear.2.1 q pivot p qIn pivotDomain pIn before later
      exact ⟨p, row, pIn, rowSub, letterPair, rowOne, earlier q qIn qBeforeP⟩
    exact (pivotClearFold_preserves_coordinate E model hOmega field actionSpec pointwise sub operationSpec pair fold
      initialSub qIn initialEdge everyRow).2
  have resultPivot := preserveBefore pivot one pivotDomain (.inl rfl) initialOne
  have resultMap := (realize_mapsTo E ![result, domain, scalars] 0 1 2).mp
    (actionSpec.1 result (sub.subset result resultSub))
  refine ⟨resultSub, ?_⟩
  intro q a qPivot
  have qIn := pivotsSub q qPivot
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![result, domain] 0 1).mp resultMap.1).2 q qIn
  rcases linear.2.2 q pivot qIn pivotDomain with equal | before | after
  · subst q
    constructor
    · intro edge
      exact .inl ⟨rfl, (unique a edge).trans (unique one resultPivot).symm⟩
    · rintro (⟨_, rfl⟩ | ⟨ne, _⟩)
      · exact resultPivot
      · exact (ne rfl).elim
  · have resultZero := preserveBefore q zero qIn (.inr before) (initialEarlier q qIn before)
    have ne : q ≠ pivot := fun equal => linear.1 pivot pivotDomain (equal ▸ before)
    constructor
    · intro edge
      exact .inr ⟨ne, (unique a edge).trans (unique zero resultZero).symm⟩
    · rintro (⟨equal, _⟩ | ⟨_, rfl⟩)
      · exact (ne equal).elim
      · exact resultZero
  · obtain ⟨i, hi, tag⟩ := laterComplete q qPivot after
    have resultZero := cleared i q hi tag
    have ne : q ≠ pivot := fun equal => linear.1 pivot pivotDomain (equal ▸ after)
    constructor
    · intro edge
      exact .inr ⟨ne, (unique a edge).trans (unique zero resultZero).symm⟩
    · rintro (⟨equal, _⟩ | ⟨_, rfl⟩)
      · exact (ne equal).elim
      · exact resultZero

#print axioms wordRun_preserves_indexedFormula
#print axioms wordFold_preserves_indexedFormula
#print axioms increasingPivotClearFold_clears_all
#print axioms laterPivotClearFold_normalizes_row

end OAI.PartitionConsistency.InternalIndexedFoldInvariant
