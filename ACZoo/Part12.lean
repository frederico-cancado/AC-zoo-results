module

public import ACZoo.Part01
public import ACZoo.Part03
public import ACZoo.Part06
public import ACZoo.Part07
public import ACZoo.Part08
public import ACZoo.Part09
public import ACZoo.Part11

@[expose] public section

/- InternalIndexedFoldInvariant · Frederico Cançado, CC BY 4.0. -/
section

/-! Position-dependent first-order invariants for internal finite runs. -/

namespace OAI.PartitionConsistency.InternalIndexedFoldInvariant

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold
open InternalFunctionVectorSpace InternalFields InternalScalarActionLaws InternalPointwiseLaws
open InternalSubspaceCosets InternalPivotEliminationOperation
open InternalFiniteLinearOrder InternalCanonicalPivotCoordinates InternalWordFoldInvariant

variable {M : Type*} (E : M → M → Prop)

def indexedTraceInvariant {n : ℕ} (p : Formula (n + 2)) : Formula (n + 3) :=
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

def clearedPrefix : Formula 5 :=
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






end OAI.PartitionConsistency.InternalIndexedFoldInvariant

end

/- InternalFinitePivotWitnesses · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite choice assembles leading-normalized witnesses for all pivots. -/

namespace OAI.PartitionConsistency.InternalFinitePivotWitnesses

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalFunctionVectorSpace InternalFunctionSpaces InternalFields InternalScalarActionLaws
open InternalSubspaceCosets InternalCanonicalPivotCoordinates InternalPivotRowNormalization
open InternalFiniteChoice InternalFiniteOrdinalTypes InternalFiniteSets InternalFiniteRanges

variable {M : Type*} (E : M → M → Prop)

/-- A family whose members are supported in a finite coordinate set has
only finitely many possible pivot coordinates. -/
theorem pivots_finite_of_finiteSupportBound (model : Models E ZF)
    {family domain zero relation pivots support : M}
    (supportFinite : Realize E ![support] finiteFormula)
    (bounded : ∀ vector coordinate value, E vector family → EdgeSpec E vector coordinate value →
      value ≠ zero → E coordinate support)
    (pivotSpec : ∀ p, E p pivots ↔ PivotCoordinate E family domain zero relation p) :
    Realize E ![pivots] finiteFormula := by
  apply finite_of_subset E model supportFinite
  intro p hp
  obtain ⟨_, vector, value, hv, edge, ne, _⟩ := (pivotSpec p).mp hp
  exact bounded vector p value hv edge ne

def indexedLeadingRow : Formula 7 :=
  .ex ((edge 4 5 7).conj ((edge 6 7 2).conj
    (.all (((Formula.mem 8 0).conj (edge 3 8 7)).imp (edge 6 8 1)))))

private theorem realize_indexedLeadingRow (domain zero one relation enumeration i row : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, zero, one, relation, enumeration] i) row) indexedLeadingRow ↔
      ∃ pivot, EdgeSpec E enumeration i pivot ∧ EdgeSpec E row pivot one ∧
        ∀ earlier, E earlier domain → EdgeSpec E relation earlier pivot → EdgeSpec E row earlier zero := by
  simp [indexedLeadingRow, Realize, realize_edge, Fin.snoc, Fin.castLT]

/-- A finite pivot set admits one internal family of leading-normalized
witnesses. The selection uses finite choice proved in ZF. -/
theorem exists_finite_leadingWitnessFamily (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      subspace relation pivots : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (pivotsFinite : Realize E ![pivots] finiteFormula)
    (pivotSpec : ∀ p, E p pivots ↔ PivotCoordinate E subspace domain zero relation p) :
    ∃ rows, Realize E ![rows, pivots, subspace] (mapsTo 0 1 2) ∧
      ∀ pivot row, E pivot pivots → EdgeSpec E rows pivot row →
        EdgeSpec E row pivot one ∧ ∀ earlier, E earlier domain →
          EdgeSpec E relation earlier pivot → EdgeSpec E row earlier zero := by
  obtain ⟨w', hw', n, hn, enumeration, enumInj, enumSurj⟩ := (realize_finiteFormula E pivots).mp pivotsFinite
  have omegaEq := omega_unique E model hw' omegaSpec
  subst w'
  have enumInfo := (realize_injection E ![enumeration, n, pivots] 0 1 2).mp enumInj
  have enumMap := (realize_mapsTo E ![enumeration, n, pivots] 0 1 2).mp enumInfo.1
  let params : Fin 5 → M := ![domain, zero, one, relation, enumeration]
  have candidates (i : M) (hi : E i n) : ∃ row, E row subspace ∧
      Realize E (Fin.snoc (Fin.snoc params i) row) indexedLeadingRow := by
    obtain ⟨pivot, edge, _⟩ := ((realize_functionOn E ![enumeration, n] 0 1).mp enumMap.1).2 i hi
    have pivotIn := enumMap.2 i pivot hi edge
    obtain ⟨row, rowIn, rowOne, earlier⟩ :=
      pivot_has_normalized_leadingWitness E model field space actionSpec sub ((pivotSpec pivot).mp pivotIn)
    exact ⟨row, rowIn, (realize_indexedLeadingRow E domain zero one relation enumeration i row).mpr
      ⟨pivot, edge, rowOne, earlier⟩⟩
  obtain ⟨selected, selectedOn, selectedSpec⟩ :=
    exists_bounded_finiteChoiceGraph E model omegaSpec hn indexedLeadingRow params candidates
  have selectedMap : Realize E ![selected, n, subspace] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![selected, n, subspace] 0 1 2).mpr
      ⟨selectedOn, fun i row hi edge => (selectedSpec i row hi edge).1⟩
  obtain ⟨inverse, inverseInj, _, inverseEdges⟩ := exists_inverse_bijection E model enumInj enumSurj
  have inverseMap := ((realize_injection E ![inverse, pivots, n] 0 1 2).mp inverseInj).1
  have inverseInfo := (realize_mapsTo E ![inverse, pivots, n] 0 1 2).mp inverseMap
  obtain ⟨rows, rowsMap, rowsEdges⟩ := exists_composition E model inverseMap selectedMap
  refine ⟨rows, rowsMap, ?_⟩
  intro pivot row pivotIn edge
  obtain ⟨_, i, inverseEdge, selectedEdge⟩ := (rowsEdges pivot row).mp edge
  have hi := inverseInfo.2 pivot i pivotIn inverseEdge
  obtain ⟨other, enumOther, rowOne, earlier⟩ :=
    (realize_indexedLeadingRow E domain zero one relation enumeration i row).mp
      (selectedSpec i row hi selectedEdge).2
  have enumPivot := ((inverseEdges pivot i).mp inverseEdge).2.2
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![enumeration, n] 0 1).mp enumMap.1).2 i hi
  have equal := (unique other enumOther).trans (unique pivot enumPivot).symm
  subst other
  exact ⟨rowOne, earlier⟩




end OAI.PartitionConsistency.InternalFinitePivotWitnesses

end

/- InternalNormalizedPivotRowExists · Frederico Cançado, CC BY 4.0. -/
section

/-! Construct a fully normalized pivot row by a finite elimination fold. -/

namespace OAI.PartitionConsistency.InternalNormalizedPivotRowExists

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteRanges InternalFiniteLinearOrder InternalWellOrderCodes InternalSortedFiniteSubsets
open InternalWordCodes InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFields
open InternalScalarActionLaws InternalPointwiseLaws InternalSubspaceCosets InternalCanonicalPivotCoordinates
open InternalFinitePivotWitnesses InternalFiniteLinearSortedSupports InternalPivotEliminationOperation
open InternalIndexedFoldInvariant

variable {M : Type*} (E : M → M → Prop)

def laterMember : Formula 3 := edge 0 1 2

private theorem realize_laterMember (relation pivot q : M) :
    Realize E (Fin.snoc ![relation, pivot] q) laterMember ↔ EdgeSpec E relation pivot q := by
  simp only [laterMember, realize_edge]
  rfl

def pairedRow : Formula 4 :=
  .ex (.ex ((edge 0 2 4).conj ((edge 1 4 5).conj (orderedPair 3 4 5))))

private theorem realize_pairedRow (tags rows i letter : M) :
    Realize E (Fin.snoc (Fin.snoc ![tags, rows] i) letter) pairedRow ↔
      ∃ pivot row, EdgeSpec E tags i pivot ∧ EdgeSpec E rows pivot row ∧ OrderedPairSpec E letter pivot row := by
  simp [pairedRow, Realize, realize_edge, realize_orderedPair]

/-- For a finite pivot set, every pivot has a fully normalized row in the
subspace. The witnesses for different pivots are assembled using finite
choice; uniqueness is established separately. -/
theorem exists_normalizedPivotRow (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      subspace relation pivots pivot : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (linear : LinearOn E relation domain) (pivotsFinite : Realize E ![pivots] finiteFormula)
    (pivotSpec : ∀ p, E p pivots ↔ PivotCoordinate E subspace domain zero relation p)
    (pivotIn : E pivot pivots) : ∃ row, NormalizedPivotRow E subspace pivots zero one pivot row := by
  have pivotsSub (p : M) (hp : E p pivots) : E p domain := ((pivotSpec p).mp hp).1
  have pivotDomain := pivotsSub pivot pivotIn
  obtain ⟨rows, rowsMap, rowsSpec⟩ := exists_finite_leadingWitnessFamily E model omegaSpec field space actionSpec sub pivotsFinite pivotSpec
  have rowsInfo := (realize_mapsTo E ![rows, pivots, subspace] 0 1 2).mp rowsMap
  obtain ⟨initial, initialEdge, _⟩ := ((realize_functionOn E ![rows, pivots] 0 1).mp rowsInfo.1).2 pivot pivotIn
  have initialSub := rowsInfo.2 pivot initial pivotIn initialEdge
  obtain ⟨initialOne, initialEarlier⟩ := rowsSpec pivot initial pivotIn initialEdge
  obtain ⟨later, laterRaw⟩ := (realize_separation E laterMember).mp
    (model _ (IsZFAxiom.separation laterMember)) ![relation, pivot] pivots
  have laterSpec (q : M) : E q later ↔ E q pivots ∧ EdgeSpec E relation pivot q :=
    (laterRaw q).trans (and_congr_right fun _ => realize_laterMember E relation pivot q)
  have laterFinite := finite_of_subset E model pivotsFinite (fun q h => ((laterSpec q).mp h).1)
  have laterSub (q : M) (h : E q later) : E q domain := pivotsSub q ((laterSpec q).mp h).1
  obtain ⟨sorted, sortedSpec, _⟩ := exists_unique_linearSortedCode E model omegaSpec linear laterFinite laterSub
  obtain ⟨length, forward, tags, lengthIn, presentation, tagsInj, tagsSurj, inverseEdges, _⟩ := sortedSpec
  have tagsInfo := (realize_injection E ![tags, length, later] 0 1 2).mp tagsInj
  have tagsLater := (realize_mapsTo E ![tags, length, later] 0 1 2).mp tagsInfo.1
  have tagsMap : Realize E ![tags, length, domain] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, length, domain] 0 1 2).mpr
      ⟨tagsLater.1, fun i q hi edge => laterSub q (tagsLater.2 i q hi edge)⟩
  have increasing (i j p q : M) (hi : E i length) (hj : E j length) (before : E i j)
      (ip : EdgeSpec E tags i p) (jq : EdgeSpec E tags j q) : EdgeSpec E relation p q := by
    have hp := tagsLater.2 i p hi ip
    have hq := tagsLater.2 j q hj jq
    have fp := ((inverseEdges i p).mp ip).2.2
    have fq := ((inverseEdges j q).mp jq).2.2
    exact (presentation.order p q i j hp hq fp fq).mpr before
  obtain ⟨alphabet, product, operation, alphabetCart, productCart, operationMap, operationSpec⟩ :=
    exists_pivotClearOperation E model field space actionSpec.1
  have total (i : M) (hi : E i length) :
      ∃! letter, Realize E (Fin.snoc (Fin.snoc ![tags, rows] i) letter) pairedRow := by
    obtain ⟨p, tag, tagUnique⟩ := ((realize_functionOn E ![tags, length] 0 1).mp tagsLater.1).2 i hi
    have pLater := tagsLater.2 i p hi tag
    have pPivot := ((laterSpec p).mp pLater).1
    obtain ⟨row, rowEdge, rowUnique⟩ := ((realize_functionOn E ![rows, pivots] 0 1).mp rowsInfo.1).2 p pPivot
    obtain ⟨letter, letterPair⟩ := orderedPair_exists E model p row
    refine ⟨letter, (realize_pairedRow E tags rows i letter).mpr ⟨p, row, tag, rowEdge, letterPair⟩, ?_⟩
    intro other otherSpec
    obtain ⟨p', row', tag', rowEdge', otherPair⟩ := (realize_pairedRow E tags rows i other).mp otherSpec
    have sameP := (tagUnique p' tag').trans (tagUnique p tag).symm
    subst p'
    have sameRow := (rowUnique row' rowEdge').trans (rowUnique row rowEdge).symm
    subst row'
    exact orderedPair_unique E model otherPair letterPair
  obtain ⟨word, wordOn, wordEdgesRaw⟩ := exists_functionGraph E model pairedRow ![tags, rows] length total
  have wordEdges (i letter : M) : EdgeSpec E word i letter ↔ E i length ∧
      ∃ p row, EdgeSpec E tags i p ∧ EdgeSpec E rows p row ∧ OrderedPairSpec E letter p row :=
    (realize_edge E ![word, i, letter] 0 1 2).symm.trans
      ((wordEdgesRaw i letter).trans (and_congr_right fun _ => realize_pairedRow E tags rows i letter))
  have wordMap : Realize E ![word, length, alphabet] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![word, length, alphabet] 0 1 2).mpr ⟨wordOn, ?_⟩
    intro i letter hi edge
    obtain ⟨_, p, row, tag, rowEdge, letterPair⟩ := (wordEdges i letter).mp edge
    have pLater := tagsLater.2 i p hi tag
    have pPivot := ((laterSpec p).mp pLater).1
    exact ((realize_cartesian E ![alphabet, domain, vectors] 0 1 2).mp alphabetCart letter).mpr
      ⟨p, row, laterSub p pLater, sub.subset row (rowsInfo.2 p row pPivot rowEdge), letterPair⟩
  obtain ⟨code, codePair⟩ := orderedPair_exists E model length word
  have codeSpec := (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨length, lengthIn, word, wordMap, codePair⟩
  obtain ⟨result, ⟨_, foldFormula⟩, _⟩ :=
    existsUnique_wordFold E model omegaSpec productCart operationMap (sub.subset initial initialSub) codeSpec
  have fold := (realize_wordFold E ![w, alphabet, operation, vectors, initial, code, result] 0 1 2 3 4 5 6).mp foldFormula
  have laterComplete (q : M) (hq : E q pivots) (after : EdgeSpec E relation pivot q) :
      ∃ i, E i length ∧ EdgeSpec E tags i q :=
    ((realize_surjection E ![tags, length, later] 0 1 2).mp tagsSurj).2 q ((laterSpec q).mpr ⟨hq, after⟩)
  have letters (i letter : M) (hi : E i length) (edge : EdgeSpec E word i letter) :
      ∃ p row, EdgeSpec E tags i p ∧ E row subspace ∧ OrderedPairSpec E letter p row ∧
        EdgeSpec E relation pivot p ∧ EdgeSpec E row p one ∧
        ∀ earlier, E earlier domain → EdgeSpec E relation earlier p → EdgeSpec E row earlier zero := by
    obtain ⟨_, p, row, tag, rowEdge, letterPair⟩ := (wordEdges i letter).mp edge
    have pLater := tagsLater.2 i p hi tag
    obtain ⟨pPivot, after⟩ := (laterSpec p).mp pLater
    obtain ⟨rowOne, earlier⟩ := rowsSpec p row pPivot rowEdge
    exact ⟨p, row, tag, rowsInfo.2 p row pPivot rowEdge, letterPair, after, rowOne, earlier⟩
  exact ⟨result, laterPivotClearFold_normalizes_row E model omegaSpec lengthIn field actionSpec pointwise sub
    linear pivotsSub pivotIn operationSpec codePair fold initialSub initialOne initialEarlier tagsMap increasing laterComplete letters⟩

/-- Each pivot of a finite pivot set has exactly one fully normalized row. -/
theorem existsUnique_normalizedPivotRow (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      subspace relation pivots pivot : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (linear : LinearOn E relation domain) (pivotsFinite : Realize E ![pivots] finiteFormula)
    (pivotSpec : ∀ p, E p pivots ↔ PivotCoordinate E subspace domain zero relation p)
    (pivotIn : E pivot pivots) : ∃! row, NormalizedPivotRow E subspace pivots zero one pivot row := by
  obtain ⟨row, rowSpec⟩ := exists_normalizedPivotRow E model omegaSpec field space actionSpec pointwise sub
    linear pivotsFinite pivotSpec pivotIn
  have pivotsSub (p : M) (hp : E p pivots) : E p domain := ((pivotSpec p).mp hp).1
  have coverage (v : M) (hv : E v subspace) (ne : v ≠ zeroVector) : ∃ p a,
      E p pivots ∧ EdgeSpec E v p a ∧ a ≠ zero := by
    obtain ⟨p, a, hp, edge, aNe, earlier⟩ := nonzero_has_leastCoordinate E model finite space.additiveGroup.1
      zeroValues linear (sub.subset v hv) ne
    exact ⟨p, a, (pivotSpec p).mpr ⟨hp, v, a, hv, edge, aNe, earlier⟩, edge, aNe⟩
  exact ⟨row, rowSpec, fun other otherSpec => normalizedPivotRow_unique E model field space finite pointwise
    zeroValues sub pivotsSub coverage otherSpec rowSpec⟩




end OAI.PartitionConsistency.InternalNormalizedPivotRowExists

end

/- InternalNormalizedPivotRows · Frederico Cançado, CC BY 4.0. -/
section

/-! Collecting the unique normalized rows and proving their independence. -/

namespace OAI.PartitionConsistency.InternalNormalizedPivotRows

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordCodes InternalWordFold InternalWordInduction InternalLinearBasis InternalFunctionSpaces InternalFunctionVectorSpace
open InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalSubspaceCosets
open InternalFiniteLinearOrder InternalCanonicalPivotCoordinates InternalNormalizedPivotRowExists
open InternalCoordinateTags InternalCoordinateTrackerFold InternalCoordinateEvaluation InternalIndependentSubsets
open InternalWordFoldInvariant InternalBasisCoordinateScaling
open InternalIndexedCombination InternalFiniteOrdinalTypes InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

def normalizedPivotRow : Formula 6 :=
  (Formula.mem 5 0).conj (.all (.all ((Formula.mem 6 1).imp ((edge 5 6 7).iff
    (((Formula.equal 6 4).conj (Formula.equal 7 3)).disj
      (((Formula.equal 6 4).neg).conj (Formula.equal 7 2)))))))

theorem realize_normalizedPivotRow (subspace pivots zero one pivot row : M) :
    Realize E (Fin.snoc (Fin.snoc ![subspace, pivots, zero, one] pivot) row) normalizedPivotRow ↔
      NormalizedPivotRow E subspace pivots zero one pivot row := by
  simp [normalizedPivotRow, NormalizedPivotRow, Realize, realize_edge, iff_def, Fin.snoc, Fin.castLT, Fin.castPred]

/-- Replacement collects the uniquely normalized rows into an internal
injection from the pivot set into the subspace. -/
theorem exists_normalizedPivotRows (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      subspace relation pivots : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (linear : LinearOn E relation domain) (pivotsFinite : Realize E ![pivots] finiteFormula)
    (pivotSpec : ∀ p, E p pivots ↔ PivotCoordinate E subspace domain zero relation p) :
    ∃ rows rowImage, Realize E ![rows, pivots, subspace] (injection 0 1 2) ∧
      (∀ pivot row, EdgeSpec E rows pivot row ↔ E pivot pivots ∧
        NormalizedPivotRow E subspace pivots zero one pivot row) ∧
      ∀ row, E row rowImage ↔ ∃ pivot, E pivot pivots ∧ EdgeSpec E rows pivot row := by
  have total (pivot : M) (hp : E pivot pivots) :
      ∃! row, Realize E (Fin.snoc (Fin.snoc ![subspace, pivots, zero, one] pivot) row) normalizedPivotRow := by
    obtain ⟨row, spec, unique⟩ := existsUnique_normalizedPivotRow E model omegaSpec field space finite actionSpec
      pointwise zeroValues sub linear pivotsFinite pivotSpec hp
    exact ⟨row, (realize_normalizedPivotRow E subspace pivots zero one pivot row).mpr spec,
      fun other h => unique other ((realize_normalizedPivotRow E subspace pivots zero one pivot other).mp h)⟩
  obtain ⟨rows, rowsOn, rawEdges⟩ := exists_functionGraph E model normalizedPivotRow ![subspace, pivots, zero, one] pivots total
  have rowsEdges (pivot row : M) : EdgeSpec E rows pivot row ↔ E pivot pivots ∧
      NormalizedPivotRow E subspace pivots zero one pivot row :=
    (realize_edge E ![rows, pivot, row] 0 1 2).symm.trans
      ((rawEdges pivot row).trans (and_congr_right fun _ => realize_normalizedPivotRow E subspace pivots zero one pivot row))
  have rowsMap : Realize E ![rows, pivots, subspace] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![rows, pivots, subspace] 0 1 2).mpr
      ⟨rowsOn, fun p row _ edge => ((rowsEdges p row).mp edge).2.1⟩
  have rowsInj : Realize E ![rows, pivots, subspace] (injection 0 1 2) := by
    refine (realize_injection E ![rows, pivots, subspace] 0 1 2).mpr ⟨rowsMap, ?_⟩
    intro p q row hp hq ep eq
    by_contra different
    have rowP := ((rowsEdges p row).mp ep).2
    have rowQ := ((rowsEdges q row).mp eq).2
    have pOne := (rowP.2 p one hp).mpr (.inl ⟨rfl, rfl⟩)
    have pZero := (rowQ.2 p zero hp).mpr (.inr ⟨different, rfl⟩)
    have rowIn := sub.subset row rowP.1
    have rowMap := (realize_mapsTo E ![row, domain, scalars] 0 1 2).mp ((finite row).mp rowIn).1
    have pDomain := ((pivotSpec p).mp hp).1
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![row, domain] 0 1).mp rowMap.1).2 p pDomain
    exact field.distinct ((unique zero pZero).trans (unique one pOne).symm)
  obtain ⟨rowImage, imageSpec⟩ := exists_image E model rowsOn (fun _ h => h)
  exact ⟨rows, rowImage, rowsInj, rowsEdges, imageSpec⟩

/-- Normalized rows indexed by distinct pivots are linearly independent. -/
theorem normalizedPivotRows_independent (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd zeroVector actionProduct action
      alphabet vectorProduct vectorEval subspace pivots rows rowImage : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (functions : ∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (pivotsSub : ∀ p, E p pivots → E p domain)
    (rowsInj : Realize E ![rows, pivots, subspace] (injection 0 1 2))
    (rowsSpec : ∀ p row, EdgeSpec E rows p row → NormalizedPivotRow E subspace pivots zero one p row)
    (imageSpec : ∀ row, E row rowImage ↔ ∃ p, E p pivots ∧ EdgeSpec E rows p row) :
    Independent E w scalars vectors rowImage zero zeroVector alphabet vectorEval := by
  have rowsVectors : Realize E ![rows, pivots, vectors] (injection 0 1 2) :=
    injection_of_codomain_subset E rowsInj sub.subset
  have rowsInfo := (realize_mapsTo E ![rows, pivots, vectors] 0 1 2).mp
    ((realize_injection E ![rows, pivots, vectors] 0 1 2).mp rowsVectors).1
  refine ⟨?_, ?_⟩
  · intro row h
    obtain ⟨p, hp, edge⟩ := (imageSpec row).mp h
    exact rowsInfo.2 p row hp edge
  · intro code coefficients combination zeroFold targetIndex targetCoefficient coefficientEdge
    obtain ⟨n, vectorList, word, hn, coefMap, vectorInj, wordMap, codePair, terms⟩ := combination
    have cm := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coefMap
    have targetIndexIn := edge_mem_domain E cm.1 coefficientEdge
    obtain ⟨image, canonicalImage, getTags⟩ := exists_coordinateTags E model (n := n) (vectorList := vectorList) rowsVectors
    have imageEq : image = rowImage := model_extensionality E model fun x => (canonicalImage x).trans (imageSpec x).symm
    obtain ⟨tags, tagInj, tagValues⟩ := getTags (imageEq.symm ▸ vectorInj)
    have tagMap := ((realize_injection E ![tags, n, pivots] 0 1 2).mp tagInj).1
    have tm := (realize_mapsTo E ![tags, n, pivots] 0 1 2).mp tagMap
    obtain ⟨target, targetTag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 targetIndex targetIndexIn
    have targetPivot := tm.2 targetIndex target targetIndexIn targetTag
    have targetIn := pivotsSub target targetPivot
    have list := (realize_injection E ![vectorList, n, rowImage] 0 1 2).mp vectorInj
    have lm := (realize_mapsTo E ![vectorList, n, rowImage] 0 1 2).mp list.1
    have wordTerms (i : M) (hi : E i n) : ∃ coefficient p row letter,
        EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i p ∧
        EdgeSpec E rows p row ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter coefficient row := by
      obtain ⟨coefficient, vector, letter, coefEdge, vectorEdge, wordEdge, letterPair⟩ := terms i hi
      obtain ⟨p, tagEdge, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tm.1).2 i hi
      obtain ⟨_, row, vectorEdge', rowEdge⟩ := (tagValues i p).mp tagEdge
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vectorList, n] 0 1).mp lm.1).2 i hi
      have eq := (unique vector vectorEdge).trans (unique row vectorEdge').symm
      subst vector
      exact ⟨coefficient, p, row, letter, coefEdge, tagEdge, rowEdge, wordEdge, letterPair⟩
    have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
    obtain ⟨evaluation, _, evaluationValues⟩ := exists_coordinateEvaluation E model targetIn functions
    obtain ⟨scalarProduct, scalarEval, scalarProductCart, scalarEvalMap, scalarValues⟩ :=
      exists_scalarCombinationStep E model targetIn functions scalarCart field.scalarLaws.addGroup.2.2.1
        field.scalarLaws.mulMap setup.1
    obtain ⟨k, _, succK⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
    have unitValues (p row : M) (edge : EdgeSpec E rows p row) (a : M) :
        EdgeSpec E row target a ↔ E target pivots ∧
          ((target = p ∧ a = one) ∨ (target ≠ p ∧ a = zero)) := by
      exact (rowsSpec p row edge).2 target a targetPivot |>.trans ⟨fun h => ⟨targetPivot, h⟩, And.right⟩
    have scalarFold := tracker_computes_coordinateFold E model omegaSpec hn succK field scalarCart scalarValues
      wordMap codePair tagInj coefMap targetPivot unitValues wordTerms (.inl ⟨_, targetIndexIn, targetTag, coefficientEdge⟩)
    have coordinateValue := coordinate_wordFold_simulation E model omegaSpec targetIn functions scalarCart
      field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap actionCart actionMap pointwise actionSpec setup
      scalarProductCart scalarEvalMap scalarValues evaluationValues zeroIn zeroValues zeroFold scalarFold
    exact ((zeroValues target targetCoefficient).mp coordinateValue).2

def memberOf : Formula 2 := Formula.mem 1 0

private theorem realize_memberOf (subspace vector : M) :
    Realize E (Fin.snoc ![subspace] vector) memberOf ↔ E vector subspace := by rfl

/-- The value of a finite combination of members of a subspace remains in
that subspace. -/
theorem combinationFold_in_subspace (model : Models E ZF)
    {w scalars vectors add zero action alphabet evalProduct eval subspace generating code coefficients result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (sub : SubspaceClosure E scalars vectors add zero action subspace)
    (generatingSub : ∀ v, E v generating → E v subspace)
    (combination : Combination E w scalars generating alphabet code coefficients)
    (fold : WordFold E w alphabet eval vectors zero code result) : E result subspace := by
  obtain ⟨n, tags, word, _, coeffMap, tagsInj, _, codePair, _, wordEdges⟩ :=
    combination_wordEdges E model combination
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tagsInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  apply (realize_memberOf E subspace result).mp
  apply wordFold_preserves_formula E model memberOf ![subspace] omegaSpec codePair fold
    ((realize_memberOf E subspace zero).mpr sub.zeroIn)
  intro i state letter next hi _ wordEdge invariant step
  have stateSub := (realize_memberOf E subspace state).mp invariant
  obtain ⟨_, a, v, ca, tv, letterPair⟩ := (wordEdges i letter).mp wordEdge
  obtain ⟨_, _, a', v', scaled, otherPair, scale, sum⟩ := (setup.2.2.2 state letter next).mp step
  obtain ⟨eqA, eqV⟩ := orderedPair_injective E otherPair letterPair
  subst a'
  subst v'
  have aIn := coeffInfo.2 i a hi ca
  have vSub := generatingSub v (tagsInfo.2 i v hi tv)
  exact (realize_memberOf E subspace next).mpr
    (sub.addClosed state scaled next stateSub (sub.scaleClosed a v scaled aIn vSub scale) sum)

/-- The normalized rows span the subspace: use the vector's pivot values
as coefficients and apply separation by pivot coordinates. -/
theorem normalizedPivotRows_span (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet vectorProduct vectorEval subspace pivots rows rowImage : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (pivotsFinite : Realize E ![pivots] finiteFormula) (pivotsSub : ∀ p, E p pivots → E p domain)
    (coverage : ∀ v, E v subspace → v ≠ zeroVector → ∃ p a,
      E p pivots ∧ EdgeSpec E v p a ∧ a ≠ zero)
    (rowsInj : Realize E ![rows, pivots, subspace] (injection 0 1 2))
    (rowsSpec : ∀ p row, EdgeSpec E rows p row → NormalizedPivotRow E subspace pivots zero one p row)
    (imageSpec : ∀ row, E row rowImage ↔ ∃ p, E p pivots ∧ EdgeSpec E rows p row) :
    ∀ vector, E vector subspace → ∃ code coefficients,
      Combination E w scalars rowImage alphabet code coefficients ∧
        WordFold E w alphabet vectorEval vectors zeroVector code vector := by
  intro vector vectorSub
  have vectorIn := sub.subset vector vectorSub
  have vectorMap := ((finite vector).mp vectorIn).1
  obtain ⟨w', hw', n, hn, tags, tagsInj, tagsSurj⟩ := (realize_finiteFormula E pivots).mp pivotsFinite
  have omegaEq := omega_unique E model hw' omegaSpec
  subst w'
  have ti := (realize_injection E ![tags, n, pivots] 0 1 2).mp tagsInj
  have tm := (realize_mapsTo E ![tags, n, pivots] 0 1 2).mp ti.1
  have tagsDomain : Realize E ![tags, n, domain] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, n, domain] 0 1 2).mpr ⟨tm.1, fun i p hi edge => pivotsSub p (tm.2 i p hi edge)⟩
  have ri := (realize_injection E ![rows, pivots, subspace] 0 1 2).mp rowsInj
  have rm := (realize_mapsTo E ![rows, pivots, subspace] 0 1 2).mp ri.1
  have rowsImage : Realize E ![rows, pivots, rowImage] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![rows, pivots, rowImage] 0 1 2).mpr
      ⟨rm.1, fun p row hp edge => (imageSpec row).mpr ⟨p, hp, edge⟩⟩
  obtain ⟨rowTags, rowTagsMap, rowTagsEdges⟩ := exists_composition E model ti.1 rowsImage
  have rowTagsInj : Realize E ![rowTags, n, rowImage] (injection 0 1 2) := by
    refine (realize_injection E ![rowTags, n, rowImage] 0 1 2).mpr ⟨rowTagsMap, ?_⟩
    intro i j row hi hj ei ej
    obtain ⟨_, pi, tip, rip⟩ := (rowTagsEdges i row).mp ei
    obtain ⟨_, pj, tjp, rjp⟩ := (rowTagsEdges j row).mp ej
    have same := ri.2 pi pj row (tm.2 i pi hi tip) (tm.2 j pj hj tjp) rip rjp
    exact ti.2 i j pi hi hj tip (same.symm ▸ tjp)
  obtain ⟨coefficients, coeffMap, coeffEdges⟩ := exists_composition E model tagsDomain vectorMap
  have imageSub (row : M) (h : E row rowImage) : E row subspace := by
    obtain ⟨p, hp, edge⟩ := (imageSpec row).mp h
    exact rm.2 p row hp edge
  obtain ⟨code, word, combination, codePair, wordMap, wordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 (fun row h => sub.subset row (imageSub row h)) rowTagsInj coeffMap
  have codeSpec := (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨n, hn, word, wordMap, codePair⟩
  obtain ⟨result, ⟨_, foldFormula⟩, _⟩ :=
    existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 codeSpec
  have fold := (realize_wordFold E ![w, alphabet, vectorEval, vectors, zeroVector, code, result] 0 1 2 3 4 5 6).mp foldFormula
  have resultSub := combinationFold_in_subspace E model omegaSpec setup sub imageSub combination fold
  have wordTerms (i : M) (hi : E i n) : ∃ coefficient p row letter,
      EdgeSpec E coefficients i coefficient ∧ EdgeSpec E tags i p ∧ EdgeSpec E rows p row ∧
        EdgeSpec E word i letter ∧ OrderedPairSpec E letter coefficient row := by
    have wi := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
    obtain ⟨letter, edge, _⟩ := ((realize_functionOn E ![word, n] 0 1).mp wi.1).2 i hi
    obtain ⟨_, coefficient, row, ce, rt, letterPair⟩ := (wordEdges i letter).mp edge
    obtain ⟨_, p, tag, rowEdge⟩ := (rowTagsEdges i row).mp rt
    exact ⟨coefficient, p, row, letter, ce, tag, rowEdge, edge, letterPair⟩
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  have vm := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp vectorMap
  have samePivot (p a : M) (hp : E p pivots) (edge : EdgeSpec E vector p a) : EdgeSpec E result p a := by
    have pIn := pivotsSub p hp
    obtain ⟨i, hi, tag⟩ := ((realize_surjection E ![tags, n, pivots] 0 1 2).mp tagsSurj).2 p hp
    have coefficientEdge := (coeffEdges i a).mpr ⟨hi, p, tag, edge⟩
    obtain ⟨evaluation, _, evalValues⟩ := exists_coordinateEvaluation E model pIn (fun f hf => ((finite f).mp hf).1)
    obtain ⟨scalarProduct, scalarEval, scalarProductCart, scalarEvalMap, scalarValues⟩ :=
      exists_scalarCombinationStep E model pIn (fun f hf => ((finite f).mp hf).1) scalarCart
        field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap setup.1
    obtain ⟨k, _, succK⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
    have unitValues (q row : M) (rowEdge : EdgeSpec E rows q row) (v : M) :
        EdgeSpec E row p v ↔ E p pivots ∧ ((p = q ∧ v = one) ∨ (p ≠ q ∧ v = zero)) :=
      ((rowsSpec q row rowEdge).2 p v hp).trans ⟨fun h => ⟨hp, h⟩, And.right⟩
    have scalarFold := tracker_computes_coordinateFold E model omegaSpec hn succK field scalarCart scalarValues
      wordMap codePair tagsInj coeffMap hp unitValues wordTerms (.inl ⟨i, hi, tag, coefficientEdge⟩)
    exact coordinate_wordFold_simulation E model omegaSpec pIn (fun f hf => ((finite f).mp hf).1) scalarCart
      field.scalarLaws.addGroup.2.2.1 field.scalarLaws.mulMap space.productCart space.actionMap pointwise actionSpec setup
      scalarProductCart scalarEvalMap scalarValues evalValues space.additiveGroup.1 zeroValues fold scalarFold
  have resultMap := (realize_mapsTo E ![result, domain, scalars] 0 1 2).mp ((finite result).mp (sub.subset result resultSub)).1
  have agree (p a : M) (hp : E p pivots) : EdgeSpec E result p a ↔ EdgeSpec E vector p a := by
    constructor
    · intro edge
      have pIn := pivotsSub p hp
      obtain ⟨b, vb, _⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vm.1).2 p pIn
      have rb := samePivot p b hp vb
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![result, domain] 0 1).mp resultMap.1).2 p pIn
      exact ((unique a edge).trans (unique b rb).symm).symm ▸ vb
    · exact samePivot p a hp
  have equal := pivotCoordinates_separate_subspace E model field space finite pointwise zeroValues sub pivotsSub coverage
    resultSub vectorSub agree
  exact ⟨code, coefficients, combination, equal ▸ fold⟩

/-- A subspace with finitely many pivots has a canonical internally indexed
independent spanning family, using ambient combination operations. -/
theorem exists_normalizedRowBasis (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet vectorProduct vectorEval subspace relation pivots : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet vectorProduct vectorEval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (linear : LinearOn E relation domain) (pivotsFinite : Realize E ![pivots] finiteFormula)
    (pivotSpec : ∀ p, E p pivots ↔ PivotCoordinate E subspace domain zero relation p) :
    ∃ rows rowImage, Realize E ![rows, pivots, subspace] (injection 0 1 2) ∧
      (∀ pivot row, EdgeSpec E rows pivot row ↔ E pivot pivots ∧
        NormalizedPivotRow E subspace pivots zero one pivot row) ∧
      (∀ row, E row rowImage ↔ ∃ pivot, E pivot pivots ∧ EdgeSpec E rows pivot row) ∧
      Independent E w scalars vectors rowImage zero zeroVector alphabet vectorEval ∧
      ∀ vector, E vector subspace → ∃ code coefficients,
        Combination E w scalars rowImage alphabet code coefficients ∧
          WordFold E w alphabet vectorEval vectors zeroVector code vector := by
  obtain ⟨rows, rowImage, rowsInj, rowsEdges, imageSpec⟩ := exists_normalizedPivotRows E model omegaSpec
    field space finite actionSpec pointwise zeroValues sub linear pivotsFinite pivotSpec
  have pivotsSub (p : M) (hp : E p pivots) : E p domain := ((pivotSpec p).mp hp).1
  have coverage (v : M) (hv : E v subspace) (ne : v ≠ zeroVector) : ∃ p a,
      E p pivots ∧ EdgeSpec E v p a ∧ a ≠ zero := by
    obtain ⟨p, a, hp, edge, aNe, earlier⟩ := nonzero_has_leastCoordinate E model finite space.additiveGroup.1
      zeroValues linear (sub.subset v hv) ne
    exact ⟨p, a, (pivotSpec p).mpr ⟨hp, v, a, hv, edge, aNe, earlier⟩, edge, aNe⟩
  have rowSpec (p row : M) (edge : EdgeSpec E rows p row) :
      NormalizedPivotRow E subspace pivots zero one p row := ((rowsEdges p row).mp edge).2
  have independent := normalizedPivotRows_independent E model omegaSpec field (fun f hf => ((finite f).mp hf).1)
    space.productCart space.actionMap actionSpec pointwise setup space.additiveGroup.1 zeroValues sub pivotsSub rowsInj rowSpec imageSpec
  have spans := normalizedPivotRows_span E model omegaSpec field space finite actionSpec pointwise setup zeroValues
    sub pivotsFinite pivotsSub coverage rowsInj rowSpec imageSpec
  exact ⟨rows, rowImage, rowsInj, rowsEdges, imageSpec, independent, spans⟩







end OAI.PartitionConsistency.InternalNormalizedPivotRows

end

/- InternalSpanSupportBound · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite spans preserve a common coordinate-support bound. -/

namespace OAI.PartitionConsistency.InternalSpanSupportBound

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalWordInduction InternalWordFoldInvariant InternalLinearBasis InternalFunctionSpaces
open InternalFunctionVectorSpace InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalSubspaceCosets
open InternalBasisCoordinateScaling InternalLinearSpan InternalFiniteLinearOrder InternalFinitePivotWitnesses
open InternalCanonicalPivotCoordinates InternalNormalizedPivotRows

variable {M : Type*} (E : M → M → Prop)

def zeroAt : Formula 3 := edge 2 0 1

private theorem realize_zeroAt (coordinate zero vector : M) :
    Realize E (Fin.snoc ![coordinate, zero] vector) zeroAt ↔ EdgeSpec E vector coordinate zero := by
  simp only [zeroAt, realize_edge]
  rfl

/-- A finite combination remains zero at a coordinate where all generators
are zero. -/
theorem combinationFold_preserves_zeroCoordinate (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd zeroVector action actionProduct
      alphabet evalProduct eval generating coordinate code coefficients result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (coordinateIn : E coordinate domain)
    (generatorsZero : ∀ v, E v generating → EdgeSpec E v coordinate zero)
    (combination : Combination E w scalars generating alphabet code coefficients)
    (fold : WordFold E w alphabet eval vectors zeroVector code result) :
    EdgeSpec E result coordinate zero := by
  obtain ⟨n, tags, word, _, coeffMap, tagsInj, _, codePair, _, wordEdges⟩ :=
    combination_wordEdges E model combination
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tagsInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  apply (realize_zeroAt E coordinate zero result).mp
  apply wordFold_preserves_formula E model zeroAt ![coordinate, zero] omegaSpec codePair fold
    ((realize_zeroAt E coordinate zero zeroVector).mpr ((zeroValues coordinate zero).mpr ⟨coordinateIn, rfl⟩))
  intro i state letter next hi stateIn wordEdge invariant step
  have stateZero := (realize_zeroAt E coordinate zero state).mp invariant
  obtain ⟨_, a, vector, ca, tag, letterPair⟩ := (wordEdges i letter).mp wordEdge
  obtain ⟨_, _, a', vector', scaled, otherPair, scale, sum⟩ := (setup.2.2.2 state letter next).mp step
  obtain ⟨sameA, sameVector⟩ := orderedPair_injective E otherPair letterPair
  subst a'
  subst vector'
  have aIn := coeffInfo.2 i a hi ca
  have vectorGenerating := tagsInfo.2 i vector hi tag
  have vectorIn := generatingSub vector vectorGenerating
  have scaledSub : E scaled vectors := by
    obtain ⟨pair, pairSpec, edge⟩ := scale
    have pairIn := ((realize_cartesian E ![actionProduct, scalars, vectors] 0 1 2).mp actionCart pair).mpr
      ⟨a, vector, aIn, vectorIn, pairSpec⟩
    exact ((realize_mapsTo E ![action, actionProduct, vectors] 0 1 2).mp actionMap).2 pair scaled pairIn edge
  have scaledZero := (((actionSpec.2 a vector scaled aIn vectorIn).mp scale).2 coordinate zero).mpr
    ⟨coordinateIn, zero, generatorsZero vector vectorGenerating, field.scalarLaws.zeroAbsorbs a aIn⟩
  have zeroZero := (field.scalarLaws.addGroup.2.2.2.2.1 zero field.scalarLaws.addGroup.1).1
  have nextZero := (((pointwise.2 state scaled next stateIn scaledSub).mp sum).2 coordinate zero).mpr
    ⟨coordinateIn, zero, zero, stateZero, scaledZero, zeroZero⟩
  exact (realize_zeroAt E coordinate zero next).mpr nextZero

/-- The finite span of a family supported on a given set has the same
coordinate-support bound. -/
theorem spanned_supportBound (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd zeroVector action actionProduct
      alphabet evalProduct eval generating bound vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (boundSpec : ∀ v x a, E v generating → EdgeSpec E v x a → a ≠ zero → E x bound)
    (span : Spanned E w scalars vectors generating zeroVector alphabet eval vector) :
    ∀ x a, EdgeSpec E vector x a → a ≠ zero → E x bound := by
  classical
  obtain ⟨code, coefficients, combination, fold⟩ := span
  intro x a edge nonzero
  by_contra outside
  have vectorIn := InternalZeroWordFold.wordFold_result_mem E fold
  have vectorMap := (realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp (actionSpec.1 vector vectorIn)
  have xIn := edge_mem_domain E vectorMap.1 edge
  have generatorsZero (v : M) (hv : E v generating) : EdgeSpec E v x zero := by
    have vMap := (realize_mapsTo E ![v, domain, scalars] 0 1 2).mp (actionSpec.1 v (generatingSub v hv))
    obtain ⟨b, vb, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vMap.1).2 x xIn
    have bZero : b = zero := by
      by_contra bNe
      exact outside (boundSpec v x b hv vb bNe)
    exact bZero ▸ vb
  have vectorZero := combinationFold_preserves_zeroCoordinate E model omegaSpec field actionCart actionMap
    actionSpec pointwise setup zeroValues generatingSub xIn generatorsZero combination fold
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp vectorMap.1).2 x xIn
  exact nonzero ((unique a edge).trans (unique zero vectorZero).symm)

/-- A family with a common finite support has a canonically normalized
independent spanning family for its span. The combination operations are
those of the ambient function space. -/
theorem finiteSupportSpan_has_normalizedRows (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval generating bound relation : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (linear : LinearOn E relation domain)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (boundFinite : Realize E ![bound] finiteFormula)
    (boundSpec : ∀ v x a, E v generating → EdgeSpec E v x a → a ≠ zero → E x bound) :
    ∃ span pivots rows rowImage,
      SubspaceClosure E scalars vectors vectorAdd zeroVector action span ∧
      (∀ v, E v span ↔ E v vectors ∧ Spanned E w scalars vectors generating zeroVector alphabet eval v) ∧
      (∀ p, E p pivots ↔ PivotCoordinate E span domain zero relation p) ∧
      Realize E ![pivots] finiteFormula ∧
      Realize E ![rows, pivots, span] (injection 0 1 2) ∧
      (∀ pivot row, EdgeSpec E rows pivot row ↔ E pivot pivots ∧
        NormalizedPivotRow E span pivots zero one pivot row) ∧
      (∀ row, E row rowImage ↔ ∃ pivot, E pivot pivots ∧ EdgeSpec E rows pivot row) ∧
      InternalIndependentSubsets.Independent E w scalars vectors rowImage zero zeroVector alphabet eval ∧
      ∀ vector, E vector span → ∃ code coefficients,
        Combination E w scalars rowImage alphabet code coefficients ∧
          WordFold E w alphabet eval vectors zeroVector code vector := by
  obtain ⟨span, spanSubspace, spanSpec⟩ :=
    exists_linearSpanSubspace E model omegaSpec field space setup generatingSub
  obtain ⟨pivots, pivotSpec, _⟩ := exists_pivotCoordinateSet E model finite space.additiveGroup.1
    zeroValues linear spanSubspace.subset
  have spanBound (v x a : M) (hv : E v span) (edge : EdgeSpec E v x a) (ne : a ≠ zero) : E x bound :=
    spanned_supportBound E model omegaSpec field space.productCart space.actionMap actionSpec pointwise setup
      zeroValues generatingSub boundSpec ((spanSpec v).mp hv).2 x a edge ne
  have pivotsFinite := pivots_finite_of_finiteSupportBound E model boundFinite spanBound pivotSpec
  obtain ⟨rows, rowImage, rowsInj, rowsSpec, imageSpec, independent, spanning⟩ :=
    exists_normalizedRowBasis E model omegaSpec field space finite actionSpec pointwise setup zeroValues
      spanSubspace linear pivotsFinite pivotSpec
  exact ⟨span, pivots, rows, rowImage, spanSubspace, spanSpec, pivotSpec, pivotsFinite,
    rowsInj, rowsSpec, imageSpec, independent, spanning⟩





end OAI.PartitionConsistency.InternalSpanSupportBound

end

/- InternalCanonicalSpanRows · Frederico Cançado, CC BY 4.0. -/
section

/-! Canonical normalized row sets for finite-support spans. -/

namespace OAI.PartitionConsistency.InternalCanonicalSpanRows

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalFunctionSpaces InternalFunctionVectorSpace
open InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalSubspaceCosets
open InternalLinearSpan InternalFiniteLinearOrder InternalCanonicalPivotCoordinates
open InternalNormalizedPivotRows InternalSpanSupportBound

variable {M : Type*} (E : M → M → Prop)

/-- The canonical row set is determined by the span, its pivot set, and the
normalized row specification. -/
def CanonicalSpanRows (w scalars vectors generating zero zeroVector alphabet eval domain relation one image : M) : Prop :=
  ∃ span pivots,
    (∀ v, E v span ↔ E v vectors ∧ Spanned E w scalars vectors generating zeroVector alphabet eval v) ∧
    (∀ p, E p pivots ↔ PivotCoordinate E span domain zero relation p) ∧
    ∀ row, E row image ↔ ∃ pivot, E pivot pivots ∧ NormalizedPivotRow E span pivots zero one pivot row

def pivotTest : Formula 5 :=
  (Formula.mem 4 1).conj (.ex (.ex ((Formula.mem 5 0).conj ((edge 5 4 6).conj
    (((Formula.equal 6 2).neg).conj (.all (((Formula.mem 7 1).conj (edge 3 7 4)).imp (edge 5 7 2))))))))

private theorem realize_pivotTest (family domain zero relation pivot : M) :
    Realize E ![family, domain, zero, relation, pivot] pivotTest ↔
      PivotCoordinate E family domain zero relation pivot := by
  simp [pivotTest, PivotCoordinate, Realize, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred]

def spanAt {n : ℕ} (w scalars vectors generating zeroVector alphabet eval point : Fin n) : Formula n :=
  rename ![w, scalars, vectors, generating, zeroVector, alphabet, eval, point] spanned

private theorem realize_spanAt {n : ℕ} (env : Fin n → M) (w scalars vectors generating zeroVector alphabet eval point : Fin n) :
    Realize E env (spanAt w scalars vectors generating zeroVector alphabet eval point) ↔
      Spanned E (env w) (env scalars) (env vectors) (env generating) (env zeroVector) (env alphabet) (env eval) (env point) := by
  rw [spanAt, realize_rename]
  have same : env ∘ ![w, scalars, vectors, generating, zeroVector, alphabet, eval, point] =
      Fin.snoc ![env w, env scalars, env vectors, env generating, env zeroVector, env alphabet, env eval] (env point) := by
    funext i; fin_cases i <;> rfl
  rw [same]
  exact realize_spanned E (env w) (env scalars) (env vectors) (env generating) (env zeroVector) (env alphabet) (env eval) (env point)

def pivotAt {n : ℕ} (family domain zero relation pivot : Fin n) : Formula n :=
  rename ![family, domain, zero, relation, pivot] pivotTest

private theorem realize_pivotAt {n : ℕ} (env : Fin n → M) (family domain zero relation pivot : Fin n) :
    Realize E env (pivotAt family domain zero relation pivot) ↔
      PivotCoordinate E (env family) (env domain) (env zero) (env relation) (env pivot) := by
  rw [pivotAt, realize_rename]
  have same : env ∘ ![family, domain, zero, relation, pivot] =
      ![env family, env domain, env zero, env relation, env pivot] := by
    funext i; fin_cases i <;> rfl
  rw [same]
  exact realize_pivotTest E (env family) (env domain) (env zero) (env relation) (env pivot)

def normalizedAt {n : ℕ} (span pivots zero one pivot row : Fin n) : Formula n :=
  rename ![span, pivots, zero, one, pivot, row] normalizedPivotRow

private theorem realize_normalizedAt {n : ℕ} (env : Fin n → M) (span pivots zero one pivot row : Fin n) :
    Realize E env (normalizedAt span pivots zero one pivot row) ↔
      NormalizedPivotRow E (env span) (env pivots) (env zero) (env one) (env pivot) (env row) := by
  rw [normalizedAt, realize_rename]
  have same : env ∘ ![span, pivots, zero, one, pivot, row] =
      Fin.snoc (Fin.snoc ![env span, env pivots, env zero, env one] (env pivot)) (env row) := by
    funext i; fin_cases i <;> rfl
  rw [same]
  exact realize_normalizedPivotRow E (env span) (env pivots) (env zero) (env one) (env pivot) (env row)

def spanSetSpec : Formula 14 :=
  .all ((Formula.mem 14 12).iff ((Formula.mem 14 2).conj (spanAt 0 1 2 3 5 6 7 14)))

def pivotSetSpec : Formula 14 :=
  .all ((Formula.mem 14 13).iff (pivotAt 12 8 4 9 14))

def rowSetSpec : Formula 14 :=
  .all ((Formula.mem 14 11).iff (.ex ((Formula.mem 15 13).conj (normalizedAt 12 13 4 10 15 14))))

private theorem realize_spanSetSpec (env : Fin 14 → M) :
    Realize E env spanSetSpec ↔ ∀ v, E v (env 12) ↔ E v (env 2) ∧
      Spanned E (env 0) (env 1) (env 2) (env 3) (env 5) (env 6) (env 7) v := by
  simp [spanSetSpec, Realize, realize_spanAt, iff_def, Fin.snoc, Fin.castLT, Fin.castPred]

private theorem realize_pivotSetSpec (env : Fin 14 → M) :
    Realize E env pivotSetSpec ↔ ∀ p, E p (env 13) ↔ PivotCoordinate E (env 12) (env 8) (env 4) (env 9) p := by
  simp [pivotSetSpec, Realize, realize_pivotAt, iff_def, Fin.snoc, Fin.castLT, Fin.castPred]

private theorem realize_rowSetSpec (env : Fin 14 → M) :
    Realize E env rowSetSpec ↔ ∀ row, E row (env 11) ↔ ∃ pivot, E pivot (env 13) ∧
      NormalizedPivotRow E (env 12) (env 13) (env 4) (env 10) pivot row := by
  simp [rowSetSpec, Realize, realize_normalizedAt, iff_def, Fin.snoc, Fin.castLT, Fin.castPred]

/-- First-order encoding of the canonical span-row set. -/
def canonicalSpanRows : Formula 12 :=
  .ex (.ex (spanSetSpec.conj (pivotSetSpec.conj rowSetSpec)))

theorem realize_canonicalSpanRows (w scalars vectors generating zero zeroVector alphabet eval domain relation one image : M) :
    Realize E ![w, scalars, vectors, generating, zero, zeroVector, alphabet, eval, domain, relation, one, image] canonicalSpanRows ↔
      CanonicalSpanRows E w scalars vectors generating zero zeroVector alphabet eval domain relation one image := by
  simp only [canonicalSpanRows, Realize, realize_spanSetSpec, realize_pivotSetSpec, realize_rowSetSpec]
  rfl

/-- The defining conditions determine the same row set independently of
the construction used to obtain it. -/
theorem canonicalSpanRows_unique (model : Models E ZF)
    {w scalars vectors generating zero zeroVector alphabet eval domain relation one left right : M}
    (leftSpec : CanonicalSpanRows E w scalars vectors generating zero zeroVector alphabet eval domain relation one left)
    (rightSpec : CanonicalSpanRows E w scalars vectors generating zero zeroVector alphabet eval domain relation one right) :
    left = right := by
  obtain ⟨leftSpan, leftPivots, leftSpanSpec, leftPivotSpec, leftRows⟩ := leftSpec
  obtain ⟨rightSpan, rightPivots, rightSpanSpec, rightPivotSpec, rightRows⟩ := rightSpec
  have sameSpan : leftSpan = rightSpan := model_extensionality E model fun v => (leftSpanSpec v).trans (rightSpanSpec v).symm
  subst rightSpan
  have samePivots : leftPivots = rightPivots := model_extensionality E model fun p => (leftPivotSpec p).trans (rightPivotSpec p).symm
  subst rightPivots
  exact model_extensionality E model fun row => (leftRows row).trans (rightRows row).symm

/-- A family with a common finite support has exactly one canonical
normalized row set for its span. -/
theorem existsUnique_canonicalSpanRows (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval generating bound relation : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (linear : LinearOn E relation domain)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (boundFinite : Realize E ![bound] finiteFormula)
    (boundSpec : ∀ v x a, E v generating → EdgeSpec E v x a → a ≠ zero → E x bound) :
    ∃! image, CanonicalSpanRows E w scalars vectors generating zero zeroVector alphabet eval domain relation one image := by
  obtain ⟨span, pivots, rows, image, _, spanSpec, pivotSpec, _, _, rowsSpec, imageSpec, _, _⟩ :=
    finiteSupportSpan_has_normalizedRows E model omegaSpec field space finite actionSpec pointwise setup zeroValues
      linear generatingSub boundFinite boundSpec
  have canonical : CanonicalSpanRows E w scalars vectors generating zero zeroVector alphabet eval domain relation one image := by
    refine ⟨span, pivots, spanSpec, pivotSpec, fun row => ?_⟩
    rw [imageSpec row]
    constructor
    · rintro ⟨p, hp, edge⟩
      exact ⟨p, hp, ((rowsSpec p row).mp edge).2⟩
    · rintro ⟨p, hp, rowSpec⟩
      exact ⟨p, hp, (rowsSpec p row).mpr ⟨hp, rowSpec⟩⟩
  exact ⟨image, canonical, fun other otherSpec => canonicalSpanRows_unique E model otherSpec canonical⟩

def canonicalGroupRows : Formula 13 :=
  .ex ((edge 10 11 13).conj
    (rename ![0, 1, 2, 13, 3, 4, 5, 6, 7, 8, 9, 12] canonicalSpanRows))

private theorem realize_canonicalGroupRows (w scalars vectors zero zeroVector alphabet eval domain relation one groups support image : M) :
    Realize E (Fin.snoc (Fin.snoc ![w, scalars, vectors, zero, zeroVector, alphabet, eval, domain, relation, one, groups]
      support) image) canonicalGroupRows ↔
      ∃ group, EdgeSpec E groups support group ∧
        CanonicalSpanRows E w scalars vectors group zero zeroVector alphabet eval domain relation one image := by
  have env (group : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc ![w, scalars, vectors, zero, zeroVector, alphabet, eval, domain, relation, one, groups]
        support) image) group) ∘ ![0, 1, 2, 13, 3, 4, 5, 6, 7, 8, 9, 12] =
          ![w, scalars, vectors, group, zero, zeroVector, alphabet, eval, domain, relation, one, image] := by
    funext i; fin_cases i <;> rfl
  simp only [canonicalGroupRows, Realize, realize_edge, realize_rename, env, realize_canonicalSpanRows]
  rfl

/-- Replacement collects the uniquely determined canonical row sets for
an internally indexed family whose members have specified finite supports. -/
theorem exists_uniform_canonicalSpanRows (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval supports groups relation : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (linear : LinearOn E relation domain)
    (groupsOn : Realize E ![groups, supports] (functionOn 0 1))
    (supportFinite : ∀ d, E d supports → Realize E ![d] finiteFormula)
    (groupSub : ∀ d group, E d supports → EdgeSpec E groups d group → ∀ v, E v group → E v vectors)
    (groupBound : ∀ d group, E d supports → EdgeSpec E groups d group →
      ∀ v x a, E v group → EdgeSpec E v x a → a ≠ zero → E x d) :
    ∃ images, Realize E ![images, supports] (functionOn 0 1) ∧
      ∀ d image, EdgeSpec E images d image ↔ E d supports ∧ ∃ group,
        EdgeSpec E groups d group ∧
          CanonicalSpanRows E w scalars vectors group zero zeroVector alphabet eval domain relation one image := by
  let params : Fin 11 → M := ![w, scalars, vectors, zero, zeroVector, alphabet, eval, domain, relation, one, groups]
  have total (d : M) (hd : E d supports) :
      ∃! image, Realize E (Fin.snoc (Fin.snoc params d) image) canonicalGroupRows := by
    obtain ⟨group, edge, groupUnique⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 d hd
    obtain ⟨image, imageSpec, imageUnique⟩ := existsUnique_canonicalSpanRows E model omegaSpec field space finite
      actionSpec pointwise setup zeroValues linear (groupSub d group hd edge) (supportFinite d hd) (groupBound d group hd edge)
    refine ⟨image, (realize_canonicalGroupRows E w scalars vectors zero zeroVector alphabet eval domain relation one groups d image).mpr
      ⟨group, edge, imageSpec⟩, ?_⟩
    intro other otherSpec
    obtain ⟨otherGroup, otherEdge, rowsSpec⟩ :=
      (realize_canonicalGroupRows E w scalars vectors zero zeroVector alphabet eval domain relation one groups d other).mp otherSpec
    have equal := (groupUnique otherGroup otherEdge).trans (groupUnique group edge).symm
    subst otherGroup
    exact imageUnique other rowsSpec
  obtain ⟨images, imagesOn, edges⟩ := exists_functionGraph E model canonicalGroupRows params supports total
  exact ⟨images, imagesOn, fun d image =>
    (realize_edge E ![images, d, image] 0 1 2).symm.trans
      ((edges d image).trans (and_congr_right fun _ =>
        realize_canonicalGroupRows E w scalars vectors zero zeroVector alphabet eval domain relation one groups d image))⟩

/-- A canonical row set is independent and spans exactly the span of the
original finite-support-bounded family, using ambient combinations. -/
theorem canonicalSpanRows_basis_properties (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval generating bound relation image : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (linear : LinearOn E relation domain)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (boundFinite : Realize E ![bound] finiteFormula)
    (boundSpec : ∀ v x a, E v generating → EdgeSpec E v x a → a ≠ zero → E x bound)
    (canonical : CanonicalSpanRows E w scalars vectors generating zero zeroVector alphabet eval domain relation one image) :
    ∃ span, SubspaceClosure E scalars vectors vectorAdd zeroVector action span ∧
      (∀ v, E v span ↔ E v vectors ∧ Spanned E w scalars vectors generating zeroVector alphabet eval v) ∧
      (∀ row, E row image → E row span) ∧
      InternalIndependentSubsets.Independent E w scalars vectors image zero zeroVector alphabet eval ∧
      ∀ v, E v span → ∃ code coefficients, Combination E w scalars image alphabet code coefficients ∧
        WordFold E w alphabet eval vectors zeroVector code v := by
  obtain ⟨span, pivots, rows, actual, spanSub, spanSpec, pivotSpec, _, _, rowsSpec, imageSpec, independent, spanning⟩ :=
    finiteSupportSpan_has_normalizedRows E model omegaSpec field space finite actionSpec pointwise setup zeroValues
      linear generatingSub boundFinite boundSpec
  have actualCanonical : CanonicalSpanRows E w scalars vectors generating zero zeroVector alphabet eval domain relation one actual := by
    refine ⟨span, pivots, spanSpec, pivotSpec, fun row => ?_⟩
    rw [imageSpec row]
    constructor
    · rintro ⟨p, hp, edge⟩
      exact ⟨p, hp, ((rowsSpec p row).mp edge).2⟩
    · rintro ⟨p, hp, rowSpec⟩
      exact ⟨p, hp, (rowsSpec p row).mpr ⟨hp, rowSpec⟩⟩
  have same : image = actual := canonicalSpanRows_unique E model canonical actualCanonical
  subst image
  refine ⟨span, spanSub, spanSpec, ?_, independent, spanning⟩
  intro row rowIn
  obtain ⟨p, _, edge⟩ := (imageSpec row).mp rowIn
  exact ((rowsSpec p row).mp edge).2.1






end OAI.PartitionConsistency.InternalCanonicalSpanRows

end

/- InternalDisjointIndependentSpans · Frederico Cançado, CC BY 4.0. -/
section

/-! Disjoint parts of an independent family have disjoint spans. -/

namespace OAI.PartitionConsistency.InternalDisjointIndependentSpans

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalLinearSpan
open InternalBasisCoordinates InternalIndependentSpanCoordinates InternalBasisSpanSupport InternalBasisNonzero
open InternalBasisCoefficientGraph InternalCombinationCodeUnique InternalBasisCoordinateUniqueness
open InternalFunctionSpaces InternalCanonicalSpanRows InternalCanonicalPivotCoordinates

variable {M : Type*} (E : M → M → Prop)

/-- If two subsets of an independent family are disjoint, a vector lying in
both of their internal finite spans is zero. No choice of bases is used. -/
theorem independent_disjoint_spans_intersect_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval left right vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (leftSub : ∀ v, E v left → E v generating)
    (rightSub : ∀ v, E v right → E v generating)
    (disjoint : ∀ v, E v left → E v right → False)
    (leftSpan : Spanned E w scalars vectors left zero alphabet eval vector)
    (rightSpan : Spanned E w scalars vectors right zero alphabet eval vector) : vector = zero := by
  classical
  obtain ⟨code, coefficients, combination, fold⟩ := leftSpan
  have combFull := combination_mono E leftSub combination
  obtain ⟨graph, ⟨graphSpec, _, _⟩, _⟩ :=
    existsUnique_spanCoefficientGraph E model omegaSpec field space setup independent
      ⟨code, coefficients, combFull, fold⟩
  have leftSupport := spanned_independent_supported E model omegaSpec field space setup independent leftSub graphSpec
    ⟨code, coefficients, combination, fold⟩
  have rightSupport := spanned_independent_supported E model omegaSpec field space setup independent rightSub graphSpec rightSpan
  have allZero (i a : M) (edge : EdgeSpec E coefficients i a) : a = scalarZero := by
    by_contra ne
    obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩ := combFull
    have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
    have tagInfo := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
      ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
    have hi := edge_mem_domain E coeffInfo.1 edge
    obtain ⟨v, tag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i hi
    have vIn := tagInfo.2 i v hi tag
    obtain ⟨assigned, _, _, assignment⟩ :=
      exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj coeffMap
    have assignedSpec : CombinationGraph E w scalars generating scalarZero alphabet code assigned :=
      ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩
    obtain ⟨graphCode, graphCombination, graphFold⟩ := graphSpec
    have same := basisCombinationGraph_unique_of_independent E model omegaSpec field space setup independent.1 independent.2
      graphCombination assignedSpec graphFold fold
    have graphEdge : EdgeSpec E graph v a := same.symm ▸ (assignment.2 v a).mpr ⟨vIn, .inl ⟨i, tag, edge⟩⟩
    exact disjoint v (leftSupport v a vIn graphEdge ne) (rightSupport v a vIn graphEdge ne)
  exact combination_allZero_value E model omegaSpec field space setup combination fold allZero

/-- Canonical rows associated with distinct exact-support fibers cannot
coincide: they are nonzero and lie in disjoint spans of the original
independent family. -/
theorem canonical_rows_distinct_supports_disjoint (model : Models E ZF)
    {w domain scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval relation leftSupport rightSupport leftGroup rightGroup leftRows rightRows row : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (zeroValues : ∀ x y, EdgeSpec E zero x y ↔ E x domain ∧ y = scalarZero)
    (leftGroupSpec : ∀ v, E v leftGroup ↔ E v generating ∧ SupportSpec E domain scalarZero v leftSupport)
    (rightGroupSpec : ∀ v, E v rightGroup ↔ E v generating ∧ SupportSpec E domain scalarZero v rightSupport)
    (different : leftSupport ≠ rightSupport)
    (leftCanonical : CanonicalSpanRows E w scalars vectors leftGroup scalarZero zero alphabet eval domain relation one leftRows)
    (rightCanonical : CanonicalSpanRows E w scalars vectors rightGroup scalarZero zero alphabet eval domain relation one rightRows)
    (leftIn : E row leftRows) (rightIn : E row rightRows) : False := by
  obtain ⟨leftSpan, leftPivots, leftSpanSpec, _, leftRowSpec⟩ := leftCanonical
  obtain ⟨rightSpan, rightPivots, rightSpanSpec, _, rightRowSpec⟩ := rightCanonical
  obtain ⟨p, hp, leftRow⟩ := (leftRowSpec row).mp leftIn
  obtain ⟨_, _, rightRow⟩ := (rightRowSpec row).mp rightIn
  have groupsDisjoint (v : M) (vl : E v leftGroup) (vr : E v rightGroup) : False := by
    have l := ((leftGroupSpec v).mp vl).2
    have r := ((rightGroupSpec v).mp vr).2
    apply different
    exact model_extensionality E model fun x => (l x).trans (r x).symm
  have rowZero := independent_disjoint_spans_intersect_zero E model omegaSpec field space setup independent
    (fun v hv => ((leftGroupSpec v).mp hv).1) (fun v hv => ((rightGroupSpec v).mp hv).1) groupsDisjoint
    ((leftSpanSpec row).mp leftRow.1).2 ((rightSpanSpec row).mp rightRow.1).2
  have edge : EdgeSpec E row p one := (leftRow.2 p one hp).mpr (.inl ⟨rfl, rfl⟩)
  have oneZero : one = scalarZero := ((zeroValues p one).mp (rowZero ▸ edge)).2
  exact field.distinct oneZero.symm





end OAI.PartitionConsistency.InternalDisjointIndependentSpans

end

/- InternalIndexedSpanReplacement · Frederico Cançado, CC BY 4.0. -/
section

/-! Spans of uniformly indexed local replacements. -/

namespace OAI.PartitionConsistency.InternalIndexedSpanReplacement

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains InternalSetOperations
open InternalWordFold InternalZeroWordFold InternalFunctionVectorSpace InternalLinearBasis InternalIndependentSubsets InternalLinearSpan
open InternalNormalizedPivotRows InternalGeneratorCombination InternalBasisCoordinates InternalCombinationCodeUnique
open InternalFunctionSpaces InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalSubspaceCosets
open InternalFiniteLinearOrder InternalCanonicalSpanRows

variable {M : Type*} (E : M → M → Prop)

/-- Spanning each generator is enough to span every finite linear
combination, including internally finite combinations in nonstandard models. -/
theorem span_mono_of_generators_spanned (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating replacement alphabet evalProduct eval vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (replacementSub : ∀ v, E v replacement → E v vectors)
    (generatorsSpanned : ∀ v, E v generating → Spanned E w scalars vectors replacement zero alphabet eval v)
    (span : Spanned E w scalars vectors generating zero alphabet eval vector) :
    Spanned E w scalars vectors replacement zero alphabet eval vector := by
  obtain ⟨target, targetSub, targetSpec⟩ := exists_linearSpanSubspace E model omegaSpec field space setup replacementSub
  obtain ⟨code, coefficients, comb, fold⟩ := span
  have inTarget := combinationFold_in_subspace E model omegaSpec setup targetSub (by
    intro v hv
    have spanned := generatorsSpanned v hv
    have vectorIn : E v vectors := by
      obtain ⟨_, _, _, f⟩ := spanned
      exact wordFold_result_mem E f
    exact (targetSpec v).mpr ⟨vectorIn, spanned⟩) comb fold
  exact ((targetSpec vector).mp inTarget).2

/-- If indexed groups cover a family and each local replacement has exactly
the same span as its group, their union has exactly the family's span. -/
theorem indexed_replacements_same_span (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval indices groups replacements : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (groupsOn : Realize E ![groups, indices] (functionOn 0 1))
    (replacementsOn : Realize E ![replacements, indices] (functionOn 0 1))
    (groupSub : ∀ i group, E i indices → EdgeSpec E groups i group → ∀ v, E v group → E v generating)
    (cover : ∀ v, E v generating → ∃ i group, E i indices ∧ EdgeSpec E groups i group ∧ E v group)
    (localForward : ∀ i group rows, E i indices → EdgeSpec E groups i group → EdgeSpec E replacements i rows →
      ∀ v, E v group → Spanned E w scalars vectors rows zero alphabet eval v)
    (localReverse : ∀ i group rows, E i indices → EdgeSpec E groups i group → EdgeSpec E replacements i rows →
      ∀ v, E v rows → Spanned E w scalars vectors group zero alphabet eval v) :
    ∃ unionRows, (∀ row, E row unionRows ↔ ∃ i rows, E i indices ∧ EdgeSpec E replacements i rows ∧ E row rows) ∧
      (∀ row, E row unionRows → E row vectors) ∧
      ∀ v, Spanned E w scalars vectors generating zero alphabet eval v ↔
        Spanned E w scalars vectors unionRows zero alphabet eval v := by
  obtain ⟨range, rangeSpec⟩ := exists_image E model replacementsOn (fun _ h => h)
  obtain ⟨unionRows, unionSpec⟩ := exists_union E model range
  have rowsSpec (row : M) : E row unionRows ↔ ∃ i rows, E i indices ∧ EdgeSpec E replacements i rows ∧ E row rows := by
    rw [unionSpec]
    constructor
    · rintro ⟨rows, hr, hrow⟩
      obtain ⟨i, hi, edge⟩ := (rangeSpec rows).mp hr
      exact ⟨i, rows, hi, edge, hrow⟩
    · rintro ⟨i, rows, hi, edge, hrow⟩
      exact ⟨rows, (rangeSpec rows).mpr ⟨i, hi, edge⟩, hrow⟩
  have rowsSpanned (v : M) (hv : E v unionRows) : Spanned E w scalars vectors generating zero alphabet eval v := by
    obtain ⟨i, rows, hi, rowEdge, rowIn⟩ := (rowsSpec v).mp hv
    obtain ⟨group, groupEdge, _⟩ := ((realize_functionOn E ![groups, indices] 0 1).mp groupsOn).2 i hi
    obtain ⟨code, coefficients, comb, fold⟩ := localReverse i group rows hi groupEdge rowEdge v rowIn
    exact ⟨code, coefficients, combination_mono E (groupSub i group hi groupEdge) comb, fold⟩
  have rowsSub (v : M) (hv : E v unionRows) : E v vectors := by
    obtain ⟨_, _, _, fold⟩ := rowsSpanned v hv
    exact wordFold_result_mem E fold
  have originalSpanned (v : M) (hv : E v generating) : Spanned E w scalars vectors unionRows zero alphabet eval v := by
    obtain ⟨i, group, hi, groupEdge, member⟩ := cover v hv
    obtain ⟨rows, rowEdge, _⟩ := ((realize_functionOn E ![replacements, indices] 0 1).mp replacementsOn).2 i hi
    obtain ⟨code, coefficients, comb, fold⟩ := localForward i group rows hi groupEdge rowEdge v member
    exact ⟨code, coefficients, combination_mono E (fun row hr => (rowsSpec row).mpr ⟨i, rows, hi, rowEdge, hr⟩) comb, fold⟩
  refine ⟨unionRows, rowsSpec, rowsSub, fun v => ⟨?_, ?_⟩⟩
  · exact span_mono_of_generators_spanned E model omegaSpec field space setup rowsSub originalSpanned
  · exact span_mono_of_generators_spanned E model omegaSpec field space setup generatingSub rowsSpanned

/-- The union of the canonical normalized rows has the same span as the
original family, for uniformly indexed finite-support groups that cover it. -/
theorem canonical_group_rows_same_span (model : Models E ZF)
    {w domain scalars scalarSquare add mul scalarZero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval generating supports groups relation replacements : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul scalarZero one)
    (space : VectorSpaceTable E scalars add mul scalarZero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain scalarZero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = scalarZero)
    (linear : LinearOn E relation domain)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (groupsOn : Realize E ![groups, supports] (functionOn 0 1))
    (replacementsOn : Realize E ![replacements, supports] (functionOn 0 1))
    (groupSub : ∀ d group, E d supports → EdgeSpec E groups d group → ∀ v, E v group → E v generating)
    (cover : ∀ v, E v generating → ∃ d group, E d supports ∧ EdgeSpec E groups d group ∧ E v group)
    (supportFinite : ∀ d, E d supports → Realize E ![d] finiteFormula)
    (groupBound : ∀ d group, E d supports → EdgeSpec E groups d group →
      ∀ v x a, E v group → EdgeSpec E v x a → a ≠ scalarZero → E x d)
    (rowsCanonical : ∀ d group rows, E d supports → EdgeSpec E groups d group → EdgeSpec E replacements d rows →
      CanonicalSpanRows E w scalars vectors group scalarZero zeroVector alphabet eval domain relation one rows) :
    ∃ unionRows, (∀ row, E row unionRows ↔ ∃ d rows, E d supports ∧ EdgeSpec E replacements d rows ∧ E row rows) ∧
      (∀ row, E row unionRows → E row vectors) ∧
      ∀ v, Spanned E w scalars vectors generating zeroVector alphabet eval v ↔
        Spanned E w scalars vectors unionRows zeroVector alphabet eval v := by
  apply indexed_replacements_same_span E model omegaSpec field space setup generatingSub groupsOn replacementsOn groupSub cover
  · intro d group rows hd groupEdge rowEdge v hv
    have groupVector (u : M) (hu : E u group) : E u vectors := generatingSub u (groupSub d group hd groupEdge u hu)
    obtain ⟨span, _, spanSpec, _, _, spanRows⟩ :=
      canonicalSpanRows_basis_properties E model omegaSpec field space finite actionSpec pointwise setup zeroValues linear
        groupVector (supportFinite d hd) (groupBound d group hd groupEdge) (rowsCanonical d group rows hd groupEdge rowEdge)
    obtain ⟨_, ⟨code, graph, fold⟩, _, _, _⟩ :=
      generator_has_oneHotCoefficients E model omegaSpec field space setup groupVector hv
    obtain ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, _⟩ := graph
    have vSpan : E v span := (spanSpec v).mpr
      ⟨groupVector v hv, code, coefficients, ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms⟩, fold⟩
    exact spanRows v vSpan
  · intro d group rows hd groupEdge rowEdge v hv
    have groupVector (u : M) (hu : E u group) : E u vectors := generatingSub u (groupSub d group hd groupEdge u hu)
    obtain ⟨span, _, spanSpec, rowsSub, _, _⟩ :=
      canonicalSpanRows_basis_properties E model omegaSpec field space finite actionSpec pointwise setup zeroValues linear
        groupVector (supportFinite d hd) (groupBound d group hd groupEdge) (rowsCanonical d group rows hd groupEdge rowEdge)
    exact ((spanSpec v).mp (rowsSub v hv)).2






end OAI.PartitionConsistency.InternalIndexedSpanReplacement

end

/- InternalIndependentSupportedCombination · Frederico Cançado, CC BY 4.0. -/
section

/-! Zero combinations supported on an independent subfamily. -/

namespace OAI.PartitionConsistency.InternalIndependentSupportedCombination

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalFunctionVectorSpace InternalFunctionSpaces InternalLinearBasis
open InternalLinearSpan InternalFields InternalIndependentSubsets InternalBasisCoordinates InternalBasisCoefficientGraph
open InternalCombinationCodeUnique InternalFiniteCoefficientRealization InternalCoefficientGraphInjective
open InternalSubspaceCosets InternalDisjointIndependentSpans InternalWordCodes InternalZeroWordFold
open InternalFiniteSets InternalFiniteOrdinalTypes InternalPointwiseOperations InternalIndexedCombination
open InternalBasisCoordinateScaling InternalPaddedCombination InternalZeroWordFold
open InternalIndexedSpanReplacement InternalCombinationSupportedSpan InternalBasisCoordinateScaling
open InternalFiniteLinearOrder InternalCanonicalSpanRows InternalPointwiseLaws InternalScalarActionLaws

variable {M : Type*} (E : M → M → Prop)

/-! The aligned realization retains the same combination code as its graph. -/
theorem supported_graph_has_aligned_realization (model : Models E ZF)
    {w scalars scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval graph support : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (graphMap : Realize E ![graph, generating, scalars] (mapsTo 0 1 2))
    (finite : Realize E ![support] finiteFormula) (supportSpec : SupportSpec E generating scalarZero graph support) :
    ∃ vector code coefficients, CombinationGraph E w scalars generating scalarZero alphabet code graph ∧
      Combination E w scalars support alphabet code coefficients ∧
      WordFold E w alphabet eval vectors zero code vector := by
  classical
  obtain ⟨w', hw', n, hn, tags, tagsInjSupport, tagsSurj⟩ := (realize_finiteFormula E support).mp finite
  have omegaEq := omega_unique E model hw' omegaSpec
  subst w'
  have tagInfo := (realize_injection E ![tags, n, support] 0 1 2).mp tagsInjSupport
  have tagMap := (realize_mapsTo E ![tags, n, support] 0 1 2).mp tagInfo.1
  have supportSub (v : M) (hv : E v support) : E v generating := ((supportSpec v).mp hv).1
  have tagsInj : Realize E ![tags, n, generating] (injection 0 1 2) :=
    (realize_injection E ![tags, n, generating] 0 1 2).mpr
      ⟨(realize_mapsTo E ![tags, n, generating] 0 1 2).mpr
        ⟨tagMap.1, fun i v hi edge => supportSub v (tagMap.2 i v hi edge)⟩, tagInfo.2⟩
  have onto := (realize_surjection E ![tags, n, support] 0 1 2).mp tagsSurj
  have graphInfo := (realize_mapsTo E ![graph, generating, scalars] 0 1 2).mp graphMap
  obtain ⟨code, coefficients, word, combination, pair, coeffEdges, wordEdges⟩ :=
    exists_combination_of_coefficientGraph E model hn setup.1 generatingSub tagsInj graphMap
  have assignment : CoefficientAssignment E tags coefficients scalarZero generating graph := by
    refine ⟨graphInfo.1, ?_⟩
    intro v a
    constructor
    · intro edge
      have vIn := edge_mem_domain E graphInfo.1 edge
      refine ⟨vIn, ?_⟩
      by_cases appears : ∃ i, EdgeSpec E tags i v
      · obtain ⟨i, tag⟩ := appears
        have hi := edge_mem_domain E tagMap.1 tag
        exact .inl ⟨i, tag, (coeffEdges i a).mpr ⟨hi, v, tag, edge⟩⟩
      · have zeroValue : a = scalarZero := by
          by_contra nonzero
          have supportIn := (supportSpec v).mpr ⟨vIn, a, edge, nonzero⟩
          obtain ⟨i, _, tag⟩ := onto.2 v supportIn
          exact appears ⟨i, tag⟩
        exact .inr ⟨appears, zeroValue⟩
    · rintro ⟨vIn, ⟨i, tag, coeff⟩ | ⟨absent, eq⟩⟩
      · obtain ⟨hi, other, otherTag, valueEdge⟩ := (coeffEdges i a).mp coeff
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagMap.1).2 i hi
        have same := (unique other otherTag).trans (unique v tag).symm
        exact same ▸ valueEdge
      · obtain ⟨value, valueEdge, _⟩ := ((realize_functionOn E ![graph, generating] 0 1).mp graphInfo.1).2 v vIn
        have same : value = scalarZero := by
          by_contra nonzero
          have supportIn := (supportSpec v).mpr ⟨vIn, value, valueEdge, nonzero⟩
          obtain ⟨i, _, tag⟩ := onto.2 v supportIn
          exact absent ⟨i, tag⟩
        exact eq.symm ▸ same ▸ valueEdge
  obtain ⟨n', tags', word', hn', coeffMap, tagsInj', wordMap, pair', terms⟩ := combination
  obtain ⟨eqN, eqWord⟩ := orderedPair_injective E pair' pair
  subst n'
  subst word'
  have codeSpec : Realize E ![w, alphabet, code] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨n, hn, word, wordMap, pair⟩
  obtain ⟨vector, ⟨_, fold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 codeSpec
  have fold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, code, vector] 0 1 2 3 4 5 6).mp fold
  have termsNew (i : M) (hi : E i n) : ∃ a v letter, EdgeSpec E coefficients i a ∧
      EdgeSpec E tags i v ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v := by
    obtain ⟨a, ca, _⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp
      ((realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap).1).2 i hi
    obtain ⟨v, tv, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagMap.1).2 i hi
    obtain ⟨letter, letterPair⟩ := orderedPair_exists E model a v
    exact ⟨a, v, letter, ca, tv, (wordEdges i letter).mpr ⟨hi, a, v, ca, tv, letterPair⟩, letterPair⟩
  have graphSpec : CombinationGraph E w scalars generating scalarZero alphabet code graph :=
    ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, termsNew, assignment⟩
  exact ⟨vector, code, coefficients, graphSpec,
    ⟨n, tags, word, hn, coeffMap, tagsInjSupport, wordMap, pair, termsNew⟩, fold'⟩


/-- A zero combination supported on an independent subset has only zero
coefficients, even if its tag list also contains zero-weighted outside tags. -/
theorem supported_zeroCombination_coefficients_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating selected alphabet evalProduct eval n tags word code coefficients : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (selectedIndependent : Independent E w scalars vectors selected scalarZero zero alphabet eval)
    (hn : E n w) (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tagsInj : Realize E ![tags, n, generating] (injection 0 1 2))
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (terms : ∀ i, E i n → ∃ a v letter, EdgeSpec E coefficients i a ∧
      EdgeSpec E tags i v ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v)
    (fold : WordFold E w alphabet eval vectors zero code zero)
    (selectedTags : ∀ i v a, EdgeSpec E tags i v → EdgeSpec E coefficients i a → a ≠ scalarZero → E v selected) :
    ∀ i a, EdgeSpec E coefficients i a → a = scalarZero := by
  classical
  obtain ⟨graph, graphMap, ⟨support, supportFinite, supportSpec⟩, assignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagsInj coeffMap
  have graphSpec : CombinationGraph E w scalars generating scalarZero alphabet code graph :=
    ⟨coefficients, n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, assignment⟩
  have vectorGraph : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval zero graph :=
    ⟨code, graphSpec, fold⟩
  have supportSub (v : M) (hv : E v support) : E v selected := by
    obtain ⟨_, a, edge, ne⟩ := (supportSpec v).mp hv
    rcases ((assignment.2 v a).mp edge).2 with ⟨i, tag, coeff⟩ | ⟨_, eq⟩
    · exact selectedTags i v a tag coeff ne
    · exact (ne eq).elim
  obtain ⟨value, selectedCode, selectedCoeffs, selectedGraph, selectedComb, selectedFold⟩ :=
    supported_graph_has_aligned_realization E model omegaSpec space setup generatingSub graphMap supportFinite supportSpec
  have valueGraph : VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval value graph :=
    ⟨selectedCode, selectedGraph, selectedFold⟩
  have valueEq := vectorCoefficientGraph_same_implies_equal E model omegaSpec field space setup generatingSub valueGraph vectorGraph
  subst value
  have selectedComb' := combination_mono E supportSub selectedComb
  have allSelected := selectedIndependent.2 selectedCode selectedCoeffs selectedComb' selectedFold
  intro i a coeffEdge
  by_contra ne
  have ci := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have ti := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  have hi := edge_mem_domain E ci.1 coeffEdge
  obtain ⟨v, tag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp ti.1).2 i hi
  have vIn := ti.2 i v hi tag
  have ga : EdgeSpec E graph v a := (assignment.2 v a).mpr ⟨vIn, .inl ⟨i, tag, coeffEdge⟩⟩
  obtain ⟨otherCoeffs, otherN, otherTags, otherWord, ohn, ocm, otm, owm, op, oterms, otherAssignment⟩ := selectedGraph
  have selectedCombFull := combination_mono E (fun v hv => ((supportSpec v).mp hv).1) selectedComb
  obtain ⟨sn, st, sw, shn, scm, sti, swm, sp, sterms⟩ := selectedCombFull
  have same := combination_presentations_unique E model ohn ocm otm owm op oterms shn scm sti swm sp sterms
  have coeffEq : otherCoeffs = selectedCoeffs := same.2.2
  subst otherCoeffs
  rcases ((otherAssignment.2 v a).mp ga).2 with ⟨j, _, otherCoeff⟩ | ⟨_, eq⟩
  · exact ne (allSelected j a otherCoeff)
  · exact ne eq

/-- If vectors from disjoint spans of one independent family add to zero,
the first vector is zero. -/
theorem zero_sum_disjoint_independent_spans (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating left right alphabet evalProduct eval x y : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (leftSub : ∀ v, E v left → E v generating) (rightSub : ∀ v, E v right → E v generating)
    (disjoint : ∀ v, E v left → E v right → False)
    (leftSpan : Spanned E w scalars vectors left zero alphabet eval x)
    (rightSpan : Spanned E w scalars vectors right zero alphabet eval y)
    (sum : StepValue E add x y zero) : x = zero := by
  have rightVector (v : M) (hv : E v right) : E v vectors := independent.1 v (rightSub v hv)
  obtain ⟨span, sub, spanSpec⟩ := exists_linearSpanSubspace E model omegaSpec field space setup rightVector
  have yIn : E y vectors := by
    obtain ⟨_, _, _, f⟩ := rightSpan
    exact wordFold_result_mem E f
  have xIn : E x vectors := by
    obtain ⟨_, _, _, f⟩ := leftSpan
    exact wordFold_result_mem E f
  have ySpan : E y span := (spanSpec y).mpr ⟨yIn, rightSpan⟩
  have xSpan : E x span := (coset_related_zero_iff E space.additiveGroup sub xIn).mp ⟨y, ySpan, sum⟩
  exact independent_disjoint_spans_intersect_zero E model omegaSpec field space setup independent leftSub rightSub disjoint
    leftSpan ((spanSpec x).mp xSpan).2

/-- In a zero combination of replacement rows, every coefficient belonging
to an independently generated block is zero when the other rows lie in the
span of a disjoint part of the original independent family. -/
theorem zeroCombination_selectedBlock_coeff_zero (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating group other rows selectedRows alphabet evalProduct eval n tags word code coefficients i row a : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (groupSub : ∀ v, E v group → E v generating) (otherSub : ∀ v, E v other → E v generating)
    (disjoint : ∀ v, E v group → E v other → False)
    (rowsSub : ∀ v, E v rows → E v vectors)
    (selectedIndependent : Independent E w scalars vectors selectedRows scalarZero zero alphabet eval)
    (selectedSpan : ∀ v, E v selectedRows → Spanned E w scalars vectors group zero alphabet eval v)
    (otherSpan : ∀ v, E v rows → ¬ E v selectedRows → Spanned E w scalars vectors other zero alphabet eval v)
    (hn : E n w) (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tagsInj : Realize E ![tags, n, rows] (injection 0 1 2))
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2)) (pair : OrderedPairSpec E code n word)
    (wordEdges : ∀ j letter, EdgeSpec E word j letter ↔ E j n ∧ ∃ c v,
      EdgeSpec E coefficients j c ∧ EdgeSpec E tags j v ∧ OrderedPairSpec E letter c v)
    (fold : WordFold E w alphabet eval vectors zero code zero)
    (tag : EdgeSpec E tags i row) (selectedIn : E row selectedRows) (coeffEdge : EdgeSpec E coefficients i a) :
    a = scalarZero := by
  obtain ⟨outsideRows, left, right, leftCode, rightCode, leftValue, rightValue, outsideSpec,
    leftComb, _, leftFold, _, leftSpan, rightSpan, sum, ⟨leftWord, leftWordMap, leftPair, leftTerms⟩,
    leftNonzero, preserved⟩ :=
    combinationFold_split_taggedFamily E model omegaSpec field space setup rowsSub hn coeffMap tagsInj wordMap pair wordEdges fold
      (selected := selectedRows)
  have groupVectors (v : M) (hv : E v group) : E v vectors := independent.1 v (groupSub v hv)
  have otherVectors (v : M) (hv : E v other) : E v vectors := independent.1 v (otherSub v hv)
  have leftOriginal : Spanned E w scalars vectors group zero alphabet eval leftValue :=
    span_mono_of_generators_spanned E model omegaSpec field space setup groupVectors selectedSpan leftSpan
  have rightOriginal : Spanned E w scalars vectors other zero alphabet eval rightValue :=
    span_mono_of_generators_spanned E model omegaSpec field space setup otherVectors
      (fun v hv => otherSpan v ((outsideSpec v).mp hv).1 ((outsideSpec v).mp hv).2) rightSpan
  have leftZero := zero_sum_disjoint_independent_spans E model omegaSpec field space setup independent groupSub otherSub
    disjoint leftOriginal rightOriginal sum
  subst leftValue
  obtain ⟨ln, lt, lw, _, leftCoeffMap, _, _, leftPair', _⟩ := leftComb
  obtain ⟨sameN, _⟩ := orderedPair_injective E leftPair' leftPair
  subst ln
  have allZero := supported_zeroCombination_coefficients_zero E model omegaSpec field space setup rowsSub selectedIndependent
    hn leftCoeffMap tagsInj leftWordMap leftPair leftTerms leftFold leftNonzero
  exact allZero i a (preserved i row a tag coeffEdge selectedIn)

/-- Canonical normalized replacement rows from all exact-support groups
form an independent family. -/
theorem canonicalRows_independent (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval generating supports groups relation replacements unionRows : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (linear : LinearOn E relation domain)
    (independent : Independent E w scalars vectors generating zero zeroVector alphabet eval)
    (groupsOn : Realize E ![groups, supports] (functionOn 0 1))
    (replacementsOn : Realize E ![replacements, supports] (functionOn 0 1))
    (supportFinite : ∀ d, E d supports → Realize E ![d] finiteFormula)
    (groupEdges : ∀ d group, EdgeSpec E groups d group → ∀ v,
      E v group ↔ E v generating ∧ SupportSpec E domain zero v d)
    (groupBound : ∀ d group, E d supports → EdgeSpec E groups d group →
      ∀ v x a, E v group → EdgeSpec E v x a → a ≠ zero → E x d)
    (rowsCanonical : ∀ d group rows, E d supports → EdgeSpec E groups d group → EdgeSpec E replacements d rows →
      CanonicalSpanRows E w scalars vectors group zero zeroVector alphabet eval domain relation one rows)
    (unionSpec : ∀ row, E row unionRows ↔ ∃ d rows, E d supports ∧ EdgeSpec E replacements d rows ∧ E row rows) :
    Independent E w scalars vectors unionRows zero zeroVector alphabet eval := by
  classical
  have groupSub (d group : M) (edge : EdgeSpec E groups d group) (v : M) (hv : E v group) : E v generating :=
    ((groupEdges d group edge v).mp hv).1
  have localProperties (d group rows : M) (hd : E d supports) (ge : EdgeSpec E groups d group)
      (re : EdgeSpec E replacements d rows) :=
    canonicalSpanRows_basis_properties E model omegaSpec field space finite actionSpec pointwise setup zeroValues linear
      (fun v hv => independent.1 v (groupSub d group ge v hv)) (supportFinite d hd) (groupBound d group hd ge)
      (rowsCanonical d group rows hd ge re)
  have rowInSpan (d group rows v : M) (hd : E d supports) (ge : EdgeSpec E groups d group)
      (re : EdgeSpec E replacements d rows) (hv : E v rows) :
      Spanned E w scalars vectors group zeroVector alphabet eval v := by
    obtain ⟨span, _, spec, rowsSub, _, _⟩ := localProperties d group rows hd ge re
    exact ((spec v).mp (rowsSub v hv)).2
  have rowsSub (v : M) (hv : E v unionRows) : E v vectors := by
    obtain ⟨d, localRows, hd, re, hr⟩ := (unionSpec v).mp hv
    obtain ⟨group, ge, _⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 d hd
    obtain ⟨_, _, _, f⟩ := rowInSpan d group localRows v hd ge re hr
    exact wordFold_result_mem E f
  refine ⟨rowsSub, ?_⟩
  intro code coefficients combination zeroFold i a coeffEdge
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, _, wordEdges⟩ :=
    combination_wordEdges E model combination
  have ci := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have ti := (realize_mapsTo E ![tags, n, unionRows] 0 1 2).mp
    ((realize_injection E ![tags, n, unionRows] 0 1 2).mp tagsInj).1
  have hi := edge_mem_domain E ci.1 coeffEdge
  obtain ⟨row, tag, _⟩ := ((realize_functionOn E ![tags, n] 0 1).mp ti.1).2 i hi
  have rowIn := ti.2 i row hi tag
  obtain ⟨d, selectedRows, hd, re, rowSelected⟩ := (unionSpec row).mp rowIn
  obtain ⟨group, ge, _⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 d hd
  obtain ⟨_, _, _, _, selectedIndependent, _⟩ := localProperties d group selectedRows hd ge re
  let p : Formula 2 := (Formula.mem 1 0).neg
  obtain ⟨other, otherRaw⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![group] generating
  have otherSpec (v : M) : E v other ↔ E v generating ∧ ¬ E v group := otherRaw v
  have otherSpan (v : M) (hv : E v unionRows) (notSelected : ¬ E v selectedRows) :
      Spanned E w scalars vectors other zeroVector alphabet eval v := by
    obtain ⟨d', rows', hd', re', vr⟩ := (unionSpec v).mp hv
    have different : d' ≠ d := by
      intro eq
      subst d'
      obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![replacements, supports] 0 1).mp replacementsOn).2 d hd
      have same := (unique rows' re').trans (unique selectedRows re).symm
      exact notSelected (same ▸ vr)
    obtain ⟨group', ge', _⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 d' hd'
    have subsetOther (u : M) (hu : E u group') : E u other := by
      have uGen := groupSub d' group' ge' u hu
      have outside : ¬ E u group := by
        intro ug
        have s' := ((groupEdges d' group' ge' u).mp hu).2
        have s := ((groupEdges d group ge u).mp ug).2
        exact different (model_extensionality E model fun x => (s' x).trans (s x).symm)
      exact (otherSpec u).mpr ⟨uGen, outside⟩
    obtain ⟨c, co, comb, f⟩ := rowInSpan d' group' rows' v hd' ge' re' vr
    exact ⟨c, co, combination_mono E subsetOther comb, f⟩
  exact zeroCombination_selectedBlock_coeff_zero E model omegaSpec field space setup independent
    (groupSub d group ge) (fun v hv => ((otherSpec v).mp hv).1)
    (fun v vg vo => ((otherSpec v).mp vo).2 vg) rowsSub selectedIndependent
    (rowInSpan d group selectedRows · hd ge re) otherSpan hn coeffMap tagsInj wordMap pair wordEdges zeroFold
    tag rowSelected coeffEdge









end OAI.PartitionConsistency.InternalIndependentSupportedCombination

end

/- InternalNonzeroScaleSpan · Frederico Cançado, CC BY 4.0. -/
section

/-! A nonzero scalar cannot move a vector into a span from outside it. -/

namespace OAI.PartitionConsistency.InternalNonzeroScaleSpan

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalWordFold InternalFields InternalFunctionVectorSpace InternalLinearBasis InternalLinearSpan
open InternalAntichains InternalZeroWordFold
open InternalVectorBridge
open InternalBasisNonzero

variable {M : Type*} (E : M → M → Prop)

set_option maxHeartbeats 800000 in
/-- If a nonzero multiple of a vector is in an internal span, the original
vector is in that span. The proof uses only the displayed internal field
and vector-space tables. -/
theorem spanned_of_nonzero_multiple (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval scalar pivot scaled : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (scalarIn : E scalar scalars) (scalarNonzero : scalar ≠ scalarZero)
    (pivotIn : E pivot vectors) (scale : StepValue E action scalar pivot scaled)
    (scaledSpan : Spanned E w scalars vectors generating zero alphabet eval scaled) :
    Spanned E w scalars vectors generating zero alphabet eval pivot := by
  obtain ⟨inverse, inverseIn, inverseRight⟩ := field.inverse scalar scalarIn scalarNonzero
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
  obtain ⟨reverseProduct, ⟨reverseIn, reverseStep⟩, _⟩ :=
    existsUnique_stepValue E model scalarCart field.scalarLaws.mulMap inverseIn scalarIn
  have reverseOne : reverseProduct = one :=
    field.mulComm inverse scalar reverseProduct one inverseIn scalarIn reverseStep inverseRight
  subst reverseProduct
  have scaledIn : E scaled vectors := by
    obtain ⟨_, _, _, fold⟩ := scaledSpan
    exact wordFold_result_mem E fold
  obtain ⟨back, ⟨_, backStep⟩, _⟩ :=
    existsUnique_action E model space ⟨inverse, inverseIn⟩ ⟨scaled, scaledIn⟩
  obtain ⟨unitValue, ⟨_, unitStep⟩, _⟩ :=
    existsUnique_action E model space ⟨one, field.scalarLaws.oneIn⟩ ⟨pivot, pivotIn⟩
  have backEqUnit := space.actionAssoc inverse scalar one pivot scaled back unitValue inverseIn scalarIn
    field.scalarLaws.oneIn pivotIn reverseStep scale backStep unitStep
  have backEqPivot : back = pivot := backEqUnit.trans (space.actionUnit pivot unitValue pivotIn unitStep)
  have spanBack := spanned_scale E model omegaSpec field space setup generatingSub inverseIn scaledSpan backStep
  exact backEqPivot ▸ spanBack

/-- If the pivot lies outside the span, any scalar multiple of it lying in
the span has zero scalar and zero vector value. -/
theorem multiple_in_span_of_outside (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval scalar pivot scaled : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (scalarIn : E scalar scalars) (pivotIn : E pivot vectors)
    (outside : ¬ Spanned E w scalars vectors generating zero alphabet eval pivot)
    (scale : StepValue E action scalar pivot scaled)
    (scaledSpan : Spanned E w scalars vectors generating zero alphabet eval scaled) :
    scalar = scalarZero ∧ scaled = zero := by
  classical
  have scalarZeroEq : scalar = scalarZero := by
    by_contra nonzero
    exact outside (spanned_of_nonzero_multiple E model omegaSpec field space setup generatingSub
      scalarIn nonzero pivotIn scale scaledSpan)
  exact ⟨scalarZeroEq, zeroScalar_action E model field space pivotIn (scalarZeroEq ▸ scale)⟩

end OAI.PartitionConsistency.InternalNonzeroScaleSpan

end

/- InternalIndependentAdjoin · Frederico Cançado, CC BY 4.0. -/
section

/-! Adjoining a vector outside the span preserves internal independence. -/

namespace OAI.PartitionConsistency.InternalIndependentAdjoin

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalWordInduction InternalZeroWordFold InternalLinearBasis InternalFields
open InternalFunctionVectorSpace InternalIndependentSubsets InternalLinearSpan InternalVectorBridge
open InternalBasisCoordinateScaling InternalCombinationSupportedSpan InternalSubspaceCosets
open InternalIndependentSupportedCombination InternalSingleActiveCombination InternalNonzeroScaleSpan

variable {M : Type*} (E : M → M → Prop)

/-- An independent family remains independent after adjoining a vector
outside its span. All sets, operation graphs and finite combinations are
internal to the model. -/
theorem independent_adjoin_outside_span (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating enlarged alphabet evalProduct eval pivot : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (independent : Independent E w scalars vectors generating scalarZero zero alphabet eval)
    (pivotIn : E pivot vectors)
    (outsideSpan : ¬ Spanned E w scalars vectors generating zero alphabet eval pivot)
    (enlargedSpec : ∀ x, E x enlarged ↔ E x generating ∨ x = pivot) :
    Independent E w scalars vectors enlarged scalarZero zero alphabet eval := by
  classical
  have enlargedSub (x : M) (hx : E x enlarged) : E x vectors := by
    rcases (enlargedSpec x).mp hx with old | eq
    · exact independent.1 x old
    · exact eq.symm ▸ pivotIn
  refine ⟨enlargedSub, ?_⟩
  intro code coefficients combination fold requested value coeffEdge
  obtain ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, pair, terms, wordEdges⟩ :=
    combination_wordEdges E model combination
  have tagInfo := (realize_mapsTo E ![tags, n, enlarged] 0 1 2).mp
    ((realize_injection E ![tags, n, enlarged] 0 1 2).mp tagsInj).1
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have tagsValues := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2
  have coeffValues := ((realize_functionOn E ![coefficients, n] 0 1).mp coeffInfo.1).2
  have inj := (realize_injection E ![tags, n, enlarged] 0 1 2).mp tagsInj
  have pivotCoeffZero : ∀ i scalar, E i n → EdgeSpec E tags i pivot →
      EdgeSpec E coefficients i scalar → scalar = scalarZero := by
    intro i scalar iIn tagAt coeffAt
    obtain ⟨singleton, singletonSpec⟩ := unorderedPair_exists E model pivot pivot
    have singletonMeaning (x : M) : E x singleton ↔ x = pivot := by
      simpa [or_self] using singletonSpec x
    obtain ⟨outside, left, right, leftCode, rightCode, leftValue, rightValue, outsideSpec,
      leftComb, _, leftFold, rightFold, _, rightSpan, sum,
      ⟨leftWord, leftWordMap, leftPair, leftTerms⟩, leftNonzero, preserved⟩ :=
      combinationFold_split_taggedFamily E model omegaSpec field space setup enlargedSub hn coeffMap
        tagsInj wordMap pair wordEdges fold (selected := singleton)
    have leftAt : EdgeSpec E left i scalar :=
      preserved i pivot scalar tagAt coeffAt ((singletonMeaning pivot).mpr rfl)
    have outsideSub (x : M) (hx : E x outside) : E x generating := by
      obtain ⟨newIn, notSingleton⟩ := (outsideSpec x).mp hx
      rcases (enlargedSpec x).mp newIn with old | eq
      · exact old
      · exact (notSingleton ((singletonMeaning x).mpr eq)).elim
    have rightOriginal : Spanned E w scalars vectors generating zero alphabet eval rightValue := by
      obtain ⟨c, a, comb, f⟩ := rightSpan
      exact ⟨c, a, combination_mono E outsideSub comb, f⟩
    have leftIn : E leftValue vectors := wordFold_result_mem E leftFold
    have rightIn : E rightValue vectors := wordFold_result_mem E rightFold
    obtain ⟨span, spanSub, spanSpec⟩ :=
      exists_linearSpanSubspace E model omegaSpec field space setup independent.1
    have rightInSpan := (spanSpec rightValue).mpr ⟨rightIn, rightOriginal⟩
    have leftInSpan := (coset_related_zero_iff E space.additiveGroup spanSub leftIn).mp
      ⟨rightValue, rightInSpan, sum⟩
    have leftOriginal := ((spanSpec leftValue).mp leftInSpan).2
    obtain ⟨ln, lt, lw, _, leftMap, _, _, leftCodePair, _⟩ := leftComb
    obtain ⟨sameN, sameWord⟩ := orderedPair_injective E leftCodePair leftPair
    subst ln
    subst lw
    have leftWordEdges (j letter : M) : EdgeSpec E leftWord j letter ↔ E j n ∧
        ∃ a v, EdgeSpec E left j a ∧ EdgeSpec E tags j v ∧ OrderedPairSpec E letter a v := by
      have wi := (realize_mapsTo E ![leftWord, n, alphabet] 0 1 2).mp leftWordMap
      constructor
      · intro edge
        have hj := edge_mem_domain E wi.1 edge
        obtain ⟨a, v, l, ca, tv, wl, lp⟩ := leftTerms j hj
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![leftWord, n] 0 1).mp wi.1).2 j hj
        have equal := (unique l wl).trans (unique letter edge).symm
        exact ⟨hj, a, v, ca, tv, equal ▸ lp⟩
      · rintro ⟨hj, a, v, ca, tv, lp⟩
        obtain ⟨a', v', l, ca', tv', wl, lp'⟩ := leftTerms j hj
        have leftInfo := (realize_mapsTo E ![left, n, scalars] 0 1 2).mp leftMap
        obtain ⟨_, _, uniqueA⟩ := ((realize_functionOn E ![left, n] 0 1).mp leftInfo.1).2 j hj
        obtain ⟨_, _, uniqueV⟩ := tagsValues j hj
        have ea := (uniqueA a' ca').trans (uniqueA a ca).symm
        have ev := (uniqueV v' tv').trans (uniqueV v tv).symm
        subst a'
        subst v'
        have equal := orderedPair_unique E model lp lp'
        exact equal.symm ▸ wl
    have leftOthers (j a : M) (hj : E j n) (jne : j ≠ i) (edge : EdgeSpec E left j a) :
        a = scalarZero := by
      by_contra nonzero
      obtain ⟨v, tv, _⟩ := tagsValues j hj
      have pivotEq := (singletonMeaning v).mp (leftNonzero j v a tv edge nonzero)
      subst v
      exact jne (inj.2 j i pivot hj iIn tv tagAt)
    have scalarIn := coeffInfo.2 i scalar iIn coeffAt
    obtain ⟨scaled, ⟨_, scale⟩, _⟩ := existsUnique_action E model space ⟨scalar, scalarIn⟩ ⟨pivot, pivotIn⟩
    have leftEq : leftValue = scaled := combination_one_active_value E model omegaSpec field space setup
      enlargedSub hn leftMap tagsInj leftWordMap leftPair leftWordEdges leftFold iIn tagAt leftAt leftOthers scale
    have scaledSpan : Spanned E w scalars vectors generating zero alphabet eval scaled := leftEq ▸ leftOriginal
    exact (multiple_in_span_of_outside E model omegaSpec field space setup independent.1 scalarIn pivotIn
      outsideSpan scale scaledSpan).1
  have supported : ∀ i v a, EdgeSpec E tags i v → EdgeSpec E coefficients i a →
      a ≠ scalarZero → E v generating := by
    intro i v a tag coeff nonzero
    have iIn := edge_mem_domain E tagInfo.1 tag
    rcases (enlargedSpec v).mp (tagInfo.2 i v iIn tag) with old | eq
    · exact old
    · subst v
      exact (nonzero (pivotCoeffZero i a iIn tag coeff)).elim
  exact supported_zeroCombination_coefficients_zero E model omegaSpec field space setup enlargedSub independent
    hn coeffMap tagsInj wordMap pair terms fold supported requested value coeffEdge

end OAI.PartitionConsistency.InternalIndependentAdjoin

end

/- InternalIndependentFiniteCapture · Frederico Cançado, CC BY 4.0. -/
section

/-! Independence from capturing each internally finite support in one stage. -/

namespace OAI.PartitionConsistency.InternalIndependentFiniteCapture

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalLinearBasis InternalIndependentSubsets

variable {M : Type*} (E : M → M → Prop)

/-- If every internally finite list of distinct elements of a family is
contained in an independent family, then the family is independent.
The finite list and the capturing family are sets of the model. -/
theorem independent_of_finite_capture
    {w scalars vectors family scalarZero vectorZero alphabet eval : M}
    (familySub : ∀ x, E x family → E x vectors)
    (capture : ∀ length tags, E length w →
      Realize E ![tags, length, family] (injection 0 1 2) →
      ∃ stage, Independent E w scalars vectors stage scalarZero vectorZero alphabet eval ∧
        ∀ i x, E i length → EdgeSpec E tags i x → E x stage) :
    Independent E w scalars vectors family scalarZero vectorZero alphabet eval := by
  refine ⟨familySub, ?_⟩
  intro code coefficients combination fold i c edge
  obtain ⟨length, tags, word, lengthIn, coeffMap, tagInj, wordMap, codeSpec, terms⟩ := combination
  obtain ⟨stage, independent, contained⟩ := capture length tags lengthIn tagInj
  have oldInj := (realize_injection E ![tags, length, family] 0 1 2).mp tagInj
  have oldMap := (realize_mapsTo E ![tags, length, family] 0 1 2).mp oldInj.1
  have newMap : Realize E ![tags, length, stage] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![tags, length, stage] 0 1 2).mpr ⟨oldMap.1, contained⟩
  have newInj : Realize E ![tags, length, stage] (injection 0 1 2) :=
    (realize_injection E ![tags, length, stage] 0 1 2).mpr ⟨newMap, oldInj.2⟩
  have stageCombination : Combination E w scalars stage alphabet code coefficients :=
    ⟨length, tags, word, lengthIn, coeffMap, newInj, wordMap, codeSpec, terms⟩
  exact independent.2 code coefficients stageCombination fold i c edge

/-- A spanning family satisfying the finite-capture criterion is a basis in
the internal finite-combination encoding. -/
theorem basis_of_spanning_and_finite_capture
    {w scalars vectors family scalarZero vectorZero alphabet eval : M}
    (familySub : ∀ x, E x family → E x vectors)
    (spans : ∀ x, E x vectors → ∃ code coefficients,
      Combination E w scalars family alphabet code coefficients ∧
        InternalWordFold.WordFold E w alphabet eval vectors vectorZero code x)
    (capture : ∀ length tags, E length w →
      Realize E ![tags, length, family] (injection 0 1 2) →
      ∃ stage, Independent E w scalars vectors stage scalarZero vectorZero alphabet eval ∧
        ∀ i x, E i length → EdgeSpec E tags i x → E x stage) :
    BasisSpec E w scalars vectors family scalarZero vectorZero alphabet eval := by
  have independent := independent_of_finite_capture E familySub capture
  exact ⟨independent.1, spans, independent.2⟩

end OAI.PartitionConsistency.InternalIndependentFiniteCapture

end

/- InternalIndependentEmpty · Frederico Cançado, CC BY 4.0. -/
section

/-! The empty set is an internally independent family. -/

namespace OAI.PartitionConsistency.InternalIndependentEmpty

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalLinearBasis InternalIndependentSubsets
open InternalWordInduction InternalAntichains

variable {M : Type*} (E : M → M → Prop)

/-- Any internally empty set is independent. This uses the actual internal
finite-combination encoding, including in externally ill-founded models. -/
theorem empty_independent {w scalars vectors empty scalarZero vectorZero alphabet eval : M}
    (isEmpty : ∀ x, ¬ E x empty) :
    Independent E w scalars vectors empty scalarZero vectorZero alphabet eval := by
  refine ⟨fun x hx => (isEmpty x hx).elim, ?_⟩
  intro code coefficients combination _ i c edge
  obtain ⟨length, tags, word, _, coeffMap, tagInj, _, _, _⟩ := combination
  have coeffOn := ((realize_mapsTo E ![coefficients, length, scalars] 0 1 2).mp coeffMap).1
  have iIn := edge_mem_domain E coeffOn edge
  have tagMap := (realize_mapsTo E ![tags, length, empty] 0 1 2).mp
    ((realize_injection E ![tags, length, empty] 0 1 2).mp tagInj).1
  obtain ⟨vector, vectorEdge, _⟩ := ((realize_functionOn E ![tags, length] 0 1).mp tagMap.1).2 i iIn
  exact (isEmpty vector (tagMap.2 i vector iIn vectorEdge)).elim

/-- Every model of ZF contains an empty independent family for the displayed
linear-combination parameters. -/
theorem exists_empty_independent (model : Models E ZF)
    (w scalars vectors scalarZero vectorZero alphabet eval : M) :
    ∃ empty, (∀ x, ¬ E x empty) ∧
      Independent E w scalars vectors empty scalarZero vectorZero alphabet eval := by
  obtain ⟨empty, spec⟩ := model emptySet IsZFAxiom.emptySet
  have isEmpty := (realize_empty E _ 0).mp spec
  exact ⟨empty, isEmpty, empty_independent E isEmpty⟩

end OAI.PartitionConsistency.InternalIndependentEmpty

end

/- InternalIndependentStageCapture · Frederico Cançado, CC BY 4.0. -/
section

/-! Finite capture for a monotone internally indexed family. -/

namespace OAI.PartitionConsistency.InternalIndependentStageCapture

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalLinearBasis InternalIndependentSubsets InternalIndependentEmpty
open InternalIndependentFiniteCapture InternalFiniteRanges InternalFiniteLinearOrder
open InternalAntichains

variable {M : Type*} (E : M → M → Prop)

/-- A monotone collection of independent stages is independent when an
internal owner graph assigns each family member to one of its stages. The
linear order is oriented so that its least element among a finite set of
indices represents a stage containing all the other stages. -/
theorem independent_of_owned_monotone_stages (model : Models E ZF)
    {w scalars vectors family scalarZero vectorZero alphabet eval indices relation stages owners : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (familySub : ∀ x, E x family → E x vectors)
    (order : LinearOn E relation indices)
    (stageGraph : Realize E ![stages, indices] (functionOn 0 1))
    (ownerMap : Realize E ![owners, family, indices] (mapsTo 0 1 2))
    (stageIndependent : ∀ index stage, E index indices → EdgeSpec E stages index stage →
      Independent E w scalars vectors stage scalarZero vectorZero alphabet eval)
    (ownerContains : ∀ x index stage, E x family → EdgeSpec E owners x index →
      EdgeSpec E stages index stage → E x stage)
    (monotone : ∀ first second firstStage secondStage,
      E first indices → E second indices → EdgeSpec E relation first second →
      EdgeSpec E stages first firstStage → EdgeSpec E stages second secondStage →
      ∀ x, E x secondStage → E x firstStage) :
    Independent E w scalars vectors family scalarZero vectorZero alphabet eval := by
  apply independent_of_finite_capture E familySub
  intro length tags lengthIn tagInj
  classical
  by_cases inhabited : ∃ i, E i length
  · have tagMap := ((realize_injection E ![tags, length, family] 0 1 2).mp tagInj).1
    obtain ⟨locations, locationMap, locationEdges⟩ := exists_composition E model tagMap ownerMap
    obtain ⟨first, firstRange, minimum⟩ := finite_range_has_least E model omegaSpec lengthIn order locationMap inhabited
    obtain ⟨i, hi, edgeFirst⟩ := firstRange
    have locationInfo := (realize_mapsTo E ![locations, length, indices] 0 1 2).mp locationMap
    have firstIn : E first indices := locationInfo.2 i first hi edgeFirst
    have stageValues := ((realize_functionOn E ![stages, indices] 0 1).mp stageGraph).2
    obtain ⟨firstStage, firstEdge, _⟩ := stageValues first firstIn
    refine ⟨firstStage, stageIndependent first firstStage firstIn firstEdge, ?_⟩
    intro j x hj tagEdge
    have tagsInfo := (realize_mapsTo E ![tags, length, family] 0 1 2).mp tagMap
    have xIn : E x family := tagsInfo.2 j x hj tagEdge
    have ownersInfo := (realize_mapsTo E ![owners, family, indices] 0 1 2).mp ownerMap
    obtain ⟨index, ownerEdge, _⟩ := ((realize_functionOn E ![owners, family] 0 1).mp ownersInfo.1).2 x xIn
    have indexIn := ownersInfo.2 x index xIn ownerEdge
    have locEdge := (locationEdges j index).mpr ⟨hj, x, tagEdge, ownerEdge⟩
    obtain ⟨stage, stageEdge, _⟩ := stageValues index indexIn
    have xStage := ownerContains x index stage xIn ownerEdge stageEdge
    rcases minimum index ⟨j, hj, locEdge⟩ with same | before
    · subst index
      obtain ⟨_, _, unique⟩ := stageValues first firstIn
      have equal := (unique stage stageEdge).trans (unique firstStage firstEdge).symm
      exact equal ▸ xStage
    · exact monotone first index firstStage stage firstIn indexIn before firstEdge stageEdge x xStage
  · obtain ⟨empty, _, independent⟩ := exists_empty_independent E model w scalars vectors scalarZero vectorZero alphabet eval
    exact ⟨empty, independent, fun i _ hi _ => (inhabited ⟨i, hi⟩).elim⟩

end OAI.PartitionConsistency.InternalIndependentStageCapture

end

/- InternalIndependentStageOwners · Frederico Cançado, CC BY 4.0. -/
section

/-! Least-stage owners for ordinal-indexed internal families. -/

namespace OAI.PartitionConsistency.InternalIndependentStageOwners

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalOrdinalBounds InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

def stageContains : Formula 4 :=
  (Formula.mem 3 1).conj (.ex ((edge 0 3 4).conj (Formula.mem 2 4)))

private theorem realize_stageContains (stages bound x index : M) :
    Realize E (Fin.snoc (Fin.snoc ![stages, bound] x) index) stageContains ↔
      E index bound ∧ ∃ stage, EdgeSpec E stages index stage ∧ E x stage := by
  simp only [stageContains, Realize, realize_edge]
  rfl

def leastStage : Formula 4 := stageContains.conj
  (.all (((Formula.mem 4 1).conj (.ex ((edge 0 4 5).conj (Formula.mem 2 5)))).imp
    (Formula.mem 4 3).neg))

private theorem realize_leastStage (stages bound x index : M) :
    Realize E (Fin.snoc (Fin.snoc ![stages, bound] x) index) leastStage ↔
      (E index bound ∧ ∃ stage, EdgeSpec E stages index stage ∧ E x stage) ∧
      ∀ earlier, E earlier bound → (∃ stage, EdgeSpec E stages earlier stage ∧ E x stage) →
        ¬ E earlier index := by
  simp [leastStage, stageContains, Realize, realize_edge, and_imp]

set_option maxHeartbeats 400000 in
/-- If every element of an internal family appears at some ordinal-indexed
stage, Replacement constructs the internal graph assigning its least stage. -/
theorem exists_least_stage_owner (model : Models E ZF) {bound stages family : M}
    (boundOrd : Realize E ![bound] (ordinal 0))
    (covered : ∀ x, E x family → ∃ index stage, E index bound ∧
      EdgeSpec E stages index stage ∧ E x stage) :
    ∃ owners, Realize E ![owners, family, bound] (mapsTo 0 1 2) ∧
      ∀ x index, EdgeSpec E owners x index → E x family ∧ E index bound ∧
        (∃ stage, EdgeSpec E stages index stage ∧ E x stage) ∧
        ∀ earlier, E earlier bound → (∃ stage, EdgeSpec E stages earlier stage ∧ E x stage) →
          ¬ E earlier index := by
  have total (x : M) (hx : E x family) :
      ∃! index, Realize E (Fin.snoc (Fin.snoc ![stages, bound] x) index) leastStage := by
    have env : ![stages, bound, x] = Fin.snoc ![stages, bound] x := by
      funext i
      fin_cases i <;> rfl
    have stageMeaning (a : M) : Realize E (Fin.snoc ![stages, bound, x] a) stageContains ↔
        E a bound ∧ ∃ stage, EdgeSpec E stages a stage ∧ E x stage := by
      rw [env]
      exact realize_stageContains E stages bound x a
    obtain ⟨index, stage, hi, edge, member⟩ := covered x hx
    have witness : ∃ a, Realize E ![a] (ordinal 0) ∧
        Realize E (Fin.snoc ![stages, bound, x] a) stageContains :=
      ⟨index, ordinal_of_mem E model boundOrd hi,
        (stageMeaning index).mpr ⟨hi, stage, edge, member⟩⟩
    obtain ⟨least, ⟨ordLeast, hLeast, minimal⟩, unique⟩ :=
      existsUnique_leastOrdinal (n := 3) E model stageContains ![stages, bound, x] witness
    have meaning := (stageMeaning least).mp hLeast
    refine ⟨least, (realize_leastStage E stages bound x least).mpr ⟨meaning, ?_⟩, ?_⟩
    · intro earlier earlierIn earlierStage
      exact minimal earlier (ordinal_of_mem E model boundOrd earlierIn)
        ((stageMeaning earlier).mpr ⟨earlierIn, earlierStage⟩)
    · intro other hOther
      obtain ⟨hOther, minOther⟩ := (realize_leastStage E stages bound x other).mp hOther
      apply unique other
      refine ⟨ordinal_of_mem E model boundOrd hOther.1,
        (stageMeaning other).mpr hOther, ?_⟩
      intro earlier _ hEarlier
      have hm := (stageMeaning earlier).mp hEarlier
      exact minOther earlier hm.1 hm.2
  obtain ⟨owners, graph, edges⟩ := exists_functionGraph E model leastStage ![stages, bound] family total
  have property (x index : M) (edge : EdgeSpec E owners x index) :
      E x family ∧ (E index bound ∧ ∃ stage, EdgeSpec E stages index stage ∧ E x stage) ∧
      ∀ earlier, E earlier bound → (∃ stage, EdgeSpec E stages earlier stage ∧ E x stage) →
        ¬ E earlier index := by
    have h := (edges x index).mp ((realize_edge E ![owners, x, index] 0 1 2).mpr edge)
    exact ⟨h.1, (realize_leastStage E stages bound x index).mp h.2⟩
  refine ⟨owners, (realize_mapsTo E ![owners, family, bound] 0 1 2).mpr
    ⟨graph, fun x index _ edge => (property x index edge).2.1.1⟩, ?_⟩
  intro x index edge
  obtain ⟨hx, ⟨hi, stage⟩, minimum⟩ := property x index edge
  exact ⟨hx, hi, stage, minimum⟩

end OAI.PartitionConsistency.InternalIndependentStageOwners

end

/- InternalIndependentOrdinalStages · Frederico Cançado, CC BY 4.0. -/
section

/-! Independence of internally ordinal-indexed increasing stages. -/

namespace OAI.PartitionConsistency.InternalIndependentOrdinalStages

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalOrdinalBounds InternalOrdinalOrder InternalSetOperations
open InternalFiniteLinearOrder InternalIndependentSubsets InternalIndependentStageCapture
open InternalIndependentStageOwners

variable {M : Type*} (E : M → M → Prop)

def reverseMembershipPair : Formula 1 :=
  .ex (.ex ((orderedPair 0 1 2).conj (Formula.mem 2 1)))

private theorem realize_reverseMembershipPair (pair : M) :
    Realize E (Fin.snoc Fin.elim0 pair) reverseMembershipPair ↔
      ∃ first second, OrderedPairSpec E pair first second ∧ E second first := by
  simp [reverseMembershipPair, Realize, realize_orderedPair, Fin.snoc, Fin.castPred, Fin.castLT]

/-- An ordinal has an internal graph for the reverse of membership, which is
a strict linear order on its elements. -/
theorem exists_reverseOrdinalOrder (model : Models E ZF) {bound : M}
    (boundOrd : Realize E ![bound] (ordinal 0)) :
    ∃ relation, LinearOn E relation bound ∧
      ∀ a b, E a bound → E b bound → (EdgeSpec E relation a b ↔ E b a) := by
  obtain ⟨square, squareCart⟩ := exists_cartesian E model bound bound
  obtain ⟨relation, spec⟩ := (realize_separation E reverseMembershipPair).mp
    (model _ (IsZFAxiom.separation reverseMembershipPair)) Fin.elim0 square
  have edgeSpec (a b : M) (ha : E a bound) (hb : E b bound) :
      EdgeSpec E relation a b ↔ E b a := by
    constructor
    · rintro ⟨pair, inRelation, ordered⟩
      obtain ⟨_, h⟩ := (spec pair).mp inRelation
      obtain ⟨a', b', ordered', membership⟩ := (realize_reverseMembershipPair E pair).mp h
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered' ordered
      exact membership
    · intro h
      obtain ⟨pair, ordered⟩ := orderedPair_exists E model a b
      have pairIn : E pair square := ((realize_cartesian E ![square, bound, bound] 0 1 2).mp
        squareCart pair).mpr ⟨a, b, ha, hb, ordered⟩
      exact ⟨pair, (spec pair).mpr ⟨pairIn,
        (realize_reverseMembershipPair E pair).mpr ⟨a, b, ordered, h⟩⟩, ordered⟩
  have linear := (realize_membershipLinear E ![bound] 0).mp boundOrd.2.1
  refine ⟨relation, ⟨?_, ?_, ?_⟩, edgeSpec⟩
  · intro a ha h
    exact linear.1 a ha ((edgeSpec a a ha ha).mp h)
  · intro a b c ha hb hc hab hbc
    exact (edgeSpec a c ha hc).mpr (linear.2.1 c b a hc hb ha
      ((edgeSpec b c hb hc).mp hbc) ((edgeSpec a b ha hb).mp hab))
  · intro a b ha hb
    rcases linear.2.2 a b ha hb with eq | before | after
    · exact .inl eq
    · exact .inr (.inr ((edgeSpec b a hb ha).mpr before))
    · exact .inr (.inl ((edgeSpec a b ha hb).mpr after))

/-- The union of a covered, increasing ordinal-indexed family of internally
independent stages is independent. The family, stage graph and covering are
all internal to the arbitrary model of ZF. -/
theorem independent_of_ordinal_stages (model : Models E ZF)
    {w scalars vectors family scalarZero vectorZero alphabet eval bound stages : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (boundOrd : Realize E ![bound] (ordinal 0))
    (familySub : ∀ x, E x family → E x vectors)
    (stageGraph : Realize E ![stages, bound] (functionOn 0 1))
    (stageIndependent : ∀ index stage, E index bound → EdgeSpec E stages index stage →
      Independent E w scalars vectors stage scalarZero vectorZero alphabet eval)
    (covered : ∀ x, E x family → ∃ index stage, E index bound ∧
      EdgeSpec E stages index stage ∧ E x stage)
    (increasing : ∀ first second firstStage secondStage,
      E first bound → E second bound → E first second →
      EdgeSpec E stages first firstStage → EdgeSpec E stages second secondStage →
      ∀ x, E x firstStage → E x secondStage) :
    Independent E w scalars vectors family scalarZero vectorZero alphabet eval := by
  obtain ⟨owners, ownerMap, ownerSpec⟩ := exists_least_stage_owner E model boundOrd covered
  obtain ⟨relation, order, reverse⟩ := exists_reverseOrdinalOrder E model boundOrd
  apply independent_of_owned_monotone_stages E model omegaSpec familySub order stageGraph ownerMap stageIndependent
  · intro x index stage _ ownerEdge stageEdge
    obtain ⟨_, _, selected, _⟩ := ownerSpec x index ownerEdge
    obtain ⟨other, otherEdge, xOther⟩ := selected
    have ownerIn := ((realize_mapsTo E ![owners, family, bound] 0 1 2).mp ownerMap).2
    have xIn := (ownerSpec x index ownerEdge).1
    have indexIn := ownerIn x index xIn ownerEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![stages, bound] 0 1).mp stageGraph).2 index indexIn
    have equal := (unique other otherEdge).trans (unique stage stageEdge).symm
    exact equal ▸ xOther
  · intro first second firstStage secondStage firstIn secondIn edge firstEdge secondEdge x hx
    exact increasing second first secondStage firstStage secondIn firstIn
      ((reverse first second firstIn secondIn).mp edge) secondEdge firstEdge x hx

end OAI.PartitionConsistency.InternalIndependentOrdinalStages

end

/- InternalGreedyBasisRecursion · Frederico Cançado, CC BY 4.0. -/
section

/-! Definable greedy stages for a well-ordered vector carrier. -/

namespace OAI.PartitionConsistency.InternalGreedyBasisRecursion

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalLinearSpan InternalOrdinalRecursion

variable {M : Type*} (E : M → M → Prop)

/-- The vector elements occurring in values of a history graph. -/
def Prior (history vectors prior : M) : Prop :=
  ∀ x, E x prior ↔ E x vectors ∧ ∃ i stage, EdgeSpec E history i stage ∧ E x stage

def priorAt : Formula 2 := .ex (.ex ((edge 0 2 3).conj (Formula.mem 1 3)))

private theorem realize_priorAt (history x : M) :
    Realize E (Fin.snoc ![history] x) priorAt ↔
      ∃ i stage, EdgeSpec E history i stage ∧ E x stage := by
  simp only [priorAt, Realize, realize_edge]
  rfl

def priorSet : Formula 3 :=
  .all ((Formula.mem 3 2).iff ((Formula.mem 3 1).conj
    (.ex (.ex ((edge 0 4 5).conj (Formula.mem 3 5))))))

private theorem realize_priorSet (history vectors prior : M) :
    Realize E ![history, vectors, prior] priorSet ↔ Prior E history vectors prior := by
  simp [priorSet, Prior, Realize, realize_edge, iff_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- One greedy stage adds the enumerated vector exactly when it is outside
the span of all earlier stage values. -/
def GreedyStep (w scalars vectors zero alphabet eval enumeration index history result : M) : Prop :=
  ∃ prior, Prior E history vectors prior ∧
    ∀ x, E x result ↔ E x prior ∨
      (E x vectors ∧ EdgeSpec E enumeration index x ∧
        ¬ Spanned E w scalars vectors prior zero alphabet eval x)

/-- First-order formula for `GreedyStep`, with seven fixed parameters followed
by the index, history and output. -/
def greedyStep : Formula 10 :=
  .ex ((rename ![8, 2, 10] priorSet).conj (.all
    ((Formula.mem 11 9).iff ((Formula.mem 11 10).disj
      ((Formula.mem 11 2).conj ((edge 6 7 11).conj
        (rename ![0, 1, 2, 10, 3, 4, 5, 11] spanned).neg))))))

theorem realize_greedyStep (w scalars vectors zero alphabet eval enumeration index history result : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc ![w, scalars, vectors, zero, alphabet, eval, enumeration]
      index) history) result) greedyStep ↔
      GreedyStep E w scalars vectors zero alphabet eval enumeration index history result := by
  have priorSem (prior : M) : Realize E
      (fun k => ![w, scalars, vectors, zero, alphabet, eval, enumeration, index, history, result, prior]
        (![8, 2, 10] k)) priorSet ↔ Prior E history vectors prior := by
    have env : (fun k => ![w, scalars, vectors, zero, alphabet, eval, enumeration, index, history, result, prior]
        (![8, 2, 10] k)) = ![history, vectors, prior] := by
      funext k
      fin_cases k <;> rfl
    rw [env]
    exact realize_priorSet E history vectors prior
  have spanSem (prior x : M) : Realize E
      (fun k => ![w, scalars, vectors, zero, alphabet, eval, enumeration, index, history, result, prior, x]
        (![0, 1, 2, 10, 3, 4, 5, 11] k)) spanned ↔
        Spanned E w scalars vectors prior zero alphabet eval x := by
    have env : (fun k => ![w, scalars, vectors, zero, alphabet, eval, enumeration, index, history, result, prior, x]
        (![0, 1, 2, 10, 3, 4, 5, 11] k)) = Fin.snoc ![w, scalars, vectors, prior, zero, alphabet, eval] x := by
      funext k
      fin_cases k <;> rfl
    rw [env]
    exact realize_spanned E w scalars vectors prior zero alphabet eval x
  simp [greedyStep, GreedyStep, Realize, realize_rename, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT, priorSem, spanSem, iff_def]

def outputAt : Formula 10 :=
  (Formula.mem 9 0).disj ((edge 1 2 9).conj
    (rename ![3, 4, 5, 0, 6, 7, 8, 9] spanned).neg)

private theorem realize_outputAt (prior enumeration index w scalars vectors zero alphabet eval x : M) :
    Realize E (Fin.snoc ![prior, enumeration, index, w, scalars, vectors, zero, alphabet, eval] x)
      outputAt ↔ E x prior ∨ (EdgeSpec E enumeration index x ∧
        ¬ Spanned E w scalars vectors prior zero alphabet eval x) := by
  have env : (fun k => ![prior, enumeration, index, w, scalars, vectors, zero, alphabet, eval, x]
      (![3, 4, 5, 0, 6, 7, 8, 9] k)) = Fin.snoc ![w, scalars, vectors, prior, zero, alphabet, eval] x := by
    funext k
    fin_cases k <;> rfl
  have vectorEnv : ![w, scalars, vectors, prior, zero, alphabet, eval, x] =
      Fin.snoc ![w, scalars, vectors, prior, zero, alphabet, eval] x := by
    funext k
    fin_cases k <;> rfl
  have spanSem : Realize E ![w, scalars, vectors, prior, zero, alphabet, eval, x] spanned ↔
      Spanned E w scalars vectors prior zero alphabet eval x := by
    rw [vectorEnv]
    exact realize_spanned E w scalars vectors prior zero alphabet eval x
  simp [outputAt, Realize, realize_rename, realize_edge, Function.comp_def, env, spanSem]

/-- Separation makes the greedy step total and single-valued for every
history, including histories that are not valid recursion runs. -/
theorem greedyStep_total (model : Models E ZF)
    (w scalars vectors zero alphabet eval enumeration index history : M) :
    ∃! result, GreedyStep E w scalars vectors zero alphabet eval enumeration index history result := by
  obtain ⟨prior, priorRaw⟩ := (realize_separation E priorAt).mp
    (model _ (IsZFAxiom.separation priorAt)) ![history] vectors
  have priorSpec : Prior E history vectors prior := fun x =>
    (priorRaw x).trans (and_congr_right fun _ => realize_priorAt E history x)
  obtain ⟨result, resultRaw⟩ := (realize_separation E outputAt).mp
    (model _ (IsZFAxiom.separation outputAt))
      ![prior, enumeration, index, w, scalars, vectors, zero, alphabet, eval] vectors
  have resultSpec (x : M) : E x result ↔ E x prior ∨
      (E x vectors ∧ EdgeSpec E enumeration index x ∧
        ¬ Spanned E w scalars vectors prior zero alphabet eval x) := by
    rw [resultRaw x, realize_outputAt]
    constructor
    · rintro ⟨hx, old | ⟨edge, outside⟩⟩
      · exact .inl old
      · exact .inr ⟨hx, edge, outside⟩
    · rintro (old | ⟨hx, edge, outside⟩)
      · exact ⟨((priorSpec x).mp old).1, .inl old⟩
      · exact ⟨hx, .inr ⟨edge, outside⟩⟩
  refine ⟨result, ⟨prior, priorSpec, resultSpec⟩, ?_⟩
  intro other ⟨otherPrior, otherPriorSpec, otherSpec⟩
  have equalPrior : otherPrior = prior := model_extensionality E model fun x =>
    (otherPriorSpec x).trans (priorSpec x).symm
  subst otherPrior
  exact model_extensionality E model fun x => (otherSpec x).trans (resultSpec x).symm

/-- Replacement and ordinal recursion build the full internal graph of
greedy stage values for any ordinal bound. -/
theorem exists_greedy_recursion (model : Models E ZF)
    {w scalars vectors zero alphabet eval enumeration bound : M}
    (boundOrd : Realize E ![bound] (ordinal 0)) :
    ∃ graph, Run E greedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration] graph bound := by
  apply exists_ordinalRecursion E model greedyStep ![w, scalars, vectors, zero, alphabet, eval, enumeration] ?_ boundOrd
  intro index history
  obtain ⟨value, h, unique⟩ := greedyStep_total E model w scalars vectors zero alphabet eval enumeration index history
  exact ⟨value, (realize_greedyStep E w scalars vectors zero alphabet eval enumeration index history value).mpr h,
    fun other hOther => unique other ((realize_greedyStep E w scalars vectors zero alphabet eval enumeration index history other).mp hOther)⟩

end OAI.PartitionConsistency.InternalGreedyBasisRecursion

end
