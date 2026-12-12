import InternalIndexedFoldInvariant
import InternalFinitePivotWitnesses
import InternalFiniteLinearSortedSupports

/-! Construct a fully normalized pivot row by a finite elimination fold. -/

namespace OAI.PartitionConsistency.InternalNormalizedPivotRowExists

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteRanges InternalFiniteLinearOrder InternalWellOrderCodes InternalSortedFiniteSubsets
open InternalWordCodes InternalWordFold InternalFunctionSpaces InternalFunctionVectorSpace InternalFields
open InternalScalarActionLaws InternalPointwiseLaws InternalSubspaceCosets InternalCanonicalPivotCoordinates
open InternalFinitePivotWitnesses InternalFiniteLinearSortedSupports InternalPivotEliminationOperation
open InternalIndexedFoldInvariant

variable {M : Type*} (E : M → M → Prop)

private def laterMember : Formula 3 := edge 0 1 2

private theorem realize_laterMember (relation pivot q : M) :
    Realize E (Fin.snoc ![relation, pivot] q) laterMember ↔ EdgeSpec E relation pivot q := by
  simp only [laterMember, realize_edge]
  rfl

private def pairedRow : Formula 4 :=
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

#print axioms exists_normalizedPivotRow
#print axioms existsUnique_normalizedPivotRow

end OAI.PartitionConsistency.InternalNormalizedPivotRowExists
