import InternalSpanSupportBound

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

private def pivotTest : Formula 5 :=
  (Formula.mem 4 1).conj (.ex (.ex ((Formula.mem 5 0).conj ((edge 5 4 6).conj
    (((Formula.equal 6 2).neg).conj (.all (((Formula.mem 7 1).conj (edge 3 7 4)).imp (edge 5 7 2))))))))

private theorem realize_pivotTest (family domain zero relation pivot : M) :
    Realize E ![family, domain, zero, relation, pivot] pivotTest ↔
      PivotCoordinate E family domain zero relation pivot := by
  simp [pivotTest, PivotCoordinate, Realize, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred]

private def spanAt {n : ℕ} (w scalars vectors generating zeroVector alphabet eval point : Fin n) : Formula n :=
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

private def pivotAt {n : ℕ} (family domain zero relation pivot : Fin n) : Formula n :=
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

private def normalizedAt {n : ℕ} (span pivots zero one pivot row : Fin n) : Formula n :=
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

private def spanSetSpec : Formula 14 :=
  .all ((Formula.mem 14 12).iff ((Formula.mem 14 2).conj (spanAt 0 1 2 3 5 6 7 14)))

private def pivotSetSpec : Formula 14 :=
  .all ((Formula.mem 14 13).iff (pivotAt 12 8 4 9 14))

private def rowSetSpec : Formula 14 :=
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

private def canonicalGroupRows : Formula 13 :=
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

#print axioms canonicalSpanRows_unique
#print axioms existsUnique_canonicalSpanRows
#print axioms exists_uniform_canonicalSpanRows
#print axioms canonicalSpanRows_basis_properties

end OAI.PartitionConsistency.InternalCanonicalSpanRows
