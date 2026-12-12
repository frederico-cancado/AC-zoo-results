import InternalCanonicalRowSupportMap

/-! Internal leading-coordinate maps for nonzero finitely supported functions. -/

namespace OAI.PartitionConsistency.InternalLeadingCoordinateMap

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalLinearBasis InternalFunctionVectorSpace InternalFunctionSpaces InternalFiniteLinearOrder
open InternalCanonicalPivotCoordinates InternalWordInduction InternalCanonicalSpanRows
open InternalFields InternalScalarActionLaws InternalPointwiseLaws InternalSubspaceCosets InternalLinearSpan

variable {M : Type*} (E : M → M → Prop)

/-- The leading coordinate of a nonzero finitely supported function. -/
def LeadingCoordinate (domain zero relation vector coordinate : M) : Prop :=
  E coordinate domain ∧ ∃ value, EdgeSpec E vector coordinate value ∧ value ≠ zero ∧
    ∀ earlier, E earlier domain → EdgeSpec E relation earlier coordinate → EdgeSpec E vector earlier zero

private def leadingCoordinate : Formula 5 :=
  (Formula.mem 4 0).conj (.ex ((edge 3 4 5).conj (((Formula.equal 5 1).neg).conj
    (.all (((Formula.mem 6 0).conj (edge 2 6 4)).imp (edge 3 6 1))))))

private theorem realize_leadingCoordinate (domain zero relation vector coordinate : M) :
    Realize E ![domain, zero, relation, vector, coordinate] leadingCoordinate ↔
      LeadingCoordinate E domain zero relation vector coordinate := by
  simp [leadingCoordinate, LeadingCoordinate, Realize, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred, and_imp]

/-- A function has at most one leading coordinate in a linear order. -/
theorem leadingCoordinate_unique {domain scalars zero relation vector left right : M}
    (linear : LinearOn E relation domain)
    (maps : Realize E ![vector, domain, scalars] (mapsTo 0 1 2))
    (leftSpec : LeadingCoordinate E domain zero relation vector left)
    (rightSpec : LeadingCoordinate E domain zero relation vector right) : left = right := by
  obtain ⟨leftIn, a, ea, aNe, leftEarlier⟩ := leftSpec
  obtain ⟨rightIn, b, eb, bNe, rightEarlier⟩ := rightSpec
  have on := ((realize_mapsTo E ![vector, domain, scalars] 0 1 2).mp maps).1
  rcases linear.2.2 left right leftIn rightIn with equal | before | after
  · exact equal
  · obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp on).2 left leftIn
    exact (aNe ((unique a ea).trans (unique zero (rightEarlier left leftIn before)).symm)).elim
  · obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vector, domain] 0 1).mp on).2 right rightIn
    exact (bNe ((unique b eb).trans (unique zero (leftEarlier right rightIn after)).symm)).elim

/-- ZF Replacement collects leading coordinates uniformly for an internal
family of nonzero finitely supported functions. -/
theorem exists_leadingCoordinateMap (model : Models E ZF)
    {domain scalars zero vectors zeroVector relation family : M}
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (zeroIn : E zeroVector vectors)
    (zeroValues : ∀ x y, EdgeSpec E zeroVector x y ↔ E x domain ∧ y = zero)
    (linear : LinearOn E relation domain)
    (familySub : ∀ v, E v family → E v vectors)
    (familyNonzero : ∀ v, E v family → v ≠ zeroVector) :
    ∃ leading, Realize E ![leading, family, domain] (mapsTo 0 1 2) ∧
      ∀ v p, EdgeSpec E leading v p ↔ E v family ∧ LeadingCoordinate E domain zero relation v p := by
  have env (v p : M) : Fin.snoc (Fin.snoc ![domain, zero, relation] v) p =
      ![domain, zero, relation, v, p] := by funext i; fin_cases i <;> rfl
  have total (v : M) (hv : E v family) :
      ∃! p, Realize E (Fin.snoc (Fin.snoc ![domain, zero, relation] v) p) leadingCoordinate := by
    obtain ⟨p, a, hp, edge, ne, earlier⟩ :=
      nonzero_has_leastCoordinate E model finite zeroIn zeroValues linear (familySub v hv) (familyNonzero v hv)
    have spec : LeadingCoordinate E domain zero relation v p := ⟨hp, a, edge, ne, earlier⟩
    refine ⟨p, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![domain, zero, relation] v) p) leadingCoordinate
      rw [env]
      exact (realize_leadingCoordinate E domain zero relation v p).mpr spec
    · intro other h
      rw [env] at h
      exact leadingCoordinate_unique E linear ((finite v).mp (familySub v hv)).1
        ((realize_leadingCoordinate E domain zero relation v other).mp h) spec
  obtain ⟨leading, on, raw⟩ := exists_functionGraph E model leadingCoordinate ![domain, zero, relation] family total
  have edges (v p : M) : EdgeSpec E leading v p ↔ E v family ∧ LeadingCoordinate E domain zero relation v p := by
    have h := raw v p
    rw [env] at h
    exact (realize_edge E ![leading, v, p] 0 1 2).symm.trans
      (h.trans (and_congr_right fun _ => realize_leadingCoordinate E domain zero relation v p))
  have maps : Realize E ![leading, family, domain] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![leading, family, domain] 0 1 2).mpr ⟨on, ?_⟩
    intro v p _ edge
    exact ((edges v p).mp edge).2.1
  exact ⟨leading, maps, edges⟩

/-- In a canonical normalized row set, the leading coordinate determines
the row. Thus the support group and leading coordinate together distinguish
rows from the full replacement family. -/
theorem canonical_rows_eq_of_same_leading (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval generating bound relation rows x y pivot : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ a b, EdgeSpec E zeroVector a b ↔ E a domain ∧ b = zero)
    (linear : LinearOn E relation domain)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (boundFinite : Realize E ![bound] finiteFormula)
    (boundSpec : ∀ v q a, E v generating → EdgeSpec E v q a → a ≠ zero → E q bound)
    (canonical : CanonicalSpanRows E w scalars vectors generating zero zeroVector alphabet eval domain relation one rows)
    (xIn : E x rows) (yIn : E y rows)
    (xLeading : LeadingCoordinate E domain zero relation x pivot)
    (yLeading : LeadingCoordinate E domain zero relation y pivot) : x = y := by
  obtain ⟨span, pivots, spanSpec, pivotSpec, rowsSpec⟩ := canonical
  obtain ⟨actualSpan, actualSub, actualSpec, _, _, _⟩ :=
    canonicalSpanRows_basis_properties E model omegaSpec field space finite actionSpec pointwise setup zeroValues
      linear generatingSub boundFinite boundSpec ⟨span, pivots, spanSpec, pivotSpec, rowsSpec⟩
  have eqSpan : actualSpan = span := model_extensionality E model fun v => (actualSpec v).trans (spanSpec v).symm
  have spanSub : SubspaceClosure E scalars vectors vectorAdd zeroVector action span := eqSpan ▸ actualSub
  have pivotsSub (p : M) (hp : E p pivots) : E p domain := ((pivotSpec p).mp hp).1
  have coverage (v : M) (hv : E v span) (ne : v ≠ zeroVector) :
      ∃ p a, E p pivots ∧ EdgeSpec E v p a ∧ a ≠ zero := by
    obtain ⟨p, a, hp, edge, ane, earlier⟩ :=
      nonzero_has_leastCoordinate E model finite space.additiveGroup.1 zeroValues linear (spanSub.subset v hv) ne
    exact ⟨p, a, (pivotSpec p).mpr ⟨hp, v, a, hv, edge, ane, earlier⟩, edge, ane⟩
  have atLeading (row : M) (hr : E row rows) (leading : LeadingCoordinate E domain zero relation row pivot) :
      NormalizedPivotRow E span pivots zero one pivot row := by
    obtain ⟨q, hq, rowSpec⟩ := (rowsSpec row).mp hr
    obtain ⟨hp, a, edge, ane, earlier⟩ := leading
    have pPivot : E pivot pivots := (pivotSpec pivot).mpr ⟨hp, row, a, rowSpec.1, edge, ane, earlier⟩
    rcases (rowSpec.2 pivot a pPivot).mp edge with ⟨equal, _⟩ | ⟨_, equal⟩
    · exact equal.symm ▸ rowSpec
    · exact (ane equal).elim
  exact normalizedPivotRow_unique E model field space finite pointwise zeroValues spanSub pivotsSub coverage
    (atLeading x xIn xLeading) (atLeading y yIn yLeading)

/-- The support-group index and leading coordinate jointly distinguish all
canonical replacement rows. -/
theorem canonical_rows_separated_by_support_and_leading (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action
      alphabet evalProduct eval supports groups relation replacements unionRows supportMap x y d pivot : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (space : VectorSpaceTable E scalars add mul zero one vectors vectorSquare vectorAdd zeroVector actionProduct action)
    (finite : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (setup : CombinationSetup E scalars vectors vectorAdd action alphabet evalProduct eval)
    (zeroValues : ∀ a b, EdgeSpec E zeroVector a b ↔ E a domain ∧ b = zero)
    (linear : LinearOn E relation domain)
    (groupsOn : Realize E ![groups, supports] (functionOn 0 1))
    (replacementsOn : Realize E ![replacements, supports] (functionOn 0 1))
    (groupSub : ∀ d group, E d supports → EdgeSpec E groups d group → ∀ v, E v group → E v vectors)
    (supportFinite : ∀ d, E d supports → Realize E ![d] finiteFormula)
    (groupBound : ∀ d group, E d supports → EdgeSpec E groups d group →
      ∀ v q a, E v group → EdgeSpec E v q a → a ≠ zero → E q d)
    (rowsCanonical : ∀ d group rows, E d supports → EdgeSpec E groups d group → EdgeSpec E replacements d rows →
      CanonicalSpanRows E w scalars vectors group zero zeroVector alphabet eval domain relation one rows)
    (supportEdges : ∀ row d, EdgeSpec E supportMap row d ↔ E row unionRows ∧ E d supports ∧
      ∃ rows, EdgeSpec E replacements d rows ∧ E row rows)
    (xSupport : EdgeSpec E supportMap x d) (ySupport : EdgeSpec E supportMap y d)
    (xLeading : LeadingCoordinate E domain zero relation x pivot)
    (yLeading : LeadingCoordinate E domain zero relation y pivot) : x = y := by
  obtain ⟨_, hd, xRows, ex, hx⟩ := (supportEdges x d).mp xSupport
  obtain ⟨_, _, yRows, ey, hy⟩ := (supportEdges y d).mp ySupport
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![replacements, supports] 0 1).mp replacementsOn).2 d hd
  have same : yRows = xRows := (unique yRows ey).trans (unique xRows ex).symm
  subst yRows
  obtain ⟨group, eg, _⟩ := ((realize_functionOn E ![groups, supports] 0 1).mp groupsOn).2 d hd
  exact canonical_rows_eq_of_same_leading E model omegaSpec field space finite actionSpec pointwise setup zeroValues linear
    (groupSub d group hd eg) (supportFinite d hd) (groupBound d group hd eg)
    (rowsCanonical d group xRows hd eg ex) hx hy xLeading yLeading

#print axioms canonical_rows_separated_by_support_and_leading

#print axioms canonical_rows_eq_of_same_leading

#print axioms leadingCoordinate_unique
#print axioms exists_leadingCoordinateMap

end OAI.PartitionConsistency.InternalLeadingCoordinateMap
