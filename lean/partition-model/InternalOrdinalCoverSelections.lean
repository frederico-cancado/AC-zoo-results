import InternalGraphOperations
import InternalSetOperations

/-!
# Selecting first intersections with an ordinal-indexed cover

This is the partition-to-multiple-selection direction in the December 6
multiple-choice note. The cover pieces need not be disjoint and their
injections into the bound are only individually assumed, not jointly chosen.
-/

namespace OAI.PartitionConsistency.InternalOrdinalCoverSelections

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalSetOperations

set_option maxHeartbeats 100000

variable {M : Type*} (E : M → M → Prop)

def meets {n : ℕ} (parts row index : Fin n) : Formula n :=
  rename ![parts, row, index]
    (.ex (.ex ((edge 0 2 3).conj ((Formula.mem 4 1).conj (Formula.mem 4 3)))) : Formula 3)

def Meets (parts row index : M) : Prop :=
  ∃ piece x, EdgeSpec E parts index piece ∧ E x row ∧ E x piece

theorem realize_meets {n : ℕ} (v : Fin n → M) (parts row index : Fin n) :
    Realize E v (meets parts row index) ↔ Meets E (v parts) (v row) (v index) := by
  simp [meets, Meets, Realize, realize_edge, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def firstMeeting {n : ℕ} (parts row index : Fin n) : Formula n :=
  rename ![parts, row, index] ((meets 0 1 2).conj
    (.all ((Formula.mem 3 2).imp (meets 0 1 3).neg)) : Formula 3)

def FirstMeeting (parts row index : M) : Prop :=
  Meets E parts row index ∧ ∀ earlier, E earlier index → ¬ Meets E parts row earlier

theorem realize_firstMeeting {n : ℕ} (v : Fin n → M) (parts row index : Fin n) :
    Realize E v (firstMeeting parts row index) ↔ FirstMeeting E (v parts) (v row) (v index) := by
  simp [firstMeeting, FirstMeeting, Realize, realize_meets, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

def intersectionAt {n : ℕ} (parts row index chosen : Fin n) : Formula n :=
  rename ![parts, row, index, chosen] (.ex ((edge 0 2 4).conj
    (.all ((Formula.mem 5 3).iff ((Formula.mem 5 1).conj (Formula.mem 5 4))))) : Formula 4)

def IntersectionAt (parts row index chosen : M) : Prop :=
  ∃ piece, EdgeSpec E parts index piece ∧ ∀ x, E x chosen ↔ E x row ∧ E x piece

theorem realize_intersectionAt {n : ℕ} (v : Fin n → M) (parts row index chosen : Fin n) :
    Realize E v (intersectionAt parts row index chosen) ↔
      IntersectionAt E (v parts) (v row) (v index) (v chosen) := by
  simp [intersectionAt, IntersectionAt, Realize, realize_edge, iff_def, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

def firstIntersection : Formula 4 :=
  .ex ((Formula.mem 4 1).conj
    ((firstMeeting 0 2 4).conj (intersectionAt 0 2 4 3)))

theorem realize_firstIntersection (parts eta row chosen : M) :
    Realize E ![parts, eta, row, chosen] firstIntersection ↔
      ∃ index, E index eta ∧ FirstMeeting E parts row index ∧
        IntersectionAt E parts row index chosen := by
  simp [firstIntersection, Realize, realize_firstMeeting, realize_intersectionAt,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- The first cover piece meeting a given covered row has a unique index. -/
theorem existsUnique_firstMeeting (model : Models E ZF) {parts eta row : M}
    (ord : Realize E ![eta] (ordinal 0))
    (covered : ∃ i, E i eta ∧ Meets E parts row i) :
    ∃! i, E i eta ∧ FirstMeeting E parts row i := by
  let p : Formula 3 := meets 0 1 2
  obtain ⟨S, hS⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) ![parts, row] eta
  have spec (i : M) : E i S ↔ E i eta ∧ Meets E parts row i :=
    (hS i).trans (and_congr_right fun _ => realize_meets E (Fin.snoc ![parts, row] i) 0 1 2)
  obtain ⟨m, hm, min⟩ := (realize_membershipWellFounded E ![eta] 0).mp ord.2.2 S
    (fun x hx => ((spec x).mp hx).1) (by obtain ⟨i, hi, h⟩ := covered; exact ⟨i, (spec i).mpr ⟨hi, h⟩⟩)
  have hm' := (spec m).mp hm
  have trans : ∀ s t, E s eta → E t s → E t eta := by
    have h := ord.1
    unfold transitiveSet at h
    rw [realize_rename] at h
    exact h
  refine ⟨m, ⟨hm'.1, hm'.2, ?_⟩, ?_⟩
  · intro j hj h
    exact min j ((spec j).mpr ⟨trans m j hm'.1 hj, h⟩) hj
  · intro j hj
    rcases ordinal_comparable E ![eta] 0 ord hj.1 hm'.1 with eq | lt | gt
    · exact eq
    · exact (min j ((spec j).mpr ⟨hj.1, hj.2.1⟩) lt).elim
    · exact (hj.2.2 m gt hm'.2).elim

/-- An ordinal-indexed cover by individually bounded sets yields an internal
family of nonempty bounded subchoices. No family of injections is assumed. -/
theorem cover_yields_bounded_selections (model : Models E ZF)
    {family parts eta bound : M} (ord : Realize E ![eta] (ordinal 0))
    (partsGraph : Realize E ![parts, eta] (functionOn 0 1))
    (covered : ∀ row, E row family → ∃ i, E i eta ∧ Meets E parts row i)
    (bounded : ∀ i piece, E i eta → EdgeSpec E parts i piece →
      ∃ inject, Realize E ![inject, piece, bound] (injection 0 1 2)) :
    ∃ selected, Realize E ![selected, family] (functionOn 0 1) ∧
      ∀ row chosen, E row family → EdgeSpec E selected row chosen →
        (∃ x, E x chosen) ∧ (∀ x, E x chosen → E x row) ∧
          ∃ inject, Realize E ![inject, chosen, bound] (injection 0 1 2) := by
  have partFunc := (realize_functionOn E ![parts, eta] 0 1).mp partsGraph
  have env (row chosen : M) :
      Fin.snoc (Fin.snoc ![parts, eta] row) chosen = ![parts, eta, row, chosen] := by
    funext i
    fin_cases i <;> rfl
  have unique (row : M) (hrow : E row family) :
      ∃! chosen, Realize E (Fin.snoc (Fin.snoc ![parts, eta] row) chosen) firstIntersection := by
    obtain ⟨i, ⟨hi, first⟩, iUnique⟩ := existsUnique_firstMeeting E model ord (covered row hrow)
    obtain ⟨piece, hp, pieceUnique⟩ := partFunc.2 i hi
    let p : Formula 2 := Formula.mem 1 0
    obtain ⟨chosen, hChosen⟩ := (realize_separation E p).mp
      (model _ (IsZFAxiom.separation p)) ![piece] row
    have intersection (x : M) : E x chosen ↔ E x row ∧ E x piece := by
      simpa [p, Realize, Fin.snoc] using hChosen x
    refine ⟨chosen, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc ![parts, eta] row) chosen) firstIntersection
      rw [env]
      exact (realize_firstIntersection E parts eta row chosen).mpr
        ⟨i, hi, first, piece, hp, intersection⟩
    intro other hOther
    rw [env] at hOther
    obtain ⟨j, hj, firstJ, q, hq, hOther⟩ :=
      (realize_firstIntersection E parts eta row other).mp hOther
    have eq : j = i := iUnique j ⟨hj, firstJ⟩
    subst j
    have eqPiece : q = piece := pieceUnique q hq
    subst q
    exact model_extensionality E model fun x => (hOther x).trans (intersection x).symm
  obtain ⟨selected, graph, edges⟩ := exists_functionGraph E model firstIntersection ![parts, eta] family unique
  refine ⟨selected, graph, ?_⟩
  intro row chosen hrow hEdge
  have h := (edges row chosen).mp ((realize_edge E ![selected, row, chosen] 0 1 2).mpr hEdge)
  rw [env] at h
  obtain ⟨i, hi, first, piece, hp, intersection⟩ :=
    (realize_firstIntersection E parts eta row chosen).mp h.2
  obtain ⟨q, x, hq, hx, hxq⟩ := first.1
  obtain ⟨_, _, uniqPiece⟩ := partFunc.2 i hi
  have eq : q = piece := (uniqPiece q hq).trans (uniqPiece piece hp).symm
  subst q
  obtain ⟨inject, inj⟩ := bounded i piece hi hp
  have sub : ∀ x, E x chosen → E x piece := fun x hx => ((intersection x).mp hx).2
  obtain ⟨inclusion, inclInj⟩ := exists_inclusion_injection E model sub
  obtain ⟨restricted, restrictedInj⟩ := exists_composition_injection E model inclInj inj
  exact ⟨⟨x, (intersection x).mpr ⟨hx, hxq⟩⟩,
    (fun x hx => ((intersection x).mp hx).1), restricted, restrictedInj⟩


/-- Every internal set has an ordinal-indexed cover by individually bounded pieces. -/
def OrdinalBoundedCover (bound : M) : Prop :=
  ∀ X, ∃ eta parts, Realize E ![eta] (ordinal 0) ∧
    Realize E ![parts, eta] (functionOn 0 1) ∧
    (∀ x, E x X → ∃ i piece, E i eta ∧ EdgeSpec E parts i piece ∧ E x piece) ∧
    ∀ i piece, E i eta → EdgeSpec E parts i piece →
      ∃ inject, Realize E ![inject, piece, bound] (injection 0 1 2)

/-- Every internal set of nonempty sets admits a graph of nonempty bounded subchoices. -/
def BoundedMultipleSelection (bound : M) : Prop :=
  ∀ family, (∀ row, E row family → ∃ x, E x row) →
    ∃ selected, Realize E ![selected, family] (functionOn 0 1) ∧
      ∀ row chosen, E row family → EdgeSpec E selected row chosen →
        (∃ x, E x chosen) ∧ (∀ x, E x chosen → E x row) ∧
          ∃ inject, Realize E ![inject, chosen, bound] (injection 0 1 2)

/-- The ordinal-bounded-cover principle implies bounded multiple selection
for all internal sets of nonempty sets, in every model of ZF. -/
theorem boundedMultipleSelection_of_ordinalBoundedCover (model : Models E ZF)
    {bound : M} (cover : OrdinalBoundedCover E bound) : BoundedMultipleSelection E bound := by
  intro family nonempty
  obtain ⟨union, unionSpec⟩ := exists_union E model family
  obtain ⟨eta, parts, ord, partsGraph, covers, bounded⟩ := cover union
  apply cover_yields_bounded_selections E model ord partsGraph _ bounded
  intro row hrow
  obtain ⟨x, hx⟩ := nonempty row hrow
  obtain ⟨i, piece, hi, edge, hxPiece⟩ := covers x ((unionSpec x).mpr ⟨row, hrow, hx⟩)
  exact ⟨i, hi, piece, x, edge, hx, hxPiece⟩


/-- Bounded selection for sets of rows also works for a set-indexed family:
repeated rows share their chosen subchoice, without any additional choice. -/
theorem boundedSelection_for_indexedFamily (model : Models E ZF)
    {bound indices family : M} (selection : BoundedMultipleSelection E bound)
    (familyGraph : Realize E ![family, indices] (functionOn 0 1))
    (nonempty : ∀ i row, E i indices → EdgeSpec E family i row → ∃ x, E x row) :
    ∃ chosen, Realize E ![chosen, indices] (functionOn 0 1) ∧
      ∀ i sub, E i indices → EdgeSpec E chosen i sub →
        ∃ row, EdgeSpec E family i row ∧ (∃ x, E x sub) ∧
          (∀ x, E x sub → E x row) ∧
            ∃ inject, Realize E ![inject, sub, bound] (injection 0 1 2) := by
  have familyFunc := (realize_functionOn E ![family, indices] 0 1).mp familyGraph
  obtain ⟨rows, rowSpec⟩ := exists_image E model familyGraph (fun _ h => h)
  have rowsNonempty (row : M) (hr : E row rows) : ∃ x, E x row := by
    obtain ⟨i, hi, edge⟩ := (rowSpec row).mp hr
    exact nonempty i row hi edge
  obtain ⟨selected, selectedGraph, selectSpec⟩ := selection rows rowsNonempty
  have selectedFunc := (realize_functionOn E ![selected, rows] 0 1).mp selectedGraph
  have total (i : M) (hi : E i indices) :
      ∃! sub, Realize E (Fin.snoc (Fin.snoc ![family, selected] i) sub) composition := by
    obtain ⟨row, hrow, uniqueRow⟩ := familyFunc.2 i hi
    have rowIn : E row rows := (rowSpec row).mpr ⟨i, hi, hrow⟩
    obtain ⟨sub, hsub, uniqueSub⟩ := selectedFunc.2 row rowIn
    refine ⟨sub, (realize_composition E family selected i sub).mpr ⟨row, hrow, hsub⟩, ?_⟩
    intro other hOther
    obtain ⟨row', hrow', hother⟩ := (realize_composition E family selected i other).mp hOther
    have sameRow : row' = row := uniqueRow row' hrow'
    subst row'
    exact uniqueSub other hother
  obtain ⟨chosen, graph, edges⟩ := exists_functionGraph E model composition ![family, selected] indices total
  refine ⟨chosen, graph, ?_⟩
  intro i sub hi hChosen
  have formula := ((edges i sub).mp ((realize_edge E ![chosen, i, sub] 0 1 2).mpr hChosen)).2
  obtain ⟨row, hrow, hsub⟩ := (realize_composition E family selected i sub).mp formula
  have rowIn : E row rows := (rowSpec row).mpr ⟨i, hi, hrow⟩
  exact ⟨row, hrow, selectSpec row sub rowIn hsub⟩


/-- An ordinal-bounded-cover principle yields bounded subchoices for every
internal set-indexed family of nonempty sets. -/
theorem indexed_boundedSelection_of_ordinalBoundedCover (model : Models E ZF)
    {bound indices family : M} (cover : OrdinalBoundedCover E bound)
    (familyGraph : Realize E ![family, indices] (functionOn 0 1))
    (nonempty : ∀ i row, E i indices → EdgeSpec E family i row → ∃ x, E x row) :
    ∃ chosen, Realize E ![chosen, indices] (functionOn 0 1) ∧
      ∀ i sub, E i indices → EdgeSpec E chosen i sub →
        ∃ row, EdgeSpec E family i row ∧ (∃ x, E x sub) ∧
          (∀ x, E x sub → E x row) ∧
            ∃ inject, Realize E ![inject, sub, bound] (injection 0 1 2) := by
  exact boundedSelection_for_indexedFamily E model
    (boundedMultipleSelection_of_ordinalBoundedCover E model cover) familyGraph nonempty

end OAI.PartitionConsistency.InternalOrdinalCoverSelections
