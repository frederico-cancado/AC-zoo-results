import InternalOrdinalChoice
import InternalGraphOperations
import InternalAntichains
import InternalPartialEnumeration
import InternalPowersetWellOrdering

/-! Choice graphs for definable families in arbitrary models of ZF. -/

namespace OAI.PartitionConsistency.InternalFullChoiceGraphs

open Formula SetLanguage InternalGraphs InternalGraphOperations InternalOrdinalChoice InternalAntichains
open InternalSlices InternalPartialEnumeration
open InternalPowersetWellOrdering

variable {M : Type*} (E : M → M → Prop)

theorem realize_choiceOn_model {n : ℕ} (v : Fin n → M) (c a : Fin n) :
    Realize E v (choiceOn c a) ↔ Realize E v (functionOn c a) ∧
      ∀ x, E x (v a) → ∃ y, EdgeSpec E (v c) x y ∧ E y x := by
  simp [choiceOn, Realize, realize_functionOn, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

theorem realize_AC_model : Realize E Fin.elim0 AC ↔
    ∀ family, (∀ a, E a family → ∃ y, E y a) →
      ∃ c, IsGraphOn E c family ∧
        ∀ a, E a family → ∃ y, EdgeSpec E c a y ∧ E y a := by
  change (∀ family : M,
    (∀ a : M, E a family → Realize E (Fin.snoc (Fin.snoc Fin.elim0 family) a) (nonempty 1)) →
    ∃ c : M, Realize E (Fin.snoc (Fin.snoc Fin.elim0 family) c) (choiceOn 1 0)) ↔ _
  simp only [realize_nonempty, realize_choiceOn_model, realize_graphOn]
  rfl

/-- Full internal Choice selects from each set in a definable family on an
arbitrary internal domain. The resulting graph itself belongs to the model. -/
theorem exists_definable_choiceGraph {n : ℕ} (model : Models E ZF)
    (choice : Realize E Fin.elim0 AC) (domain : M) (p : Formula (n + 2)) (v : Fin n → M)
    (sets : ∀ i, E i domain → ∃! set, Realize E (Fin.snoc (Fin.snoc v i) set) p)
    (nonemptySets : ∀ i, E i domain → ∀ set, Realize E (Fin.snoc (Fin.snoc v i) set) p →
      ∃ y, E y set) :
    ∃ selected, IsGraphOn E selected domain ∧
      ∀ i, E i domain → ∀ y, EdgeSpec E selected i y →
        ∀ set, Realize E (Fin.snoc (Fin.snoc v i) set) p → E y set := by
  obtain ⟨familyGraph, graph, edges⟩ := exists_functionGraph E model p v domain sets
  obtain ⟨family, familySpec⟩ := exists_image E model graph (fun _ h => h)
  have familyNonempty (set : M) (h : E set family) : ∃ y, E y set := by
    obtain ⟨i, hi, edge⟩ := (familySpec set).mp h
    exact nonemptySets i hi set ((edges i set).mp ((realize_edge E ![familyGraph, i, set] 0 1 2).mpr edge)).2
  obtain ⟨c, cGraph, cSelect⟩ := (realize_AC_model E).mp choice family familyNonempty
  let selectFormula : Formula 4 := .ex ((edge 0 2 4).conj (edge 1 4 3))
  have meaning (i y : M) : Realize E (Fin.snoc (Fin.snoc ![familyGraph, c] i) y) selectFormula ↔
      ∃ set, EdgeSpec E familyGraph i set ∧ EdgeSpec E c set y := by
    simp only [selectFormula, Realize, realize_edge]
    rfl
  have total (i : M) (hi : E i domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![familyGraph, c] i) y) selectFormula := by
    obtain ⟨set, edge, uniqueSet⟩ := ((realize_functionOn E ![familyGraph, domain] 0 1).mp graph).2 i hi
    have setIn := (familySpec set).mpr ⟨i, hi, edge⟩
    obtain ⟨y, hy, uniqueY⟩ := cGraph.2 set setIn
    refine ⟨y, (meaning i y).mpr ⟨set, edge, hy⟩, ?_⟩
    intro z hz
    obtain ⟨other, hOther, hZ⟩ := (meaning i z).mp hz
    have eq := (uniqueSet other hOther).trans (uniqueSet set edge).symm
    subst other
    exact (uniqueY z hZ).trans (uniqueY y hy).symm
  obtain ⟨selected, selectedGraph, selectedEdges⟩ :=
    exists_functionGraph E model selectFormula ![familyGraph, c] domain total
  refine ⟨selected, (realize_graphOn E ![selected, domain] 0 1).mp selectedGraph, ?_⟩
  intro i hi y hy set hSet
  obtain ⟨other, edge, chosen⟩ := (meaning i y).mp
    ((selectedEdges i y).mp ((realize_edge E ![selected, i, y] 0 1 2).mpr hy)).2
  have edgeSet : EdgeSpec E familyGraph i set :=
    (realize_edge E ![familyGraph, i, set] 0 1 2).mp ((edges i set).mpr ⟨hi, hSet⟩)
  obtain ⟨_, _, uniqueSet⟩ := ((realize_functionOn E ![familyGraph, domain] 0 1).mp graph).2 i hi
  have same := (uniqueSet other edge).trans (uniqueSet set edgeSet).symm
  subst other
  have setIn := (familySpec set).mpr ⟨i, hi, edgeSet⟩
  obtain ⟨z, hz, member⟩ := cSelect set setIn
  obtain ⟨_, _, uniqueY⟩ := cGraph.2 set setIn
  have equal := (uniqueY z hz).trans (uniqueY y chosen).symm
  exact equal ▸ member

private def fiberAt : Formula 4 :=
  .all ((Formula.mem 4 3).iff ((Formula.mem 4 1).conj (edge 0 4 2)))

private theorem realize_fiberAt (f x i u : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, x] i) u) fiberAt ↔
      ∀ a, E a u ↔ E a x ∧ EdgeSpec E f a i := by
  simp only [fiberAt, Realize, realize_edge]
  exact forall_congr' fun _ => iff_def.symm

/-- In an arbitrary model of ZF satisfying Choice, every internal surjection
has an internal right inverse. -/
theorem surjection_has_section (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    {projection domain codomain : M}
    (onto : Realize E ![projection, domain, codomain] (surjection 0 1 2)) :
    ∃ sectionGraph, Realize E ![sectionGraph, codomain, domain] (mapsTo 0 1 2) ∧
      ∀ y x, E y codomain → EdgeSpec E sectionGraph y x → EdgeSpec E projection x y := by
  have surj := (realize_surjection E ![projection, domain, codomain] 0 1 2).mp onto
  let predicate : Formula 3 := edge 0 2 1
  have unique (i : M) (_ : E i codomain) :
      ∃! u, Realize E (Fin.snoc (Fin.snoc ![projection, domain] i) u) fiberAt := by
    obtain ⟨u, spec⟩ := (realize_separation E predicate).mp
      (model _ (IsZFAxiom.separation predicate)) ![projection, i] domain
    have members (a : M) : E a u ↔ E a domain ∧ EdgeSpec E projection a i :=
      (spec a).trans (and_congr_right fun _ => realize_edge E _ 0 2 1)
    refine ⟨u, (realize_fiberAt E projection domain i u).mpr members, fun u' hu' => ?_⟩
    exact model_extensionality E model fun a =>
      ((realize_fiberAt E projection domain i u').mp hu' a).trans (members a).symm
  obtain ⟨sectionGraph, graph, selected⟩ := exists_definable_choiceGraph E model choice codomain
    fiberAt ![projection, domain] unique (by
      intro i hi set hSet
      obtain ⟨x, hx, he⟩ := surj.2 i hi
      exact ⟨x, ((realize_fiberAt E projection domain i set).mp hSet x).mpr ⟨hx, he⟩⟩)
  have value (i x : M) (hi : E i codomain) (hx : EdgeSpec E sectionGraph i x) :
      E x domain ∧ EdgeSpec E projection x i := by
    obtain ⟨set, hSet, _⟩ := unique i hi
    exact ((realize_fiberAt E projection domain i set).mp hSet x).mp (selected i hi x hx set hSet)
  exact ⟨sectionGraph, (realize_mapsTo E ![sectionGraph, codomain, domain] 0 1 2).mpr
    ⟨(realize_functionOn E ![sectionGraph, codomain] 0 1).mpr graph,
      fun i x hi hx => (value i x hi hx).1⟩,
    fun i x hi hx => (value i x hi hx).2⟩

/-- The encoded Axiom of Choice well-orders every internal set, including in
externally ill-founded models of ZF. -/
theorem all_sets_wellorderable_of_AC (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    (target : M) : Realize E ![target] (wellorderable 0) := by
  apply wellorderable_of_forgetSection E model target
  intro bound histories pairs projection _ _ _ onto _
  exact surjection_has_section E model choice onto

/-- Full Choice supplies the choice functions required by ordinal-indexed
Choice, for any internal ordinal-indexed family. -/
theorem ACwo_of_AC (model : Models E ZF) (choice : Realize E Fin.elim0 AC) :
    Realize E Fin.elim0 ACwo := by
  apply (realize_ACwo E).mpr
  intro domain _ family nonemptyFamily
  let p : Formula 3 := edge 0 1 2
  have interpretation (i set : M) : Realize E (Fin.snoc (Fin.snoc ![family] i) set) p ↔
      EdgeSpec E family i set := realize_edge E _ 0 1 2
  have total (i : M) (hi : E i domain) :
      ∃! set, Realize E (Fin.snoc (Fin.snoc ![family] i) set) p := by
    obtain ⟨set, edge, only⟩ := nonemptyFamily.1.2 i hi
    exact ⟨set, (interpretation i set).mpr edge, fun other h => only other ((interpretation i other).mp h)⟩
  obtain ⟨selected, graph, selects⟩ := exists_definable_choiceGraph E model choice domain p ![family]
    total (fun i hi set hSet => nonemptyFamily.2 i hi set ((interpretation i set).mp hSet))
  refine ⟨selected, graph, ?_⟩
  intro i hi set hSet
  obtain ⟨y, edge, _⟩ := graph.2 i hi
  exact ⟨y, edge, selects i hi y edge set ((interpretation i set).mpr hSet)⟩

/-- The implication from Choice to ordinal-indexed Choice holds in every
model of the full first-order ZF theory. -/
theorem realize_AC_implies_ACwo (model : Models E ZF) :
    Realize E Fin.elim0 (AC.imp ACwo) := fun choice => ACwo_of_AC E model choice

/-- First-order completeness turns the model-theoretic result into a finite
formal derivation from ZF. -/
theorem derives_AC_implies_ACwo :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 (AC.imp ACwo)) := by
  classical
  let sentence := AC.imp ACwo
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_AC_implies_ACwo member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

/-- The first-order sentence saying that every set admits an injection into
an ordinal. -/
def allSetsWellorderable : Sentence := .all (wellorderable 0)

theorem realize_allSetsWellorderable : Realize E Fin.elim0 allSetsWellorderable ↔
    ∀ target, Realize E ![target] (wellorderable 0) := by
  have env (target : M) : Fin.snoc (Fin.elim0 : Fin 0 → M) target = ![target] := by
    funext i
    fin_cases i
    rfl
  simp [allSetsWellorderable, Realize, env]

/-- Full Choice and the internal well-orderability of all sets are equivalent
in every model of ZF. -/
theorem realize_AC_iff_allSetsWellorderable (model : Models E ZF) :
    Realize E Fin.elim0 (AC.iff allSetsWellorderable) := by
  change (Realize E Fin.elim0 AC → Realize E Fin.elim0 allSetsWellorderable) ∧
    (Realize E Fin.elim0 allSetsWellorderable → Realize E Fin.elim0 AC)
  exact ⟨fun choice => (realize_allSetsWellorderable E).mpr (all_sets_wellorderable_of_AC E model choice),
    fun order => realize_AC_of_all_sets_wellorderable E model ((realize_allSetsWellorderable E).mp order)⟩

/-- A finite first-order ZF derivation of Choice's well-ordering equivalent. -/
theorem derives_AC_iff_allSetsWellorderable :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 (AC.iff allSetsWellorderable)) := by
  classical
  let sentence := AC.iff allSetsWellorderable
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_AC_iff_allSetsWellorderable member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalFullChoiceGraphs
