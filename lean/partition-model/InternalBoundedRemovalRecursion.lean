import InternalOrdinalCoverSelections
import InternalOrdinalRecursion
import InternalHartogs

/-!
# Bounded removals for ordinal recursion

Preparation for the multiple-selection-to-ordinal-cover direction. The input
selection graph chooses a nonempty bounded subset of each nonempty subset of
one fixed set. No simultaneous family of injections is required.
-/

namespace OAI.PartitionConsistency.InternalBoundedRemovalRecursion

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalOrdinalCoverSelections InternalOrdinalRecursion
open InternalCardinalMinima InternalHartogs InternalFiniteSets InternalOrdinalOrder InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)

/-- Multiple selection yields a single graph choosing a bounded nonempty
subset of each nonempty subset of a given internal set. -/
theorem exists_boundedRemovalSelector (model : Models E ZF) {bound X : M}
    (multiple : BoundedMultipleSelection E bound) :
    ∃ family selected,
      (∀ A, E A family ↔ (∀ x, E x A → E x X) ∧ ∃ x, E x A) ∧
      Realize E ![selected, family] (functionOn 0 1) ∧
      ∀ A B, E A family → EdgeSpec E selected A B →
        (∃ x, E x B) ∧ (∀ x, E x B → E x A) ∧
          ∃ inject, Realize E ![inject, B, bound] (injection 0 1 2) := by
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model X
  let p : Formula 1 := nonempty 0
  obtain ⟨family, familyRaw⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) Fin.elim0 power
  have familySpec (A : M) : E A family ↔ (∀ x, E x A → E x X) ∧ ∃ x, E x A := by
    rw [familyRaw A, powerSpec A, realize_nonempty]
    rfl
  obtain ⟨selected, selectedGraph, selectedSpec⟩ := multiple family
    (fun A hA => ((familySpec A).mp hA).2)
  exact ⟨family, selected, familySpec, selectedGraph, selectedSpec⟩

/-- The elements of `X` occurring in any preceding stage of a history. -/
def Removed (history X removed : M) : Prop :=
  ∀ x, E x removed ↔ E x X ∧ ∃ i block, EdgeSpec E history i block ∧ E x block

private def removedAt : Formula 2 := .ex (.ex ((edge 0 2 3).conj (Formula.mem 1 3)))

private theorem realize_removedAt (history x : M) :
    Realize E (Fin.snoc ![history] x) removedAt ↔
      ∃ i block, EdgeSpec E history i block ∧ E x block := by
  simp only [removedAt, Realize, realize_edge]
  rfl

def removedSet {n : ℕ} (history X removed : Fin n) : Formula n :=
  rename ![history, X, removed] (.all ((Formula.mem 3 2).iff
    ((Formula.mem 3 1).conj (.ex (.ex ((edge 0 4 5).conj (Formula.mem 3 5)))))) : Formula 3)

theorem realize_removedSet {n : ℕ} (v : Fin n → M) (history X removed : Fin n) :
    Realize E v (removedSet history X removed) ↔ Removed E (v history) (v X) (v removed) := by
  simp [removedSet, Removed, Realize, realize_edge, iff_def, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- The remaining elements of `X` after the prior stages. -/
def Remainder (X removed rest : M) : Prop :=
  ∀ x, E x rest ↔ E x X ∧ ¬ E x removed

def remainderSet {n : ℕ} (X removed rest : Fin n) : Formula n :=
  rename ![X, removed, rest] (.all ((Formula.mem 3 2).iff
    ((Formula.mem 3 0).conj (Formula.mem 3 1).neg)) : Formula 3)

theorem realize_remainderSet {n : ℕ} (v : Fin n → M) (X removed rest : Fin n) :
    Realize E v (remainderSet X removed rest) ↔ Remainder E (v X) (v removed) (v rest) := by
  simp [remainderSet, Remainder, Realize, iff_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- The stage value is the selected subchoice of the remainder, or the empty
remainder itself once the set has been exhausted. -/
def RemovalStep (X selected history output : M) : Prop :=
  ∃ removed rest, Removed E history X removed ∧ Remainder E X removed rest ∧
    ((∃ x, E x rest) ∧ EdgeSpec E selected rest output ∨
      (¬ ∃ x, E x rest) ∧ output = rest)

def removalStep : Formula 5 :=
  .ex (.ex ((removedSet 3 0 5).conj ((remainderSet 0 5 6).conj
    (((nonempty 6).conj (edge 1 6 4)).disj
      ((nonempty 6).neg.conj (Formula.equal 4 6))))))

theorem realize_removalStep (X selected index history output : M) :
    Realize E ![X, selected, index, history, output] removalStep ↔
      RemovalStep E X selected history output := by
  simp [removalStep, RemovalStep, Realize, realize_removedSet, realize_remainderSet,
    realize_nonempty, realize_edge, Fin.snoc, Fin.castPred, Fin.castLT]


/-- Separation makes the removal step total and single-valued for every
history, including histories that are not valid recursion runs. -/
theorem removalStep_total (model : Models E ZF) {X family selected : M}
    (familySpec : ∀ A, E A family ↔ (∀ x, E x A → E x X) ∧ ∃ x, E x A)
    (selectedGraph : Realize E ![selected, family] (functionOn 0 1))
    (index history : M) :
    ∃! output, Realize E ![X, selected, index, history, output] removalStep := by
  classical
  obtain ⟨removed, removedRaw⟩ := (realize_separation E removedAt).mp
    (model _ (IsZFAxiom.separation removedAt)) ![history] X
  have removedSpec : Removed E history X removed := fun x =>
    (removedRaw x).trans (and_congr_right fun _ => realize_removedAt E history x)
  let notRemoved : Formula 2 := (Formula.mem 1 0).neg
  obtain ⟨rest, restRaw⟩ := (realize_separation E notRemoved).mp
    (model _ (IsZFAxiom.separation notRemoved)) ![removed] X
  have restSpec : Remainder E X removed rest := by
    intro x
    simpa [notRemoved, Realize, Fin.snoc] using restRaw x
  have resultUnique (output other : M)
      (ho : ((∃ x, E x rest) ∧ EdgeSpec E selected rest output ∨
        (¬ ∃ x, E x rest) ∧ output = rest))
      (ht : ((∃ x, E x rest) ∧ EdgeSpec E selected rest other ∨
        (¬ ∃ x, E x rest) ∧ other = rest)) : other = output := by
    rcases ho with ⟨nonempty, edge⟩ | ⟨empty, same⟩
    · rcases ht with ⟨_, otherEdge⟩ | ⟨empty, _⟩
      · have restIn : E rest family := (familySpec rest).mpr
          ⟨fun x hx => ((restSpec x).mp hx).1, nonempty⟩
        obtain ⟨_, _, uniq⟩ := ((realize_functionOn E ![selected, family] 0 1).mp selectedGraph).2 rest restIn
        exact (uniq other otherEdge).trans (uniq output edge).symm
      · exact (empty nonempty).elim
    · rcases ht with ⟨nonempty, _⟩ | ⟨_, otherSame⟩
      · exact (empty nonempty).elim
      · exact otherSame.trans same.symm
  have total : ∃ output,
      ((∃ x, E x rest) ∧ EdgeSpec E selected rest output ∨
        (¬ ∃ x, E x rest) ∧ output = rest) := by
    by_cases h : ∃ x, E x rest
    · have restIn : E rest family := (familySpec rest).mpr
        ⟨fun x hx => ((restSpec x).mp hx).1, h⟩
      obtain ⟨output, edge, _⟩ := ((realize_functionOn E ![selected, family] 0 1).mp selectedGraph).2 rest restIn
      exact ⟨output, .inl ⟨h, edge⟩⟩
    · exact ⟨rest, .inr ⟨h, rfl⟩⟩
  obtain ⟨output, outputSpec⟩ := total
  refine ⟨output, (realize_removalStep E X selected index history output).mpr
    ⟨removed, rest, removedSpec, restSpec, outputSpec⟩, ?_⟩
  intro other hOther
  obtain ⟨removed', rest', removedSpec', restSpec', otherSpec⟩ :=
    (realize_removalStep E X selected index history other).mp hOther
  have removedEq : removed' = removed := model_extensionality E model fun x =>
    (removedSpec' x).trans (removedSpec x).symm
  subst removed'
  have restEq : rest' = rest := model_extensionality E model fun x =>
    (restSpec' x).trans (restSpec x).symm
  subst rest'
  exact resultUnique output other outputSpec otherSpec

/-- For every internal ordinal, Replacement assembles the deterministic
bounded-removal stages into a single internal graph. -/
theorem exists_boundedRemovalRecursion (model : Models E ZF) {X family selected eta : M}
    (familySpec : ∀ A, E A family ↔ (∀ x, E x A → E x X) ∧ ∃ x, E x A)
    (selectedGraph : Realize E ![selected, family] (functionOn 0 1))
    (ord : Realize E ![eta] (ordinal 0)) :
    ∃ graph, Run E removalStep ![X, selected] graph eta := by
  apply exists_ordinalRecursion E model removalStep ![X, selected] _ ord
  intro index history
  have env (output : M) :
      Fin.snoc (Fin.snoc (Fin.snoc ![X, selected] index) history) output =
        ![X, selected, index, history, output] := by
    funext i
    fin_cases i <;> rfl
  simpa only [env] using removalStep_total E model familySpec selectedGraph index history


/-- Bounded multiple selection supplies the selector and, for every ordinal,
an internal run of the corresponding removal procedure. -/
theorem exists_removalRun_of_multipleSelection (model : Models E ZF)
    {bound X eta : M} (multiple : BoundedMultipleSelection E bound)
    (ord : Realize E ![eta] (ordinal 0)) :
    ∃ family selected graph,
      (∀ A, E A family ↔ (∀ x, E x A → E x X) ∧ ∃ x, E x A) ∧
      Realize E ![selected, family] (functionOn 0 1) ∧
      (∀ A B, E A family → EdgeSpec E selected A B →
        (∃ x, E x B) ∧ (∀ x, E x B → E x A) ∧
          ∃ inject, Realize E ![inject, B, bound] (injection 0 1 2)) ∧
      Run E removalStep ![X, selected] graph eta := by
  obtain ⟨family, selected, familySpec, graphSpec, selectedSpec⟩ :=
    exists_boundedRemovalSelector E model multiple
  obtain ⟨graph, run⟩ := exists_boundedRemovalRecursion E model familySpec graphSpec ord
  exact ⟨family, selected, graph, familySpec, graphSpec, selectedSpec, run⟩


/-- Every stage stays inside its current remainder and is individually
bounded, including the empty stages after exhaustion. -/
theorem removal_stage_properties (model : Models E ZF)
    {bound X family selected eta graph i block : M}
    (familySpec : ∀ A, E A family ↔ (∀ x, E x A → E x X) ∧ ∃ x, E x A)
    (selectedSpec : ∀ A B, E A family → EdgeSpec E selected A B →
      (∃ x, E x B) ∧ (∀ x, E x B → E x A) ∧
        ∃ inject, Realize E ![inject, B, bound] (injection 0 1 2))
    (run : Run E removalStep ![X, selected] graph eta)
    (hi : E i eta) (edge : EdgeSpec E graph i block) :
    ∃ history removed rest, History E graph i history ∧ Removed E history X removed ∧
      Remainder E X removed rest ∧ (∀ x, E x block → E x rest) ∧
        ∃ inject, Realize E ![inject, block, bound] (injection 0 1 2) := by
  obtain ⟨history, hHistory, stage⟩ := run.2 i block hi edge
  have env : Fin.snoc (Fin.snoc (Fin.snoc ![X, selected] i) history) block =
      ![X, selected, i, history, block] := by
    funext k
    fin_cases k <;> rfl
  rw [env] at stage
  obtain ⟨removed, rest, removedSpec, restSpec, hStage⟩ :=
    (realize_removalStep E X selected i history block).mp stage
  rcases hStage with ⟨nonempty, selectedEdge⟩ | ⟨empty, equal⟩
  · have restIn : E rest family := (familySpec rest).mpr
      ⟨fun x hx => ((restSpec x).mp hx).1, nonempty⟩
    have chosen := selectedSpec rest block restIn selectedEdge
    exact ⟨history, removed, rest, hHistory, removedSpec, restSpec, chosen.2.1, chosen.2.2⟩
  · have subset : ∀ x, E x block → E x rest := fun x hx => equal ▸ hx
    obtain ⟨inject, inj⟩ := exists_inclusion_injection E model
      (a := block) (b := bound) (fun x hx => (empty ⟨x, subset x hx⟩).elim)
    exact ⟨history, removed, rest, hHistory, removedSpec, restSpec, subset, inject, inj⟩

/-- An earlier removal stage and a later removal stage are disjoint. -/
theorem removal_stages_disjoint (model : Models E ZF)
    {bound X family selected eta graph i j first second : M}
    (familySpec : ∀ A, E A family ↔ (∀ x, E x A → E x X) ∧ ∃ x, E x A)
    (selectedSpec : ∀ A B, E A family → EdgeSpec E selected A B →
      (∃ x, E x B) ∧ (∀ x, E x B → E x A) ∧
        ∃ inject, Realize E ![inject, B, bound] (injection 0 1 2))
    (run : Run E removalStep ![X, selected] graph eta)
    (hi : E i eta) (hj : E j eta) (earlier : E i j)
    (hFirst : EdgeSpec E graph i first) (hSecond : EdgeSpec E graph j second) :
    ∀ x, E x first → ¬ E x second := by
  obtain ⟨_, _, firstRest, _, _, firstRestSpec, firstSub, _⟩ :=
    removal_stage_properties E model familySpec selectedSpec run hi hFirst
  obtain ⟨history, removed, rest, historySpec, removedSpec, restSpec, secondSub, _⟩ :=
    removal_stage_properties E model familySpec selectedSpec run hj hSecond
  have firstInHistory : EdgeSpec E history i first := (historySpec.2 i first).mpr ⟨earlier, hFirst⟩
  intro x hxFirst hxSecond
  have xInX : E x X := ((firstRestSpec x).mp (firstSub x hxFirst)).1
  have xRemoved : E x removed := (removedSpec x).mpr ⟨xInX, i, first, firstInHistory, hxFirst⟩
  exact ((restSpec x).mp (secondSub x hxSecond)).2 xRemoved


/-- A removal run cannot have only nonempty stages along an ordinal that
cannot inject into the internal powerset of the carrier. -/
theorem exists_emptyRemovalStage (model : Models E ZF)
    {bound X family selected eta graph power : M}
    (familySpec : ∀ A, E A family ↔ (∀ x, E x A → E x X) ∧ ∃ x, E x A)
    (selectedSpec : ∀ A B, E A family → EdgeSpec E selected A B →
      (∃ x, E x B) ∧ (∀ x, E x B → E x A) ∧
        ∃ inject, Realize E ![inject, B, bound] (injection 0 1 2))
    (ord : Realize E ![eta] (ordinal 0))
    (powerSpec : ∀ A, E A power ↔ ∀ x, E x A → E x X)
    (noEmbedding : ¬ Injects E eta power)
    (run : Run E removalStep ![X, selected] graph eta) :
    ∃ i block, E i eta ∧ EdgeSpec E graph i block ∧ ¬ ∃ x, E x block := by
  classical
  by_contra noEmpty
  have nonempty (i block : M) (hi : E i eta) (edge : EdgeSpec E graph i block) :
      ∃ x, E x block := by
    by_contra empty
    exact noEmpty ⟨i, block, hi, edge, empty⟩
  apply noEmbedding
  refine ⟨graph, (realize_injection E ![graph, eta, power] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · apply (realize_mapsTo E ![graph, eta, power] 0 1 2).mpr
    refine ⟨run.1, ?_⟩
    intro i block hi edge
    obtain ⟨_, _, rest, _, _, restSpec, sub, _⟩ :=
      removal_stage_properties E model familySpec selectedSpec run hi edge
    exact (powerSpec block).mpr fun x hx => ((restSpec x).mp (sub x hx)).1
  · intro i j block hi hj first second
    rcases ordinal_comparable E ![eta] 0 ord hi hj with same | before | after
    · exact same
    · obtain ⟨x, hx⟩ := nonempty i block hi first
      exact (removal_stages_disjoint E model familySpec selectedSpec run hi hj before first second x hx hx).elim
    · obtain ⟨x, hx⟩ := nonempty i block hi first
      exact (removal_stages_disjoint E model familySpec selectedSpec run hj hi after second first x hx hx).elim

/-- An empty stage certifies that earlier stages have exhausted the carrier. -/
theorem emptyRemovalStage_exhausts
    {bound X family selected eta graph i block : M}
    (familySpec : ∀ A, E A family ↔ (∀ x, E x A → E x X) ∧ ∃ x, E x A)
    (selectedSpec : ∀ A B, E A family → EdgeSpec E selected A B →
      (∃ x, E x B) ∧ (∀ x, E x B → E x A) ∧
        ∃ inject, Realize E ![inject, B, bound] (injection 0 1 2))
    (run : Run E removalStep ![X, selected] graph eta)
    (hi : E i eta) (edge : EdgeSpec E graph i block) (empty : ¬ ∃ x, E x block) :
    ∀ x, E x X → ∃ j prior, E j i ∧ EdgeSpec E graph j prior ∧ E x prior := by
  classical
  obtain ⟨history, historySpec, stage⟩ := run.2 i block hi edge
  have env : Fin.snoc (Fin.snoc (Fin.snoc ![X, selected] i) history) block =
      ![X, selected, i, history, block] := by
    funext k
    fin_cases k <;> rfl
  rw [env] at stage
  obtain ⟨removed, rest, removedSpec, restSpec, hStage⟩ :=
    (realize_removalStep E X selected i history block).mp stage
  have restEmpty : ¬ ∃ x, E x rest := by
    rcases hStage with ⟨nonempty, selectedEdge⟩ | ⟨emptyRest, _⟩
    · have restIn : E rest family := (familySpec rest).mpr
        ⟨fun x hx => ((restSpec x).mp hx).1, nonempty⟩
      exact (empty (selectedSpec rest block restIn selectedEdge).1).elim
    · exact emptyRest
  intro x hx
  have inRemoved : E x removed := by
    by_contra outside
    exact restEmpty ⟨x, (restSpec x).mpr ⟨hx, outside⟩⟩
  obtain ⟨_, j, prior, priorEdge, member⟩ := (removedSpec x).mp inRemoved
  exact ⟨j, prior, ((historySpec.2 j prior).mp priorEdge).1,
    ((historySpec.2 j prior).mp priorEdge).2, member⟩

/-- Bounded multiple selection yields ordinal-indexed covers by individually
bounded sets, in every model of ZF. Empty pieces are allowed. -/
theorem ordinalBoundedCover_of_boundedMultipleSelection (model : Models E ZF)
    {bound : M} (multiple : BoundedMultipleSelection E bound) : OrdinalBoundedCover E bound := by
  intro X
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model X
  obtain ⟨eta, ⟨ord, hartogs⟩, _⟩ := existsUnique_hartogs E model power
  have noEmbedding : ¬ Injects E eta power := fun h =>
    mem_irrefl E model eta ((hartogs eta).mpr ⟨ord, h⟩)
  obtain ⟨family, selected, graph, familySpec, selectedGraph, selectedSpec, run⟩ :=
    exists_removalRun_of_multipleSelection E model multiple ord
  obtain ⟨i, emptyBlock, hi, emptyEdge, empty⟩ :=
    exists_emptyRemovalStage E model familySpec selectedSpec ord powerSpec noEmbedding run
  refine ⟨eta, graph, ord, run.1, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, block, hji, edge, member⟩ :=
      emptyRemovalStage_exhausts E familySpec selectedSpec run hi emptyEdge empty x hx
    exact ⟨j, block, ordinal_transitive E ord hi hji, edge, member⟩
  · intro j block hj edge
    obtain ⟨_, _, _, _, _, _, _, inject, inj⟩ :=
      removal_stage_properties E model familySpec selectedSpec run hj edge
    exact ⟨inject, inj⟩


/-- A cover by pairwise disjoint individually bounded pieces. Empty pieces
are permitted, so the graph can be indexed by a full internal ordinal. -/
def OrdinalBoundedPartition (bound : M) : Prop :=
  ∀ X, ∃ eta parts, Realize E ![eta] (ordinal 0) ∧
    Realize E ![parts, eta] (functionOn 0 1) ∧
    (∀ x, E x X ↔ ∃ i piece, E i eta ∧ EdgeSpec E parts i piece ∧ E x piece) ∧
    (∀ i piece, E i eta → EdgeSpec E parts i piece →
      ∃ inject, Realize E ![inject, piece, bound] (injection 0 1 2)) ∧
    ∀ i j first second x, E i eta → E j eta → i ≠ j →
      EdgeSpec E parts i first → EdgeSpec E parts j second →
        E x first → ¬ E x second

/-- The removal construction yields a pairwise disjoint bounded cover,
with empty pieces allowed, under bounded multiple selection. -/
theorem ordinalBoundedPartition_of_boundedMultipleSelection (model : Models E ZF)
    {bound : M} (multiple : BoundedMultipleSelection E bound) :
    OrdinalBoundedPartition E bound := by
  intro X
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model X
  obtain ⟨eta, ⟨ord, hartogs⟩, _⟩ := existsUnique_hartogs E model power
  have noEmbedding : ¬ Injects E eta power := fun h =>
    mem_irrefl E model eta ((hartogs eta).mpr ⟨ord, h⟩)
  obtain ⟨family, selected, graph, familySpec, _, selectedSpec, run⟩ :=
    exists_removalRun_of_multipleSelection E model multiple ord
  obtain ⟨i, emptyBlock, hi, emptyEdge, empty⟩ :=
    exists_emptyRemovalStage E model familySpec selectedSpec ord powerSpec noEmbedding run
  refine ⟨eta, graph, ord, run.1, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨j, block, hji, edge, member⟩ :=
        emptyRemovalStage_exhausts E familySpec selectedSpec run hi emptyEdge empty x hx
      exact ⟨j, block, ordinal_transitive E ord hi hji, edge, member⟩
    · rintro ⟨j, block, hj, edge, member⟩
      obtain ⟨_, _, rest, _, _, restSpec, sub, _⟩ :=
        removal_stage_properties E model familySpec selectedSpec run hj edge
      exact ((restSpec x).mp (sub x member)).1
  · intro j block hj edge
    obtain ⟨_, _, _, _, _, _, _, inject, inj⟩ :=
      removal_stage_properties E model familySpec selectedSpec run hj edge
    exact ⟨inject, inj⟩
  · intro j k first second x hj hk different firstEdge secondEdge firstIn secondIn
    rcases ordinal_comparable E ![eta] 0 ord hj hk with same | before | after
    · exact different same
    · exact removal_stages_disjoint E model familySpec selectedSpec run hj hk before
        firstEdge secondEdge x firstIn secondIn
    · exact removal_stages_disjoint E model familySpec selectedSpec run hk hj after
        secondEdge firstEdge x secondIn firstIn

/-- For each internal bound, ordinal-indexed bounded covers and bounded
multiple selection are equivalent in every model of ZF. -/
theorem ordinalBoundedCover_iff_boundedMultipleSelection (model : Models E ZF)
    {bound : M} : OrdinalBoundedCover E bound ↔ BoundedMultipleSelection E bound :=
  ⟨boundedMultipleSelection_of_ordinalBoundedCover E model,
    ordinalBoundedCover_of_boundedMultipleSelection E model⟩


/-- Bounded multiple selection is equivalent to the existence of an
ordinal-indexed disjoint bounded cover of each set, allowing empty pieces. -/
theorem ordinalBoundedPartition_iff_boundedMultipleSelection (model : Models E ZF)
    {bound : M} : OrdinalBoundedPartition E bound ↔ BoundedMultipleSelection E bound := by
  constructor
  · intro partition
    apply boundedMultipleSelection_of_ordinalBoundedCover E model
    intro X
    obtain ⟨eta, parts, ord, graph, membership, bounded, _⟩ := partition X
    exact ⟨eta, parts, ord, graph, (fun x hx => (membership x).mp hx), bounded⟩
  · exact ordinalBoundedPartition_of_boundedMultipleSelection E model


/-- A genuine ordinal-indexed partition by nonempty, individually bounded pieces. -/
def OrdinalNonemptyBoundedPartition (bound : M) : Prop :=
  ∀ X, ∃ eta parts, Realize E ![eta] (ordinal 0) ∧
    Realize E ![parts, eta] (functionOn 0 1) ∧
    (∀ x, E x X ↔ ∃ i piece, E i eta ∧ EdgeSpec E parts i piece ∧ E x piece) ∧
    (∀ i piece, E i eta → EdgeSpec E parts i piece →
      (∃ x, E x piece) ∧ ∃ inject, Realize E ![inject, piece, bound] (injection 0 1 2)) ∧
    ∀ i j first second x, E i eta → E j eta → i ≠ j →
      EdgeSpec E parts i first → EdgeSpec E parts j second → E x first → ¬ E x second

private def emptyStage : Formula 2 := .ex ((edge 0 1 2).conj (nonempty 2).neg)

private theorem realize_emptyStage (graph i : M) :
    Realize E (Fin.snoc ![graph] i) emptyStage ↔
      ∃ block, EdgeSpec E graph i block ∧ ¬ ∃ x, E x block := by
  simp [emptyStage, Realize, realize_edge, realize_nonempty]

/-- The least empty stage truncates the removal run to an ordinal-indexed
partition whose pieces are all nonempty and individually bounded. -/
theorem ordinalNonemptyBoundedPartition_of_multipleSelection (model : Models E ZF)
    {bound : M} (multiple : BoundedMultipleSelection E bound) :
    OrdinalNonemptyBoundedPartition E bound := by
  intro X
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model X
  obtain ⟨eta, ⟨ord, hartogs⟩, _⟩ := existsUnique_hartogs E model power
  have noEmbedding : ¬ Injects E eta power := fun h =>
    mem_irrefl E model eta ((hartogs eta).mpr ⟨ord, h⟩)
  obtain ⟨family, selected, graph, familySpec, _, selectedSpec, run⟩ :=
    exists_removalRun_of_multipleSelection E model multiple ord
  obtain ⟨i, emptyBlock, hi, emptyEdge, empty⟩ :=
    exists_emptyRemovalStage E model familySpec selectedSpec ord powerSpec noEmbedding run
  obtain ⟨stops, stopRaw⟩ := (realize_separation E emptyStage).mp
    (model _ (IsZFAxiom.separation emptyStage)) ![graph] eta
  have stopSpec (j : M) : E j stops ↔ E j eta ∧
      ∃ block, EdgeSpec E graph j block ∧ ¬ ∃ x, E x block :=
    (stopRaw j).trans (and_congr_right fun _ => realize_emptyStage E graph j)
  obtain ⟨cutoff, cutoffStop, minimal⟩ := foundation_minimal E model
    ⟨i, (stopSpec i).mpr ⟨hi, emptyBlock, emptyEdge, empty⟩⟩
  obtain ⟨cutoffIn, stopBlock, stopEdge, stopEmpty⟩ := (stopSpec cutoff).mp cutoffStop
  have sub (j : M) (hj : E j cutoff) : E j eta := ordinal_transitive E ord cutoffIn hj
  obtain ⟨parts, partsGraph, edges⟩ := exists_graphRestriction E model run.1 sub
  refine ⟨cutoff, parts, ordinal_of_mem E model ord cutoffIn, partsGraph, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨j, block, hj, edge, member⟩ :=
        emptyRemovalStage_exhausts E familySpec selectedSpec run cutoffIn stopEdge stopEmpty x hx
      exact ⟨j, block, hj, (edges j block).mpr ⟨hj, edge⟩, member⟩
    · rintro ⟨j, block, hj, edge, member⟩
      obtain ⟨_, _, rest, _, _, restSpec, subset, _⟩ :=
        removal_stage_properties E model familySpec selectedSpec run (sub j hj) ((edges j block).mp edge).2
      exact ((restSpec x).mp (subset x member)).1
  · intro j block hj edge
    have original := ((edges j block).mp edge).2
    have nonemptyBlock : ∃ x, E x block := by
      by_contra emptyBlock'
      exact minimal j ((stopSpec j).mpr ⟨sub j hj, block, original, emptyBlock'⟩) hj
    obtain ⟨_, _, _, _, _, _, _, inject, inj⟩ :=
      removal_stage_properties E model familySpec selectedSpec run (sub j hj) original
    exact ⟨nonemptyBlock, inject, inj⟩
  · intro j k first second x hj hk different firstEdge secondEdge firstIn secondIn
    rcases ordinal_comparable E ![eta] 0 ord (sub j hj) (sub k hk) with same | before | after
    · exact different same
    · exact removal_stages_disjoint E model familySpec selectedSpec run (sub j hj) (sub k hk) before
        ((edges j first).mp firstEdge).2 ((edges k second).mp secondEdge).2 x firstIn secondIn
    · exact removal_stages_disjoint E model familySpec selectedSpec run (sub k hk) (sub j hj) after
        ((edges k second).mp secondEdge).2 ((edges j first).mp firstEdge).2 x secondIn firstIn

/-- The nonempty-partition formulation is equivalent to bounded multiple
selection for internal sets of nonempty sets, in every ZF model. -/
theorem ordinalNonemptyBoundedPartition_iff_boundedMultipleSelection (model : Models E ZF)
    {bound : M} : OrdinalNonemptyBoundedPartition E bound ↔ BoundedMultipleSelection E bound := by
  constructor
  · intro partition
    apply boundedMultipleSelection_of_ordinalBoundedCover E model
    intro X
    obtain ⟨eta, parts, ord, graph, membership, bounded, _⟩ := partition X
    exact ⟨eta, parts, ord, graph, (fun x hx => (membership x).mp hx),
      fun i piece hi edge => (bounded i piece hi edge).2⟩
  · exact ordinalNonemptyBoundedPartition_of_multipleSelection E model

end OAI.PartitionConsistency.InternalBoundedRemovalRecursion
