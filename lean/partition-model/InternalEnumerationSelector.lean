import InternalOrdinalRecursion
import InternalHartogsTermination
import InternalPowersetWellOrdering

/-!
# Enumerating an internal set from a selector on partial enumerations

The first paragraph of Section 4 of Frederico Cançado's fixed-field bases
preprint uses a section assigning a fresh value to each injective partial
enumeration. Here the section is supplied as an internal graph. The
transfinite recursion and Hartogs termination are carried out inside an
arbitrary model of ZF.
-/

namespace OAI.PartitionConsistency.InternalEnumerationSelector

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets InternalHartogs
open InternalOrdinalRecursion InternalHartogsTermination

variable {M : Type*} (E : M → M → Prop)

/-- A proper partial enumeration is an injection with an unvisited target. -/
def Proper (target index history : M) : Prop :=
  Realize E ![history, index, target] (injection 0 1 2) ∧
    ∃ y, E y target ∧ ∀ j, E j index → ¬ EdgeSpec E history j y

def properFormula : Formula 5 :=
  (injection 4 3 0).conj
    (.ex ((Formula.mem 5 0).conj (.all ((Formula.mem 6 3).imp (edge 4 6 5).neg))))

theorem realize_properFormula (target marker selector index history : M) :
    Realize E ![target, marker, selector, index, history] properFormula ↔ Proper E target index history := by
  simp only [properFormula, Proper, Realize, realize_injection, realize_edge]
  rfl

/-- A selector is a functional graph choosing a fresh target for every
proper partial enumeration below the specified ordinal bound. -/
def Selector (target bound selector : M) : Prop :=
  ∀ index history, E index bound → Proper E target index history →
    (∃! y, EdgeSpec E selector history y) ∧
    ∀ y, EdgeSpec E selector history y →
      E y target ∧ ∀ j, E j index → ¬ EdgeSpec E history j y

private def step : Formula 6 :=
  (((Formula.mem 3 1).conj (rename ![0, 1, 2, 3, 4] properFormula)).conj (edge 2 4 5)).disj
    (((Formula.mem 3 1).conj (rename ![0, 1, 2, 3, 4] properFormula)).neg.conj
      (Formula.equal 5 0))

private theorem realize_step (target bound selector index history value : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc ![target, bound, selector] index) history) value) step ↔
      ((E index bound ∧ Proper E target index history) ∧ EdgeSpec E selector history value) ∨
        (¬ (E index bound ∧ Proper E target index history) ∧ value = target) := by
  have env : Fin.snoc (Fin.snoc (Fin.snoc ![target, bound, selector] index) history) value ∘
      ![0, 1, 2, 3, 4] = ![target, bound, selector, index, history] := by
    funext i
    fin_cases i <;> rfl
  simp only [step, Realize, realize_rename, env, realize_properFormula, realize_edge]
  rfl

/-- The selector recurses until it has enumerated the entire target. -/
theorem wellorderable_of_selector (model : Models E ZF) {target bound selector : M}
    (hartogs : Realize E ![bound] (ordinal 0) ∧
      ∀ o, E o bound ↔ Realize E ![o] (ordinal 0) ∧ InternalCardinalMinima.Injects E o target)
    (selection : Selector E target bound selector) :
    Realize E ![target] (wellorderable 0) := by
  classical
  let params : Fin 3 → M := ![target, bound, selector]
  have total (i h : M) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step := by
    by_cases good : E i bound ∧ Proper E target i h
    · obtain ⟨y, chosen, single⟩ := (selection i h good.1 good.2).1
      refine ⟨y, (realize_step E target bound selector i h y).mpr (.inl ⟨good, chosen⟩), ?_⟩
      intro z hz
      rcases (realize_step E target bound selector i h z).mp hz with ⟨_, edge⟩ | ⟨bad, _⟩
      · exact single z edge
      · exact (bad good).elim
    · refine ⟨target, (realize_step E target bound selector i h target).mpr (.inr ⟨good, rfl⟩), ?_⟩
      intro z hz
      rcases (realize_step E target bound selector i h z).mp hz with ⟨valid, _⟩ | ⟨_, same⟩
      · exact (good valid).elim
      · exact same
  obtain ⟨graph, run⟩ := exists_ordinalRecursion E model step params total hartogs.1
  have markerOutside : ¬ E target target := mem_irrefl E model target
  have selected (i y : M) (hi : E i bound) (edge : EdgeSpec E graph i y) :
      ∃ h, History E graph i h ∧
        (((E i bound ∧ Proper E target i h) ∧ EdgeSpec E selector h y) ∨
          (¬ (E i bound ∧ Proper E target i h) ∧ y = target)) := by
    obtain ⟨h, history, output⟩ := run.2 i y hi edge
    exact ⟨h, history, (realize_step E target bound selector i h y).mp output⟩
  have values (i y : M) (hi : E i bound) (edge : EdgeSpec E graph i y) :
      E y target ∨ y = target := by
    obtain ⟨h, _, good | stop⟩ := selected i y hi edge
    · exact .inl ((selection i h hi good.1.2).2 y good.2).1
    · exact .inr stop.2
  have fresh (i j y : M) (hi : E i bound) (hj : E j bound) (before : E i j)
      (hy : E y target) (first : EdgeSpec E graph i y) (second : EdgeSpec E graph j y) : False := by
    obtain ⟨h, history, good | stop⟩ := selected j y hj second
    · have forbidden := (selection j h hj good.1.2).2 y good.2
      exact forbidden.2 i before ((history.2 i y).mpr ⟨before, first⟩)
    · exact markerOutside (stop.2 ▸ hy)
  apply wellorderable_of_hartogs_first_stop E model hartogs run.1 values
    (fun i j y hi hj before hy first second => fresh i j y hi hj before hy first second)
  intro i hi stop previous y hy
  obtain ⟨h, history, good | bad⟩ := selected i target hi stop
  · exact ((mem_irrefl E model target) ((selection i h hi good.1.2).2 target good.2).1).elim
  · have ordI := ordinal_of_mem E model hartogs.1 hi
    have valid : Realize E ![h, i, target] (injection 0 1 2) := by
      apply (realize_injection E ![h, i, target] 0 1 2).mpr
      refine ⟨(realize_mapsTo E ![h, i, target] 0 1 2).mpr ⟨history.1, ?_⟩, ?_⟩
      · intro j v hj edge
        exact previous j v hj ((history.2 j v).mp edge).2
      · intro j k v hj hk edgeJ edgeK
        have jBound := ordinal_transitive E hartogs.1 hi hj
        have kBound := ordinal_transitive E hartogs.1 hi hk
        have vTarget := previous j v hj ((history.2 j v).mp edgeJ).2
        rcases ordinal_trichotomy E model (ordinal_of_mem E model ordI hj)
          (ordinal_of_mem E model ordI hk) with same | before | after
        · exact same
        · exact (fresh j k v jBound kBound before vTarget ((history.2 j v).mp edgeJ).2
            ((history.2 k v).mp edgeK).2).elim
        · exact (fresh k j v kBound jBound after vTarget ((history.2 k v).mp edgeK).2
            ((history.2 j v).mp edgeJ).2).elim
    have noFresh : ¬ ∃ z, E z target ∧ ∀ j, E j i → ¬ EdgeSpec E h j z :=
      fun possible => bad.1 ⟨hi, valid, possible⟩
    by_contra noPrevious
    apply noFresh
    refine ⟨y, hy, fun j hj hjEdge => ?_⟩
    exact noPrevious ⟨j, hj, ((history.2 j y).mp hjEdge).2⟩

/-- First-order assertion that a graph selects a fresh value from each
proper partial enumeration indexed below the bound. -/
def selectorFor {n : ℕ} (target bound selector : Fin n) : Formula n :=
  let uniqueEdge : Formula 5 :=
    .ex ((edge 2 4 5).conj (.all ((edge 2 4 6).imp (Formula.equal 6 5))))
  let freshEdges : Formula 5 :=
    .all ((edge 2 4 5).imp ((Formula.mem 5 0).conj
      (.all ((Formula.mem 6 3).imp (edge 4 6 5).neg))))
  rename ![target, bound, selector]
    (.all (.all (((Formula.mem 3 1).conj properFormula).imp (uniqueEdge.conj freshEdges))) : Formula 3)

theorem realize_selectorFor {n : ℕ} (env : Fin n → M) (target bound selector : Fin n) :
    Realize E env (selectorFor target bound selector) ↔ Selector E (env target) (env bound) (env selector) := by
  simp [selectorFor, Selector, properFormula, Proper, Realize, realize_injection, realize_edge,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, ExistsUnique, and_imp]

/-- Every powerset of an ordinal has a Hartogs-indexed selector. -/
def ordinalPowersetSelectors : Sentence :=
  .all ((ordinal 0).imp (.all ((InternalPowerSets.powerSetOf 0 1).imp
    (.ex ((hartogsFor 1 2).conj (.ex (selectorFor 1 2 3)))))))

/-- Selectors for ordinal powersets imply the existing first-order
well-orderability hypothesis. -/
theorem realize_ordinalPowersetSelectors_implies_wellordering (model : Models E ZF) :
    Realize E Fin.elim0 (ordinalPowersetSelectors.imp
      InternalPowersetWellOrdering.ordinalPowersetWellOrdering) := by
  intro selectors a ord p power
  obtain ⟨bound, hartogs, selector, selected⟩ := selectors a ord p power
  have spec := (realize_hartogsFor E _ 1 2).mp hartogs
  have choose := (realize_selectorFor E _ 1 2 3).mp selected
  have ordered := wellorderable_of_selector E model spec choose
  exact (InternalEmbeddingOrdinals.realize_wellorderable E _ 1).mpr
    ((InternalEmbeddingOrdinals.realize_wellorderable E ![p] 0).mp ordered)

/-- In ZF, the selector principle for ordinal powersets entails Choice. -/
theorem realize_ordinalPowersetSelectors_implies_AC (model : Models E ZF) :
    Realize E Fin.elim0 (ordinalPowersetSelectors.imp AC) := fun h =>
  InternalPowersetWellOrdering.realize_ordinalPowersetWellOrdering_implies_AC E model
    (realize_ordinalPowersetSelectors_implies_wellordering E model h)

/-- A finite first-order ZF derivation of the selector-to-Choice implication. -/
theorem derives_ordinalPowersetSelectors_implies_AC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 (ordinalPowersetSelectors.imp AC)) := by
  classical
  let sentence := ordinalPowersetSelectors.imp AC
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_ordinalPowersetSelectors_implies_AC member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalEnumerationSelector
