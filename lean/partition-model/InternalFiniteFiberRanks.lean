import InternalHartogs

/-!
# Ranking fibers and Hartogs

This module assembles the injection used in the fixed-field allocation
argument once a definable natural-valued strict rank on each label fiber is
available. Constructing such ranks from finite fibers is a separate open step.
-/

namespace OAI.PartitionConsistency.InternalFiniteFiberRanks

open Formula SetLanguage InternalGraphs InternalAntichains InternalGraphOperations InternalSlices
open InternalSetOperations InternalOrdinalOrder InternalOrdinalBounds InternalFiniteSets
open InternalCardinalMinima InternalHartogs

variable {M : Type*} (E : M → M → Prop)

private def pairedValues : Formula 4 :=
  .ex (.ex ((edge 0 2 4).conj ((edge 1 2 5).conj (orderedPair 3 4 5))))

private theorem realize_pairedValues (labels ranks i pair : M) :
    Realize E (Fin.snoc (Fin.snoc ![labels, ranks] i) pair) pairedValues ↔
      ∃ label rank, EdgeSpec E labels i label ∧ EdgeSpec E ranks i rank ∧
        OrderedPairSpec E pair label rank := by
  simp [pairedValues, Realize, realize_edge, realize_orderedPair]

/-- A definable strictly increasing rank on each label fiber produces an
internal injection from the ordinal index set into `labels × ranks`. -/
theorem exists_fiberRankInjection {n : ℕ} (model : Models E ZF)
    (rankFormula : Formula (n + 2)) (params : Fin n → M)
    {theta labels labelSet ranks target : M}
    (ordinalTheta : Realize E ![theta] (ordinal 0))
    (labelMap : Realize E ![labels, theta, labelSet] (mapsTo 0 1 2))
    (product : Realize E ![target, labelSet, ranks] (cartesian 0 1 2))
    (rankTotal : ∀ i, E i theta → ∃! k, Realize E (Fin.snoc (Fin.snoc params i) k) rankFormula)
    (rankBound : ∀ i k, E i theta → Realize E (Fin.snoc (Fin.snoc params i) k) rankFormula → E k ranks)
    (rankStrict : ∀ i j a ki kj, E i theta → E j theta → E i j →
      EdgeSpec E labels i a → EdgeSpec E labels j a →
      Realize E (Fin.snoc (Fin.snoc params i) ki) rankFormula →
      Realize E (Fin.snoc (Fin.snoc params j) kj) rankFormula → E ki kj) :
    ∃ f, Realize E ![f, theta, target] (injection 0 1 2) ∧
      ∀ i pair, EdgeSpec E f i pair ↔ E i theta ∧
        ∃ a k, EdgeSpec E labels i a ∧ Realize E (Fin.snoc (Fin.snoc params i) k) rankFormula ∧
          OrderedPairSpec E pair a k := by
  obtain ⟨rankGraph, rankFunc, rankEdges⟩ := exists_functionGraph E model rankFormula params theta rankTotal
  have rankSpec (i k : M) : EdgeSpec E rankGraph i k ↔ E i theta ∧
      Realize E (Fin.snoc (Fin.snoc params i) k) rankFormula := by
    simpa using (realize_edge E ![rankGraph, i, k] 0 1 2).symm.trans (rankEdges i k)
  have labelMap' := (realize_mapsTo E ![labels, theta, labelSet] 0 1 2).mp labelMap
  have labelValues := ((realize_functionOn E ![labels, theta] 0 1).mp labelMap'.1).2
  have rankValues := ((realize_functionOn E ![rankGraph, theta] 0 1).mp rankFunc).2
  have total (i : M) (hi : E i theta) :
      ∃! pair, Realize E (Fin.snoc (Fin.snoc ![labels, rankGraph] i) pair) pairedValues := by
    obtain ⟨a, ha, uniqueA⟩ := labelValues i hi
    obtain ⟨k, hk, uniqueK⟩ := rankValues i hi
    obtain ⟨pair, hp⟩ := orderedPair_exists E model a k
    refine ⟨pair, (realize_pairedValues E labels rankGraph i pair).mpr ⟨a, k, ha, hk, hp⟩, ?_⟩
    intro other ho
    obtain ⟨b, l, hb, hl, hOther⟩ := (realize_pairedValues E labels rankGraph i other).mp ho
    have eqA := (uniqueA b hb).trans (uniqueA a ha).symm
    have eqK := (uniqueK l hl).trans (uniqueK k hk).symm
    subst b; subst l
    exact orderedPair_unique E model hOther hp
  obtain ⟨f, graph, edges⟩ := exists_functionGraph E model pairedValues ![labels, rankGraph] theta total
  have spec (i pair : M) : EdgeSpec E f i pair ↔ E i theta ∧
      ∃ a k, EdgeSpec E labels i a ∧ Realize E (Fin.snoc (Fin.snoc params i) k) rankFormula ∧
        OrderedPairSpec E pair a k := by
    rw [← (show Realize E ![f, i, pair] (edge 0 1 2) ↔ EdgeSpec E f i pair by
      simpa using realize_edge E ![f, i, pair] 0 1 2), edges i pair]
    constructor
    · rintro ⟨hi, h⟩
      obtain ⟨a, k, ha, hk, hp⟩ := (realize_pairedValues E labels rankGraph i pair).mp h
      exact ⟨hi, a, k, ha, ((rankSpec i k).mp hk).2, hp⟩
    · rintro ⟨hi, a, k, ha, hk, hp⟩
      exact ⟨hi, (realize_pairedValues E labels rankGraph i pair).mpr
        ⟨a, k, ha, (rankSpec i k).mpr ⟨hi, hk⟩, hp⟩⟩
  have productSpec := (realize_cartesian E ![target, labelSet, ranks] 0 1 2).mp product
  have maps : Realize E ![f, theta, target] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![f, theta, target] 0 1 2).mpr ⟨graph, ?_⟩
    intro i pair hi edge
    obtain ⟨_, a, k, ha, hk, hp⟩ := (spec i pair).mp edge
    exact (productSpec pair).mpr ⟨a, k, labelMap'.2 i a hi ha, rankBound i k hi hk, hp⟩
  refine ⟨f, (realize_injection E ![f, theta, target] 0 1 2).mpr ⟨maps, ?_⟩, spec⟩
  intro i j pair hi hj edgeI edgeJ
  obtain ⟨_, a, k, ai, ki, pi⟩ := (spec i pair).mp edgeI
  obtain ⟨_, b, l, bj, lj, pj⟩ := (spec j pair).mp edgeJ
  obtain ⟨eqA, eqK⟩ := orderedPair_injective E pi pj
  subst b; subst l
  have ordI := ordinal_of_mem E model ordinalTheta hi
  have ordJ := ordinal_of_mem E model ordinalTheta hj
  rcases ordinal_trichotomy E model ordI ordJ with equal | before | after
  · exact equal
  · exact (mem_irrefl E model k (rankStrict i j a k k hi hj before ai bj ki lj)).elim
  · exact (mem_irrefl E model k (rankStrict j i a k k hj hi after bj ai lj ki)).elim

/-- Hartogs forbids the supplied rank data when its product target is the
set whose Hartogs ordinal is the index set. -/
theorem no_fiberRanks_at_hartogs {n : ℕ} (model : Models E ZF)
    (rankFormula : Formula (n + 2)) (params : Fin n → M)
    {theta labels labelSet ranks target : M}
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (labelMap : Realize E ![labels, theta, labelSet] (mapsTo 0 1 2))
    (product : Realize E ![target, labelSet, ranks] (cartesian 0 1 2))
    (rankTotal : ∀ i, E i theta → ∃! k, Realize E (Fin.snoc (Fin.snoc params i) k) rankFormula)
    (rankBound : ∀ i k, E i theta → Realize E (Fin.snoc (Fin.snoc params i) k) rankFormula → E k ranks)
    (rankStrict : ∀ i j a ki kj, E i theta → E j theta → E i j →
      EdgeSpec E labels i a → EdgeSpec E labels j a →
      Realize E (Fin.snoc (Fin.snoc params i) ki) rankFormula →
      Realize E (Fin.snoc (Fin.snoc params j) kj) rankFormula → E ki kj) : False := by
  have h := (realize_hartogsFor E ![target, theta] 0 1).mp hartogs
  obtain ⟨f, inj, _⟩ := exists_fiberRankInjection E model rankFormula params h.1 labelMap product
    rankTotal rankBound rankStrict
  exact mem_irrefl E model theta ((h.2 theta).mpr ⟨h.1, ⟨f, inj⟩⟩)

end OAI.PartitionConsistency.InternalFiniteFiberRanks
