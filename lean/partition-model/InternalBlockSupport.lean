import InternalFiniteOwnerSets
import InternalFunctionSpaces
import InternalRejectionFixedPoint
import InternalPointwiseOperations

/-!
# Finite support of blockwise maps

For pairwise disjoint blocks, only finitely many blocks meet a finite set of
coordinates. Consequently any definable blockwise output which vanishes away
from that set is finitely supported. The existence and algebraic properties of
the manuscript's particular weighted sums are separate obligations.
-/

namespace OAI.PartitionConsistency.InternalBlockSupport

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteOwnerSets InternalFiniteRanges InternalVectorSupports InternalFunctionSpaces
open InternalRejectionFixedPoint InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- A coefficient graph is finitely supported if its nonzero values occur
only at blocks meeting a supplied finite coordinate set. -/
theorem finiteSupport_of_blockLocal (model : Models E ZF)
    {indices blocks support zero result : M}
    (finiteSupport : Realize E ![support] finiteFormula)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (locality : ∀ i a, E i indices → EdgeSpec E result i a → a ≠ zero →
      ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ E c support) :
    ∃ resultSupport, Realize E ![resultSupport] finiteFormula ∧ SupportSpec E indices zero result resultSupport := by
  obtain ⟨met, metFinite, metSpec⟩ := finite_indices_meeting_finite_set E model finiteSupport disjoint
  obtain ⟨resultSupport, supportSpec⟩ := exists_vectorSupport E model result zero indices
  refine ⟨resultSupport, finite_of_subset E model metFinite ?_, supportSpec⟩
  intro i hi
  obtain ⟨iIn, a, edge, nonzero⟩ := (supportSpec i).mp hi
  obtain ⟨block, c, blockEdge, cBlock, cSupport⟩ := locality i a iIn edge nonzero
  exact (metSpec i).mpr ⟨iIn, block, c, blockEdge, cBlock, cSupport⟩

/-- Replacement assembles any total, single-valued definable blockwise
coefficient rule satisfying the locality condition into a finitely
supported output vector. -/
theorem exists_finitelySupportedBlockOutput {n : ℕ} (model : Models E ZF)
    (value : Formula (n + 2)) (params : Fin n → M)
    {indices blocks support scalars zero outputSpace : M}
    (finiteSupport : Realize E ![support] finiteFormula)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (total : ∀ i, E i indices → ∃! a, Realize E (Fin.snoc (Fin.snoc params i) a) value)
    (scalarBound : ∀ i a, E i indices → Realize E (Fin.snoc (Fin.snoc params i) a) value → E a scalars)
    (locality : ∀ i a, E i indices → Realize E (Fin.snoc (Fin.snoc params i) a) value → a ≠ zero →
      ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ E c support)
    (space : ∀ f, E f outputSpace ↔ Realize E ![f, indices, scalars] (mapsTo 0 1 2) ∧
      ∃ resultSupport, Realize E ![resultSupport] finiteFormula ∧ SupportSpec E indices zero f resultSupport) :
    ∃ result, E result outputSpace ∧
      ∀ i a, EdgeSpec E result i a ↔ E i indices ∧ Realize E (Fin.snoc (Fin.snoc params i) a) value := by
  obtain ⟨result, graph, edges⟩ := exists_functionGraph E model value params indices total
  have spec (i a : M) : EdgeSpec E result i a ↔ E i indices ∧
      Realize E (Fin.snoc (Fin.snoc params i) a) value := by
    simpa using (realize_edge E ![result, i, a] 0 1 2).symm.trans (edges i a)
  have maps : Realize E ![result, indices, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![result, indices, scalars] 0 1 2).mpr
      ⟨graph, fun i a hi edge => scalarBound i a hi ((spec i a).mp edge).2⟩
  obtain ⟨resultSupport, finite, supportSpec⟩ := finiteSupport_of_blockLocal E model finiteSupport disjoint
    (fun i a hi edge nonzero => locality i a hi ((spec i a).mp edge).2 nonzero)
  exact ⟨result, (space result).mpr ⟨maps, resultSupport, finite, supportSpec⟩, spec⟩

def localOutput {n : ℕ} (value : Formula (n + 3)) : Formula (n + 3) :=
  let indices : Fin (n + 5) := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let source : Fin (n + 5) := (Fin.last (n + 1)).castSucc.castSucc.castSucc
  let result : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let i : Fin (n + 5) := (Fin.last (n + 3)).castSucc
  let a : Fin (n + 5) := Fin.last (n + 4)
  (functionOn (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc).conj
    (.all (.all ((edge result i a).iff ((Formula.mem i indices).conj
      (relation3 value (fun j => j.castSucc.castSucc.castSucc.castSucc.castSucc) source i a)))))

theorem realize_localOutput {n : ℕ} (value : Formula (n + 3)) (params : Fin n → M)
    (indices source result : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc params indices) source) result) (localOutput value) ↔
      Realize E ![result, indices] (functionOn 0 1) ∧
      ∀ i a, EdgeSpec E result i a ↔ E i indices ∧
        Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) i) a) value := by
  have env (i a : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params indices) source) result) i) a ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc.castSucc) = params := by
    funext j; simp
  simp only [localOutput, Realize, realize_functionOn, realize_edge, realize_relation3,
    Fin.snoc_castSucc, Fin.snoc_last, env]
  constructor
  · rintro ⟨graph, h⟩
    exact ⟨graph, fun i a => ⟨(h i a).1, (h i a).2⟩⟩
  · rintro ⟨graph, h⟩
    exact ⟨graph, fun i a => ⟨(h i a).mp, (h i a).mpr⟩⟩

/-- A uniformly definable local coefficient rule assembles into an internal
map between finite-support spaces. No linearity or splitting equation is
asserted without additional hypotheses. -/
theorem exists_blockLocalMap {n : ℕ} (model : Models E ZF)
    (value : Formula (n + 3)) (params : Fin n → M)
    {inputs sourceDomain indices blocks scalars zero outputSpace : M}
    (sourceSupports : ∀ source, E source inputs → ∃ support,
      Realize E ![support] finiteFormula ∧ SupportSpec E sourceDomain zero source support)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (total : ∀ source, E source inputs → ∀ i, E i indices →
      ∃! a, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) i) a) value)
    (scalarBound : ∀ source i a, E source inputs → E i indices →
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) i) a) value → E a scalars)
    (locality : ∀ source support i a, E source inputs → SupportSpec E sourceDomain zero source support →
      E i indices → Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) i) a) value → a ≠ zero →
      ∃ block c, EdgeSpec E blocks i block ∧ E c block ∧ E c support)
    (space : ∀ f, E f outputSpace ↔ Realize E ![f, indices, scalars] (mapsTo 0 1 2) ∧
      ∃ resultSupport, Realize E ![resultSupport] finiteFormula ∧ SupportSpec E indices zero f resultSupport) :
    ∃ map, Realize E ![map, inputs, outputSpace] (mapsTo 0 1 2) ∧
      ∀ source result, EdgeSpec E map source result ↔ E source inputs ∧
        Realize E ![result, indices] (functionOn 0 1) ∧
        ∀ i a, EdgeSpec E result i a ↔ E i indices ∧
          Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) i) a) value := by
  let p := localOutput value
  let env : Fin (n + 1) → M := Fin.snoc params indices
  have meaning (source result : M) : Realize E (Fin.snoc (Fin.snoc env source) result) p ↔
      Realize E ![result, indices] (functionOn 0 1) ∧
      ∀ i a, EdgeSpec E result i a ↔ E i indices ∧
        Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) i) a) value :=
    realize_localOutput E value params indices source result
  have totalMap (source : M) (hs : E source inputs) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc env source) result) p := by
    obtain ⟨support, supportFinite, supportSpec⟩ := sourceSupports source hs
    obtain ⟨result, inSpace, edgeSpec⟩ := exists_finitelySupportedBlockOutput E model value
      (Fin.snoc params source) supportFinite disjoint (total source hs)
      (fun i a hi hv => scalarBound source i a hs hi hv)
      (fun i a hi hv hn => locality source support i a hs supportSpec hi hv hn) space
    have graph := ((realize_mapsTo E ![result, indices, scalars] 0 1 2).mp ((space result).mp inSpace).1).1
    refine ⟨result, (meaning source result).mpr ⟨graph, edgeSpec⟩, ?_⟩
    intro other ho
    obtain ⟨otherGraph, otherEdges⟩ := (meaning source other).mp ho
    exact graph_eq_of_edges E model otherGraph graph fun i a => (otherEdges i a).trans (edgeSpec i a).symm
  obtain ⟨map, graph, edges⟩ := exists_functionGraph E model p env inputs totalMap
  have mapSpec (source result : M) : EdgeSpec E map source result ↔ E source inputs ∧
      Realize E ![result, indices] (functionOn 0 1) ∧
      ∀ i a, EdgeSpec E result i a ↔ E i indices ∧
        Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) i) a) value := by
    simpa using (realize_edge E ![map, source, result] 0 1 2).symm.trans
      ((edges source result).trans (and_congr_right fun _ => meaning source result))
  refine ⟨map, (realize_mapsTo E ![map, inputs, outputSpace] 0 1 2).mpr ⟨graph, ?_⟩, mapSpec⟩
  intro source result hs edge
  obtain ⟨support, finite, supportSpec⟩ := sourceSupports source hs
  have resultInfo := (mapSpec source result).mp edge
  have resultMap : Realize E ![result, indices, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![result, indices, scalars] 0 1 2).mpr
      ⟨resultInfo.2.1, fun i a hi h => scalarBound source i a hs hi ((resultInfo.2.2 i a).mp h).2⟩
  obtain ⟨rs, rsFinite, rsSpec⟩ := finiteSupport_of_blockLocal E model finite disjoint
    (fun i a hi h nz => locality source support i a hs supportSpec hi ((resultInfo.2.2 i a).mp h).2 nz)
  exact (space result).mpr ⟨resultMap, rs, rsFinite, rsSpec⟩

end OAI.PartitionConsistency.InternalBlockSupport
