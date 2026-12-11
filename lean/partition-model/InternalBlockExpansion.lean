import InternalFiniteFamilyUnion
import InternalBlockSupport

/-! Expansion of finitely supported coefficients along disjoint finite blocks. -/

namespace OAI.PartitionConsistency.InternalBlockExpansion

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteRanges InternalFiniteFamilyUnion InternalSetOperations
open InternalVectorSupports InternalFunctionSpaces InternalBlockSupport InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

def BlockOwner (indices blocks point : M) : Prop :=
  ∃ i block, E i indices ∧ EdgeSpec E blocks i block ∧ E point block

def blockOwner {n : ℕ} (indices blocks point : Fin n) : Formula n :=
  rename ![indices, blocks, point] (.ex (.ex ((mem 3 0).conj
    ((edge 1 3 4).conj (mem 2 4)))) : Formula 3)

theorem realize_blockOwner {n : ℕ} (v : Fin n → M) (indices blocks point : Fin n) :
    Realize E v (blockOwner indices blocks point) ↔ BlockOwner E (v indices) (v blocks) (v point) := by
  simp [blockOwner, BlockOwner, Realize, realize_edge, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def expansionValue : Formula 6 :=
  (.ex (.ex ((mem 6 0).conj ((edge 1 6 7).conj ((mem 4 7).conj (edge 3 6 5))))) : Formula 6).disj
    (((blockOwner 0 1 4).neg).conj (Formula.equal 5 2))

theorem realize_expansionValue (indices blocks zero source point value : M) :
    Realize E (Fin.snoc (Fin.snoc ![indices, blocks, zero, source] point) value) expansionValue ↔
      (∃ i block, E i indices ∧ EdgeSpec E blocks i block ∧ E point block ∧ EdgeSpec E source i value) ∨
      (¬ BlockOwner E indices blocks point ∧ value = zero) := by
  simp [expansionValue, Realize, realize_edge, realize_blockOwner, Fin.snoc, Fin.castPred, Fin.castLT]

def Expansion (indices blocks zero source domain result : M) : Prop :=
  Realize E ![result, domain] (functionOn 0 1) ∧
  ∀ point value, EdgeSpec E result point value ↔ E point domain ∧
    ((∃ i block, E i indices ∧ EdgeSpec E blocks i block ∧ E point block ∧ EdgeSpec E source i value) ∨
      (¬ BlockOwner E indices blocks point ∧ value = zero))

/-- Expand a coefficient function along a disjoint block family. -/
theorem exists_blockExpansion (model : Models E ZF)
    {indices blocks domain scalars zero source : M}
    (zeroIn : E zero scalars)
    (sourceMap : Realize E ![source, indices, scalars] (mapsTo 0 1 2))
    (disjoint : ∀ i j bi bj c, E i indices → E j indices → EdgeSpec E blocks i bi →
      EdgeSpec E blocks j bj → E c bi → E c bj → i = j) :
    ∃ result, Realize E ![result, domain, scalars] (mapsTo 0 1 2) ∧
      Expansion E indices blocks zero source domain result := by
  classical
  have sourceInfo := (realize_mapsTo E ![source, indices, scalars] 0 1 2).mp sourceMap
  have sourceValues := ((realize_functionOn E ![source, indices] 0 1).mp sourceInfo.1).2
  have total (point : M) (_ : E point domain) : ∃! value,
      Realize E (Fin.snoc (Fin.snoc ![indices, blocks, zero, source] point) value) expansionValue := by
    by_cases owns : BlockOwner E indices blocks point
    · obtain ⟨i, block, hi, hedge, hp⟩ := owns
      obtain ⟨a, ha, unique⟩ := sourceValues i hi
      refine ⟨a, (realize_expansionValue E indices blocks zero source point a).mpr (.inl ⟨i, block, hi, hedge, hp, ha⟩), ?_⟩
      intro b hb
      rcases (realize_expansionValue E indices blocks zero source point b).mp hb with ⟨j, other, hj, edge, hpoint, hb⟩ | ⟨none, _⟩
      · have same := disjoint j i other block point hj hi edge hedge hpoint hp
        subst j
        exact unique b hb
      · exact (none ⟨i, block, hi, hedge, hp⟩).elim
    · refine ⟨zero, (realize_expansionValue E indices blocks zero source point zero).mpr (.inr ⟨owns, rfl⟩), ?_⟩
      intro b hb
      rcases (realize_expansionValue E indices blocks zero source point b).mp hb with ⟨i, block, hi, edge, hp, _⟩ | ⟨_, eq⟩
      · exact (owns ⟨i, block, hi, edge, hp⟩).elim
      · exact eq
  obtain ⟨result, graph, edges⟩ := exists_functionGraph E model expansionValue ![indices, blocks, zero, source] domain total
  have spec (point value : M) : EdgeSpec E result point value ↔ E point domain ∧
      ((∃ i block, E i indices ∧ EdgeSpec E blocks i block ∧ E point block ∧ EdgeSpec E source i value) ∨
      (¬ BlockOwner E indices blocks point ∧ value = zero)) := by
    simpa using (realize_edge E ![result, point, value] 0 1 2).symm.trans
      ((edges point value).trans (and_congr_right fun _ => realize_expansionValue E indices blocks zero source point value))
  have maps : Realize E ![result, domain, scalars] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![result, domain, scalars] 0 1 2).mpr ⟨graph, ?_⟩
    intro point value _ edge
    rcases ((spec point value).mp edge).2 with ⟨i, _, hi, _, _, coeff⟩ | ⟨_, eq⟩
    · exact sourceInfo.2 i value hi coeff
    · exact eq.symm ▸ zeroIn
  exact ⟨result, maps, graph, spec⟩

/-- Expanding a finitely supported coefficient graph over finite blocks has
finite support. -/
theorem finiteSupport_of_expansion (model : Models E ZF)
    {indices blocks domain zero source result support : M}
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (supportFinite : Realize E ![support] finiteFormula)
    (sourceSupport : SupportSpec E indices zero source support)
    (expansion : Expansion E indices blocks zero source domain result) :
    ∃ outputSupport, Realize E ![outputSupport] finiteFormula ∧ SupportSpec E domain zero result outputSupport := by
  have sub : ∀ i, E i support → E i indices := fun i hi => ((sourceSupport i).mp hi).1
  obtain ⟨restricted, restrictedGraph, restrictedEdges⟩ := exists_graphRestriction E model blocksGraph sub
  obtain ⟨range, rangeSpec⟩ := exists_image E model restrictedGraph (fun _ h => h)
  obtain ⟨union, unionSpec⟩ := exists_union E model range
  have unionMeaning (x : M) : E x union ↔ ∃ i block,
      E i support ∧ EdgeSpec E restricted i block ∧ E x block := by
    rw [unionSpec x]
    constructor
    · rintro ⟨block, hb, hx⟩
      obtain ⟨i, hi, edge⟩ := (rangeSpec block).mp hb
      exact ⟨i, block, hi, edge, hx⟩
    · rintro ⟨i, block, hi, edge, hx⟩
      exact ⟨block, (rangeSpec block).mpr ⟨i, hi, edge⟩, hx⟩
  have unionFinite : Realize E ![union] finiteFormula :=
    finite_union_of_finite_family E model supportFinite restrictedGraph
      (fun i block hi edge => blocksFinite i block (sub i hi) ((restrictedEdges i block).mp edge).2) unionMeaning
  obtain ⟨outputSupport, outputSpec⟩ := exists_vectorSupport E model result zero domain
  refine ⟨outputSupport, finite_of_subset E model unionFinite ?_, outputSpec⟩
  intro point hp
  obtain ⟨_, value, edge, nonzero⟩ := (outputSpec point).mp hp
  rcases ((expansion.2 point value).mp edge).2 with ⟨i, block, hi, blockEdge, pointIn, coeff⟩ | ⟨_, eq⟩
  · have iSupport : E i support := (sourceSupport i).mpr ⟨hi, value, coeff, nonzero⟩
    exact (unionMeaning point).mpr ⟨i, block, iSupport, (restrictedEdges i block).mpr ⟨iSupport, blockEdge⟩, pointIn⟩
  · exact (nonzero eq).elim

set_option maxHeartbeats 200000 in
/-- Replacement assembles expansion into one internal map between the two
finitely supported function spaces. -/
theorem exists_blockExpansionMap (model : Models E ZF)
    {indices blocks domain scalars zero inputs outputs : M}
    (zeroIn : E zero scalars)
    (blocksGraph : Realize E ![blocks, indices] (functionOn 0 1))
    (blocksFinite : ∀ i block, E i indices → EdgeSpec E blocks i block → Realize E ![block] finiteFormula)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices → EdgeSpec E blocks i bi →
      EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (inputSpace : ∀ f, E f inputs ↔ Realize E ![f, indices, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E indices zero f support)
    (outputSpace : ∀ f, E f outputs ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) :
    ∃ map, Realize E ![map, inputs, outputs] (mapsTo 0 1 2) ∧
      ∀ source result, EdgeSpec E map source result ↔ E source inputs ∧ Expansion E indices blocks zero source domain result := by
  let params : Fin 3 → M := ![indices, blocks, zero]
  let p : Formula 6 := localOutput expansionValue
  let env : Fin 4 → M := Fin.snoc params domain
  have meaning (source result : M) : Realize E (Fin.snoc (Fin.snoc env source) result) p ↔
      Expansion E indices blocks zero source domain result := by
    have envEq (point value : M) : (Fin.snoc (Fin.snoc (Fin.snoc params source) point) value : Fin 6 → M) =
        (Fin.snoc (Fin.snoc (![indices, blocks, zero, source] : Fin 4 → M) point) value : Fin 6 → M) := by
      funext j
      fin_cases j <;> rfl
    have h := realize_localOutput E expansionValue params domain source result
    rw [h]
    change (Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ point value, EdgeSpec E result point value ↔ E point domain ∧
        Realize E (Fin.snoc (Fin.snoc (Fin.snoc params source) point) value) expansionValue) ↔ _
    simp only [Expansion, envEq, realize_expansionValue]

  have total (source : M) (hs : E source inputs) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc env source) result) p := by
    have info := (inputSpace source).mp hs
    obtain ⟨result, _, expansion⟩ := exists_blockExpansion E model zeroIn info.1 disjoint
    refine ⟨result, (meaning source result).mpr expansion, ?_⟩
    intro other ho
    have otherSpec := (meaning source other).mp ho
    exact graph_eq_of_edges E model otherSpec.1 expansion.1 fun point value =>
      (otherSpec.2 point value).trans (expansion.2 point value).symm
  obtain ⟨map, graph, edges⟩ := exists_functionGraph E (n := 4) model p env inputs total
  have mapSpec (source result : M) : EdgeSpec E map source result ↔
      E source inputs ∧ Expansion E indices blocks zero source domain result := by
    simpa using (realize_edge E ![map, source, result] 0 1 2).symm.trans
      ((edges source result).trans (and_congr_right fun _ => meaning source result))
  refine ⟨map, (realize_mapsTo E ![map, inputs, outputs] 0 1 2).mpr ⟨graph, ?_⟩, mapSpec⟩
  intro source result hs edge
  have info := (inputSpace source).mp hs
  have expansion := ((mapSpec source result).mp edge).2
  obtain ⟨canonical, canonicalMaps, canonicalSpec⟩ := exists_blockExpansion E model zeroIn info.1 disjoint
  have same : result = canonical := graph_eq_of_edges E model expansion.1 canonicalSpec.1
    (fun point value => (expansion.2 point value).trans (canonicalSpec.2 point value).symm)
  obtain ⟨support, supportFinite, supportSpec⟩ := info.2
  obtain ⟨outputSupport, outputFinite, outputSpec⟩ :=
    finiteSupport_of_expansion E model blocksGraph blocksFinite supportFinite supportSpec expansion
  exact (outputSpace result).mpr ⟨same.symm ▸ canonicalMaps, outputSupport, outputFinite, outputSpec⟩

#print axioms exists_blockExpansionMap

#print axioms finiteSupport_of_expansion

end OAI.PartitionConsistency.InternalBlockExpansion
