import InternalFiberCoefficientSum
import InternalPointwiseOperations
import InternalWordInduction

/-! Uniformly sum the coefficients on every fiber. -/

namespace OAI.PartitionConsistency.InternalFiberSumGraph

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalWordInduction InternalGroupTable InternalFunctionSpaces InternalPointwiseOperations
open InternalFiniteCoefficientSum InternalFiberCoefficientSum

variable {M : Type*} (E : M → M → Prop)

def FiberMaskSpec (domain projection zero vector index masked : M) : Prop :=
  Realize E ![masked, domain] (functionOn 0 1) ∧
  ∀ x y, EdgeSpec E masked x y ↔ E x domain ∧
    ((EdgeSpec E projection x index ∧ EdgeSpec E vector x y) ∨
      (¬ EdgeSpec E projection x index ∧ y = zero))

private def fiberMask : Formula 6 :=
  (functionOn 5 0).conj (.all (.all ((edge 5 6 7).iff ((Formula.mem 6 0).conj
    (((edge 1 6 4).conj (edge 3 6 7)).disj (((edge 1 6 4).neg).conj (Formula.equal 7 2)))))))

private theorem realize_fiberMask (domain projection zero vector index masked : M) :
    Realize E ![domain, projection, zero, vector, index, masked] fiberMask ↔
      FiberMaskSpec E domain projection zero vector index masked := by
  simp [fiberMask, FiberMaskSpec, Realize, realize_functionOn, realize_edge,
    Fin.snoc, Fin.castLT, Fin.castPred]
  intro _ _
  constructor
  · intro h x y
    exact ⟨(h x y).1, fun ⟨hx, hy⟩ => (h x y).2 hx hy⟩
  · intro h x y
    exact ⟨(h x y).mp, fun hx hy => (h x y).mpr ⟨hx, hy⟩⟩

private def fiberSum : Formula 9 :=
  .ex ((rename ![0, 1, 2, 3, 7, 9] fiberMask).conj
    (rename ![4, 5, 6, 2, 0, 9, 8] coefficientSum))

private theorem realize_fiberSum (domain projection zero vector w scalars add index result : M) :
    Realize E ![domain, projection, zero, vector, w, scalars, add, index, result] fiberSum ↔
      ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
        CoefficientSum E w scalars add zero domain masked result := by
  have envMask (masked : M) : Fin.snoc ![domain, projection, zero, vector, w, scalars, add, index, result] masked ∘
      ![0, 1, 2, 3, 7, 9] = ![domain, projection, zero, vector, index, masked] := by
    funext i; fin_cases i <;> rfl
  have envSum (masked : M) : Fin.snoc ![domain, projection, zero, vector, w, scalars, add, index, result] masked ∘
      ![4, 5, 6, 2, 0, 9, 8] = ![w, scalars, add, zero, domain, masked, result] := by
    funext i; fin_cases i <;> rfl
  simp only [fiberSum, Realize, realize_rename, envMask, envSum, realize_fiberMask, realize_coefficientSum]

private theorem sum_output {w scalars add zero domain graph result : M}
    (sum : CoefficientSum E w scalars add zero domain graph result) : E result scalars := by
  obtain ⟨_, _, n, enumeration, letters, code, _, _, _, _, _, _, fold⟩ := sum
  obtain ⟨length, word, trace, ⟨n', f', k, _, _, _, run⟩, _, edge⟩ := fold
  have info := (realize_mapsTo E ![trace, k, scalars] 0 1 2).mp run.2.1
  exact info.2 length result (edge_mem_domain E info.1 edge) edge

/-- One internal scalar-valued function records the finite coefficient sum
on each fiber of the given graph. -/
theorem exists_fiberSumGraph (model : Models E ZF)
    {w domain codomain projection scalars square add zero finiteSpace vector : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars square add zero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (finiteSpec : ∀ f, E f finiteSpace ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support)
    (vectorIn : E vector finiteSpace) :
    ∃ result, Realize E ![result, codomain, scalars] (mapsTo 0 1 2) ∧
      ∀ index value, EdgeSpec E result index value ↔ E index codomain ∧
        ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
          CoefficientSum E w scalars add zero domain masked value := by
  let φ : Formula 9 := fiberSum
  let params : Fin 7 → M := ![domain, projection, zero, vector, w, scalars, add]
  have meaning (index value : M) :
      Realize E (Fin.snoc (Fin.snoc params index) value) φ ↔
        ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
          CoefficientSum E w scalars add zero domain masked value := by
    have env : Fin.snoc (Fin.snoc params index) value =
        ![domain, projection, zero, vector, w, scalars, add, index, value] := by
      funext i; fin_cases i <;> rfl
    rw [env]
    exact realize_fiberSum E domain projection zero vector w scalars add index value
  have maskUnique (index a b : M) (ha : FiberMaskSpec E domain projection zero vector index a)
      (hb : FiberMaskSpec E domain projection zero vector index b) : b = a :=
    graph_eq_of_edges E model hb.1 ha.1 fun x y => (hb.2 x y).trans (ha.2 x y).symm
  have total (index : M) (_ : E index codomain) :
      ∃! value, Realize E (Fin.snoc (Fin.snoc params index) value) φ := by
    obtain ⟨masked, result, maskedIn, resultIn, edges, sum⟩ :=
      exists_fiberCoefficientSum E model omegaSpec group comm finiteSpec vectorIn (index := index)
    obtain ⟨maps, support, fs, ss⟩ := (finiteSpec masked).mp maskedIn
    have mspec : FiberMaskSpec E domain projection zero vector index masked :=
      ⟨((realize_mapsTo E ![masked, domain, scalars] 0 1 2).mp maps).1, edges⟩
    obtain ⟨_, _, unique⟩ := existsUnique_coefficientSum E model omegaSpec group comm maps fs ss
    refine ⟨result, (meaning index result).mpr ⟨masked, mspec, sum⟩, ?_⟩
    intro other ho
    obtain ⟨otherMask, otherSpec, otherSum⟩ := (meaning index other).mp ho
    have eq := maskUnique index masked otherMask mspec otherSpec
    subst otherMask
    exact (unique other ⟨sum_output E otherSum, otherSum⟩).trans (unique result ⟨resultIn, sum⟩).symm
  obtain ⟨result, graph, edges⟩ := exists_functionGraph E model φ params codomain total
  have spec (index value : M) : EdgeSpec E result index value ↔ E index codomain ∧
      ∃ masked, FiberMaskSpec E domain projection zero vector index masked ∧
        CoefficientSum E w scalars add zero domain masked value :=
    (realize_edge E ![result, index, value] 0 1 2).symm.trans
      ((edges index value).trans (and_congr_right fun _ => meaning index value))
  refine ⟨result, (realize_mapsTo E ![result, codomain, scalars] 0 1 2).mpr ⟨graph, ?_⟩, spec⟩
  intro index value _ edge
  obtain ⟨_, _, _, sum⟩ := (spec index value).mp edge
  exact sum_output E sum

end OAI.PartitionConsistency.InternalFiberSumGraph
