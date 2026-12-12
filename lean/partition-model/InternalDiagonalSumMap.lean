import InternalDiagonalCoefficientGraph
import InternalFiniteCoefficientSum

/-! A uniform internal map summing the diagonal coefficients. -/

namespace OAI.PartitionConsistency.InternalDiagonalSumMap

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalPointwiseOperations InternalWordFold InternalWordInduction InternalFunctionSpaces InternalGroupTable InternalFiniteCoefficientSum InternalDiagonalCoefficientGraph

variable {M : Type*} (E : M → M → Prop)

def DiagonalGraph (domain f hom graph : M) : Prop :=
  Realize E ![graph, domain] (functionOn 0 1) ∧
    ∀ x y, EdgeSpec E graph x y ↔ E x domain ∧
      ∃ a g, EdgeSpec E f x a ∧ EdgeSpec E hom a g ∧ EdgeSpec E g x y

private def diagonalGraph : Formula 4 :=
  (functionOn 3 0).conj (.all (.all ((edge 3 4 5).iff
    ((Formula.mem 4 0).conj (rename ![1, 2, 4, 5] diagonalValue)))))

private theorem realize_diagonalGraph (domain f hom graph : M) :
    Realize E ![domain, f, hom, graph] diagonalGraph ↔ DiagonalGraph E domain f hom graph := by
  simp [diagonalGraph, DiagonalGraph, diagonalValue, Realize, realize_functionOn, realize_edge,
    Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]
  intro _ _
  constructor
  · intro h x y
    exact ⟨(h x y).1, fun ⟨hx, a, g, fa, ag, gy⟩ => (h x y).2 hx a g fa ag gy⟩
  · intro h x y
    exact ⟨(h x y).mp, fun hx a g fa ag gy => (h x y).mpr ⟨hx, a, g, fa, ag, gy⟩⟩

private def diagonalSum : Formula 8 :=
  .ex ((rename ![0, 1, 2, 8] diagonalGraph).conj
    (rename ![3, 4, 5, 6, 0, 8, 7] coefficientSum))

private theorem realize_diagonalSum (domain f hom w scalars add zero result : M) :
    Realize E ![domain, f, hom, w, scalars, add, zero, result] diagonalSum ↔
      ∃ graph, DiagonalGraph E domain f hom graph ∧
        CoefficientSum E w scalars add zero domain graph result := by
  have envGraph (graph : M) : Fin.snoc ![domain, f, hom, w, scalars, add, zero, result] graph ∘
      ![0, 1, 2, 8] = ![domain, f, hom, graph] := by
    funext i; fin_cases i <;> rfl
  have envSum (graph : M) : Fin.snoc ![domain, f, hom, w, scalars, add, zero, result] graph ∘
      ![3, 4, 5, 6, 0, 8, 7] = ![w, scalars, add, zero, domain, graph, result] := by
    funext i; fin_cases i <;> rfl
  simp only [diagonalSum, Realize, realize_rename, envGraph, envSum,
    realize_diagonalGraph, realize_coefficientSum]

private theorem coefficientSum_output {w scalars add zero domain graph result : M}
    (sum : CoefficientSum E w scalars add zero domain graph result) : E result scalars := by
  obtain ⟨_, _, n, enumeration, letters, code, _, _, _, _, _, _, fold⟩ := sum
  obtain ⟨length, word, trace, ⟨n', f', k, _, _, _, run⟩, _, edge⟩ := fold
  have info := (realize_mapsTo E ![trace, k, scalars] 0 1 2).mp run.2.1
  exact info.2 length result (edge_mem_domain E info.1 edge) edge

/-- Summing each internally defined diagonal produces a single internal graph.
The zero-image hypothesis ensures the sums are finite. -/
theorem exists_diagonalSumMap (model : Models E ZF)
    {domain values baseZero scalars scalarSquare add scalarZero products hom inputs w : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E scalars scalarSquare add scalarZero)
    (comm : ∀ a b ab ba, E a scalars → E b scalars →
      StepValue E add a b ab → StepValue E add b a ba → ab = ba)
    (homMap : Realize E ![hom, values, products] (mapsTo 0 1 2))
    (productMaps : ∀ g, E g products → Realize E ![g, domain, scalars] (mapsTo 0 1 2))
    (zeroImage : ∀ g x y, EdgeSpec E hom baseZero g → E x domain → EdgeSpec E g x y → y = scalarZero)
    (inputsSpec : ∀ f, E f inputs → Realize E ![f, domain, values] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain baseZero f support) :
    ∃ sumMap, Realize E ![sumMap, inputs, scalars] (mapsTo 0 1 2) ∧
      ∀ f result, EdgeSpec E sumMap f result ↔ E f inputs ∧
        ∃ graph, DiagonalGraph E domain f hom graph ∧
          CoefficientSum E w scalars add scalarZero domain graph result := by
  let φ : Formula 8 := rename ![0, 6, 1, 2, 3, 4, 5, 7] diagonalSum
  let params : Fin 6 → M := ![domain, hom, w, scalars, add, scalarZero]
  have meaning (f result : M) :
      Realize E (Fin.snoc (Fin.snoc params f) result) φ ↔
        ∃ graph, DiagonalGraph E domain f hom graph ∧
          CoefficientSum E w scalars add scalarZero domain graph result := by
    have env : (Fin.snoc (Fin.snoc params f) result) ∘ ![0, 6, 1, 2, 3, 4, 5, 7] =
        ![domain, f, hom, w, scalars, add, scalarZero, result] := by
      funext i; fin_cases i <;> rfl
    simpa only [φ, realize_rename, env] using
      (realize_diagonalSum E domain f hom w scalars add scalarZero result)
  have graphUnique (f graph other : M) (a : DiagonalGraph E domain f hom graph)
      (b : DiagonalGraph E domain f hom other) : other = graph :=
    graph_eq_of_edges E model b.1 a.1 fun x y => (b.2 x y).trans (a.2 x y).symm
  have total (f : M) (hf : E f inputs) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc params f) result) φ := by
    obtain ⟨fm, support, fs, ss⟩ := inputsSpec f hf
    obtain ⟨graph, gm, ge, dSupport, df, ds⟩ :=
      exists_finiteDiagonalGraph E model homMap productMaps zeroImage fm fs ss
    have dg : DiagonalGraph E domain f hom graph :=
      ⟨((realize_mapsTo E ![graph, domain, scalars] 0 1 2).mp gm).1, ge⟩
    obtain ⟨result, ⟨_, sum⟩, unique⟩ :=
      existsUnique_coefficientSum E model omegaSpec group comm gm df ds
    refine ⟨result, (meaning f result).mpr ⟨graph, dg, sum⟩, ?_⟩
    intro other ho
    obtain ⟨g, gspec, otherSum⟩ := (meaning f other).mp ho
    have eq := graphUnique f graph g dg gspec
    subst g
    have otherIn : E other scalars := coefficientSum_output E otherSum
    exact unique other ⟨otherIn, otherSum⟩
  obtain ⟨sumMap, graph, edges⟩ := exists_functionGraph E model φ params inputs total
  have spec (f result : M) : EdgeSpec E sumMap f result ↔ E f inputs ∧
      ∃ g, DiagonalGraph E domain f hom g ∧ CoefficientSum E w scalars add scalarZero domain g result :=
    (realize_edge E ![sumMap, f, result] 0 1 2).symm.trans
      ((edges f result).trans (and_congr_right fun _ => meaning f result))
  refine ⟨sumMap, (realize_mapsTo E ![sumMap, inputs, scalars] 0 1 2).mpr ⟨graph, ?_⟩, spec⟩
  intro f result hf edge
  obtain ⟨_, g, gspec, sum⟩ := (spec f result).mp edge
  obtain ⟨fm, support, fs, ss⟩ := inputsSpec f hf
  obtain ⟨canonical, cm, ce, cs, cf, css⟩ :=
    exists_finiteDiagonalGraph E model homMap productMaps zeroImage fm fs ss
  have eq := graphUnique f canonical g
    ⟨((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp cm).1, ce⟩ gspec
  subst g
  exact coefficientSum_output E sum

end OAI.PartitionConsistency.InternalDiagonalSumMap
