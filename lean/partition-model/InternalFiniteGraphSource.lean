import InternalFiniteGraphAncestors
import InternalFiniteRanges
import InternalSubsetLexOrder
import InternalOmegaBounds

/-! Finite directed graphs have source strongly connected components. -/

namespace OAI.PartitionConsistency.InternalFiniteGraphSource

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalFiniteSets InternalFiniteRanges InternalFiniteGraphReachability InternalFiniteGraphAncestors
open InternalOrdinalBounds InternalOmegaBounds InternalSubsetLexOrder InternalFiniteLinearOrder

variable {M : Type*} (E : M → M → Prop)

/-- Any internally finite nonempty directed graph has a source-component
vertex. No choice of a graph vertex or component is needed in the model. -/
theorem finite_graph_has_source (model : Models E ZF) {vertices edges : M}
    (finite : Realize E ![vertices] finiteFormula) (inhabited : ∃ v, E v vertices) :
    ∃ v, SourceVertex E vertices edges v := by
  obtain ⟨w, omegaSpec, n, nIn, enumeration, enumerationInj, enumerationSurj⟩ :=
    (realize_finiteFormula E vertices).mp finite
  have ordN := ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) nIn
  have enumMap := (realize_mapsTo E ![enumeration, n, vertices] 0 1 2).mp
    ((realize_injection E ![enumeration, n, vertices] 0 1 2).mp enumerationInj).1
  have enumValues := ((realize_functionOn E ![enumeration, n] 0 1).mp enumMap.1).2
  have enumOnto := (realize_surjection E ![enumeration, n, vertices] 0 1 2).mp enumerationSurj
  obtain ⟨reach, reachSpec⟩ := exists_reachGraph E model vertices edges
  obtain ⟨codes, codesOn, codesSpec⟩ := exists_ancestorCodeGraph E model vertices n enumeration reach
  have codeValues := ((realize_functionOn E ![codes, vertices] 0 1).mp codesOn).2
  obtain ⟨image, imageSpec⟩ := exists_image E model codesOn (fun _ h => h)
  have imageFinite : Realize E ![image] finiteFormula :=
    finite_image_of_finite_domain E model codesOn finite (fun code => imageSpec code)
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model n
  have imageSub (code : M) (inImage : E code image) : E code power := by
    obtain ⟨v, hv, edge⟩ := (imageSpec code).mp inImage
    exact (powerSpec code).mpr fun i hi => (((codesSpec v code).mp edge).2 i).mp hi |>.1
  obtain ⟨lex, linear, lexSpec⟩ := exists_subsetLexOrder E model ordN powerSpec
  obtain ⟨v0, v0In⟩ := inhabited
  obtain ⟨code0, code0Edge, _⟩ := codeValues v0 v0In
  have imageHas : ∃ code, E code image := ⟨code0, (imageSpec code0).mpr ⟨v0, v0In, code0Edge⟩⟩
  obtain ⟨least, ⟨leastIn, minimal⟩, _⟩ := finite_set_has_unique_least E model imageFinite imageSub linear imageHas
  obtain ⟨v, vIn, vCode⟩ := (imageSpec least).mp leastIn
  refine ⟨v, vIn, ?_⟩
  intro u uIn uv
  by_contra notVU
  obtain ⟨other, uCode, _⟩ := codeValues u uIn
  have otherIn := (imageSpec other).mpr ⟨u, uIn, uCode⟩
  have otherSubLeast (i : M) (hi : E i other) : E i least := by
    obtain ⟨inN, x, xi, xu⟩ := (((codesSpec u other).mp uCode).2 i).mp hi
    have xv := reach_trans E ((reachSpec x u).mp xu) uv
    exact (((codesSpec v least).mp vCode).2 i).mpr ⟨inN, x, xi, (reachSpec x v).mpr xv⟩
  obtain ⟨vIndex, vIndexIn, vIndexEdge⟩ := enumOnto.2 v vIn
  have indexLeast : E vIndex least := (((codesSpec v least).mp vCode).2 vIndex).mpr
    ⟨vIndexIn, v, vIndexEdge, (reachSpec v v).mpr (reach_refl E vIn)⟩
  have indexNotOther : ¬ E vIndex other := by
    intro indexOther
    obtain ⟨_, x, xEdge, xu⟩ := (((codesSpec u other).mp uCode).2 vIndex).mp indexOther
    obtain ⟨_, _, unique⟩ := enumValues vIndex vIndexIn
    have same := (unique x xEdge).trans (unique v vIndexEdge).symm
    subst x
    exact notVU ((reachSpec v u).mp xu)
  have different : other ≠ least := by
    intro same
    exact indexNotOther (same.symm ▸ indexLeast)
  have otherSub := (powerSpec other).mp (imageSub other otherIn)
  have leastSub := (powerSpec least).mp (imageSub least leastIn)
  obtain ⟨i, _, difference, before⟩ := least_disagreement E model ordN otherSub leastSub different
  have leastOnly : E i least ∧ ¬ E i other := by
    rcases difference with ⟨inOther, notLeast⟩ | h
    · exact (notLeast (otherSubLeast i inOther)).elim
    · exact h
  have lower : EdgeSpec E lex other least := (lexSpec other least (imageSub other otherIn) (imageSub least leastIn)).mpr
    ⟨i, leastOnly.1, leastOnly.2, before⟩
  rcases minimal other otherIn with equal | higher
  · exact different equal
  · exact linear.1 other (imageSub other otherIn)
      (linear.2.1 other least other (imageSub other otherIn) (imageSub least leastIn) (imageSub other otherIn) lower higher)

private def componentMember : Formula 4 :=
  (graphReach 0 1 2 3).conj (graphReach 0 1 3 2)

private theorem realize_componentMember (vertices edges center x : M) :
    Realize E (Fin.snoc ![vertices, edges, center] x) componentMember ↔
      Reach E vertices edges center x ∧ Reach E vertices edges x center := by
  simp [componentMember, Realize, realize_graphReach]

/-- The union of source components is a canonical nonempty finite block.
Each of its points lies in a finite component closed under incoming edges
from the original vertex set. -/
theorem exists_sourceBlock (model : Models E ZF) {vertices edges : M}
    (finite : Realize E ![vertices] finiteFormula) (inhabited : ∃ v, E v vertices) :
    ∃ block, Realize E ![block] finiteFormula ∧ (∃ v, E v block) ∧
      (∀ v, E v block ↔ SourceVertex E vertices edges v) ∧
      ∀ center, E center block → ∃ component,
        Realize E ![component] finiteFormula ∧
        (∀ x, E x component ↔ E x vertices ∧ Reach E vertices edges center x ∧ Reach E vertices edges x center) ∧
        E center component ∧ (∀ x, E x component → E x block) ∧
        (∀ x, E x component → Reach E vertices edges center x) ∧
        (∀ u x, E u vertices → E x component → EdgeSpec E edges u x → E u component) := by
  obtain ⟨block, blockSpec⟩ := exists_sourceVertices E model vertices edges
  have blockFinite := finite_of_subset E model finite fun x hx => ((blockSpec x).mp hx).1
  obtain ⟨v, sourceV⟩ := finite_graph_has_source E model finite inhabited
  refine ⟨block, blockFinite, ⟨v, (blockSpec v).mpr sourceV⟩, blockSpec, ?_⟩
  intro center centerIn
  have source := (blockSpec center).mp centerIn
  obtain ⟨component, componentRaw⟩ := (realize_separation E componentMember).mp
    (model _ (IsZFAxiom.separation componentMember)) ![vertices, edges, center] vertices
  have componentSpec (x : M) : E x component ↔ E x vertices ∧
      Reach E vertices edges center x ∧ Reach E vertices edges x center :=
    (componentRaw x).trans (and_congr_right fun _ => realize_componentMember E vertices edges center x)
  have centerComponent := (componentSpec center).mpr ⟨source.1, reach_refl E source.1, reach_refl E source.1⟩
  refine ⟨component, finite_of_subset E model finite (fun x hx => ((componentSpec x).mp hx).1),
    componentSpec, centerComponent, ?_, ?_, ?_⟩
  · intro x inComponent
    obtain ⟨xIn, _, xc⟩ := (componentSpec x).mp inComponent
    exact (blockSpec x).mpr (source_of_reach E source xIn xc)
  · intro x inComponent
    exact ((componentSpec x).mp inComponent).2.1
  · intro u x uIn xIn edge
    obtain ⟨xVertex, _, xc⟩ := (componentSpec x).mp xIn
    obtain ⟨uc, cu⟩ := source_predecessor E source xVertex uIn edge xc
    exact (componentSpec u).mpr ⟨uIn, cu, uc⟩

#print axioms exists_sourceBlock
#print axioms finite_graph_has_source

end OAI.PartitionConsistency.InternalFiniteGraphSource
