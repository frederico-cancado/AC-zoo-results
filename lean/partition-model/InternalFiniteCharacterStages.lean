import InternalFinitePowerGraph
import InternalFiniteFamilyUnion

/-! Finite unions of finite character sets at each reachability stage. -/

namespace OAI.PartitionConsistency.InternalFiniteCharacterStages

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordInduction InternalFiniteSets InternalFiniteFamilyUnion

variable {M : Type*} (E : M → M → Prop)

private def stageValue : Formula 4 :=
  .ex ((edge 0 2 4).conj (.all ((Formula.mem 5 3).iff
    (.ex (.ex ((Formula.mem 6 4).conj ((edge 1 6 7).conj (Formula.mem 5 7))))))))

private theorem realize_stageValue (families characters input result : M) :
    Realize E (Fin.snoc (Fin.snoc ![families, characters] input) result) stageValue ↔
      ∃ family, EdgeSpec E families input family ∧ ∀ x, E x result ↔
        ∃ d values, E d family ∧ EdgeSpec E characters d values ∧ E x values := by
  simp [stageValue, Realize, realize_edge, iff_def]

/-- If a finite family of coordinate subsets and a finite character set for
each subset are supplied internally, their union is a finite internal stage. -/
theorem exists_finiteCharacterStages (model : Models E ZF)
    {inputs families subsetDomain characters : M}
    (familiesOn : Realize E ![families, inputs] (functionOn 0 1))
    (familyFinite : ∀ i f, EdgeSpec E families i f → Realize E ![f] finiteFormula)
    (familySub : ∀ i f d, EdgeSpec E families i f → E d f → E d subsetDomain)
    (charactersOn : Realize E ![characters, subsetDomain] (functionOn 0 1))
    (characterFinite : ∀ d values, EdgeSpec E characters d values → Realize E ![values] finiteFormula) :
    ∃ stages, Realize E ![stages, inputs] (functionOn 0 1) ∧
      (∀ i stage, EdgeSpec E stages i stage ↔ E i inputs ∧ ∃ family,
        EdgeSpec E families i family ∧ ∀ x, E x stage ↔
          ∃ d values, E d family ∧ EdgeSpec E characters d values ∧ E x values) ∧
      ∀ i stage, EdgeSpec E stages i stage → Realize E ![stage] finiteFormula := by
  have stageExists (i family : M) (edge : EdgeSpec E families i family) :
      ∃ stage, Realize E ![stage] finiteFormula ∧ ∀ x, E x stage ↔
        ∃ d values, E d family ∧ EdgeSpec E characters d values ∧ E x values := by
    have sub (d : M) (hd : E d family) : E d subsetDomain := familySub i family d edge hd
    obtain ⟨restricted, restrictedOn, restriction⟩ := exists_graphRestriction E model charactersOn sub
    obtain ⟨range, rangeSpec⟩ := exists_image E model restrictedOn (fun _ h => h)
    obtain ⟨stage, stageSpec⟩ := exists_union E model range
    have stageEdges (x : M) : E x stage ↔ ∃ d values, E d family ∧ EdgeSpec E characters d values ∧ E x values := by
      rw [stageSpec x]
      constructor
      · rintro ⟨values, inRange, hx⟩
        obtain ⟨d, hd, ed⟩ := (rangeSpec values).mp inRange
        exact ⟨d, values, hd, ((restriction d values).mp ed).2, hx⟩
      · rintro ⟨d, values, hd, ed, hx⟩
        exact ⟨values, (rangeSpec values).mpr ⟨d, hd, (restriction d values).mpr ⟨hd, ed⟩⟩, hx⟩
    have unionMeaning (x : M) : E x stage ↔ ∃ d values, E d family ∧ EdgeSpec E restricted d values ∧ E x values := by
      rw [stageSpec x]
      constructor
      · rintro ⟨values, inRange, hx⟩
        obtain ⟨d, hd, ed⟩ := (rangeSpec values).mp inRange
        exact ⟨d, values, hd, ed, hx⟩
      · rintro ⟨d, values, hd, ed, hx⟩
        exact ⟨values, (rangeSpec values).mpr ⟨d, hd, ed⟩, hx⟩
    have finite := finite_union_of_finite_family E model (familyFinite i family edge) restrictedOn
      (fun d values _ ed => characterFinite d values ((restriction d values).mp ed).2) unionMeaning
    exact ⟨stage, finite, stageEdges⟩
  have total (i : M) (hi : E i inputs) : ∃! stage,
      Realize E (Fin.snoc (Fin.snoc ![families, characters] i) stage) stageValue := by
    obtain ⟨family, familyEdge, uniqueFamily⟩ := ((realize_functionOn E ![families, inputs] 0 1).mp familiesOn).2 i hi
    obtain ⟨stage, _, stageEdges⟩ := stageExists i family familyEdge
    refine ⟨stage, (realize_stageValue E families characters i stage).mpr ⟨family, familyEdge, stageEdges⟩, ?_⟩
    intro other h
    obtain ⟨family', familyEdge', otherEdges⟩ := (realize_stageValue E families characters i other).mp h
    have same := uniqueFamily family' familyEdge'
    subst family'
    exact model_extensionality E model fun x => (otherEdges x).trans (stageEdges x).symm
  obtain ⟨stages, stagesOn, edgesRaw⟩ := exists_functionGraph E model stageValue ![families, characters] inputs total
  have edges (i stage : M) : EdgeSpec E stages i stage ↔ E i inputs ∧ ∃ family,
      EdgeSpec E families i family ∧ ∀ x, E x stage ↔
        ∃ d values, E d family ∧ EdgeSpec E characters d values ∧ E x values :=
    (realize_edge E ![stages, i, stage] 0 1 2).symm.trans
      ((edgesRaw i stage).trans (and_congr_right fun _ => realize_stageValue E families characters i stage))
  refine ⟨stages, stagesOn, edges, ?_⟩
  intro i stage edge
  obtain ⟨_, family, familyEdge, stageEdges⟩ := (edges i stage).mp edge
  obtain ⟨other, finite, otherEdges⟩ := stageExists i family familyEdge
  have same := model_extensionality E model fun x => (stageEdges x).trans (otherEdges x).symm
  exact same.symm ▸ finite

#print axioms exists_finiteCharacterStages

end OAI.PartitionConsistency.InternalFiniteCharacterStages
