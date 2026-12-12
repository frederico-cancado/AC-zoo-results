import InternalLinearSpan
import InternalIndexedCombination
import InternalWordFoldLaws
import InternalBasisCoefficientGraph

/-! The one-term representation of a generating vector. -/

namespace OAI.PartitionConsistency.InternalGeneratorCombination

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws InternalZeroWordFold
open InternalGroupTable InternalFunctionVectorSpace InternalLinearBasis InternalIndexedCombination
open InternalBasisCoefficientGraph InternalBasisCoordinates InternalFunctionSpaces InternalLinearSpan

variable {M : Type*} (E : M → M → Prop)

/-- Every generator has a one-term expansion and a one-hot coefficient
graph, without choosing from the generating set. -/
theorem generator_has_oneHotCoefficients (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval generator : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors) (generatorIn : E generator generating) :
    ∃ graph, VectorCoefficientGraph E w scalars vectors generating scalarZero zero alphabet eval generator graph ∧
      Realize E ![graph, generating, scalars] (mapsTo 0 1 2) ∧
      (∀ x a, EdgeSpec E graph x a ↔ E x generating ∧
        ((x = generator ∧ a = one) ∨ (x ≠ generator ∧ a = scalarZero))) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E generating scalarZero graph support := by
  classical
  obtain ⟨empty, emptyIn, emptySpec⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.1
  obtain ⟨n, hn, succ⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 empty emptyIn
  have singleton (i : M) (hi : E i n) : i = empty := ((succ i).mp hi).resolve_left (emptySpec i)
  let constant : Formula 3 := Formula.equal 2 0
  have constantGraph (v target : M) (hv : E v target) :
      ∃ graph, Realize E ![graph, n, target] (mapsTo 0 1 2) ∧
        ∀ i a, EdgeSpec E graph i a ↔ E i n ∧ a = v := by
    obtain ⟨graph, on, edges⟩ := exists_functionGraph E model constant ![v] n (by
      intro i _
      exact ⟨v, rfl, fun a h => h⟩)
    have spec (i a : M) : EdgeSpec E graph i a ↔ E i n ∧ a = v := by
      have meaning : Realize E (Fin.snoc (Fin.snoc ![v] i) a) constant ↔ a = v := by rfl
      exact (realize_edge E ![graph, i, a] 0 1 2).symm.trans
        ((edges i a).trans (and_congr_right fun _ => meaning))
    refine ⟨graph, (realize_mapsTo E ![graph, n, target] 0 1 2).mpr ⟨on, ?_⟩, spec⟩
    intro i a _ edge
    exact ((spec i a).mp edge).2.symm ▸ hv
  obtain ⟨coefficients, coeffMap, coeffValues⟩ := constantGraph one scalars field.scalarLaws.oneIn
  obtain ⟨tags, tagMap, tagValues⟩ := constantGraph generator generating generatorIn
  have tagInj : Realize E ![tags, n, generating] (injection 0 1 2) := by
    refine (realize_injection E ![tags, n, generating] 0 1 2).mpr ⟨tagMap, ?_⟩
    intro i j a hi hj _ _
    exact (singleton i hi).trans (singleton j hj).symm
  obtain ⟨code, word, combination, pair, wordMap, wordEdges⟩ :=
    exists_indexedCombination E model hn setup.1 generatingSub tagInj coeffMap
  obtain ⟨before, beforeWord, letter, beforePair, beforeMap, letterIn, append⟩ :=
    decompose_successor_word E model succ pair wordMap
  have beforeCode : Realize E ![w, alphabet, before] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, before] 0 1 2).mpr ⟨empty, emptyIn, beforeWord, beforeMap, beforePair⟩
  have codeSpec : Realize E ![w, alphabet, code] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, code] 0 1 2).mpr ⟨n, hn, word, wordMap, pair⟩
  obtain ⟨beforeValue, ⟨_, beforeFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 beforeCode
  obtain ⟨result, ⟨resultIn, resultFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 codeSpec
  have beforeFold' : WordFold E w alphabet eval vectors zero before beforeValue :=
    (realize_wordFold E ![w, alphabet, eval, vectors, zero, before, beforeValue] 0 1 2 3 4 5 6).mp beforeFold
  have resultFold' : WordFold E w alphabet eval vectors zero code result :=
    (realize_wordFold E ![w, alphabet, eval, vectors, zero, code, result] 0 1 2 3 4 5 6).mp resultFold
  have beforeEq := wordFold_empty_value E emptySpec beforePair beforeFold'
  subst beforeValue
  have appendInfo := (realize_wordAppend E ![before, letter, code] 0 1 2).mp append
  obtain ⟨k, f, k', g, beforePair', succ', pair', _, appendEdges⟩ := appendInfo
  obtain ⟨ek, ef⟩ := orderedPair_injective E pair' pair
  subst k'
  subst g
  obtain ⟨ek', ef'⟩ := orderedPair_injective E beforePair' beforePair
  subst k
  subst f
  have letterEdge := (appendEdges empty letter).mpr (.inr ⟨rfl, rfl⟩)
  obtain ⟨_, a, v, ca, tv, letterPair⟩ := (wordEdges empty letter).mp letterEdge
  have ea := ((coeffValues empty a).mp ca).2
  have ev := ((tagValues empty v).mp tv).2
  subst a
  subst v
  have step := wordFold_append_value E model omegaSpec setup.2.1 setup.2.2.1 space.additiveGroup.1 append beforeFold' resultFold'
  obtain ⟨_, _, a, v, scaled, letterPair', scaledStep, sumStep⟩ := (setup.2.2.2 zero letter result).mp step
  obtain ⟨ea, ev⟩ := orderedPair_injective E letterPair' letterPair
  subst a
  subst v
  have scaledEq := space.actionUnit generator scaled (generatingSub generator generatorIn) scaledStep
  subst scaled
  have cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, vectors, vectors] 0 1 2).mpr
      ((realize_cartesian E ![square, vectors] 0 1 1).mp space.additiveGroup.2.1)
  obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart space.additiveGroup.2.2.1
    space.additiveGroup.1 (generatingSub generator generatorIn)
  have resultEq := (unique result ⟨resultIn, sumStep⟩).trans
    (unique generator ⟨generatingSub generator generatorIn, (space.additiveGroup.2.2.2.2.1 generator (generatingSub generator generatorIn)).1⟩).symm
  subst result
  obtain ⟨graph, graphMap, finite, assignment⟩ :=
    exists_coefficientAssignment E model omegaSpec hn field.scalarLaws.addGroup.1 tagInj coeffMap
  have graphSpec : InternalCombinationCodeUnique.CombinationGraph E w scalars generating scalarZero alphabet code graph :=
    ⟨coefficients, n, tags, word, hn, coeffMap, tagInj, wordMap, pair, by
      intro i hi
      obtain ⟨l, edge, _⟩ := ((realize_functionOn E ![word, n] 0 1).mp
        ((realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap).1).2 i hi
      obtain ⟨_, a, v, ca, tv, lp⟩ := (wordEdges i l).mp edge
      exact ⟨a, v, l, ca, tv, edge, lp⟩, assignment⟩
  have values (x a : M) : EdgeSpec E graph x a ↔ E x generating ∧
      ((x = generator ∧ a = one) ∨ (x ≠ generator ∧ a = scalarZero)) := by
    rw [assignment.2 x a]
    constructor
    · rintro ⟨hx, (⟨i, tag, coefficient⟩ | ⟨absent, eq⟩)⟩
      · exact ⟨hx, .inl ⟨((tagValues i x).mp tag).2, ((coeffValues i a).mp coefficient).2⟩⟩
      · refine ⟨hx, .inr ⟨?_, eq⟩⟩
        intro same
        subst x
        have emptyInN : E empty n := (succ empty).mpr (.inr rfl)
        exact absent ⟨empty, (tagValues empty generator).mpr ⟨emptyInN, rfl⟩⟩
    · rintro ⟨hx, (⟨eqX, eqA⟩ | ⟨ne, eqA⟩)⟩
      · subst x
        subst a
        have emptyInN : E empty n := (succ empty).mpr (.inr rfl)
        exact ⟨hx, .inl ⟨empty, (tagValues empty generator).mpr ⟨emptyInN, rfl⟩,
          (coeffValues empty one).mpr ⟨emptyInN, rfl⟩⟩⟩
      · exact ⟨hx, .inr ⟨fun ⟨i, tag⟩ => ne ((tagValues i x).mp tag).2, eqA⟩⟩
  exact ⟨graph, ⟨code, graphSpec, resultFold'⟩, graphMap, values, finite⟩

#print axioms generator_has_oneHotCoefficients

end OAI.PartitionConsistency.InternalGeneratorCombination
