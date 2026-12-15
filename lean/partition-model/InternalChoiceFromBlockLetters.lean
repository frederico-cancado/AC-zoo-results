import InternalFirstBlockGenerator

/-! Choice from a family of words that each contain a letter from its block. -/
namespace OAI.PartitionConsistency.InternalChoiceFromBlockLetters

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalOrdinalOrder InternalOrdinalBounds InternalOmegaBounds InternalFirstBlockGenerator InternalFullChoiceGraphs

variable {M : Type*} (E : M → M → Prop)

private def firstFromCode : Formula 3 :=
  .ex (.ex (.ex ((edge 0 1 3).conj ((orderedPair 3 4 5).conj
    (rename ![5, 1, 4, 2] firstBlockGenerator)))))

private theorem realize_firstFromCode (codes block generator : M) :
    Realize E (Fin.snoc (Fin.snoc ![codes] block) generator) firstFromCode ↔
      ∃ code length word, EdgeSpec E codes block code ∧ OrderedPairSpec E code length word ∧
        Realize E (Fin.snoc (Fin.snoc ![word, block] length) generator) firstBlockGenerator := by
  have env (code length word : M) :
      ![codes, block, generator, code, length, word] ∘ ![5, 1, 4, 2] =
        Fin.snoc (Fin.snoc ![word, block] length) generator := by
    funext i
    fin_cases i <;> rfl
  simp [firstFromCode, Realize, realize_edge, realize_orderedPair, realize_rename, env]

/-- A uniform family of internally finite signed words, each containing a
letter whose generator belongs to the corresponding block, yields a choice
graph. It chooses the generator at the first such position. -/
theorem exists_choiceGraph_of_blockLetters (model : Models E ZF)
    {w alphabet blocks codes : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (codesOn : Realize E ![codes, blocks] (functionOn 0 1))
    (codeSpec : ∀ block code, E block blocks → EdgeSpec E codes block code →
      Realize E ![w, alphabet, code] (wordCode 0 1 2))
    (hit : ∀ block code length word, E block blocks → EdgeSpec E codes block code →
      OrderedPairSpec E code length word → ∃ i, E i length ∧ ∃ generator letter sign,
        EdgeSpec E word i letter ∧ OrderedPairSpec E letter sign generator ∧ E generator block) :
    ∃ choice, Realize E ![choice, blocks] (choiceOn 0 1) := by
  have total (block : M) (blockIn : E block blocks) : ∃! generator,
      Realize E (Fin.snoc (Fin.snoc ![codes] block) generator) firstFromCode := by
    obtain ⟨code, codeEdge, uniqueCode⟩ := ((realize_functionOn E ![codes, blocks] 0 1).mp codesOn).2 block blockIn
    obtain ⟨length, lengthIn, word, maps, pair⟩ :=
      (realize_wordCode E ![w, alphabet, code] 0 1 2).mp (codeSpec block code blockIn codeEdge)
    have wordOn := ((realize_mapsTo E ![word, length, alphabet] 0 1 2).mp maps).1
    have lengthOrd := ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) lengthIn
    obtain ⟨generator, generatorSpec, unique⟩ := existsUnique_firstBlockGenerator E model wordOn lengthOrd
      (fun _ hi => hi) (hit block code length word blockIn codeEdge pair)
    refine ⟨generator, (realize_firstFromCode E codes block generator).mpr ⟨code, length, word, codeEdge, pair, generatorSpec⟩, ?_⟩
    intro other otherSpec
    obtain ⟨otherCode, otherLength, otherWord, otherEdge, otherPair, otherGenerator⟩ :=
      (realize_firstFromCode E codes block other).mp otherSpec
    have sameCode := (uniqueCode otherCode otherEdge).trans (uniqueCode code codeEdge).symm
    subst otherCode
    obtain ⟨sameLength, sameWord⟩ := orderedPair_injective E otherPair pair
    subst otherLength
    subst otherWord
    exact unique other otherGenerator
  obtain ⟨choice, choiceOn, edges⟩ := exists_functionGraph E model firstFromCode ![codes] blocks total
  have spec (block generator : M) : EdgeSpec E choice block generator ↔ E block blocks ∧
      Realize E (Fin.snoc (Fin.snoc ![codes] block) generator) firstFromCode :=
    (realize_edge E ![choice, block, generator] 0 1 2).symm.trans (edges block generator)
  apply Exists.intro choice
  apply (realize_choiceOn_model E ![choice, blocks] 0 1).mpr
  refine ⟨choiceOn, ?_⟩
  intro block blockIn
  obtain ⟨generator, edge, _⟩ := ((realize_functionOn E ![choice, blocks] 0 1).mp choiceOn).2 block blockIn
  obtain ⟨_, _, word, _, _, first⟩ := (realize_firstFromCode E codes block generator).mp ((spec block generator).mp edge).2
  obtain ⟨_, _, ⟨_, _, _, _, inBlock⟩, _⟩ := (realize_firstBlockGenerator E word block _ generator).mp first
  exact ⟨generator, edge, inBlock⟩

/-- It suffices for each selected code to have some prefix containing a
block letter; the prefix or its endpoint need not be selected uniformly. -/
theorem exists_choiceGraph_of_somePrefixHit (model : Models E ZF)
    {w alphabet blocks codes : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (codesOn : Realize E ![codes, blocks] (functionOn 0 1))
    (codeSpec : ∀ block code, E block blocks → EdgeSpec E codes block code →
      Realize E ![w, alphabet, code] (wordCode 0 1 2))
    (hit : ∀ block code, E block blocks → EdgeSpec E codes block code →
      ∃ center length word i generator letter sign, OrderedPairSpec E code length word ∧
        E center length ∧ E i center ∧ EdgeSpec E word i letter ∧
        OrderedPairSpec E letter sign generator ∧ E generator block) :
    ∃ choice, Realize E ![choice, blocks] (choiceOn 0 1) := by
  apply exists_choiceGraph_of_blockLetters E model omegaSpec codesOn codeSpec
  intro block code length word blockIn codeEdge pair
  obtain ⟨center, otherLength, otherWord, i, generator, letter, sign,
    otherPair, centerIn, iIn, letterEdge, letterPair, generatorIn⟩ := hit block code blockIn codeEdge
  obtain ⟨sameLength, sameWord⟩ := orderedPair_injective E otherPair pair
  subst otherLength
  subst otherWord
  obtain ⟨actualLength, actualIn, actualWord, _, actualPair⟩ :=
    (realize_wordCode E ![w, alphabet, code] 0 1 2).mp (codeSpec block code blockIn codeEdge)
  have sameLength := (orderedPair_injective E actualPair pair).1
  subst actualLength
  have lengthOrd := ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) actualIn
  exact ⟨i, ordinal_transitive E lengthOrd centerIn iIn, generator, letter, sign, letterEdge, letterPair, generatorIn⟩

end OAI.PartitionConsistency.InternalChoiceFromBlockLetters
