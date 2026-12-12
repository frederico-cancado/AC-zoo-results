import InternalLinearMapFold

/-! Mapping the vector component of scalar-vector letters. -/

namespace OAI.PartitionConsistency.InternalLinearMapLetters

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordInduction InternalWordFold InternalFunctionVectorSpace InternalLinearBasis InternalProjectionLinearity
open InternalFields InternalLinearMapFold

variable {M : Type*} (E : M → M → Prop)

private def mappedLetter : Formula 3 :=
  .ex (.ex (.ex ((orderedPair 1 3 4).conj ((edge 0 4 5).conj (orderedPair 2 3 5)))))

private theorem realize_mappedLetter (operator letter result : M) :
    Realize E (Fin.snoc (Fin.snoc ![operator] letter) result) mappedLetter ↔
      ∃ scalar vector image, OrderedPairSpec E letter scalar vector ∧
        EdgeSpec E operator vector image ∧ OrderedPairSpec E result scalar image := by
  simp [mappedLetter, Realize, realize_orderedPair, realize_edge]

/-- A linear self-map induces a map on scalar-vector letters, preserving
the scalar and mapping the vector component. -/
theorem exists_mappedLetterMap (model : Models E ZF)
    {scalars vectors alphabet operator : M}
    (alphabetCart : Realize E ![alphabet, scalars, vectors] (cartesian 0 1 2))
    (operatorMap : Realize E ![operator, vectors, vectors] (mapsTo 0 1 2)) :
    ∃ letterMap, Realize E ![letterMap, alphabet, alphabet] (mapsTo 0 1 2) ∧
      ∀ letter result, EdgeSpec E letterMap letter result ↔ E letter alphabet ∧
        ∃ scalar vector image, OrderedPairSpec E letter scalar vector ∧
          EdgeSpec E operator vector image ∧ OrderedPairSpec E result scalar image := by
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp operatorMap
  have total (letter : M) (hl : E letter alphabet) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![operator] letter) result) mappedLetter := by
    obtain ⟨scalar, vector, _, vectorIn, pair⟩ :=
      ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    obtain ⟨image, imageEdge, unique⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 vector vectorIn
    obtain ⟨result, resultPair⟩ := orderedPair_exists E model scalar image
    refine ⟨result, (realize_mappedLetter E operator letter result).mpr ⟨scalar, vector, image, pair, imageEdge, resultPair⟩, ?_⟩
    intro other h
    obtain ⟨s, v, u, pair', edge', resultPair'⟩ := (realize_mappedLetter E operator letter other).mp h
    obtain ⟨es, ev⟩ := orderedPair_injective E pair' pair
    subst s
    subst v
    have eu := unique u edge'
    subst u
    exact orderedPair_unique E model resultPair' resultPair
  obtain ⟨letterMap, on, edges⟩ := exists_functionGraph E model mappedLetter ![operator] alphabet total
  have spec (letter result : M) : EdgeSpec E letterMap letter result ↔ E letter alphabet ∧
      ∃ scalar vector image, OrderedPairSpec E letter scalar vector ∧
        EdgeSpec E operator vector image ∧ OrderedPairSpec E result scalar image :=
    (realize_edge E ![letterMap, letter, result] 0 1 2).symm.trans
      ((edges letter result).trans (and_congr_right fun _ => realize_mappedLetter E operator letter result))
  have maps : Realize E ![letterMap, alphabet, alphabet] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![letterMap, alphabet, alphabet] 0 1 2).mpr ⟨on, ?_⟩
    intro letter result hl edge
    obtain ⟨_, scalar, vector, image, pair, imageEdge, resultPair⟩ := (spec letter result).mp edge
    obtain ⟨s, v, sIn, vIn, pair'⟩ :=
      ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mp hl
    obtain ⟨es, ev⟩ := orderedPair_injective E pair pair'
    subst scalar
    subst vector
    exact ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart result).mpr
      ⟨s, image, sIn, opInfo.2 v image vIn imageEdge, resultPair⟩
  exact ⟨letterMap, maps, spec⟩

/-- Every internal linear-combination fold admits the word obtained by
mapping its vector letters. Its fold is the image of the original value. -/
theorem exists_mappedCombinationFold (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      alphabet evalProduct eval operator n word code value image : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (linear : LinearMapSpec E scalars vectors add action operator)
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (pair : OrderedPairSpec E code n word)
    (fold : WordFold E w alphabet eval vectors zero code value)
    (imageEdge : EdgeSpec E operator value image) :
    ∃ mapped mappedCode, Realize E ![mapped, n, alphabet] (mapsTo 0 1 2) ∧
      OrderedPairSpec E mappedCode n mapped ∧
      (∀ i la lb, E i n → EdgeSpec E word i la → EdgeSpec E mapped i lb →
        ∃ scalar v u, OrderedPairSpec E la scalar v ∧ OrderedPairSpec E lb scalar u ∧ EdgeSpec E operator v u) ∧
      WordFold E w alphabet eval vectors zero mappedCode image := by
  obtain ⟨letterMap, letterMapSpec, letters⟩ := exists_mappedLetterMap E model setup.1 linear.1
  obtain ⟨mapped, mappedMap, mappedEdges⟩ := exists_composition E model wordMap letterMapSpec
  obtain ⟨mappedCode, mappedPair⟩ := orderedPair_exists E model n mapped
  have codeSpec : Realize E ![w, alphabet, mappedCode] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, alphabet, mappedCode] 0 1 2).mpr ⟨n, hn, mapped, mappedMap, mappedPair⟩
  obtain ⟨result, ⟨_, resultFold⟩, _⟩ := existsUnique_wordFold E model omegaSpec setup.2.1 setup.2.2.1
    space.additiveGroup.1 codeSpec
  have resultFold' := (realize_wordFold E ![w, alphabet, eval, vectors, zero, mappedCode, result] 0 1 2 3 4 5 6).mp resultFold
  have originalInfo := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp wordMap
  have aligned (i la lb : M) (hi : E i n) (laEdge : EdgeSpec E word i la) (lbEdge : EdgeSpec E mapped i lb) :
      ∃ scalar v u, OrderedPairSpec E la scalar v ∧ OrderedPairSpec E lb scalar u ∧ EdgeSpec E operator v u := by
    obtain ⟨_, other, otherEdge, letterEdge⟩ := (mappedEdges i lb).mp lbEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![word, n] 0 1).mp originalInfo.1).2 i hi
    have eq := (unique other otherEdge).trans (unique la laEdge).symm
    subst other
    obtain ⟨_, scalar, v, u, first, opEdge, second⟩ := (letters la lb).mp letterEdge
    exact ⟨scalar, v, u, first, second, opEdge⟩
  have resultEdge := linearMap_preserves_alignedFold E model omegaSpec field space setup linear pair mappedPair fold resultFold' aligned
  have opInfo := (realize_mapsTo E ![operator, vectors, vectors] 0 1 2).mp linear.1
  have valueIn := edge_mem_domain E opInfo.1 imageEdge
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![operator, vectors] 0 1).mp opInfo.1).2 value valueIn
  have same := (unique result resultEdge).trans (unique image imageEdge).symm
  exact ⟨mapped, mappedCode, mappedMap, mappedPair, aligned, same ▸ resultFold'⟩

#print axioms exists_mappedLetterMap
#print axioms exists_mappedCombinationFold

end OAI.PartitionConsistency.InternalLinearMapLetters
