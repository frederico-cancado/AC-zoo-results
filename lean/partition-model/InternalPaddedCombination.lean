import InternalBasisCoefficientGraph

/-! Form an encoded combination from an enumerated coefficient graph. -/

namespace OAI.PartitionConsistency.InternalPaddedCombination

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordInduction InternalLinearBasis InternalBasisCoefficientGraph

variable {M : Type*} (E : M → M → Prop)

private def pairedTerm : Formula 4 :=
  .ex (.ex ((edge 0 2 4).conj ((edge 1 2 5).conj (orderedPair 3 4 5))))

private theorem realize_pairedTerm (coefficients tags i letter : M) :
    Realize E (Fin.snoc (Fin.snoc ![coefficients, tags] i) letter) pairedTerm ↔
      ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v := by
  simp [pairedTerm, Realize, realize_edge, realize_orderedPair]

/-- An injective enumeration and a scalar-valued coefficient graph define
an encoded linear combination over that enumeration. Coefficients are read
pointwise from the graph; no assertion about its fold is made here. -/
theorem exists_combination_of_coefficientGraph (model : Models E ZF)
    {w scalars vectors basis alphabet n tags graph : M}
    (hn : E n w)
    (alphabetCart : Realize E ![alphabet, scalars, vectors] (cartesian 0 1 2))
    (basisSub : ∀ v, E v basis → E v vectors)
    (tagsInj : Realize E ![tags, n, basis] (injection 0 1 2))
    (graphMap : Realize E ![graph, basis, scalars] (mapsTo 0 1 2)) :
    ∃ code coefficients word, Combination E w scalars basis alphabet code coefficients ∧
      OrderedPairSpec E code n word ∧
      (∀ i a, EdgeSpec E coefficients i a ↔ E i n ∧
        ∃ v, EdgeSpec E tags i v ∧ EdgeSpec E graph v a) ∧
      (∀ i letter, EdgeSpec E word i letter ↔ E i n ∧
        ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v) := by
  have tagMap := ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have tagInfo := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp tagMap
  obtain ⟨coefficients, coeffMap, coeffEdges⟩ := exists_composition E model tagMap graphMap
  have coeffInfo := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have total (i : M) (hi : E i n) : ∃! letter,
      Realize E (Fin.snoc (Fin.snoc ![coefficients, tags] i) letter) pairedTerm := by
    obtain ⟨a, ca, uniqueA⟩ := ((realize_functionOn E ![coefficients, n] 0 1).mp coeffInfo.1).2 i hi
    obtain ⟨v, tv, uniqueV⟩ := ((realize_functionOn E ![tags, n] 0 1).mp tagInfo.1).2 i hi
    obtain ⟨letter, pair⟩ := orderedPair_exists E model a v
    refine ⟨letter, (realize_pairedTerm E coefficients tags i letter).mpr ⟨a, v, ca, tv, pair⟩, ?_⟩
    intro other h
    obtain ⟨a', v', ca', tv', pair'⟩ := (realize_pairedTerm E coefficients tags i other).mp h
    have eqA := (uniqueA a' ca').trans (uniqueA a ca).symm
    have eqV := (uniqueV v' tv').trans (uniqueV v tv).symm
    subst a'
    subst v'
    exact orderedPair_unique E model pair' pair
  obtain ⟨word, wordOn, wordEdges'⟩ := exists_functionGraph E model pairedTerm ![coefficients, tags] n total
  have wordEdges (i letter : M) : EdgeSpec E word i letter ↔ E i n ∧
      ∃ a v, EdgeSpec E coefficients i a ∧ EdgeSpec E tags i v ∧ OrderedPairSpec E letter a v :=
    (realize_edge E ![word, i, letter] 0 1 2).symm.trans
      ((wordEdges' i letter).trans (and_congr_right fun _ => realize_pairedTerm E coefficients tags i letter))
  have wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![word, n, alphabet] 0 1 2).mpr ⟨wordOn, ?_⟩
    intro i letter hi edge
    obtain ⟨_, a, v, ca, tv, pair⟩ := (wordEdges i letter).mp edge
    exact ((realize_cartesian E ![alphabet, scalars, vectors] 0 1 2).mp alphabetCart letter).mpr
      ⟨a, v, coeffInfo.2 i a hi ca, basisSub v (tagInfo.2 i v hi tv), pair⟩
  obtain ⟨code, codePair⟩ := orderedPair_exists E model n word
  have terms (i : M) (hi : E i n) : ∃ a v letter, EdgeSpec E coefficients i a ∧
      EdgeSpec E tags i v ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter a v := by
    obtain ⟨letter, edge, _⟩ := ((realize_functionOn E ![word, n] 0 1).mp wordOn).2 i hi
    obtain ⟨_, a, v, ca, tv, pair⟩ := (wordEdges i letter).mp edge
    exact ⟨a, v, letter, ca, tv, edge, pair⟩
  exact ⟨code, coefficients, word, ⟨n, tags, word, hn, coeffMap, tagsInj, wordMap, codePair, terms⟩,
    codePair, coeffEdges, wordEdges⟩

/-- Reading a coefficient assignment at a tag absent from the original
list yields scalar zero. -/
theorem padded_coefficient_zero {basis zero originalTags originalCoefficients graph tags n i vector : M}
    (tagsInj : Realize E ![tags, n, basis] (injection 0 1 2))
    (assignment : CoefficientAssignment E originalTags originalCoefficients zero basis graph)
    (hi : E i n) (tag : EdgeSpec E tags i vector)
    (absent : ¬ ∃ j, EdgeSpec E originalTags j vector)
    {coefficients : M}
    (coeffEdges : ∀ i a, EdgeSpec E coefficients i a ↔ E i n ∧
      ∃ v, EdgeSpec E tags i v ∧ EdgeSpec E graph v a) :
    EdgeSpec E coefficients i zero := by
  have tagMap := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have vectorIn := tagMap.2 i vector hi tag
  have graphZero := (assignment.2 vector zero).mpr ⟨vectorIn, .inr ⟨absent, rfl⟩⟩
  exact (coeffEdges i zero).mpr ⟨hi, vector, tag, graphZero⟩

/-- Reading a coefficient assignment at a tag from the original list
preserves that tag's original coefficient. -/
theorem padded_coefficient_original {basis zero originalTags originalCoefficients graph tags n i vector j value : M}
    (tagsInj : Realize E ![tags, n, basis] (injection 0 1 2))
    (assignment : CoefficientAssignment E originalTags originalCoefficients zero basis graph)
    (hi : E i n) (tag : EdgeSpec E tags i vector)
    (oldTag : EdgeSpec E originalTags j vector)
    (oldCoefficient : EdgeSpec E originalCoefficients j value)
    {coefficients : M}
    (coeffEdges : ∀ i a, EdgeSpec E coefficients i a ↔ E i n ∧
      ∃ v, EdgeSpec E tags i v ∧ EdgeSpec E graph v a) :
    EdgeSpec E coefficients i value := by
  have tagMap := (realize_mapsTo E ![tags, n, basis] 0 1 2).mp
    ((realize_injection E ![tags, n, basis] 0 1 2).mp tagsInj).1
  have vectorIn := tagMap.2 i vector hi tag
  have graphValue := (assignment.2 vector value).mpr ⟨vectorIn, .inl ⟨j, oldTag, oldCoefficient⟩⟩
  exact (coeffEdges i value).mpr ⟨hi, vector, tag, graphValue⟩

#print axioms padded_coefficient_original

#print axioms exists_combination_of_coefficientGraph
#print axioms padded_coefficient_zero

end OAI.PartitionConsistency.InternalPaddedCombination
