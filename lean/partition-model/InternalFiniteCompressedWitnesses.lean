import InternalFiniteChoice
import InternalCompressedWitnessUnique

/-! Finite choice of witnesses for compressed characters in a ZF model. -/

namespace OAI.PartitionConsistency.InternalFiniteCompressedWitnesses

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalBasisCoordinates InternalFiniteChoice
open InternalCompressedCharacters InternalCompressedWitnessUnique

variable {M : Type*} (E : M → M → Prop)

private def witnessSupport : Formula 11 :=
  .all (.all (((Formula.mem 11 1).conj ((edge 10 11 12).conj ((Formula.equal 12 2).neg))).imp (Formula.mem 11 7)))

private def witnessEigen : Formula 11 :=
  let premises : Formula 18 := (Formula.mem 11 4).conj ((edge 5 11 12).conj ((edge 12 9 13).conj
    ((edge 6 13 14).conj ((Formula.mem 15 7).conj ((edge 10 15 16).conj (edge 14 15 17))))))
  let conclusions : Formula 18 := ((Formula.mem 11 8).imp (Formula.equal 17 16)).conj
    (((Formula.mem 11 8).neg).imp (Formula.equal 17 2))
  .all <| .all <| .all <| .all <| .all <| .all <| .all <| premises.imp conclusions

private def witnessFormula : Formula 10 :=
  .ex ((Formula.mem 9 0).conj (((Formula.equal 9 3).neg).conj
    ((edge 6 9 10).conj (witnessSupport.conj witnessEigen))))

private theorem realize_witnessFormula (vectors basis scalarZero zero indices family coefficientMap d character vector : M) :
    Realize E ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, character, vector] witnessFormula ↔
      ∃ graph, CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph := by
  simp [witnessFormula, witnessSupport, witnessEigen, CompressedWitness, Realize, realize_edge,
    Fin.snoc, Fin.castLT, Fin.castPred, and_imp]

private def enumeratedWitness : Formula 11 :=
  .ex ((edge 8 9 11).conj (rename ![0, 1, 2, 3, 4, 5, 6, 7, 11, 10] witnessFormula))

private theorem realize_enumeratedWitness
    (vectors basis scalarZero zero indices family coefficientMap d enumeration i vector : M) :
    Realize E (Fin.snoc (Fin.snoc ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, enumeration] i) vector)
      enumeratedWitness ↔ ∃ character graph, EdgeSpec E enumeration i character ∧
        CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph := by
  have env (character : M) :
      ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, enumeration, i, vector, character] ∘
        ![0, 1, 2, 3, 4, 5, 6, 7, 11, 10] =
          ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, character, vector] := by
    funext j; fin_cases j <;> rfl
  simp [enumeratedWitness, Realize, realize_edge, realize_rename, env, realize_witnessFormula,
    ]

/-- From any internally finite enumeration of compressed characters, finite
choice selects a witness vector at every position. No choice over an infinite
character set is assumed. -/
theorem exists_finiteCompressedWitnesses (model : Models E ZF)
    {w n vectors basis scalarZero zero indices family coefficientMap d characterSet enumeration : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (enumerationMap : Realize E ![enumeration, n, characterSet] (mapsTo 0 1 2))
    (characters : ∀ character, E character characterSet →
      CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character) :
    ∃ witnesses, Realize E ![witnesses, n, vectors] (mapsTo 0 1 2) ∧
      ∀ i vector, E i n → EdgeSpec E witnesses i vector → ∃ character graph,
        EdgeSpec E enumeration i character ∧
          CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph := by
  have enumInfo := (realize_mapsTo E ![enumeration, n, characterSet] 0 1 2).mp enumerationMap
  have candidates (i : M) (hi : E i n) : ∃ vector, E vector vectors ∧
      Realize E (Fin.snoc (Fin.snoc ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, enumeration] i) vector)
        enumeratedWitness := by
    obtain ⟨character, edge, _⟩ := ((realize_functionOn E ![enumeration, n] 0 1).mp enumInfo.1).2 i hi
    have charIn := enumInfo.2 i character hi edge
    obtain ⟨vector, graph, witness⟩ := (compressedCharacter_iff_witness E).mp (characters character charIn)
    exact ⟨vector, witness.1, (realize_enumeratedWitness E vectors basis scalarZero zero indices family coefficientMap d enumeration i vector).mpr
      ⟨character, graph, edge, witness⟩⟩
  obtain ⟨witnesses, on, picked⟩ := exists_bounded_finiteChoiceGraph E model omegaSpec hn enumeratedWitness
    ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, enumeration] candidates
  have maps : Realize E ![witnesses, n, vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![witnesses, n, vectors] 0 1 2).mpr ⟨on, fun i v hi edge => (picked i v hi edge).1⟩
  refine ⟨witnesses, maps, ?_⟩
  intro i vector hi edge
  exact (realize_enumeratedWitness E vectors basis scalarZero zero indices family coefficientMap d enumeration i vector).mp
    (picked i vector hi edge).2

/-- Witnesses selected for an injective finite character enumeration are
injectively indexed: a nonzero vector cannot witness two distinct characters. -/
theorem finiteCompressedWitnesses_injective (model : Models E ZF)
    {w n scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      basis alphabet evalProduct eval indices family coefficientMap d characterSet enumeration witnesses : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : InternalFunctionVectorSpace.VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : InternalLinearBasis.CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (basisSpec : InternalLinearBasis.BasisSpec E w scalars vectors basis scalarZero zero alphabet eval)
    (familyOn : Realize E ![family, indices] (functionOn 0 1))
    (operatorMap : ∀ i op, EdgeSpec E family i op → Realize E ![op, vectors, vectors] (mapsTo 0 1 2))
    (coeffOn : Realize E ![coefficientMap, vectors] (functionOn 0 1))
    (coeffSpec : ∀ vector graph, EdgeSpec E coefficientMap vector graph ↔ E vector vectors ∧
      VectorCoefficientGraph E w scalars vectors basis scalarZero zero alphabet eval vector graph)
    (coefficientMaps : ∀ vector graph, EdgeSpec E coefficientMap vector graph → Realize E ![graph, basis, scalars] (mapsTo 0 1 2))
    (charSub : ∀ character, E character characterSet → ∀ i, E i character → E i indices)
    (enumerationInj : Realize E ![enumeration, n, characterSet] (injection 0 1 2))
    (witnessMap : Realize E ![witnesses, n, vectors] (mapsTo 0 1 2))
    (selected : ∀ i vector, E i n → EdgeSpec E witnesses i vector → ∃ character graph,
      EdgeSpec E enumeration i character ∧
        CompressedWitness E vectors basis scalarZero zero indices family coefficientMap d character vector graph) :
    Realize E ![witnesses, n, vectors] (injection 0 1 2) := by
  have enumInfo := (realize_injection E ![enumeration, n, characterSet] 0 1 2).mp enumerationInj
  have enumMap := (realize_mapsTo E ![enumeration, n, characterSet] 0 1 2).mp enumInfo.1
  refine (realize_injection E ![witnesses, n, vectors] 0 1 2).mpr ⟨witnessMap, ?_⟩
  intro i j vector hi hj first second
  obtain ⟨a, ga, ea, wa⟩ := selected i vector hi first
  obtain ⟨b, gb, eb, wb⟩ := selected j vector hj second
  have vectorIn := wa.1
  obtain ⟨_, _, uniqueGraph⟩ := ((realize_functionOn E ![coefficientMap, vectors] 0 1).mp coeffOn).2 vector vectorIn
  have sameGraph := (uniqueGraph ga wa.2.2.1).trans (uniqueGraph gb wb.2.2.1).symm
  subst gb
  have aIn := enumMap.2 i a hi ea
  have bIn := enumMap.2 j b hj eb
  have equal := compressedWitness_character_unique E model omegaSpec field space setup basisSpec familyOn operatorMap
    coeffOn coeffSpec coefficientMaps (charSub a aIn) (charSub b bIn) wa wb
  subst b
  exact enumInfo.2 i j a hi hj ea eb

#print axioms exists_finiteCompressedWitnesses
#print axioms finiteCompressedWitnesses_injective

end OAI.PartitionConsistency.InternalFiniteCompressedWitnesses
