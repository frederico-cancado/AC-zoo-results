import InternalBasisReachability

/-! First-order compressed joint characters on a finite basis subset. -/

namespace OAI.PartitionConsistency.InternalCompressedCharacters

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalFunctionSpaces InternalBasisCoordinates

variable {M : Type*} (E : M → M → Prop)

/-- A nonzero vector supported on `d` witnesses the bit-valued joint
character of the family after restricting output coordinates to `d`. -/
def CompressedCharacter (vectors basis scalarZero zero indices family coefficientMap d character : M) : Prop :=
  ∃ vector graph, E vector vectors ∧ vector ≠ zero ∧ EdgeSpec E coefficientMap vector graph ∧
    (∀ b a, E b basis → EdgeSpec E graph b a → a ≠ scalarZero → E b d) ∧
    ∀ i op output outputGraph b a t, E i indices → EdgeSpec E family i op → EdgeSpec E op vector output →
      EdgeSpec E coefficientMap output outputGraph → E b d → EdgeSpec E graph b a → EdgeSpec E outputGraph b t →
      (E i character → t = a) ∧ (¬ E i character → t = scalarZero)

private def compressedSupport : Formula 11 :=
  .all (.all (((Formula.mem 11 1).conj ((edge 10 11 12).conj ((Formula.equal 12 2).neg))).imp (Formula.mem 11 7)))

private def compressedEigen : Formula 11 :=
  let premises : Formula 18 := (Formula.mem 11 4).conj ((edge 5 11 12).conj ((edge 12 9 13).conj
    ((edge 6 13 14).conj ((Formula.mem 15 7).conj ((edge 10 15 16).conj (edge 14 15 17))))))
  let conclusions : Formula 18 := ((Formula.mem 11 8).imp (Formula.equal 17 16)).conj
    (((Formula.mem 11 8).neg).imp (Formula.equal 17 2))
  .all <| .all <| .all <| .all <| .all <| .all <| .all <| premises.imp conclusions

/-- Formula with parameters vectors, basis, scalar zero, vector zero,
index set, operator family, coefficient map, coordinate subset, character. -/
def compressedCharacter : Formula 9 :=
  .ex (.ex ((Formula.mem 9 0).conj (((Formula.equal 9 3).neg).conj
    ((edge 6 9 10).conj (compressedSupport.conj compressedEigen)))))

theorem realize_compressedCharacter (vectors basis scalarZero zero indices family coefficientMap d character : M) :
    Realize E ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, character] compressedCharacter ↔
      CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  simp [compressedCharacter, compressedSupport, compressedEigen, CompressedCharacter, Realize, realize_edge,
    Fin.snoc, Fin.castLT, Fin.castPred, and_imp]

/-- Separation forms the set of characters realized by the compression to
one specified coordinate subset. -/
theorem exists_compressedCharacterSet (model : Models E ZF)
    (vectors basis scalarZero zero indices family coefficientMap d characters : M) :
    ∃ result, ∀ character, E character result ↔ E character characters ∧
      CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  obtain ⟨result, spec⟩ := (realize_separation E compressedCharacter).mp
    (model _ (IsZFAxiom.separation compressedCharacter))
      ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d] characters
  refine ⟨result, fun character => (spec character).trans ?_⟩
  have env : Fin.snoc ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d] character =
      ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, character] := by
    funext i; fin_cases i <;> rfl
  rw [env]
  exact and_congr_right fun _ => realize_compressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character

private def compressedSetValue : Formula 10 :=
  .all ((Formula.mem 10 9).iff ((Formula.mem 10 7).conj
    (rename ![0, 1, 2, 3, 4, 5, 6, 8, 10] compressedCharacter)))

private theorem realize_compressedSetValue
    (vectors basis scalarZero zero indices family coefficientMap characters d result : M) :
    Realize E (Fin.snoc (Fin.snoc ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, characters] d) result)
      compressedSetValue ↔
      ∀ character, E character result ↔ E character characters ∧
        CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  have env (character : M) :
      ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, characters, d, result, character] ∘
        ![0, 1, 2, 3, 4, 5, 6, 8, 10] =
          ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, d, character] := by
    funext i; fin_cases i <;> rfl
  simp [compressedSetValue, Realize, realize_rename, env, realize_compressedCharacter,
    Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- One internal function assigns every supplied coordinate subset its set
of compressed bit-valued joint characters. -/
theorem exists_compressedCharacterGraph (model : Models E ZF)
    (vectors basis scalarZero zero indices family coefficientMap characters subsets : M) :
    ∃ graph, Realize E ![graph, subsets] (functionOn 0 1) ∧
      ∀ d result, EdgeSpec E graph d result ↔ E d subsets ∧ ∀ character,
        E character result ↔ E character characters ∧
          CompressedCharacter E vectors basis scalarZero zero indices family coefficientMap d character := by
  have total (d : M) (_ : E d subsets) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, characters] d) result)
        compressedSetValue := by
    obtain ⟨result, spec⟩ := exists_compressedCharacterSet E model vectors basis scalarZero zero indices family coefficientMap d characters
    refine ⟨result, (realize_compressedSetValue E vectors basis scalarZero zero indices family coefficientMap characters d result).mpr spec, ?_⟩
    intro other h
    have otherSpec := (realize_compressedSetValue E vectors basis scalarZero zero indices family coefficientMap characters d other).mp h
    exact model_extensionality E model fun character => (otherSpec character).trans (spec character).symm
  obtain ⟨graph, on, edges⟩ := exists_functionGraph E model compressedSetValue
    ![vectors, basis, scalarZero, zero, indices, family, coefficientMap, characters] subsets total
  exact ⟨graph, on, fun d result => (realize_edge E ![graph, d, result] 0 1 2).symm.trans
    ((edges d result).trans (and_congr_right fun _ => realize_compressedSetValue E vectors basis scalarZero zero indices family coefficientMap characters d result))⟩

#print axioms exists_compressedCharacterGraph
#print axioms exists_compressedCharacterSet

end OAI.PartitionConsistency.InternalCompressedCharacters
