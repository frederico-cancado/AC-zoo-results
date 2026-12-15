import InternalEvaluationFaithful
import InternalWordFoldInvariant

/-! Internal group-word evaluation vanishes when all occurring letters have
identity value. -/

namespace OAI.PartitionConsistency.InternalEvaluationLocality

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordFold InternalWordFoldInvariant InternalGroupTable
  InternalEvaluationFaithful

variable {M : Type*} (E : M → M → Prop)

/-- A word folded from the identity through a group action remains at the
identity when all of its letters map to the identity. -/
theorem wordFold_identity_of_identityLetters (model : Models E ZF)
    {w alphabet values carrier square op unit action code length word result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (group : GroupTable E carrier square op unit)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (actionSpec : ∀ state letter out, StepValue E action state letter out ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v out)
    (pair : OrderedPairSpec E code length word)
    (fold : WordFold E w alphabet action carrier unit code result)
    (identityLetters : ∀ i letter, E i length → EdgeSpec E word i letter → EdgeSpec E values letter unit) :
    result = unit := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  let p : Formula 2 := Formula.equal 1 0
  have final := wordFold_preserves_formula E model p ![unit] omegaSpec pair fold (by rfl) (by
    intro i state letter next hi stateIn letterEdge stateEq step
    change state = unit at stateEq
    subst state
    obtain ⟨_, letterIn, v, valueEdge, operation⟩ := (actionSpec unit letter next).mp step
    have on := ((realize_mapsTo E ![values, alphabet, carrier] 0 1 2).mp valuesMap).1
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![values, alphabet] 0 1).mp on).2 letter letterIn
    have eq := (unique v valueEdge).trans (unique unit (identityLetters i letter hi letterEdge)).symm
    subst v
    have nextIn : E next carrier := by
      obtain ⟨p, ordered, edge⟩ := operation
      have hp := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart p).mpr
        ⟨unit, unit, group.1, group.1, ordered⟩
      exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1).2 p next hp edge
    obtain ⟨_, _, uniqueStep⟩ := existsUnique_stepValue E model cart group.2.2.1 group.1 group.1
    exact (uniqueStep next ⟨nextIn, operation⟩).trans
      (uniqueStep unit ⟨group.1, (group.2.2.2.2.1 unit group.1).1⟩).symm)
  exact final

/-- An evaluation graph represented by such a fold maps the word to the
identity when the occurring signed letters all have identity value. -/
theorem evaluation_identity_of_identityLetters (model : Models E ZF)
    {w alphabet values carrier square op unit action graph reduced code length word result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op unit)
    (valuesMap : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (actionSpec : ∀ state letter out, StepValue E action state letter out ↔
      E state carrier ∧ E letter alphabet ∧ ∃ v, EdgeSpec E values letter v ∧ StepValue E op state v out)
    (evaluation : ∀ x y, EdgeSpec E graph x y ↔ E x reduced ∧ WordFold E w alphabet action carrier unit x y)
    (pair : OrderedPairSpec E code length word) (eval : EdgeSpec E graph code result)
    (identityLetters : ∀ i letter, E i length → EdgeSpec E word i letter → EdgeSpec E values letter unit) :
    result = unit :=
  wordFold_identity_of_identityLetters E model omegaSpec group valuesMap actionSpec pair
    ((evaluation code result).mp eval).2 identityLetters

end OAI.PartitionConsistency.InternalEvaluationLocality
