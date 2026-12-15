import InternalAlignedCombinationAddition
import InternalOneHotFold
import InternalVectorBridge
import InternalBasisNonzero

/-! A combination with at most one active position. -/

namespace OAI.PartitionConsistency.InternalSingleActiveCombination

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalWordInduction InternalZeroWordFold InternalLinearBasis InternalFields
open InternalFunctionVectorSpace InternalCombinationReordering InternalAlignedCombinationAddition
open InternalPrefixTracker InternalOneHotFold InternalVectorBridge InternalBasisNonzero

variable {M : Type*} (E : M → M → Prop)

/-- If all coefficients except one are zero, the fold is the scalar multiple
at that position, for the model's own finite lengths. -/
theorem combination_one_active_value (model : Models E ZF)
    {w scalars scalarSquare scalarAdd scalarMul scalarZero one vectors square add zero product action
      generating alphabet evalProduct eval n tags coefficients word code result i scalar pivot scaled : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (space : VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero product action)
    (setup : CombinationSetup E scalars vectors add action alphabet evalProduct eval)
    (generatingSub : ∀ v, E v generating → E v vectors)
    (hn : E n w) (coeffMap : Realize E ![coefficients, n, scalars] (mapsTo 0 1 2))
    (tagsInj : Realize E ![tags, n, generating] (injection 0 1 2))
    (wordMap : Realize E ![word, n, alphabet] (mapsTo 0 1 2)) (pair : OrderedPairSpec E code n word)
    (wordEdges : ∀ j letter, EdgeSpec E word j letter ↔ E j n ∧
      ∃ a v, EdgeSpec E coefficients j a ∧ EdgeSpec E tags j v ∧ OrderedPairSpec E letter a v)
    (fold : WordFold E w alphabet eval vectors zero code result)
    (iIn : E i n) (tagAt : EdgeSpec E tags i pivot) (coeffAt : EdgeSpec E coefficients i scalar)
    (otherZero : ∀ j a, E j n → j ≠ i → EdgeSpec E coefficients j a → a = scalarZero)
    (scale : StepValue E action scalar pivot scaled) : result = scaled := by
  have ti := (realize_mapsTo E ![tags, n, generating] 0 1 2).mp
    ((realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj).1
  have ci := (realize_mapsTo E ![coefficients, n, scalars] 0 1 2).mp coeffMap
  have scalarIn := ci.2 i scalar iIn coeffAt
  have pivotIn := generatingSub pivot (ti.2 i pivot iIn tagAt)
  obtain ⟨actionValue, ⟨actionIn, actionStep⟩, actionUnique⟩ :=
    existsUnique_action E model space ⟨scalar, scalarIn⟩ ⟨pivot, pivotIn⟩
  have scaledEq : scaled = actionValue := actionUnique scaled ⟨by
    obtain ⟨p, hp, he⟩ := scale
    have pIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart p).mpr
      ⟨scalar, pivot, scalarIn, pivotIn, hp⟩
    exact ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap).2 p scaled pIn he, scale⟩
  subst scaled
  obtain ⟨letterMap, letterMapSpec, letterSpec⟩ :=
    exists_scaledLetterMap E model setup.1 space.productCart space.actionMap
  obtain ⟨scaledWord, scaledCode, scaledMap, scaledPair, scaledEdges, scaledFold⟩ :=
    exists_scaledWordFold E model omegaSpec hn space.additiveGroup space.actionMap setup letterMapSpec
      letterSpec wordMap pair fold
  have tagsValues := ((realize_functionOn E ![tags, n] 0 1).mp ti.1).2
  have coeffValues := ((realize_functionOn E ![coefficients, n] 0 1).mp ci.1).2
  have inj := (realize_injection E ![tags, n, generating] 0 1 2).mp tagsInj
  have letters (j tag value : M) (hj : E j n) (tagEdge : EdgeSpec E tags j tag)
      (valueEdge : EdgeSpec E scaledWord j value) :
      (tag = pivot → value = actionValue) ∧ (tag ≠ pivot → value = zero) := by
    obtain ⟨_, letter, wordEdge, letterEdge⟩ := (scaledEdges j value).mp valueEdge
    obtain ⟨_, a, v, ca, tv, letterPair⟩ := (wordEdges j letter).mp wordEdge
    obtain ⟨_, a', v', letterPair', action⟩ := (letterSpec letter value).mp letterEdge
    obtain ⟨ea, ev⟩ := orderedPair_injective E letterPair' letterPair
    subst a'
    subst v'
    obtain ⟨_, _, tagUnique⟩ := tagsValues j hj
    have vEq : v = tag := (tagUnique v tv).trans (tagUnique tag tagEdge).symm
    subst v
    constructor
    · intro tagEq
      subst tag
      have jEq : j = i := inj.2 j i pivot hj iIn tagEdge tagAt
      subst j
      obtain ⟨_, _, coeffUnique⟩ := coeffValues i iIn
      have aEq : a = scalar := (coeffUnique a ca).trans (coeffUnique scalar coeffAt).symm
      subst a
      exact actionUnique value ⟨by
        obtain ⟨p, hp, he⟩ := action
        have pIn := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp space.productCart p).mpr
          ⟨scalar, pivot, scalarIn, pivotIn, hp⟩
        exact ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp space.actionMap).2 p value pIn he, action⟩
    · intro tagNe
      have jNe : j ≠ i := by
        intro eq
        subst j
        exact tagNe ((tagUnique tag tagEdge).trans (tagUnique pivot tagAt).symm)
      have aZero := otherZero j a hj jNe ca
      subst a
      have tagIn := generatingSub tag (ti.2 j tag hj tagEdge)
      exact zeroScalar_action E model field space tagIn action
  have result := oneHotFold_value E model omegaSpec hn space.additiveGroup actionIn tagsInj
    scaledMap scaledPair letters scaledFold
  exact result.1 ⟨i, iIn, tagAt⟩

end OAI.PartitionConsistency.InternalSingleActiveCombination
