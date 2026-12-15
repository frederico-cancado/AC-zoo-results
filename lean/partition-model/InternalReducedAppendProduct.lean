import InternalBlockHomWordWitness
import InternalWordMonoid

/-! Appending a letter to a reduced word agrees with the free-group product. -/

namespace OAI.PartitionConsistency.InternalReducedAppendProduct

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalWordOperations InternalWordFold InternalWordReduction InternalWordMonoid
  InternalReducedWords InternalReducedProduct InternalGroupTable InternalWordGenerators InternalRewriteCongruence

variable {M : Type*} (E : M → M → Prop)

/-- The supplied reduced-product operation agrees with every product edge of
the internal group table. -/
theorem reducedProduct_is_groupProduct (model : Models E ZF)
    {w alphabet words inverse reduced square op zero left right result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (group : GroupTable E reduced square op zero)
    (sourceProduct : ∀ a b c, StepValue E op a b c → ReducedProduct E w alphabet words inverse a b c)
    (leftIn : E left reduced) (rightIn : E right reduced) (resultIn : E result reduced)
    (product : ReducedProduct E w alphabet words inverse left right result) : StepValue E op left right result := by
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have leftWords := (codes left).mpr (wordReduced_code E ((reducedMembers left).mp leftIn))
  have rightWords := (codes right).mpr (wordReduced_code E ((reducedMembers right).mp rightIn))
  have cart : Realize E ![square, reduced, reduced] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, reduced, reduced] 0 1 2).mpr
      ((realize_cartesian E ![square, reduced] 0 1 1).mp group.2.1)
  obtain ⟨actual, ⟨actualIn, actualStep⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 leftIn rightIn
  obtain ⟨_, _, unique⟩ := existsUnique_reducedProduct (inverse := inverse) E model omegaSpec wordsSpec leftWords rightWords
  have same := (unique actual ⟨(reducedMembers actual).mp actualIn, sourceProduct left right actual actualStep⟩).trans
    (unique result ⟨(reducedMembers result).mp resultIn, product⟩).symm
  exact same ▸ actualStep

/-- If appending a letter leaves a word reduced, the resulting word is the
group product with that letter's singleton word. -/
theorem reducedAppend_is_groupProduct (model : Models E ZF)
    {w alphabet words inverse reduced square op zero before letter singleton after : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (empty : EmptyWord E w alphabet zero)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (group : GroupTable E reduced square op zero)
    (sourceProduct : ∀ a b c, StepValue E op a b c → ReducedProduct E w alphabet words inverse a b c)
    (beforeIn : E before reduced) (letterIn : E letter alphabet)
    (singletonAppend : Realize E ![zero, letter, singleton] (wordAppend 0 1 2))
    (append : Realize E ![before, letter, after] (wordAppend 0 1 2)) (afterIn : E after reduced) :
    StepValue E op before singleton after := by
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have beforeWords : E before words := (codes before).mpr (wordReduced_code E ((reducedMembers before).mp beforeIn))
  have zeroWords : E zero words := (codes zero).mpr (emptyWord_is_wordCode E empty)
  have singletonReduced := singletonWord_reduced (inverse := inverse) E model omegaSpec wordsSpec empty letterIn singletonAppend
  have singletonIn := (reducedMembers singleton).mpr singletonReduced
  have singletonWords : E singleton words := (codes singleton).mpr (wordReduced_code E singletonReduced)
  have afterWords : E after words := (codes after).mpr (wordReduced_code E ((reducedMembers after).mp afterIn))
  have concatenation := wordConcatenation_append E model omegaSpec wordsSpec beforeWords zeroWords letterIn
    singletonAppend (wordConcatenation_empty_right E model omegaSpec wordsSpec beforeWords empty) append
  obtain ⟨output, _, reduction⟩ := exists_wordReduction (inverse := inverse) E model omegaSpec wordsSpec afterWords
  have same := wordReduction_fixes_reduced E model omegaSpec wordsSpec ((reducedMembers after).mp afterIn) reduction
  have reducedProduct : ReducedProduct E w alphabet words inverse before singleton after :=
    ⟨after, concatenation, same ▸ reduction⟩
  have cart : Realize E ![square, reduced, reduced] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, reduced, reduced] 0 1 2).mpr
      ((realize_cartesian E ![square, reduced] 0 1 1).mp group.2.1)
  obtain ⟨actual, ⟨actualIn, actualStep⟩, _⟩ :=
    existsUnique_stepValue E model cart group.2.2.1 beforeIn singletonIn
  obtain ⟨_, _, unique⟩ := existsUnique_reducedProduct (inverse := inverse) E model omegaSpec wordsSpec
    beforeWords singletonWords
  have sameProduct := (unique actual ⟨(reducedMembers actual).mp actualIn, sourceProduct before singleton actual actualStep⟩).trans
    (unique after ⟨(reducedMembers after).mp afterIn, reducedProduct⟩).symm
  exact sameProduct ▸ actualStep

end OAI.PartitionConsistency.InternalReducedAppendProduct
