import InternalEvaluationUniqueness
import InternalSignedLetterValues

/-!
# The free universal property inside an arbitrary model of ZF

A generator assignment extends by the evaluation homomorphism. Agreement
on positive letters implies agreement on negative letters by inverse
uniqueness, and internal word induction makes that extension unique.
-/

namespace OAI.PartitionConsistency.InternalFreeUniversalProperty

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalGroupTable InternalWordCodes InternalWordOperations InternalWordInduction
open InternalWordFold InternalWordReduction InternalWordMonoid InternalWordConcatenation
open InternalReducedWords InternalReducedProduct InternalWordGenerators InternalRewriteCongruence
open InternalSignedWordReduction InternalSignedWordGroup InternalSignedLetterValues
open InternalEvaluationHomomorphism InternalEvaluationUniqueness

variable {M : Type*} (E : M → M → Prop)

def ExtendsGeneratorMap (generators assigned hom : M) : Prop :=
  ∀ a x y, EdgeSpec E generators a x → EdgeSpec E assigned a y → EdgeSpec E hom x y

def extendsGeneratorMap {n : ℕ} (generators assigned hom : Fin n) : Formula n :=
  rename ![generators, assigned, hom] (.all (.all (.all
    ((edge 0 3 4).imp ((edge 1 3 5).imp (edge 2 4 5))))) : Formula 3)

theorem realize_extendsGeneratorMap {n : ℕ} (v : Fin n → M) (generators assigned hom : Fin n) :
    Realize E v (extendsGeneratorMap generators assigned hom) ↔
      ExtendsGeneratorMap E (v generators) (v assigned) (v hom) := by
  simp only [extendsGeneratorMap, ExtendsGeneratorMap, realize_rename, Realize, realize_edge]
  rfl

theorem singleton_opposites_mul_zero (model : Models E ZF)
    {w alphabet words inverse reduced sourceOp zero a b aw bw : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (symm : ∀ x y, EdgeSpec E inverse x y → EdgeSpec E inverse y x)
    (empty : EmptyWord E w alphabet zero)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (productEdge : ∀ a b c, E a reduced → E b reduced →
      ReducedProduct E w alphabet words inverse a b c → StepValue E sourceOp a b c)
    (aMem : E a alphabet) (bMem : E b alphabet) (opposite : EdgeSpec E inverse a b)
    (appendA : Realize E ![zero, a, aw] (wordAppend 0 1 2))
    (appendB : Realize E ![zero, b, bw] (wordAppend 0 1 2)) : StepValue E sourceOp aw bw zero := by
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have zeroMem := (codes zero).mpr (emptyWord_is_wordCode E empty)
  have aWord := append_mem_wordSet E model omegaSpec wordsSpec zeroMem aMem appendA
  obtain ⟨raw, _, append⟩ := exists_wordAppend E model omegaSpec wordsSpec aWord bMem
  have concat := wordConcatenation_append E model omegaSpec wordsSpec aWord zeroMem bMem appendB
    (wordConcatenation_empty_right E model omegaSpec wordsSpec aWord empty) append
  obtain ⟨_, _, result, zeroRun, rawRun⟩ := reductionEqual_inverse_pair E model omegaSpec wordsSpec
    inverseMap symm zeroMem aMem bMem opposite appendA append
  have eq := wordReduction_fixes_reduced E model omegaSpec wordsSpec (emptyWord_reduced E empty) zeroRun
  exact productEdge aw bw zero
    ((reducedMembers aw).mpr (singletonWord_reduced E model omegaSpec wordsSpec empty aMem appendA))
    ((reducedMembers bw).mpr (singletonWord_reduced E model omegaSpec wordsSpec empty bMem appendB))
    ⟨raw, concat, eq ▸ rawRun⟩

private theorem homomorphisms_eq_of_extend_generators (model : Models E ZF)
    {generators w alphabet words inverse reduced sourceOp zero tCarrier tSquare tOp tOne
      pos neg signs genMap assignment f g : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (inverseSpec : ∀ p q, EdgeSpec E inverse p q ↔ E p alphabet ∧ Opposite E pos neg p q)
    (symm : ∀ a b, EdgeSpec E inverse a b → EdgeSpec E inverse b a)
    (tagSpec : PairSpec E signs pos neg)
    (alphabetSpec : Realize E ![alphabet, signs, generators] (cartesian 0 1 2))
    (empty : EmptyWord E w alphabet zero)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (productEdge : ∀ a b c, E a reduced → E b reduced →
      ReducedProduct E w alphabet words inverse a b c → StepValue E sourceOp a b c)
    (genSpec : ∀ x y, EdgeSpec E genMap x y ↔ E x generators ∧
      Realize E ![pos, zero, x, y] (generatorWord 0 1 2 3))
    (target : GroupTable E tCarrier tSquare tOp tOne)
    (assigned : Realize E ![assignment, generators, tCarrier] (mapsTo 0 1 2))
    (hf : GroupHomomorphism E reduced tCarrier sourceOp tOp zero tOne f)
    (hg : GroupHomomorphism E reduced tCarrier sourceOp tOp zero tOne g)
    (fAgrees : ExtendsGeneratorMap E genMap assignment f)
    (gAgrees : ExtendsGeneratorMap E genMap assignment g) : f = g := by
  apply homomorphisms_eq_of_agree_on_letters E model omegaSpec wordsSpec empty reducedMembers productEdge target hf hg
  have letters := (realize_cartesian E ![alphabet, signs, generators] 0 1 2).mp alphabetSpec
  have assignmentMap := (realize_mapsTo E ![assignment, generators, tCarrier] 0 1 2).mp assigned
  have assignmentOn := (realize_functionOn E ![assignment, generators] 0 1).mp assignmentMap.1
  have fMap := (realize_mapsTo E ![f, reduced, tCarrier] 0 1 2).mp hf.1
  have gMap := (realize_mapsTo E ![g, reduced, tCarrier] 0 1 2).mp hg.1
  have fOn := (realize_functionOn E ![f, reduced] 0 1).mp fMap.1
  have gOn := (realize_functionOn E ![g, reduced] 0 1).mp gMap.1
  have onPositive {a letter code value : M} (ha : E a generators)
      (pair : OrderedPairSpec E letter pos a) (append : Realize E ![zero, letter, code] (wordAppend 0 1 2))
      (given : EdgeSpec E assignment a value) : EdgeSpec E f code value ∧ EdgeSpec E g code value := by
    have edge := (genSpec a code).mpr ⟨ha, (realize_generatorWord E _ 0 1 2 3).mpr ⟨letter, pair, append⟩⟩
    exact ⟨fAgrees a code value edge given, gAgrees a code value edge given⟩
  have agree {code value : M} (hc : E code reduced) (fx : EdgeSpec E f code value) (gx : EdgeSpec E g code value)
      (y : M) : EdgeSpec E f code y ↔ EdgeSpec E g code y := by
    obtain ⟨_, _, fUnique⟩ := fOn.2 code hc
    obtain ⟨_, _, gUnique⟩ := gOn.2 code hc
    exact ⟨fun he => ((fUnique y he).trans (fUnique value fx).symm).symm ▸ gx,
      fun he => ((gUnique y he).trans (gUnique value gx).symm).symm ▸ fx⟩
  intro letter code letterMem append y
  have codeMem := (reducedMembers code).mpr
    (singletonWord_reduced E model omegaSpec wordsSpec empty letterMem append)
  obtain ⟨sgn, a, signMem, ha, pair⟩ := (letters letter).mp letterMem
  obtain ⟨value, given, _⟩ := assignmentOn.2 a ha
  rcases (tagSpec sgn).mp signMem with isPositive | isNegative
  · subst sgn
    obtain ⟨fx, gx⟩ := onPositive ha pair append given
    exact agree codeMem fx gx y
  · subst sgn
    obtain ⟨positive, pPair⟩ := orderedPair_exists E model pos a
    have positiveMem := (letters positive).mpr ⟨pos, a, (tagSpec pos).mpr (.inl rfl), ha, pPair⟩
    obtain ⟨pWord, pAppend, _⟩ := existsUnique_wordAppend E model omegaSpec
      (emptyWord_is_wordCode E empty) positiveMem
    obtain ⟨fp, gp⟩ := onPositive ha pPair pAppend given
    have opposite := (inverseSpec positive letter).mpr ⟨positiveMem, a, .inl ⟨pPair, pair⟩⟩
    have pTimesN := singleton_opposites_mul_zero E model omegaSpec wordsSpec inverseMap symm empty
      reducedMembers productEdge positiveMem letterMem opposite pAppend append
    have nTimesP := singleton_opposites_mul_zero E model omegaSpec wordsSpec inverseMap symm empty
      reducedMembers productEdge letterMem positiveMem (symm _ _ opposite) append pAppend
    obtain ⟨x, fx, _⟩ := fOn.2 code codeMem
    obtain ⟨z, gz, _⟩ := gOn.2 code codeMem
    have eq := groupInverse_unique E target (assignmentMap.2 a value ha given)
      (fMap.2 code x codeMem fx) (gMap.2 code z codeMem gz)
      (hf.2.2 code pWord zero x value tOne nTimesP fx fp hf.2.1)
      (hg.2.2 pWord code zero value z tOne pTimesN gp gz hg.2.1)
    exact agree codeMem fx (eq.symm ▸ gz) y

/-- Each generator set has an internal group with an injective generator map
and a unique homomorphism extending every internal generator assignment. -/
theorem exists_freeGroup_in_model (model : Models E ZF) (generators : M) :
    ∃ reduced square sourceOp zero genMap,
      Realize E ![reduced, square, sourceOp, zero] (groupTable 0 1 2 3) ∧
      Realize E ![genMap, generators, reduced] (injection 0 1 2) ∧
      ∀ carrier targetSquare targetOp unit assignment,
        Realize E ![carrier, targetSquare, targetOp, unit] (groupTable 0 1 2 3) →
        Realize E ![assignment, generators, carrier] (mapsTo 0 1 2) →
        ∃! hom, GroupHomomorphism E reduced carrier sourceOp targetOp zero unit hom ∧
          ExtendsGeneratorMap E genMap assignment hom := by
  obtain ⟨alphabet, inverse, w, words, reduced, square, sourceOp, zero, signed, omegaSpec, wordsSpec,
    empty, reducedMembers, group, sourceProduct⟩ := exists_signedWordGroup E model generators
  have symm (a b : M) (h : EdgeSpec E inverse a b) : EdgeSpec E inverse b a :=
    (signedInverse_involutive E signed h).1
  obtain ⟨pos, neg, signs, distinct, tags, cart, inverseMap, inverseEdges⟩ := signed
  obtain ⟨genMap, genMaps, genEdges, genInjective⟩ :=
    exists_generatorGraph_for_tag E model tags cart omegaSpec wordsSpec empty reducedMembers
  refine ⟨reduced, square, sourceOp, zero, genMap, group,
    (realize_injection E _ 0 1 2).mpr ⟨genMaps, fun a b word _ _ => genInjective a b word⟩, ?_⟩
  intro carrier targetSquare targetOp unit assignment hTarget assigned
  have target := (realize_groupTable E ![carrier, targetSquare, targetOp, unit] 0 1 2 3).mp hTarget
  obtain ⟨values, valueMaps, positive, opposite⟩ :=
    exists_signedLetterValues E model distinct tags cart inverseEdges target assigned
  obtain ⟨hom, hHom, single⟩ := exists_evaluationHomomorphism E model omegaSpec wordsSpec inverseMap symm
    empty reducedMembers (fun a b c hc => ((sourceProduct a b c).mp hc).2.2) target valueMaps opposite
  have homSpec := (realize_groupHomomorphism E ![reduced, carrier, sourceOp, targetOp, zero, unit, hom]
    0 1 2 3 4 5 6).mp hHom
  have agreement : ExtendsGeneratorMap E genMap assignment hom := by
    intro a x y hx hy
    obtain ⟨letter, pair, append⟩ := (realize_generatorWord E ![pos, zero, a, x] 0 1 2 3).mp ((genEdges a x).mp hx).2
    have into := (realize_mapsTo E ![genMap, generators, reduced] 0 1 2).mp genMaps
    exact single letter x y (into.2 a x ((genEdges a x).mp hx).1 hx) append (positive a letter y pair hy)
  refine ⟨hom, ⟨homSpec, agreement⟩, ?_⟩
  rintro other ⟨otherHom, otherExtends⟩
  exact homomorphisms_eq_of_extend_generators E model omegaSpec wordsSpec inverseMap inverseEdges symm tags cart
    empty reducedMembers (fun a b c ha hb prod => (sourceProduct a b c).mpr ⟨ha, hb, prod⟩)
    genEdges target assigned otherHom homSpec otherExtends agreement

end OAI.PartitionConsistency.InternalFreeUniversalProperty
