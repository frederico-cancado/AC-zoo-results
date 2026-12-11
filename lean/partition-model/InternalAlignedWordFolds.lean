import InternalWordFoldSimulation
import InternalFiniteIndexedFold

/-! Simulation of folds over different, positionwise-related internal words. -/

namespace OAI.PartitionConsistency.InternalAlignedWordFolds

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold
open InternalGroupTable InternalFiniteIndexedFold InternalZeroWordFold

variable {M : Type*} (E : M → M → Prop)

theorem wordRuns_simulate_aligned (model : Models E ZF)
    {w alphabetA alphabetB opA opB statesA statesB initialA initialB n wordA wordB k traceA traceB relationGraph : M}
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w)
    (hWordA : Realize E ![wordA, n, alphabetA] (mapsTo 0 1 2))
    (hWordB : Realize E ![wordB, n, alphabetB] (mapsTo 0 1 2))
    (letterRelation : M → M → Prop)
    (aligned : ∀ i la lb, E i n → EdgeSpec E wordA i la → EdgeSpec E wordB i lb → letterRelation la lb)
    (hA : RunOn E opA statesA initialA n wordA k traceA)
    (hB : RunOn E opB statesB initialB n wordB k traceB)
    (base : EdgeSpec E relationGraph initialA initialB)
    (step : ∀ a b la lb a' b', E a statesA → E b statesB → E la alphabetA → E lb alphabetB →
      letterRelation la lb → EdgeSpec E relationGraph a b → StepValue E opA a la a' → StepValue E opB b lb b' →
      EdgeSpec E relationGraph a' b') :
    ∀ i, E i k → ∀ a b, EdgeSpec E traceA i a → EdgeSpec E traceB i b → EdgeSpec E relationGraph a b := by
  obtain ⟨j, hj, hSucc⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 n hn
  have hk : E k w := (successor_unique E model hA.1 hSucc).symm ▸ hj
  have ordW := omega_is_ordinal E model hOmega
  have ordK := ordinal_of_mem E model ordW hk
  have wordMapA := (realize_mapsTo E ![wordA, n, alphabetA] 0 1 2).mp hWordA
  have wordMapB := (realize_mapsTo E ![wordB, n, alphabetB] 0 1 2).mp hWordB
  have wordTotalA := ((realize_functionOn E ![wordA, n] 0 1).mp wordMapA.1).2
  have wordTotalB := ((realize_functionOn E ![wordB, n] 0 1).mp wordMapB.1).2
  have aMap := (realize_mapsTo E ![traceA, k, statesA] 0 1 2).mp hA.2.1
  have bMap := (realize_mapsTo E ![traceB, k, statesB] 0 1 2).mp hB.2.1
  have aTotal := ((realize_functionOn E ![traceA, k] 0 1).mp aMap.1).2
  have bTotal := ((realize_functionOn E ![traceB, k] 0 1).mp bMap.1).2
  let invariant : Formula 5 := .all (.all ((Formula.mem 4 0).imp
    ((edge 1 4 5).imp ((edge 2 4 6).imp (edge 3 5 6)))))
  have calibrated (i : M) : Realize E (Fin.snoc (![k, traceA, traceB, relationGraph] : Fin 4 → M) i) invariant ↔
      ∀ a b, E i k → EdgeSpec E traceA i a → EdgeSpec E traceB i b → EdgeSpec E relationGraph a b := by
    simp [invariant, Realize, realize_edge, Fin.snoc, Fin.castPred, Fin.castLT]
  have all := omega_induction E model hOmega invariant ![k, traceA, traceB, relationGraph] (by
    intro i _ hi
    apply (calibrated i).mpr
    intro a b hiK ha hb
    obtain ⟨u, _, uniqueA⟩ := aTotal i hiK
    obtain ⟨v, _, uniqueB⟩ := bTotal i hiK
    have ea : a = initialA := (uniqueA a ha).trans (uniqueA initialA (hA.2.2.1 i hi)).symm
    have eb : b = initialB := (uniqueB b hb).trans (uniqueB initialB (hB.2.2.1 i hi)).symm
    exact ea.symm ▸ eb.symm ▸ base) (by
    intro i j _ _ hNext ih
    apply (calibrated j).mpr
    intro a' b' hjK ha' hb'
    have hiK := ordinal_transitive E ordK hjK ((hNext i).mpr (.inr rfl))
    have hiN : E i n := ((hA.1 i).mp hiK).elim id (fun eq => by
      subst n
      have eq := successor_unique E model hNext hA.1
      exact (mem_irrefl E model k (eq ▸ hjK)).elim)
    obtain ⟨a, ha, _⟩ := aTotal i hiK
    obtain ⟨b, hb, _⟩ := bTotal i hiK
    obtain ⟨la, hla, _⟩ := wordTotalA i hiN
    obtain ⟨lb, hlb, _⟩ := wordTotalB i hiN
    have related := (calibrated i).mp ih a b hiK ha hb
    exact step a b la lb a' b' (aMap.2 i a hiK ha) (bMap.2 i b hiK hb)
      (wordMapA.2 i la hiN hla) (wordMapB.2 i lb hiN hlb) (aligned i la lb hiN hla hlb) related
      (hA.2.2.2 i j a la a' hiN hNext ha hla ha')
      (hB.2.2.2 i j b lb b' hiN hNext hb hlb hb'))
  intro i hi a b ha hb
  exact (calibrated i).mp (all i (ordinal_transitive E ordW hk hi)) a b hi ha hb


/-- Corresponding final values are related for two equal-length word codes
whose letters are related position by position. -/
theorem wordFold_simulate_aligned (model : Models E ZF)
    {w alphabetA alphabetB opA opB statesA statesB initialA initialB n wordA wordB codeA codeB
      resultA resultB relationGraph : M}
    (hOmega : Realize E ![w] (omega 0))
    (pairA : OrderedPairSpec E codeA n wordA) (pairB : OrderedPairSpec E codeB n wordB)
    (foldA : WordFold E w alphabetA opA statesA initialA codeA resultA)
    (foldB : WordFold E w alphabetB opB statesB initialB codeB resultB)
    (letterRelation : M → M → Prop)
    (aligned : ∀ i la lb, E i n → EdgeSpec E wordA i la → EdgeSpec E wordB i lb → letterRelation la lb)
    (base : EdgeSpec E relationGraph initialA initialB)
    (step : ∀ a b la lb a' b', E a statesA → E b statesB → E la alphabetA → E lb alphabetB →
      letterRelation la lb → EdgeSpec E relationGraph a b → StepValue E opA a la a' → StepValue E opB b lb b' →
      EdgeSpec E relationGraph a' b') : EdgeSpec E relationGraph resultA resultB := by
  obtain ⟨na, wa, traceA, runA, pA, resultEdgeA⟩ := foldA
  obtain ⟨lenEqA, wordEqA⟩ := orderedPair_injective E pA pairA
  subst na
  subst wa
  obtain ⟨nb, wb, traceB, runB, pB, resultEdgeB⟩ := foldB
  obtain ⟨lenEqB, wordEqB⟩ := orderedPair_injective E pB pairB
  subst nb
  subst wb
  obtain ⟨na, wa, k, hn, pA, wordMapA, runA⟩ := runA
  obtain ⟨lenEqA, wordEqA⟩ := orderedPair_injective E pA pairA
  subst na
  subst wa
  obtain ⟨nb, wb, k', _, pB, wordMapB, runB⟩ := runB
  obtain ⟨lenEqB, wordEqB⟩ := orderedPair_injective E pB pairB
  subst nb
  subst wb
  have eqK := successor_unique E model runB.1 runA.1
  subst k'
  have inK : E n k := (runA.1 n).mpr (.inr rfl)
  exact wordRuns_simulate_aligned E model hOmega hn wordMapA wordMapB letterRelation aligned runA runB base step
    n inK resultA resultB resultEdgeA resultEdgeB

/-- An operation-preserving internal graph carries an aligned finite fold
to the fold of the image letters. This is the homomorphism calculation
needed to normalize weights using a scalar functional. -/
theorem wordFold_operationHom (model : Models E ZF)
    {w carrierA carrierB opA opB zeroA zeroB n wordA wordB codeA codeB outA outB hom : M}
    (hOmega : Realize E ![w] (omega 0))
    (pairA : OrderedPairSpec E codeA n wordA) (pairB : OrderedPairSpec E codeB n wordB)
    (foldA : WordFold E w carrierA opA carrierA zeroA codeA outA)
    (foldB : WordFold E w carrierB opB carrierB zeroB codeB outB)
    (letterImages : ∀ i x y, E i n → EdgeSpec E wordA i x → EdgeSpec E wordB i y → EdgeSpec E hom x y)
    (zeroImage : EdgeSpec E hom zeroA zeroB)
    (operationImage : ∀ x y x' y' z z', E x carrierA → E y carrierA → E x' carrierB → E y' carrierB →
      EdgeSpec E hom x x' → EdgeSpec E hom y y' → StepValue E opA x y z → StepValue E opB x' y' z' →
      EdgeSpec E hom z z') : EdgeSpec E hom outA outB := by
  apply wordFold_simulate_aligned E model hOmega pairA pairB foldA foldB (EdgeSpec E hom) letterImages zeroImage
  intro x x' y y' z z' hx hx' hy hy' hyImage hxImage stepA stepB
  exact operationImage x y x' y' z z' hx hy hx' hy' hxImage hyImage stepA stepB

/-- If an operation homomorphism sends a finite vector fold to one, its
pointwise images form a normalized finite-indexed scalar fold. -/
theorem exists_normalizedImageFold (model : Models E ZF)
    {w carrierA carrierB squareB opA opB zeroA zeroB one indexSet units vectorSum hom : M}
    (hOmega : Realize E ![w] (omega 0)) (groupB : GroupTable E carrierB squareB opB zeroB)
    (unitsMap : Realize E ![units, indexSet, carrierA] (mapsTo 0 1 2))
    (homMap : Realize E ![hom, carrierA, carrierB] (mapsTo 0 1 2))
    (vectorFold : FiniteIndexedFold E w carrierA opA zeroA indexSet units vectorSum)
    (zeroImage : EdgeSpec E hom zeroA zeroB) (sumImage : EdgeSpec E hom vectorSum one)
    (operationImage : ∀ x y x' y' z z', E x carrierA → E y carrierA → E x' carrierB → E y' carrierB →
      EdgeSpec E hom x x' → EdgeSpec E hom y y' → StepValue E opA x y z → StepValue E opB x' y' z' →
      EdgeSpec E hom z z') :
    ∃ weights, Realize E ![weights, indexSet, carrierB] (mapsTo 0 1 2) ∧
      (∀ c a, EdgeSpec E weights c a ↔ E c indexSet ∧ ∃ vector,
        EdgeSpec E units c vector ∧ EdgeSpec E hom vector a) ∧
      FiniteIndexedFold E w carrierB opB zeroB indexSet weights one := by
  obtain ⟨n, enumeration, vectorLetters, vectorCode, hn, enumInj, enumSurj, vectorMap,
    vectorEdges, vectorPair, vectorWordFold⟩ := vectorFold
  obtain ⟨weights, weightsMap, weightsEdges⟩ := exists_composition E model unitsMap homMap
  obtain ⟨scalarLetters, scalarMap, scalarEdges⟩ := exists_composition E model vectorMap homMap
  obtain ⟨scalarCode, scalarPair⟩ := orderedPair_exists E model n scalarLetters
  have scalarCodeSpec := (realize_wordCode E ![w, carrierB, scalarCode] 0 1 2).mpr
    ⟨n, hn, scalarLetters, scalarMap, scalarPair⟩
  have cart : Realize E ![squareB, carrierB, carrierB] (cartesian 0 1 2) :=
    (realize_cartesian E ![squareB, carrierB, carrierB] 0 1 2).mpr
      ((realize_cartesian E ![squareB, carrierB] 0 1 1).mp groupB.2.1)
  obtain ⟨out, ⟨_, scalarFold⟩, _⟩ := existsUnique_wordFold E model hOmega cart groupB.2.2.1 groupB.1 scalarCodeSpec
  have scalarFold' : WordFold E w carrierB opB carrierB zeroB scalarCode out :=
    (realize_wordFold E ![w, carrierB, opB, carrierB, zeroB, scalarCode, out] 0 1 2 3 4 5 6).mp scalarFold
  have vectorFunction := ((realize_mapsTo E ![vectorLetters, n, carrierA] 0 1 2).mp vectorMap).1
  have aligned (i x y : M) (hi : E i n) (ex : EdgeSpec E vectorLetters i x)
      (ey : EdgeSpec E scalarLetters i y) : EdgeSpec E hom x y := by
    obtain ⟨_, x', ex', hy⟩ := (scalarEdges i y).mp ey
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![vectorLetters, n] 0 1).mp vectorFunction).2 i hi
    have eq := (unique x' ex').trans (unique x ex).symm
    exact eq ▸ hy
  have resultImage := wordFold_operationHom E model hOmega vectorPair scalarPair vectorWordFold scalarFold'
    aligned zeroImage operationImage
  have homFunction := ((realize_mapsTo E ![hom, carrierA, carrierB] 0 1 2).mp homMap).1
  have sumIn := wordFold_result_mem E vectorWordFold
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![hom, carrierA] 0 1).mp homFunction).2 vectorSum sumIn
  have outEq := (unique out resultImage).trans (unique one sumImage).symm
  subst out
  have enumMap := (realize_mapsTo E ![enumeration, n, indexSet] 0 1 2).mp
    ((realize_injection E ![enumeration, n, indexSet] 0 1 2).mp enumInj).1
  have scalarValues (i a : M) : EdgeSpec E scalarLetters i a ↔ E i n ∧ ∃ c,
      EdgeSpec E enumeration i c ∧ EdgeSpec E weights c a := by
    constructor
    · intro edge
      obtain ⟨hi, vector, ev, ea⟩ := (scalarEdges i a).mp edge
      obtain ⟨_, c, ec, eu⟩ := (vectorEdges i vector).mp ev
      exact ⟨hi, c, ec, (weightsEdges c a).mpr ⟨enumMap.2 i c hi ec, vector, eu, ea⟩⟩
    · rintro ⟨hi, c, ec, ea⟩
      obtain ⟨_, vector, eu, eh⟩ := (weightsEdges c a).mp ea
      exact (scalarEdges i a).mpr ⟨hi, vector, (vectorEdges i vector).mpr ⟨hi, c, ec, eu⟩, eh⟩
  exact ⟨weights, weightsMap, weightsEdges, n, enumeration, scalarLetters, scalarCode, hn,
    enumInj, enumSurj, scalarMap, scalarValues, scalarPair, scalarFold'⟩

#print axioms exists_normalizedImageFold

#print axioms wordFold_operationHom

#print axioms wordFold_simulate_aligned

end OAI.PartitionConsistency.InternalAlignedWordFolds
