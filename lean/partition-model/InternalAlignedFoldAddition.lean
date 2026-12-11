import InternalAlignedWordFolds
import InternalCommutativeMedial

/-! Addition of folds over aligned internal finite words. -/

namespace OAI.PartitionConsistency.InternalAlignedFoldAddition

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalGroupTable
open InternalCommutativeMedial InternalFiniteIndexedFold InternalEnumerationReordering InternalZeroWordFold

variable {M : Type*} (E : M → M → Prop)

/-- Three aligned runs preserve pointwise addition of their states. -/
theorem wordRuns_add (model : Models E ZF)
    {w carrier square op zero n wordA wordB wordC k traceA traceB traceC : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (mapA : Realize E ![wordA, n, carrier] (mapsTo 0 1 2))
    (mapB : Realize E ![wordB, n, carrier] (mapsTo 0 1 2))
    (mapC : Realize E ![wordC, n, carrier] (mapsTo 0 1 2))
    (letters : ∀ i a b c, E i n → EdgeSpec E wordA i a → EdgeSpec E wordB i b →
      EdgeSpec E wordC i c → StepValue E op a b c)
    (runA : RunOn E op carrier zero n wordA k traceA)
    (runB : RunOn E op carrier zero n wordB k traceB)
    (runC : RunOn E op carrier zero n wordC k traceC) :
    ∀ i, E i k → ∀ a b c, EdgeSpec E traceA i a → EdgeSpec E traceB i b →
      EdgeSpec E traceC i c → StepValue E op a b c := by
  obtain ⟨j, hj, hSucc⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 n hn
  have hk : E k w := (successor_unique E model runA.1 hSucc).symm ▸ hj
  have ordW := omega_is_ordinal E model omegaSpec
  have ordK := ordinal_of_mem E model ordW hk
  have wordAInfo := (realize_mapsTo E ![wordA, n, carrier] 0 1 2).mp mapA
  have wordBInfo := (realize_mapsTo E ![wordB, n, carrier] 0 1 2).mp mapB
  have wordCInfo := (realize_mapsTo E ![wordC, n, carrier] 0 1 2).mp mapC
  have wordATotal := ((realize_functionOn E ![wordA, n] 0 1).mp wordAInfo.1).2
  have wordBTotal := ((realize_functionOn E ![wordB, n] 0 1).mp wordBInfo.1).2
  have wordCTotal := ((realize_functionOn E ![wordC, n] 0 1).mp wordCInfo.1).2
  have aInfo := (realize_mapsTo E ![traceA, k, carrier] 0 1 2).mp runA.2.1
  have bInfo := (realize_mapsTo E ![traceB, k, carrier] 0 1 2).mp runB.2.1
  have cInfo := (realize_mapsTo E ![traceC, k, carrier] 0 1 2).mp runC.2.1
  have aTotal := ((realize_functionOn E ![traceA, k] 0 1).mp aInfo.1).2
  have bTotal := ((realize_functionOn E ![traceB, k] 0 1).mp bInfo.1).2
  have cTotal := ((realize_functionOn E ![traceC, k] 0 1).mp cInfo.1).2
  let p : Formula 6 := .all (.all (.all ((mem 5 0).imp
    ((edge 1 5 6).imp ((edge 2 5 7).imp ((edge 3 5 8).imp (stepValue 4 6 7 8)))))))
  have meaning (i : M) : Realize E (Fin.snoc ![k, traceA, traceB, traceC, op] i) p ↔
      ∀ a b c, E i k → EdgeSpec E traceA i a → EdgeSpec E traceB i b → EdgeSpec E traceC i c → StepValue E op a b c := by
    simp [p, Realize, realize_edge, realize_stepValue, Fin.snoc, Fin.castPred, Fin.castLT]
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have all := omega_induction E model omegaSpec p ![k, traceA, traceB, traceC, op] (by
    intro i _ empty
    apply (meaning i).mpr
    intro a b c hi ea eb ec
    obtain ⟨_, _, ua⟩ := aTotal i hi
    obtain ⟨_, _, ub⟩ := bTotal i hi
    obtain ⟨_, _, uc⟩ := cTotal i hi
    have eqA := (ua a ea).trans (ua zero (runA.2.2.1 i empty)).symm
    have eqB := (ub b eb).trans (ub zero (runB.2.2.1 i empty)).symm
    have eqC := (uc c ec).trans (uc zero (runC.2.2.1 i empty)).symm
    subst a
    subst b
    subst c
    exact (group.2.2.2.2.1 zero group.1).1) (by
    intro i j _ _ next ih
    apply (meaning j).mpr
    intro a' b' c' hj ea' eb' ec'
    have hiK := ordinal_transitive E ordK hj ((next i).mpr (.inr rfl))
    have hiN : E i n := ((runA.1 i).mp hiK).elim id (fun eq => by
      subst n
      have same := successor_unique E model next runA.1
      exact (mem_irrefl E model k (same ▸ hj)).elim)
    obtain ⟨a, ea, _⟩ := aTotal i hiK
    obtain ⟨b, eb, _⟩ := bTotal i hiK
    obtain ⟨c, ec, _⟩ := cTotal i hiK
    obtain ⟨la, ela, _⟩ := wordATotal i hiN
    obtain ⟨lb, elb, _⟩ := wordBTotal i hiN
    obtain ⟨lc, elc, _⟩ := wordCTotal i hiN
    have sumOld := (meaning i).mp ih a b c hiK ea eb ec
    have sumLetters := letters i la lb lc hiN ela elb elc
    have aStep := runA.2.2.2 i j a la a' hiN next ea ela ea'
    have bStep := runB.2.2.2 i j b lb b' hiN next eb elb eb'
    have cStep := runC.2.2.2 i j c lc c' hiN next ec elc ec'
    have aIn := aInfo.2 i a hiK ea
    have bIn := bInfo.2 i b hiK eb
    have laIn := wordAInfo.2 i la hiN ela
    have lbIn := wordBInfo.2 i lb hiN elb
    have a'In := aInfo.2 j a' hj ea'
    have b'In := bInfo.2 j b' hj eb'
    obtain ⟨s, ⟨_, step⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 a'In b'In
    have same := commutative_medial E model group comm aIn bIn laIn lbIn sumOld sumLetters aStep bStep cStep step
    exact same.symm ▸ step)
  intro i hi a b c ea eb ec
  exact (meaning i).mp (all i (ordinal_transitive E ordW hk hi)) a b c hi ea eb ec

/-- The fold of a positionwise sum is the sum of the folds, for three
supplied equal-length internal words. -/
theorem wordFold_add_aligned (model : Models E ZF)
    {w carrier square op zero n wordA wordB wordC codeA codeB codeC outA outB outC : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (pairA : OrderedPairSpec E codeA n wordA) (pairB : OrderedPairSpec E codeB n wordB)
    (pairC : OrderedPairSpec E codeC n wordC)
    (foldA : WordFold E w carrier op carrier zero codeA outA)
    (foldB : WordFold E w carrier op carrier zero codeB outB)
    (foldC : WordFold E w carrier op carrier zero codeC outC)
    (letters : ∀ i a b c, E i n → EdgeSpec E wordA i a → EdgeSpec E wordB i b →
      EdgeSpec E wordC i c → StepValue E op a b c) : StepValue E op outA outB outC := by
  obtain ⟨na, wa, traceA, wrA, pA, edgeA⟩ := foldA
  obtain ⟨lenA, wordEqA⟩ := orderedPair_injective E pA pairA
  subst na
  subst wa
  obtain ⟨nb, wb, traceB, wrB, pB, edgeB⟩ := foldB
  obtain ⟨lenB, wordEqB⟩ := orderedPair_injective E pB pairB
  subst nb
  subst wb
  obtain ⟨nc, wc, traceC, wrC, pC, edgeC⟩ := foldC
  obtain ⟨lenC, wordEqC⟩ := orderedPair_injective E pC pairC
  subst nc
  subst wc
  obtain ⟨na, wa, k, hn, pA, mapA, runA⟩ := wrA
  obtain ⟨lenA, wordEqA⟩ := orderedPair_injective E pA pairA
  subst na
  subst wa
  obtain ⟨nb, wb, k', _, pB, mapB, runB⟩ := wrB
  obtain ⟨lenB, wordEqB⟩ := orderedPair_injective E pB pairB
  subst nb
  subst wb
  obtain ⟨nc, wc, k'', _, pC, mapC, runC⟩ := wrC
  obtain ⟨lenC, wordEqC⟩ := orderedPair_injective E pC pairC
  subst nc
  subst wc
  have eqB := successor_unique E model runB.1 runA.1
  have eqC := successor_unique E model runC.1 runA.1
  subst k'
  subst k''
  have inK : E n k := (runA.1 n).mpr (.inr rfl)
  exact wordRuns_add E model omegaSpec hn group comm mapA mapB mapC letters runA runB runC
    n inK outA outB outC edgeA edgeB edgeC

/-- Finite folds respect pointwise addition, including when their supplied
enumerations differ, assuming reordering invariance. -/
theorem finiteIndexedFold_add_of_pointwise (model : Models E ZF)
    {w carrier square op zero indexSet valuesA valuesB valuesC sumA sumB sumC : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (valuesBMap : Realize E ![valuesB, indexSet, carrier] (mapsTo 0 1 2))
    (valuesCMap : Realize E ![valuesC, indexSet, carrier] (mapsTo 0 1 2))
    (pointwise : ∀ c a b d, E c indexSet → EdgeSpec E valuesA c a → EdgeSpec E valuesB c b →
      EdgeSpec E valuesC c d → StepValue E op a b d)
    (foldA : FiniteIndexedFold E w carrier op zero indexSet valuesA sumA)
    (foldB : FiniteIndexedFold E w carrier op zero indexSet valuesB sumB)
    (foldC : FiniteIndexedFold E w carrier op zero indexSet valuesC sumC)
    (invariant : ∀ x y a b, WordReordering E w carrier x y →
      WordFold E w carrier op carrier zero x a → WordFold E w carrier op carrier zero y b → a = b) :
    StepValue E op sumA sumB sumC := by
  obtain ⟨n, enumeration, wordA, codeA, hn, enumInj, enumSurj, mapA, valuesAEdges, pairA, wordFoldA⟩ := foldA
  have enumMap := ((realize_injection E ![enumeration, n, indexSet] 0 1 2).mp enumInj).1
  have enumInfo := (realize_mapsTo E ![enumeration, n, indexSet] 0 1 2).mp enumMap
  obtain ⟨wordB, mapB, valuesBEdges⟩ := exists_composition E model enumMap valuesBMap
  obtain ⟨wordC, mapC, valuesCEdges⟩ := exists_composition E model enumMap valuesCMap
  obtain ⟨codeB, pairB⟩ := orderedPair_exists E model n wordB
  obtain ⟨codeC, pairC⟩ := orderedPair_exists E model n wordC
  have codeBSpec := (realize_wordCode E ![w, carrier, codeB] 0 1 2).mpr ⟨n, hn, wordB, mapB, pairB⟩
  have codeCSpec := (realize_wordCode E ![w, carrier, codeC] 0 1 2).mpr ⟨n, hn, wordC, mapC, pairC⟩
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  obtain ⟨canonicalB, ⟨_, foldB'⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeBSpec
  obtain ⟨canonicalC, ⟨_, foldC'⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeCSpec
  have wordFoldB : WordFold E w carrier op carrier zero codeB canonicalB :=
    (realize_wordFold E ![w, carrier, op, carrier, zero, codeB, canonicalB] 0 1 2 3 4 5 6).mp foldB'
  have wordFoldC : WordFold E w carrier op carrier zero codeC canonicalC :=
    (realize_wordFold E ![w, carrier, op, carrier, zero, codeC, canonicalC] 0 1 2 3 4 5 6).mp foldC'
  have canonicalFoldB : FiniteIndexedFold E w carrier op zero indexSet valuesB canonicalB :=
    ⟨n, enumeration, wordB, codeB, hn, enumInj, enumSurj, mapB, valuesBEdges, pairB, wordFoldB⟩
  have canonicalFoldC : FiniteIndexedFold E w carrier op zero indexSet valuesC canonicalC :=
    ⟨n, enumeration, wordC, codeC, hn, enumInj, enumSurj, mapC, valuesCEdges, pairC, wordFoldC⟩
  have eqB := finiteIndexedFold_unique_of_reordering E model invariant canonicalFoldB foldB
  have eqC := finiteIndexedFold_unique_of_reordering E model invariant canonicalFoldC foldC
  have aligned (i a b c : M) (hi : E i n) (ea : EdgeSpec E wordA i a)
      (eb : EdgeSpec E wordB i b) (ec : EdgeSpec E wordC i c) : StepValue E op a b c := by
    obtain ⟨_, x, ex, va⟩ := (valuesAEdges i a).mp ea
    obtain ⟨_, y, ey, vb⟩ := (valuesBEdges i b).mp eb
    obtain ⟨_, z, ez, vc⟩ := (valuesCEdges i c).mp ec
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![enumeration, n] 0 1).mp enumInfo.1).2 i hi
    have xy := (unique y ey).trans (unique x ex).symm
    have xz := (unique z ez).trans (unique x ex).symm
    subst y
    subst z
    exact pointwise x a b c (enumInfo.2 i x hi ex) va vb vc
  have result := wordFold_add_aligned E model omegaSpec group comm pairA pairB pairC wordFoldA wordFoldB wordFoldC aligned
  exact eqC ▸ eqB ▸ result

#print axioms finiteIndexedFold_add_of_pointwise

#print axioms wordFold_add_aligned

end OAI.PartitionConsistency.InternalAlignedFoldAddition
