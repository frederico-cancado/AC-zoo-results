import InternalEnumerationReordering
import InternalFiniteOrdinalTypes
import InternalZeroWordFold
import InternalBlockSupport

/-! A fold over a finite set, presented by an internal enumeration. Equality
of results is conditional on the still-open reordering-invariance theorem. -/

namespace OAI.PartitionConsistency.InternalFiniteIndexedFold

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalWordInduction InternalGroupTable
open InternalFiniteSets InternalFiniteOrdinalTypes InternalEnumerationReordering InternalZeroWordFold
open InternalFields InternalFunctionSpaces InternalBlockSupport

variable {M : Type*} (E : M → M → Prop)

def FiniteIndexedFold (w carrier op zero indexSet values result : M) : Prop :=
  ∃ n enumeration letters code, E n w ∧
    Realize E ![enumeration, n, indexSet] (injection 0 1 2) ∧
    Realize E ![enumeration, n, indexSet] (surjection 0 1 2) ∧
    Realize E ![letters, n, carrier] (mapsTo 0 1 2) ∧
    (∀ i a, EdgeSpec E letters i a ↔ E i n ∧ ∃ x, EdgeSpec E enumeration i x ∧ EdgeSpec E values x a) ∧
    OrderedPairSpec E code n letters ∧ WordFold E w carrier op carrier zero code result

def finiteIndexedFold {n : ℕ} (w carrier op zero indexSet values result : Fin n) : Formula n :=
  let letters : Formula 11 := .all (.all ((edge 9 11 12).iff
    ((mem 11 7).conj (.ex ((edge 8 11 13).conj (edge 5 13 12))))))
  let body : Formula 11 := (mem 7 0).conj ((injection 8 7 4).conj ((surjection 8 7 4).conj
    ((mapsTo 9 7 1).conj (letters.conj ((orderedPair 10 7 9).conj
      (wordFold 0 1 2 1 3 10 6))))))
  rename ![w, carrier, op, zero, indexSet, values, result] (.ex (.ex (.ex (.ex body))))

theorem realize_finiteIndexedFold {n : ℕ} (v : Fin n → M)
    (w carrier op zero indexSet values result : Fin n) :
    Realize E v (finiteIndexedFold w carrier op zero indexSet values result) ↔
      FiniteIndexedFold E (v w) (v carrier) (v op) (v zero) (v indexSet) (v values) (v result) := by
  simp [finiteIndexedFold, FiniteIndexedFold, Realize, realize_injection, realize_surjection,
    realize_mapsTo, realize_edge, realize_orderedPair, realize_wordFold, iff_def,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Every finite index set has an enumerated fold. -/
theorem exists_finiteIndexedFold (model : Models E ZF)
    {w carrier square op zero indexSet values : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (finite : Realize E ![indexSet] finiteFormula)
    (valuesMap : Realize E ![values, indexSet, carrier] (mapsTo 0 1 2)) :
    ∃ result, E result carrier ∧ FiniteIndexedFold E w carrier op zero indexSet values result := by
  obtain ⟨w', hw', n, hn, enumeration, enumInj, enumSurj⟩ := (realize_finiteFormula E indexSet).mp finite
  have same := omega_unique E model hw' omegaSpec
  subst w'
  have enumMap := ((realize_injection E ![enumeration, n, indexSet] 0 1 2).mp enumInj).1
  obtain ⟨letters, lettersMap, letterEdge⟩ := exists_composition E model enumMap valuesMap
  obtain ⟨code, pair⟩ := orderedPair_exists E model n letters
  have wordCode : Realize E ![w, carrier, code] (wordCode 0 1 2) :=
    (realize_wordCode E ![w, carrier, code] 0 1 2).mpr ⟨n, hn, letters, lettersMap, pair⟩
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  obtain ⟨result, ⟨resultIn, fold⟩, _⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 wordCode
  exact ⟨result, resultIn, n, enumeration, letters, code, hn, enumInj, enumSurj, lettersMap, letterEdge, pair,
    (realize_wordFold E ![w, carrier, op, carrier, zero, code, result] 0 1 2 3 4 5 6).mp fold⟩

/-- An enumerated fold of zero values is zero, without any reordering
invariance assumption. -/
theorem finiteIndexedFold_zero_of_zeroValues (model : Models E ZF)
    {w carrier square op zero indexSet values result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (fold : FiniteIndexedFold E w carrier op zero indexSet values result)
    (zeros : ∀ x a, E x indexSet → EdgeSpec E values x a → a = zero) : result = zero := by
  obtain ⟨n, en, letters, code, hn, enInj, _, lettersMap, edges, pair, resultFold⟩ := fold
  have enMap := (realize_mapsTo E ![en, n, indexSet] 0 1 2).mp
    ((realize_injection E ![en, n, indexSet] 0 1 2).mp enInj).1
  have allZero : Realize E (Fin.snoc ![zero] code) zeroWord :=
    (realize_zeroWord E zero code).mpr ⟨n, letters, pair, fun i a edge => by
      obtain ⟨hi, x, ex, val⟩ := (edges i a).mp edge
      exact zeros x a (enMap.2 i x hi ex) val⟩
  have codeSpec := (realize_wordCode E ![w, carrier, code] 0 1 2).mpr
    ⟨n, hn, letters, lettersMap, pair⟩
  have zeroFold := wordFold_zeroLetters E model omegaSpec group codeSpec allZero
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  obtain ⟨_, _, unique⟩ := existsUnique_wordFold E model omegaSpec cart group.2.2.1 group.1 codeSpec
  have value (x : M) (h : WordFold E w carrier op carrier zero code x) :
      E x carrier ∧ Realize E ![w, carrier, op, carrier, zero, code, x] (wordFold 0 1 2 3 4 5 6) :=
    ⟨wordFold_result_mem E h, (realize_wordFold E _ 0 1 2 3 4 5 6).mpr h⟩
  exact (unique result (value result resultFold)).trans (unique zero (value zero zeroFold)).symm

/-- A nonzero finite-indexed fold contains a nonzero input value. -/
theorem finiteIndexedFold_nonzero_has_input (model : Models E ZF)
    {w carrier square op zero indexSet values result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (fold : FiniteIndexedFold E w carrier op zero indexSet values result)
    (nonzero : result ≠ zero) : ∃ x a, E x indexSet ∧ EdgeSpec E values x a ∧ a ≠ zero := by
  classical
  by_contra noInput
  apply nonzero
  exact finiteIndexedFold_zero_of_zeroValues E model omegaSpec group fold (by
    intro x a hx edge
    by_contra ha
    exact noInput ⟨x, a, hx, edge, ha⟩)

/-- A nonzero weighted block fold meets the source support, for every
chosen enumeration and without assuming enumeration independence. -/
theorem weightedFiniteIndexedFold_nonzero_meetsSupport (model : Models E ZF)
    {w scalars square add mul zero one domain block source support weights values result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (supportSpec : SupportSpec E domain zero source support)
    (terms : ∀ c a, E c block → EdgeSpec E values c a →
      ∃ coefficient weight, E c domain ∧ EdgeSpec E source c coefficient ∧
        EdgeSpec E weights c weight ∧ StepValue E mul weight coefficient a)
    (fold : FiniteIndexedFold E w scalars add zero block values result)
    (nonzero : result ≠ zero) : ∃ c, E c block ∧ E c support := by
  obtain ⟨c, a, cBlock, edge, aNonzero⟩ :=
    finiteIndexedFold_nonzero_has_input E model omegaSpec field.scalarLaws.addGroup fold nonzero
  obtain ⟨coefficient, weight, cDomain, cSource, cWeight, product⟩ := terms c a cBlock edge
  have weightIn := ((realize_mapsTo E ![weights, domain, scalars] 0 1 2).mp weightMap).2 c weight cDomain cWeight
  have coefficientNonzero : coefficient ≠ zero := by
    intro eq
    subst coefficient
    have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
      (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
        ((realize_cartesian E ![square, scalars] 0 1 1).mp field.scalarLaws.addGroup.2.1)
    have inCarrier : E a scalars := by
      obtain ⟨pair, pairSpec, mulEdge⟩ := product
      have map := (realize_mapsTo E ![mul, square, scalars] 0 1 2).mp field.scalarLaws.mulMap
      exact map.2 pair a (edge_mem_domain E map.1 mulEdge) mulEdge
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart field.scalarLaws.mulMap weightIn field.scalarLaws.addGroup.1
    have same := (unique a ⟨inCarrier, product⟩).trans
      (unique zero ⟨field.scalarLaws.addGroup.1, field.scalarLaws.zeroAbsorbs weight weightIn⟩).symm
    exact aNonzero same
  exact ⟨c, cBlock, (supportSpec c).mpr ⟨cDomain, coefficient, cSource, coefficientNonzero⟩⟩

/-- A graph whose entries are such weighted block folds has finite support
when the source support is finite and the blocks are disjoint. -/
theorem weightedBlockFold_has_finiteSupport (model : Models E ZF)
    {w scalars square add mul zero one domain indices blocks source support weights result : M}
    (omegaSpec : Realize E ![w] (omega 0)) (field : FieldTable E scalars square add mul zero one)
    (weightMap : Realize E ![weights, domain, scalars] (mapsTo 0 1 2))
    (sourceSupport : SupportSpec E domain zero source support)
    (finiteSupport : Realize E ![support] finiteFormula)
    (disjoint : ∀ i j bi bj c, E i indices → E j indices →
      EdgeSpec E blocks i bi → EdgeSpec E blocks j bj → E c bi → E c bj → i = j)
    (entries : ∀ i a, E i indices → EdgeSpec E result i a → ∃ block values,
      EdgeSpec E blocks i block ∧ FiniteIndexedFold E w scalars add zero block values a ∧
      ∀ c v, E c block → EdgeSpec E values c v →
        ∃ coefficient weight, E c domain ∧ EdgeSpec E source c coefficient ∧
          EdgeSpec E weights c weight ∧ StepValue E mul weight coefficient v) :
    ∃ resultSupport, Realize E ![resultSupport] finiteFormula ∧ SupportSpec E indices zero result resultSupport := by
  apply finiteSupport_of_blockLocal E model finiteSupport disjoint
  intro i a hi edge nonzero
  obtain ⟨block, values, blockEdge, fold, terms⟩ := entries i a hi edge
  obtain ⟨c, cBlock, cSupport⟩ := weightedFiniteIndexedFold_nonzero_meetsSupport E model omegaSpec
    field weightMap sourceSupport terms fold nonzero
  exact ⟨block, c, blockEdge, cBlock, cSupport⟩

#print axioms weightedBlockFold_has_finiteSupport

#print axioms weightedFiniteIndexedFold_nonzero_meetsSupport

#print axioms finiteIndexedFold_zero_of_zeroValues
#print axioms finiteIndexedFold_nonzero_has_input

/-- All enumerated folds agree if commutative folds respect the explicitly
stated first-order word-reordering relation. -/
theorem finiteIndexedFold_unique_of_reordering (model : Models E ZF)
    {w carrier op zero indexSet values a b : M}
    (invariant : ∀ x y out out', WordReordering E w carrier x y →
      WordFold E w carrier op carrier zero x out → WordFold E w carrier op carrier zero y out' → out = out')
    (ha : FiniteIndexedFold E w carrier op zero indexSet values a)
    (hb : FiniteIndexedFold E w carrier op zero indexSet values b) : a = b := by
  obtain ⟨n, en, f, x, hn, enInj, enSurj, fMap, fEdge, xPair, xFold⟩ := ha
  obtain ⟨m, em, g, y, hm, emInj, emSurj, gMap, gEdge, yPair, yFold⟩ := hb
  have enS := (realize_surjection E ![en, n, indexSet] 0 1 2).mp enSurj
  have emS := (realize_surjection E ![em, m, indexSet] 0 1 2).mp emSurj
  have enM := (realize_mapsTo E ![en, n, indexSet] 0 1 2).mp enS.1
  have emM := (realize_mapsTo E ![em, m, indexSet] 0 1 2).mp emS.1
  have ranges (z : M) : (∃ i, E i n ∧ EdgeSpec E en i z) ↔
      (∃ j, E j m ∧ EdgeSpec E em j z) := by
    constructor
    · rintro ⟨i, hi, ei⟩
      exact emS.2 z (enM.2 i z hi ei)
    · rintro ⟨j, hj, ej⟩
      exact enS.2 z (emM.2 j z hj ej)
  obtain ⟨p, pInj, pSurj, pEdge⟩ := exists_matchingBijection E model enInj emInj ranges
  have reordering : WordReordering E w carrier x y := by
    refine ⟨n, m, f, g, p, hn, hm, xPair, yPair, fMap, gMap, pInj, pSurj, ?_⟩
    intro i j value ep ef
    obtain ⟨hi, z, eni, emj⟩ := (pEdge i j).mp ep
    obtain ⟨_, z', eni', val⟩ := (fEdge i value).mp ef
    obtain ⟨t, _, unique⟩ := ((realize_functionOn E ![en, n] 0 1).mp enM.1).2 i hi
    have eq := (unique z' eni').trans (unique z eni).symm
    have jDom := edge_mem_domain E emM.1 emj
    exact (gEdge j value).mpr ⟨jDom, z, emj, eq ▸ val⟩
  exact invariant x y a b reordering xFold yFold

/-- Conditional on reordering invariance, the encoded finite-indexed fold is
first-order definable and single-valued in every ZF model. -/
theorem existsUnique_finiteIndexedFold_of_reordering (model : Models E ZF)
    {w carrier square op zero indexSet values : M}
    (omegaSpec : Realize E ![w] (omega 0)) (group : GroupTable E carrier square op zero)
    (finite : Realize E ![indexSet] finiteFormula)
    (valuesMap : Realize E ![values, indexSet, carrier] (mapsTo 0 1 2))
    (invariant : ∀ x y out out', WordReordering E w carrier x y →
      WordFold E w carrier op carrier zero x out → WordFold E w carrier op carrier zero y out' → out = out') :
    ∃! result, Realize E ![w, carrier, op, zero, indexSet, values, result]
      (finiteIndexedFold 0 1 2 3 4 5 6) := by
  obtain ⟨result, _, fold⟩ := exists_finiteIndexedFold E model omegaSpec group finite valuesMap
  refine ⟨result, (realize_finiteIndexedFold E _ 0 1 2 3 4 5 6).mpr fold, ?_⟩
  intro other ho
  exact finiteIndexedFold_unique_of_reordering E model invariant
    ((realize_finiteIndexedFold E _ 0 1 2 3 4 5 6).mp ho) fold

#print axioms existsUnique_finiteIndexedFold_of_reordering

#print axioms exists_finiteIndexedFold
#print axioms finiteIndexedFold_unique_of_reordering

end OAI.PartitionConsistency.InternalFiniteIndexedFold
