import InternalEnumerationReordering
import InternalFiniteOrdinalTypes
import InternalZeroWordFold

/-! A fold over a finite set, presented by an internal enumeration. Equality
of results is conditional on the still-open reordering-invariance theorem. -/

namespace OAI.PartitionConsistency.InternalFiniteIndexedFold

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordFold InternalWordInduction InternalGroupTable
open InternalFiniteSets InternalFiniteOrdinalTypes InternalEnumerationReordering InternalZeroWordFold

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
