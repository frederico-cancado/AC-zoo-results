import InternalLinearCombinationStep

/-!
# First-order finite linear combinations and bases

A finite combination uses an internal natural-number length, a scalar
coefficient function, and an injection of positions into the candidate basis.
Its evaluation is an internal word fold using the linear-combination step.
The basis predicate requires spanning and uniqueness of the zero combination.
-/

namespace OAI.PartitionConsistency.InternalLinearBasis

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordCodes InternalWordFold

variable {M : Type*} (E : M → M → Prop)

def Combination (w scalars basis alphabet code coefficients : M) : Prop :=
  ∃ length vectors word, E length w ∧
    Realize E ![coefficients, length, scalars] (mapsTo 0 1 2) ∧
    Realize E ![vectors, length, basis] (injection 0 1 2) ∧
    Realize E ![word, length, alphabet] (mapsTo 0 1 2) ∧
    OrderedPairSpec E code length word ∧
    ∀ i, E i length → ∃ scalar vector letter, EdgeSpec E coefficients i scalar ∧
      EdgeSpec E vectors i vector ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter scalar vector

def combination {n : ℕ} (w scalars basis alphabet code coefficients : Fin n) : Formula n :=
  let point : Formula 10 := (Formula.mem 9 6).imp (.ex (.ex (.ex
    ((edge 5 9 10).conj ((edge 7 9 11).conj ((edge 8 9 12).conj (orderedPair 12 10 11)))))))
  let body : Formula 9 := (Formula.mem 6 0).conj ((mapsTo 5 6 1).conj
    ((injection 7 6 2).conj ((mapsTo 8 6 3).conj ((orderedPair 4 6 8).conj (.all point)))))
  rename ![w, scalars, basis, alphabet, code, coefficients] (.ex (.ex (.ex body)) : Formula 6)

theorem realize_combination {n : ℕ} (v : Fin n → M) (w scalars basis alphabet code coefficients : Fin n) :
    Realize E v (combination w scalars basis alphabet code coefficients) ↔
      Combination E (v w) (v scalars) (v basis) (v alphabet) (v code) (v coefficients) := by
  simp [combination, Combination, Realize, realize_mapsTo, realize_injection, realize_orderedPair,
    realize_edge, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

/-- A basis spans through finite folds and has only the trivial finite
linear relation, with each basis vector appearing at most once. -/
def BasisSpec (w scalars vectors basis scalarZero vectorZero alphabet eval : M) : Prop :=
  (∀ x, E x basis → E x vectors) ∧
  (∀ x, E x vectors → ∃ code coefficients,
    Combination E w scalars basis alphabet code coefficients ∧
      WordFold E w alphabet eval vectors vectorZero code x) ∧
  ∀ code coefficients, Combination E w scalars basis alphabet code coefficients →
    WordFold E w alphabet eval vectors vectorZero code vectorZero →
      ∀ i c, EdgeSpec E coefficients i c → c = scalarZero

def linearBasis {n : ℕ} (w scalars vectors basis scalarZero vectorZero alphabet eval : Fin n) : Formula n :=
  let spans : Formula 8 := .all ((Formula.mem 8 2).imp (.ex (.ex
    ((combination 0 1 3 6 9 10).conj (wordFold 0 6 7 2 5 9 8)))))
  let independent : Formula 8 := .all (.all ((combination 0 1 3 6 8 9).imp
    ((wordFold 0 6 7 2 5 8 5).imp (.all (.all ((edge 9 10 11).imp (Formula.equal 11 4)))))))
  rename ![w, scalars, vectors, basis, scalarZero, vectorZero, alphabet, eval]
    ((subset 3 2).conj (spans.conj independent) : Formula 8)

theorem realize_linearBasis {n : ℕ} (v : Fin n → M)
    (w scalars vectors basis scalarZero vectorZero alphabet eval : Fin n) :
    Realize E v (linearBasis w scalars vectors basis scalarZero vectorZero alphabet eval) ↔
      BasisSpec E (v w) (v scalars) (v vectors) (v basis) (v scalarZero) (v vectorZero) (v alphabet) (v eval) := by
  simp [linearBasis, BasisSpec, Realize, realize_subset, realize_combination, realize_wordFold,
    realize_edge, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]

/-- The combination-fold alphabet and transition are exactly the scalar-vector
pairs and the operation `state + scalar • vector`. -/
def CombinationSetup (scalars vectors add action alphabet product eval : M) : Prop :=
  Realize E ![alphabet, scalars, vectors] (cartesian 0 1 2) ∧
  Realize E ![product, vectors, alphabet] (cartesian 0 1 2) ∧
  Realize E ![eval, product, vectors] (mapsTo 0 1 2) ∧
  ∀ state letter result, StepValue E eval state letter result ↔
    E state vectors ∧ E letter alphabet ∧ ∃ scalar vector scaled,
      OrderedPairSpec E letter scalar vector ∧ StepValue E action scalar vector scaled ∧
        StepValue E add state scaled result

def combinationSetup {n : ℕ} (scalars vectors add action alphabet product eval : Fin n) : Formula n :=
  let step : Formula 10 := (stepValue 6 7 8 9).iff
    ((Formula.mem 7 1).conj ((Formula.mem 8 4).conj (.ex (.ex (.ex
      ((orderedPair 8 10 11).conj ((stepValue 3 10 11 12).conj (stepValue 2 7 12 9))))))))
  rename ![scalars, vectors, add, action, alphabet, product, eval]
    ((cartesian 4 0 1).conj ((cartesian 5 1 4).conj
      ((mapsTo 6 5 1).conj (.all (.all (.all step))))) : Formula 7)

theorem realize_combinationSetup {n : ℕ} (v : Fin n → M) (scalars vectors add action alphabet product eval : Fin n) :
    Realize E v (combinationSetup scalars vectors add action alphabet product eval) ↔
      CombinationSetup E (v scalars) (v vectors) (v add) (v action) (v alphabet) (v product) (v eval) := by
  simp [combinationSetup, CombinationSetup, Realize, realize_cartesian, realize_mapsTo,
    realize_stepValue, realize_orderedPair, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]
  intro _ _ _ _
  constructor
  · intro h x y z
    refine ⟨(h x y z).1, ?_⟩
    rintro ⟨hx, hy, s, v, t, order, scale, sum⟩
    exact (h x y z).2 hx hy s v t order scale sum
  · intro h x y z
    refine ⟨(h x y z).mp, ?_⟩
    exact fun hx hy s v t order scale sum => (h x y z).mpr ⟨hx,hy,s,v,t,order,scale,sum⟩

/-- Every pair of suitable operation tables admits a combination setup. -/
theorem exists_combinationSetup (model : Models E ZF)
    {scalars vectors actionProduct action addSquare add : M}
    (actionCart : Realize E ![actionProduct, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, actionProduct, vectors] (mapsTo 0 1 2))
    (addCart : Realize E ![addSquare, vectors, vectors] (cartesian 0 1 2))
    (addMap : Realize E ![add, addSquare, vectors] (mapsTo 0 1 2)) :
    ∃ alphabet product eval, CombinationSetup E scalars vectors add action alphabet product eval :=
  InternalLinearCombinationStep.exists_combinationStep E model actionCart actionMap addCart addMap

end OAI.PartitionConsistency.InternalLinearBasis
