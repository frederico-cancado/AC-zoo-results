/-
AC ZOO, Frederico Cançado, CC BY 4.0. The set-theoretic definitions
adapt OpenAI's Apache-2.0 sources. See the provenance and licence links
in the README and the notices in the corresponding Challenge.
-/
module

public import ACZoo.Part23

/-!
The formulas below mirror the independent Challenge in a separate namespace.
Lean can share the proofs of bounds on finite variable indices differently in
different files. Keeping their order fixed makes the exported terms comparable.
We prove equality of the axiom sets, then check each sentence by reflexivity
before applying the corresponding first-order theorem from the archive.
-/

public section

namespace ACZoo.Basis

open OAI.PartitionConsistency

namespace SetLanguage
open OAI.PartitionConsistency.Formula

/-- `a ⊆ b`. -/
@[expose] def subset {n} (a b : Fin n) : Formula n :=
  rename ![a, b] (Formula.all ((Formula.mem 2 0).imp (Formula.mem 2 1)) : Formula 2)

/-- `a = ∅`. -/
@[expose] def empty {n} (a : Fin n) : Formula n :=
  rename ![a] (Formula.all (Formula.mem 1 0).neg : Formula 1)

/-- `a ≠ ∅`, stated as existence of a member. -/
@[expose] def nonempty {n} (a : Fin n) : Formula n :=
  rename ![a] (Formula.ex (Formula.mem 1 0) : Formula 1)

/-- `p = {x,y}`. -/
@[expose] def unorderedPair {n} (p x y : Fin n) : Formula n :=
  rename ![p, x, y]
    (Formula.all ((Formula.mem 3 0).iff ((Formula.equal 3 1).disj (Formula.equal 3 2))) : Formula 3)

/-- `b = a ∪ {a}`. -/
@[expose] def successor {n} (b a : Fin n) : Formula n :=
  rename ![b, a]
    (Formula.all ((Formula.mem 2 0).iff ((Formula.mem 2 1).disj (Formula.equal 2 1))) : Formula 2)

/-- The Kuratowski pair satisfies `p = {{x},{x,y}}`. -/
@[expose] def orderedPair {n} (p x y : Fin n) : Formula n :=
  rename ![p, x, y]
    (Formula.ex (Formula.ex ((unorderedPair 3 1 1).conj
      ((unorderedPair 4 1 2).conj (unorderedPair 0 3 4)))) : Formula 3)

/-- The internal graph relation `⟨x,y⟩ ∈ f`. -/
@[expose] def edge {n} (f x y : Fin n) : Formula n :=
  rename ![f, x, y]
    (Formula.ex ((Formula.mem 3 0).conj (orderedPair 3 1 2)) : Formula 3)

/-- `f` is a set graph of a function whose domain is exactly `d`.
All entries are pairs with first component in `d`, and every element of `d` has a unique image. -/
@[expose] def functionOn {n} (f d : Fin n) : Formula n :=
  rename ![f, d]
    ((Formula.all ((Formula.mem 2 0).imp
        (Formula.ex (Formula.ex ((Formula.mem 3 1).conj (orderedPair 2 3 4)))))).conj
      (Formula.all ((Formula.mem 2 1).imp
        (Formula.ex ((edge 0 2 3).conj (Formula.all ((edge 0 2 4).imp (Formula.equal 4 3))))))) : Formula 2)

/-- Internal set function `f : d → r`. -/
@[expose] def mapsTo {n} (f d r : Fin n) : Formula n :=
  rename ![f, d, r]
    ((functionOn 0 1).conj
      (Formula.all (Formula.all ((Formula.mem 3 1).imp ((edge 0 3 4).imp (Formula.mem 4 2))))) : Formula 3)

/-- Internal set injection `f : d ↪ r`. -/
@[expose] def injection {n} (f d r : Fin n) : Formula n :=
  rename ![f, d, r]
    ((mapsTo 0 1 2).conj
      (Formula.all (Formula.all (.all
        ((Formula.mem 3 1).imp ((Formula.mem 4 1).imp
          (((edge 0 3 5).conj (edge 0 4 5)).imp (Formula.equal 3 4))))))) : Formula 3)

/-- A choice function on the set `A` of nonempty sets. -/
@[expose] def choiceOn {n} (c A : Fin n) : Formula n :=
  rename ![c, A]
    ((functionOn 0 1).conj
      (Formula.all ((Formula.mem 2 1).imp (Formula.ex ((edge 0 2 3).conj (Formula.mem 3 2))))) : Formula 2)

/-- Ordinary Choice for every set of nonempty sets. -/
@[expose] def AC : Sentence :=
  Formula.all ((Formula.all ((Formula.mem 1 0).imp (nonempty 1))).imp (Formula.ex (choiceOn 1 0)))

/-- Sets with precisely the same elements are equal. -/
@[expose] def extensionality : Sentence :=
  Formula.all (Formula.all ((Formula.all ((Formula.mem 2 0).iff (Formula.mem 2 1))).imp (Formula.equal 0 1)))

/-- An empty set exists. -/
@[expose] def emptySet : Sentence := Formula.ex (empty 0)

/-- For each pair of sets, their unordered pair exists. -/
@[expose] def pairing : Sentence := Formula.all (Formula.all (Formula.ex (unorderedPair 2 0 1)))

/-- Every set has a union. -/
@[expose] def union : Sentence :=
  Formula.all (Formula.ex (Formula.all ((Formula.mem 2 1).iff (Formula.ex ((Formula.mem 3 0).conj (Formula.mem 2 3))))))

/-- Every set has a set of all its subsets. -/
@[expose] def powerSet : Sentence := Formula.all (Formula.ex (Formula.all ((Formula.mem 2 1).iff (subset 2 0))))

/-- An inductive set containing the empty set exists. -/
@[expose] def infinity : Sentence :=
  Formula.ex ((Formula.ex ((Formula.mem 1 0).conj (empty 1))).conj
    (Formula.all ((Formula.mem 1 0).imp (Formula.ex ((Formula.mem 2 0).conj (successor 2 1))))))

/-- Every nonempty set has an element disjoint from it. -/
@[expose] def foundation : Sentence :=
  Formula.all ((nonempty 0).imp
    (Formula.ex ((Formula.mem 1 0).conj (Formula.all ((Formula.mem 2 1).imp (Formula.mem 2 0).neg)))))

/-- The instance of Separation for an entirely arbitrary formula `p(params,x)`.
All parameters are universally closed. Neither the quantifier complexity of
`p` nor the number of parameters is bounded. -/
@[expose] def separation {n} (p : Formula (n + 1)) : Sentence :=
  let A : Fin (n + 3) := (Fin.last n).castSucc.castSucc
  let B : Fin (n + 3) := (Fin.last (n + 1)).castSucc
  let x : Fin (n + 3) := Fin.last (n + 2)
  let r : Fin (n + 1) → Fin (n + 3) :=
    Fin.lastCases x (fun i => i.castSucc.castSucc.castSucc)
  close (Formula.all (Formula.ex (Formula.all ((Formula.mem x B).iff ((Formula.mem x A).conj (rename r p))))))

/-- Substitution into a binary formula with `n` additional parameters. -/
@[expose] def relation {n m} (p : Formula (n + 2)) (params : Fin n → Fin m) (x y : Fin m) :
    Formula m :=
  rename (Fin.lastCases y (Fin.lastCases x params)) p

/-- The instance of Replacement for an entirely arbitrary formula
`p(params,x,y)`. If it is single-valued and total on `A`, its image is a set.
As with Separation, the parameters are all universally closed. -/
@[expose] def replacement {n} (p : Formula (n + 2)) : Sentence :=
  let unique : Formula (n + 3) :=
    Formula.all ((relation p (fun i => i.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 3))).imp
      (Formula.equal (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc))
  let totalFunctional : Formula (n + 1) :=
    Formula.all ((Formula.mem (Fin.last (n + 1)) (Fin.last n).castSucc).imp
      (Formula.ex ((relation p (fun i => i.castSucc.castSucc.castSucc)
        (Fin.last (n + 1)).castSucc (Fin.last (n + 2))).conj unique)))
  let image : Formula (n + 1) :=
    Formula.ex (Formula.all ((Formula.mem (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc).iff
      (Formula.ex ((Formula.mem (Fin.last (n + 3)) (Fin.last n).castSucc.castSucc.castSucc).conj
        (relation p (fun i => i.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc)))))
  close (Formula.all (totalFunctional.imp image))

/-- Exactly the axioms and all schema instances of pure first-order ZF. -/
inductive IsZFAxiom : Sentence → Prop where
  | extensionality : IsZFAxiom extensionality
  | emptySet : IsZFAxiom emptySet
  | pairing : IsZFAxiom pairing
  | union : IsZFAxiom union
  | powerSet : IsZFAxiom powerSet
  | infinity : IsZFAxiom infinity
  | foundation : IsZFAxiom foundation
  | separation {n} (p : Formula (n + 1)) : IsZFAxiom (separation p)
  | replacement {n} (p : Formula (n + 2)) : IsZFAxiom (replacement p)

/-- Zermelo–Fraenkel set theory, without Choice. -/
@[expose] def ZF : Theory := {p | IsZFAxiom p}


/-- The registry statement has the same ZF premises as the archive.
Check each axiom and both schemes in both directions. -/
theorem sameZF : ZF = OAI.PartitionConsistency.SetLanguage.ZF := by
  ext p
  change IsZFAxiom p ↔ OAI.PartitionConsistency.SetLanguage.IsZFAxiom p
  constructor
  · intro h
    cases h with
    | extensionality => exact OAI.PartitionConsistency.SetLanguage.IsZFAxiom.extensionality
    | emptySet => exact OAI.PartitionConsistency.SetLanguage.IsZFAxiom.emptySet
    | pairing => exact OAI.PartitionConsistency.SetLanguage.IsZFAxiom.pairing
    | union => exact OAI.PartitionConsistency.SetLanguage.IsZFAxiom.union
    | powerSet => exact OAI.PartitionConsistency.SetLanguage.IsZFAxiom.powerSet
    | infinity => exact OAI.PartitionConsistency.SetLanguage.IsZFAxiom.infinity
    | foundation => exact OAI.PartitionConsistency.SetLanguage.IsZFAxiom.foundation
    | separation q => exact OAI.PartitionConsistency.SetLanguage.IsZFAxiom.separation q
    | replacement q => exact OAI.PartitionConsistency.SetLanguage.IsZFAxiom.replacement q
  · intro h
    cases h with
    | extensionality => exact IsZFAxiom.extensionality
    | emptySet => exact IsZFAxiom.emptySet
    | pairing => exact IsZFAxiom.pairing
    | union => exact IsZFAxiom.union
    | powerSet => exact IsZFAxiom.powerSet
    | infinity => exact IsZFAxiom.infinity
    | foundation => exact IsZFAxiom.foundation
    | separation q => exact IsZFAxiom.separation q
    | replacement q => exact IsZFAxiom.replacement q

end SetLanguage
open OAI.PartitionConsistency.Formula ACZoo.Basis.SetLanguage

namespace SetLanguage

/-- The element z is a pair with first entry in a and second entry in b. -/
@[expose] def productMember {n : ℕ} (a b z : Fin n) : Formula n :=
  rename ![a, b, z] (.ex (.ex (((Formula.mem 3 0).conj (.mem 4 1)).conj
    (orderedPair 2 3 4))) : Formula 3)

/-- The set c is exactly the Cartesian product of a and b. -/
@[expose] def cartesian {n : ℕ} (c a b : Fin n) : Formula n :=
  rename ![c, a, b] (.all ((Formula.mem 3 0).iff (productMember 1 2 3)) : Formula 3)

end SetLanguage

namespace InternalAntichains

/-- The set a contains the empty set and is closed under von Neumann successor. -/
@[expose] def inductiveSet {n : ℕ} (a : Fin n) : Formula n :=
  rename ![a] (((Formula.ex ((Formula.mem 1 0).conj (empty 1))).conj
    (.all ((Formula.mem 1 0).imp (.ex ((Formula.mem 2 0).conj (successor 2 1)))))) : Formula 1)

/-- The least inductive set, which supplies the internal natural numbers. -/
@[expose] def omega {n : ℕ} (a : Fin n) : Formula n :=
  rename ![a] ((inductiveSet 0).conj
    (.all ((inductiveSet 1).imp (subset 0 1))) : Formula 1)

end InternalAntichains

namespace InternalWordFold

/-- The graph op maps the pair (state, letter) to result. -/
@[expose] def stepValue {n : ℕ} (op state letter result : Fin n) : Formula n :=
  rename ![op, state, letter, result]
    (.ex ((orderedPair 4 1 2).conj (edge 0 4 3)) : Formula 4)

/-- The trace on the successor of the length starts at the initial state.
At position i it applies op to the current state and the i-th letter and
records the result at the successor of i. -/
@[expose] def runOn {n : ℕ} (op states initial length word domain trace : Fin n) : Formula n :=
  let base : Formula 7 := .all ((empty 7).imp (edge 6 7 2))
  let advance : Formula 12 := (Formula.mem 7 3).imp ((successor 8 7).imp ((edge 6 7 9).imp
    ((edge 4 7 10).imp ((edge 6 8 11).imp (stepValue 0 9 10 11)))))
  let step : Formula 7 := .all (.all (.all (.all (.all advance))))
  rename ![op, states, initial, length, word, domain, trace]
    ((successor 5 3).conj ((mapsTo 6 5 1).conj (base.conj step)) : Formula 7)

/-- The code consists of a length in w and a function from that length to
the alphabet. The trace is a run on this word. -/
@[expose] def wordRun {n : ℕ} (w alphabet op states initial code trace : Fin n) : Formula n :=
  let body : Formula 10 := (Formula.mem 7 0).conj ((orderedPair 5 7 8).conj
    ((mapsTo 8 7 1).conj (runOn 2 3 4 7 8 9 6)))
  rename ![w, alphabet, op, states, initial, code, trace] (.ex (.ex (.ex body)) : Formula 7)

/-- A run exists whose value at the word length is the given result. -/
@[expose] def wordFold {n : ℕ} (w alphabet op states initial code result : Fin n) : Formula n :=
  let body : Formula 10 := (wordRun 0 1 2 3 4 5 9).conj ((orderedPair 5 7 8).conj (edge 9 7 6))
  rename ![w, alphabet, op, states, initial, code, result] (.ex (.ex (.ex body)) : Formula 7)

end InternalWordFold

namespace InternalGroupTable

open ACZoo.Basis.InternalWordFold

/-- The carrier contains the identity and the binary operation is a function
on its full Cartesian square. It is associative and has a two-sided identity
and two-sided inverses. -/
@[expose] def groupTable {n : ℕ} (carrier square multiplication identity : Fin n) : Formula n :=
  let assocBody : Formula 11 := (Formula.mem 4 0).imp ((Formula.mem 5 0).imp ((Formula.mem 6 0).imp
    ((stepValue 2 4 5 7).imp ((stepValue 2 5 6 8).imp
      ((stepValue 2 7 6 9).imp ((stepValue 2 4 8 10).imp (Formula.equal 9 10)))))))
  let assoc : Formula 4 := .all (.all (.all (.all (.all (.all (.all assocBody))))))
  let unit : Formula 4 := .all ((Formula.mem 4 0).imp ((stepValue 2 3 4 4).conj (stepValue 2 4 3 4)))
  let inverse : Formula 4 := .all ((Formula.mem 4 0).imp
    (.ex ((Formula.mem 5 0).conj ((stepValue 2 4 5 3).conj (stepValue 2 5 4 3)))))
  rename ![carrier, square, multiplication, identity] ((Formula.mem 3 0).conj
    ((cartesian 1 0 0).conj ((mapsTo 2 1 0).conj (assoc.conj (unit.conj inverse)))))

end InternalGroupTable

namespace InternalAlgebraFormulas

open ACZoo.Basis.InternalGroupTable ACZoo.Basis.InternalWordFold

/-- Multiplication on the right by zero gives zero. -/
@[expose] def scalarAbsorbs {n : ℕ} (carrier mul zero : Fin n) : Formula n :=
  rename ![carrier, mul, zero] (.all ((Formula.mem 3 0).imp (stepValue 1 3 2 2)) : Formula 3)

/-- The operation on the carrier is commutative. -/
@[expose] def operationComm {n : ℕ} (carrier op : Fin n) : Formula n :=
  rename ![carrier, op] (.all (.all (.all (.all
    ((Formula.mem 2 0).imp ((Formula.mem 3 0).imp
      ((stepValue 1 2 3 4).imp ((stepValue 1 3 2 5).imp (Formula.equal 4 5)))))))) : Formula 2)

/-- The operation on the carrier is associative. -/
@[expose] def operationAssoc {n : ℕ} (carrier op : Fin n) : Formula n :=
  rename ![carrier, op]
    ((.all (.all (.all (.all (.all (.all (.all ((Formula.mem 2 0).imp ((Formula.mem 3 0).imp
      ((Formula.mem 4 0).imp ((stepValue 1 2 3 5).imp ((stepValue 1 3 4 6).imp
      ((stepValue 1 5 4 7).imp ((stepValue 1 2 6 8).imp
      (Formula.equal 7 8))))))))))))))) : Formula 2)

/-- Multiplication on the left by one fixes every element. -/
@[expose] def operationLeftUnit {n : ℕ} (carrier op one : Fin n) : Formula n :=
  rename ![carrier, op, one] (.all ((Formula.mem 3 0).imp (stepValue 1 2 3 3)) : Formula 3)

/-- Scalar multiplication distributes over sums in its second argument, a(b+c) = ab+ac. -/
@[expose] def operationVectorDistrib {n : ℕ} (carrier add mul : Fin n) : Formula n :=
  rename ![carrier, add, mul]
    ((.all (.all (.all (.all (.all (.all (.all (.all ((Formula.mem 3 0).imp ((Formula.mem 4 0).imp
      ((Formula.mem 5 0).imp ((stepValue 1 4 5 6).imp ((stepValue 2 3 4 7).imp
      ((stepValue 2 3 5 8).imp ((stepValue 2 3 6 9).imp ((stepValue 1 7 8 10).imp
      (Formula.equal 9 10))))))))))))))))) : Formula 3)

/-- Scalar multiplication distributes over sums in its first argument, (a+b)c = ac+bc. -/
@[expose] def operationScalarDistrib {n : ℕ} (carrier add mul : Fin n) : Formula n :=
  rename ![carrier, add, mul]
    ((.all (.all (.all (.all (.all (.all (.all (.all ((Formula.mem 3 0).imp ((Formula.mem 4 0).imp
      ((Formula.mem 5 0).imp ((stepValue 1 3 4 6).imp ((stepValue 2 3 5 7).imp
      ((stepValue 2 4 5 8).imp ((stepValue 2 6 5 9).imp ((stepValue 1 7 8 10).imp
      (Formula.equal 9 10))))))))))))))))) : Formula 3)

/-- The scalars form an additive abelian group. Multiplication is total,
associative and distributive, with a left unit and an absorbing zero. -/
@[expose] def scalarLaws {n : ℕ} (scalars square add mul zero one : Fin n) : Formula n :=
  (groupTable scalars square add zero).conj ((Formula.mem one scalars).conj
    ((mapsTo mul square scalars).conj ((scalarAbsorbs scalars mul zero).conj
      ((operationComm scalars add).conj ((operationAssoc scalars mul).conj
        ((operationLeftUnit scalars mul one).conj
          ((operationVectorDistrib scalars add mul).conj (operationScalarDistrib scalars add mul))))))))

/-- The action satisfies a • (b • v) = (ab) • v. -/
@[expose] def actionAssoc {n : ℕ} (scalars vectors mul action : Fin n) : Formula n :=
  rename ![scalars, vectors, mul, action]
    ((.all (.all (.all (.all (.all (.all (.all ((Formula.mem 4 0).imp ((Formula.mem 5 0).imp
      ((Formula.mem 6 0).imp ((Formula.mem 7 1).imp ((stepValue 2 4 5 6).imp
      ((stepValue 3 5 7 8).imp ((stepValue 3 4 8 9).imp ((stepValue 3 6 7 10).imp
      (Formula.equal 9 10)))))))))))))))) : Formula 4)

/-- The action of one fixes each vector. -/
@[expose] def actionUnit {n : ℕ} (vectors one action : Fin n) : Formula n :=
  rename ![vectors, one, action]
    ((.all (.all ((Formula.mem 3 0).imp ((stepValue 2 1 3 4).imp
      (Formula.equal 4 3))))) : Formula 3)

/-- The action satisfies a • (v+w) = a • v + a • w. -/
@[expose] def actionVectorDistrib {n : ℕ} (scalars vectors addOp action : Fin n) : Formula n :=
  rename ![scalars, vectors, addOp, action]
    ((.all (.all (.all (.all (.all (.all (.all (.all ((Formula.mem 4 0).imp ((Formula.mem 5 1).imp
      ((Formula.mem 6 1).imp ((stepValue 2 5 6 7).imp ((stepValue 3 4 5 8).imp
      ((stepValue 3 4 6 9).imp ((stepValue 3 4 7 10).imp ((stepValue 2 8 9 11).imp
      (Formula.equal 10 11))))))))))))))))) : Formula 4)

/-- The action satisfies (a+b) • v = a • v + b • v. -/
@[expose] def actionScalarDistrib {n : ℕ} (scalars vectors add action addOp : Fin n) : Formula n :=
  rename ![scalars, vectors, add, action, addOp]
    ((.all (.all (.all (.all (.all (.all (.all (.all ((Formula.mem 5 0).imp ((Formula.mem 6 0).imp
      ((Formula.mem 7 0).imp ((Formula.mem 8 1).imp ((stepValue 2 5 6 7).imp
      ((stepValue 3 5 8 9).imp ((stepValue 3 6 8 10).imp ((stepValue 3 7 8 11).imp
      ((stepValue 4 9 10 12).imp (Formula.equal 11 12)))))))))))))))))) : Formula 5)

/-- The additive abelian group of vectors carries a total action of the
specified scalar field satisfying the module laws. The zero vector is z.
The action of the scalar zero follows from distributivity and cancellation. -/
@[expose] def vectorSpaceTable {n : ℕ} (scalars add mul _zero one vectors square addOp z product action : Fin n) : Formula n :=
  (groupTable vectors square addOp z).conj ((operationComm vectors addOp).conj
    ((cartesian product scalars vectors).conj ((mapsTo action product vectors).conj
      ((actionAssoc scalars vectors mul action).conj ((actionUnit vectors one action).conj
        ((actionVectorDistrib scalars vectors addOp action).conj
          (actionScalarDistrib scalars vectors add action addOp)))))))

end InternalAlgebraFormulas

namespace InternalFields

open ACZoo.Basis.InternalAlgebraFormulas ACZoo.Basis.InternalWordFold

/-- Each nonzero scalar has a multiplicative inverse. -/
@[expose] def nonzeroInverse {n : ℕ} (scalars mul zero one : Fin n) : Formula n :=
  rename ![scalars, mul, zero, one] (.all ((Formula.mem 4 0).imp
    (((Formula.equal 4 2).neg).imp (.ex ((Formula.mem 5 0).conj (stepValue 1 4 5 3))))) : Formula 4)

/-- The field laws require distinct zero and one, commutative multiplication
and inverses for every nonzero element in addition to the scalar laws. -/
@[expose] def fieldTable {n : ℕ} (scalars square add mul zero one : Fin n) : Formula n :=
  (scalarLaws scalars square add mul zero one).conj (((Formula.equal zero one).neg).conj
    ((operationComm scalars mul).conj (nonzeroInverse scalars mul zero one)))

end InternalFields

namespace InternalLinearBasis

open ACZoo.Basis.InternalWordFold

/-- The alphabet is the product of the scalar and vector sets. The evaluation
graph maps (state, (a, v)) to state + a • v on its full product domain. -/
@[expose] def combinationSetup {n : ℕ} (scalars vectors add action alphabet product eval : Fin n) : Formula n :=
  let step : Formula 10 := (stepValue 6 7 8 9).iff
    ((Formula.mem 7 1).conj ((Formula.mem 8 4).conj (.ex (.ex (.ex
      ((orderedPair 8 10 11).conj ((stepValue 3 10 11 12).conj (stepValue 2 7 12 9))))))))
  rename ![scalars, vectors, add, action, alphabet, product, eval]
    ((cartesian 4 0 1).conj ((cartesian 5 1 4).conj
      ((mapsTo 6 5 1).conj (.all (.all (.all step))))) : Formula 7)

/-- A combination specifies a length in w, a coefficient at each position,
an injection from positions to basis elements, and the corresponding word
of scalar-vector pairs. The injection prevents repeated basis elements. -/
@[expose] def combination {n : ℕ} (w scalars basis alphabet code coefficients : Fin n) : Formula n :=
  let point : Formula 10 := (Formula.mem 9 6).imp (.ex (.ex (.ex
    ((edge 5 9 10).conj ((edge 7 9 11).conj ((edge 8 9 12).conj (orderedPair 12 10 11)))))))
  let body : Formula 9 := (Formula.mem 6 0).conj ((mapsTo 5 6 1).conj
    ((injection 7 6 2).conj ((mapsTo 8 6 3).conj ((orderedPair 4 6 8).conj (.all point)))))
  rename ![w, scalars, basis, alphabet, code, coefficients] (.ex (.ex (.ex body)) : Formula 6)

/-- A subset of the vector set spans when every vector is a finite sum.
Independence requires every coefficient of a sum giving the zero vector
to equal the scalar zero. All folds start at the zero vector. -/
@[expose] def linearBasis {n : ℕ} (w scalars vectors basis scalarZero vectorZero alphabet eval : Fin n) : Formula n :=
  let spans : Formula 8 := .all ((Formula.mem 8 2).imp (.ex (.ex
    ((combination 0 1 3 6 9 10).conj (wordFold 0 6 7 2 5 9 8)))))
  let independent : Formula 8 := .all (.all ((combination 0 1 3 6 8 9).imp
    ((wordFold 0 6 7 2 5 8 5).imp (.all (.all ((edge 9 10 11).imp (Formula.equal 11 4)))))))
  rename ![w, scalars, vectors, basis, scalarZero, vectorZero, alphabet, eval]
    ((subset 3 2).conj (spans.conj independent) : Formula 8)

end InternalLinearBasis

namespace InternalFixedFieldBasis

open ACZoo.Basis.InternalAntichains ACZoo.Basis.InternalAlgebraFormulas ACZoo.Basis.InternalLinearBasis

/-- For every vector space over the given field, every valid evaluation
setup, and the least inductive set w, there is a basis. The six parameters
of the field remain fixed throughout these quantifiers. -/
@[expose] def basesForField {n : ℕ} (scalars scalarSquare add mul zero one : Fin n) : Formula n :=
  let body : Formula 16 := (omega 15).imp
    ((vectorSpaceTable 0 2 3 4 5 6 7 8 9 10 11).imp
      ((combinationSetup 0 6 8 11 12 13 14).imp (.ex (linearBasis 15 0 6 16 4 9 12 14))))
  let quantified : Formula 6 := .all (.all (.all (.all (.all (.all (.all (.all (.all (.all body)))))))))
  rename ![scalars, scalarSquare, add, mul, zero, one] quantified

end InternalFixedFieldBasis

namespace InternalFixedFieldBasisEquivalence

open ACZoo.Basis.InternalFields ACZoo.Basis.InternalFixedFieldBasis

/-- The closed sentence quantifies over the six components of a field and
asserts the equivalence B(F) ↔ AC for that field. -/
@[expose] def fixedFieldBasisIffAC : Sentence :=
  .all (.all (.all (.all (.all (.all
    ((fieldTable 0 1 2 3 4 5).imp
      ((basesForField 0 1 2 3 4 5).iff (rename Fin.elim0 AC))))))))

/-- The sentence compared by Palomar is definitionally equal to the archive sentence. -/
theorem fixedFieldBasisIffAC_eq : fixedFieldBasisIffAC = OAI.PartitionConsistency.InternalFixedFieldBasisEquivalence.fixedFieldBasisIffAC := rfl

/-- In the first-order proof system above, ZF derives the fixed-field
basis equivalence. The existential n is a finite variable context for the
derivation of the closed sentence. -/
theorem derives_fixedFieldBasisIffAC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 fixedFieldBasisIffAC) := by
  rw [sameZF, fixedFieldBasisIffAC_eq]
  exact OAI.PartitionConsistency.InternalFixedFieldBasisEquivalence.derives_fixedFieldBasisIffAC

end InternalFixedFieldBasisEquivalence

end ACZoo.Basis
