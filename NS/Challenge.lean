/-
The membership syntax and ZF axioms are adapted from OpenAI's math repository
at adc7f1241b42e322a6451854ab7e4b4c146bf78a, Apache-2.0.
https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/SetTheory/PartitionConsistency/Logic
Only the needed definitions from Proofs.lean and SetLanguage.lean are reproduced,
with module visibility and explanatory comments adjusted.

The group formulas are adapted from Frederico Cançado’s AC ZOO formalization,
developed with Codex assistance. Original material is licensed under CC BY 4.0
to the extent covered by the source repository's terms.
https://github.com/frederico-cancado/AC-zoo-results/tree/04d3af99628826b4511d8ea2eafb77d6b1573db2/lean/partition-model
https://creativecommons.org/licenses/by/4.0/
This standalone statement collects the definitions, adjusts layout and
visibility, adds explanatory documentation, and omits the proofs.
-/
module

public import Mathlib

/-!
# Nielsen–Schreier and the axiom of choice over ZF

Nielsen–Schreier asserts that every subgroup of a free group is free.
The second version requires this only of normal subgroups. The two
theorems at the end assert that first-order ZF proves the equivalence
of each version with the axiom of choice.

All groups, bases, functions and assignments are sets in the membership
language. There is no bound on the size of the generator set. An injection
of an index set into a group is a free basis when every assignment of the
indices to an arbitrary group extends uniquely to a homomorphism.

A formula uses numbered variables. In `rename ![a, b, …] p`, slots 0, 1,
and so on in `p` refer to the listed arguments. A quantifier appends a
fresh slot. The group formulas below combine into two closed sentences.

The proof uses classical Lean as metatheory and first-order completeness
to establish derivability. The object theory contains all instances of
Separation and Replacement and has no axiom of choice.
-/

public section

namespace OAI.PartitionConsistency

/-- Pure first-order membership syntax with equality. `n` variables are in scope.
A quantifier binds the last variable in its body. There are no atoms/urelements,
function symbols, constants, semantic predicates, or mathematical assumptions
in this syntax. -/
inductive Formula : ℕ → Type where
  | bot {n} : Formula n
  | mem {n} (x y : Fin n) : Formula n
  | equal {n} (x y : Fin n) : Formula n
  | imp {n} (p q : Formula n) : Formula n
  | conj {n} (p q : Formula n) : Formula n
  | disj {n} (p q : Formula n) : Formula n
  | all {n} (p : Formula (n + 1)) : Formula n
  | ex {n} (p : Formula (n + 1)) : Formula n

namespace Formula

/-- Negation is implication to falsity. -/
abbrev neg {n} (p : Formula n) : Formula n := p.imp .bot
/-- Equivalence is the conjunction of the two implications. -/
abbrev iff {n} (p q : Formula n) : Formula n := (p.imp q).conj (q.imp p)

/-- Under a binder, a renaming leaves the newly bound variable bound. -/
@[expose] def liftRen {n m} (r : Fin n → Fin m) : Fin (n + 1) → Fin (m + 1) :=
  Fin.lastCases (Fin.last m) (fun i => (r i).castSucc)

/-- Capture-avoiding renaming of variables, the only terms in the language. -/
@[expose] def rename {n m} (r : Fin n → Fin m) : Formula n → Formula m
  | .bot => .bot
  | .mem x y => .mem (r x) (r y)
  | .equal x y => .equal (r x) (r y)
  | .imp p q => .imp (rename r p) (rename r q)
  | .conj p q => .conj (rename r p) (rename r q)
  | .disj p q => .disj (rename r p) (rename r q)
  | .all p => .all (rename (liftRen r) p)
  | .ex p => .ex (rename (liftRen r) p)
/-- Add an unused final variable to the context. -/
abbrev raise {n} (p : Formula n) : Formula (n + 1) := rename Fin.castSucc p

/-- Substitution of a variable term for the variable just quantified. -/
@[expose] def instantiate {n} (p : Formula (n + 1)) (x : Fin n) : Formula n :=
  rename (Fin.lastCases x id) p

/-- Universal closure of all the free variables. -/
@[expose] def close : {n : ℕ} → Formula n → Formula 0
  | 0, p => p
  | _ + 1, p => close (.all p)

end Formula

/-- A first-order formula with no free variables. -/
abbrev Sentence := Formula 0
/-- A set of first-order sentences. -/
abbrev Theory := Set Sentence

/-- Classical first-order natural deduction with equality. Hypotheses may be an
infinite theory, but a derivation is a finite inductive proof. The `allI` and
`exE` rules use a fresh last variable, and shift all assumptions to avoid
capture. We allow finitely many free variables in proofs of closed sentences. -/
inductive Derives : {n : ℕ} → Set (Formula n) → Formula n → Prop where
  | hyp {n} {Γ : Set (Formula n)} {p} : p ∈ Γ → Derives Γ p
  | weaken {n} {Γ Δ : Set (Formula n)} {p} :
      Γ ⊆ Δ → Derives Γ p → Derives Δ p
  | impI {n} {Γ : Set (Formula n)} {p q} :
      Derives (insert p Γ) q → Derives Γ (.imp p q)
  | impE {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ (.imp p q) → Derives Γ p → Derives Γ q
  | botE {n} {Γ : Set (Formula n)} {p} : Derives Γ .bot → Derives Γ p
  | classical {n} {Γ : Set (Formula n)} {p} :
      Derives (insert p.neg Γ) .bot → Derives Γ p
  | conjI {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ p → Derives Γ q → Derives Γ (.conj p q)
  | conjL {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ (.conj p q) → Derives Γ p
  | conjR {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ (.conj p q) → Derives Γ q
  | disjL {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ p → Derives Γ (.disj p q)
  | disjR {n} {Γ : Set (Formula n)} {p q} :
      Derives Γ q → Derives Γ (.disj p q)
  | disjE {n} {Γ : Set (Formula n)} {p q r} :
      Derives Γ (.disj p q) → Derives (insert p Γ) r →
      Derives (insert q Γ) r → Derives Γ r
  | allI {n} {Γ : Set (Formula n)} {p : Formula (n + 1)} :
      Derives (Formula.raise '' Γ) p → Derives Γ (.all p)
  | allE {n} {Γ : Set (Formula n)} {p : Formula (n + 1)} (t : Fin n) :
      Derives Γ (.all p) → Derives Γ (p.instantiate t)
  | exI {n} {Γ : Set (Formula n)} {p : Formula (n + 1)} (t : Fin n) :
      Derives Γ (p.instantiate t) → Derives Γ (.ex p)
  | exE {n} {Γ : Set (Formula n)} {p : Formula (n + 1)} {q : Formula n} :
      Derives Γ (.ex p) → Derives (insert p (Formula.raise '' Γ)) q.raise →
      Derives Γ q
  | eqRefl {n} {Γ : Set (Formula n)} (t : Fin n) : Derives Γ (.equal t t)
  | eqSubst {n} {Γ : Set (Formula n)} {s t : Fin n} (p : Formula (n + 1)) :
      Derives Γ (.equal s t) → Derives Γ (p.instantiate s) →
      Derives Γ (p.instantiate t)
  | rename {n m} {Γ : Set (Formula n)} {p : Formula n} (r : Fin n → Fin m) :
      Derives Γ p → Derives (Formula.rename r '' Γ) (Formula.rename r p)

/-- Sentences are usable as open hypotheses with any finite supply of variables. -/
@[expose] def Theory.at (T : Theory) (n : ℕ) : Set (Formula n) :=
  Formula.rename Fin.elim0 '' T

end OAI.PartitionConsistency

namespace ACZoo.NS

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

end SetLanguage
open OAI.PartitionConsistency.Formula ACZoo.NS.SetLanguage

namespace SetLanguage

/-- The element z is a pair with first entry in a and second entry in b. -/
@[expose] def productMember {n : ℕ} (a b z : Fin n) : Formula n :=
  rename ![a, b, z] (.ex (.ex (((Formula.mem 3 0).conj (.mem 4 1)).conj
    (orderedPair 2 3 4))) : Formula 3)

/-- The set c is exactly the Cartesian product of a and b. -/
@[expose] def cartesian {n : ℕ} (c a b : Fin n) : Formula n :=
  rename ![c, a, b] (.all ((Formula.mem 3 0).iff (productMember 1 2 3)) : Formula 3)

end SetLanguage

namespace InternalWordFold

/-- The graph op maps the pair (state, letter) to result. -/
@[expose] def stepValue {n : ℕ} (op state letter result : Fin n) : Formula n :=
  rename ![op, state, letter, result]
    (.ex ((orderedPair 4 1 2).conj (edge 0 4 3)) : Formula 4)

end InternalWordFold

namespace InternalGroupTable

open ACZoo.NS.InternalWordFold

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

namespace InternalEvaluationHomomorphism

open ACZoo.NS.InternalWordFold

/-- The graph is a function from source to target that preserves the
identity elements and the multiplication tables. -/
@[expose] def groupHomomorphism {n : ℕ} (source target sourceOp targetOp zero unit graph : Fin n) : Formula n :=
  let respects : Formula 13 := (stepValue 2 7 8 9).imp ((edge 6 7 10).imp
    ((edge 6 8 11).imp ((edge 6 9 12).imp (stepValue 3 10 11 12))))
  rename ![source, target, sourceOp, targetOp, zero, unit, graph]
    ((mapsTo 6 0 1).conj ((edge 6 4 5).conj
      (.all (.all (.all (.all (.all (.all respects))))))) : Formula 7)

end InternalEvaluationHomomorphism

namespace InternalFreeUniversalProperty

/-- At each index, the homomorphism sends the value of the generating
map to the value of the assignment. -/
@[expose] def extendsGeneratorMap {n : ℕ} (generators assigned hom : Fin n) : Formula n :=
  rename ![generators, assigned, hom] (.all (.all (.all
    ((edge 0 3 4).imp ((edge 1 3 5).imp (edge 2 4 5))))) : Formula 3)

end InternalFreeUniversalProperty

namespace InternalNSPrinciples

open ACZoo.NS.InternalWordFold ACZoo.NS.InternalGroupTable ACZoo.NS.InternalEvaluationHomomorphism
  ACZoo.NS.InternalFreeUniversalProperty

/-- The map f is a homomorphism from G to D extending the assignment input along gen. -/
@[expose] def extension {n : ℕ} (G D m op e d gen input f : Fin n) : Formula n :=
  (groupHomomorphism G D m op e d f).conj (extendsGeneratorMap gen input f)

/-- The map gen embeds the basis index set B into G. Slots 5–8 range over
a target carrier, its square, its multiplication and its identity. For each
assignment in slot 9, there is an extension in slot 10 and every other
extension in slot 11 equals it. -/
@[expose] def freeOn {n : ℕ} (B G m e gen : Fin n) : Formula n :=
  let unique : Formula 10 := .ex ((extension 1 5 2 7 3 8 4 9 10).conj
    (.all ((extension 1 5 2 7 3 8 4 9 11).imp (Formula.equal 11 10))))
  let body : Formula 5 := (injection 4 0 1).conj (.all (.all (.all (.all (.all
    ((groupTable 5 6 7 8).imp ((mapsTo 9 0 5).imp unique)))))))
  rename ![B, G, m, e, gen] body

/-- The given group has some index set and a free basis indexed by it. -/
@[expose] def freeGroup {n : ℕ} (G m e : Fin n) : Formula n :=
  rename ![G, m, e] (.ex (.ex (freeOn 3 0 1 2 4)) : Formula 3)

/-- The subgroup carrier is contained in the ambient carrier and the subgroup
operation agrees with the ambient operation. The group laws and the common
identity are required separately by `forSubgroups`. -/
@[expose] def subgroupTable {n : ℕ} (G m H op : Fin n) : Formula n :=
  rename ![G, m, H, op] ((.all ((Formula.mem 4 2).imp (Formula.mem 4 0)) : Formula 4).conj
    (.all (.all (.all ((stepValue 3 4 5 6).imp (stepValue 1 4 5 6))))))

/-- For every g in G, its inverse i, and k in H, the product (g k) i belongs
to H. Slots 7 and 8 hold the intermediate product and the conjugate. -/
@[expose] def normalTable {n : ℕ} (G m e H : Fin n) : Formula n :=
  let body : Formula 9 := (Formula.mem 4 0).imp ((Formula.mem 5 0).imp ((Formula.mem 6 3).imp
    ((stepValue 1 4 5 2).imp ((stepValue 1 4 6 7).imp ((stepValue 1 7 5 8).imp (Formula.mem 8 3))))))
  rename ![G, m, e, H] (.all (.all (.all (.all (.all body)))))

/-- Quantify over an ambient group with carrier, square, multiplication and
identity in slots 0–3 and a subgroup with carrier, square and multiplication
in slots 4–6. They share the identity in slot 3. Require the given conclusion
whenever the ambient group is free. -/
@[expose] def forSubgroups (conclusion : Formula 7) : Sentence :=
  let body : Formula 7 := (groupTable 0 1 2 3).imp ((freeGroup 0 2 3).imp
    ((groupTable 4 5 6 3).imp ((subgroupTable 0 2 4 6).imp conclusion)))
  .all (.all (.all (.all (.all (.all (.all body))))))

/-- Every subgroup of every free group is free. -/
@[expose] def nielsenSchreier : Sentence := forSubgroups (freeGroup 4 6 3)

/-- Every normal subgroup of every free group is free. -/
@[expose] def normalNielsenSchreier : Sentence := forSubgroups ((normalTable 0 2 3 4).imp (freeGroup 4 6 3))

end InternalNSPrinciples

namespace InternalNSEquivalence

open ACZoo.NS.InternalNSPrinciples

/-- The closed sentence asserting that Nielsen–Schreier is equivalent to Choice. -/
@[expose] def nielsenSchreierIffAC : Sentence := nielsenSchreier.iff AC

/-- The closed sentence giving the same equivalence for the normal-subgroup version. -/
@[expose] def normalNielsenSchreierIffAC : Sentence := normalNielsenSchreier.iff AC

/-- ZF derives the equivalence for all subgroups. The existential n supplies
a finite variable context for a derivation of the closed sentence. -/
theorem derives_nielsenSchreierIffAC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 nielsenSchreierIffAC) := by
  sorry

/-- ZF derives the equivalence for normal subgroups, with the same proof
calculus and the same axiom schemes. -/
theorem derives_normalNielsenSchreierIffAC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 normalNielsenSchreierIffAC) := by
  sorry

end InternalNSEquivalence

end ACZoo.NS
