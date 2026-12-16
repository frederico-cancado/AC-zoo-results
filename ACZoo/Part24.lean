module

public import ACZoo.Part01
public import ACZoo.Part02
public import ACZoo.Part03
public import ACZoo.Part06
public import ACZoo.Part13
public import ACZoo.Part22
public import ACZoo.Part23
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/- InternalFixedFieldConsequences · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Consequences of the fixed-field basis equivalence

These statements retain the internal field, vector-space and basis encodings.
In particular, a witness to failure of Choice produces an internal vector-space
presentation for which the encoded basis predicate has no witness.
-/

namespace OAI.PartitionConsistency.InternalFixedFieldConsequences

open Formula SetLanguage InternalFields InternalFixedFieldBasis InternalLinearBasis
open InternalFunctionVectorSpace InternalAntichains InternalFixedFieldBasisEquivalence

variable {M : Type*} (E : M → M → Prop)

/-- A single internal field whose spaces all have bases implies internal Choice. -/
theorem AC_of_some_field_with_bases (model : Models E ZF)
    (witness : ∃ scalars square add mul zero one,
      FieldTable E scalars square add mul zero one ∧
        BasesForField E scalars square add mul zero one) : Realize E Fin.elim0 AC := by
  obtain ⟨scalars, square, add, mul, zero, one, field, bases⟩ := witness
  exact (realize_fixedFieldBasisIffAC E).mp
    (realize_fixedFieldBasisIffAC_of_ZF E model) scalars square add mul zero one field |>.mp bases

/-- If internal Choice fails, every internal field has an internally presented
vector space and compatible finite-combination setup with no encoded basis. -/
theorem exists_space_without_basis_of_not_AC (model : Models E ZF)
    (notChoice : ¬ Realize E Fin.elim0 AC)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one : M}
    (field : FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one) :
    ∃ vectors square add zero product action alphabet foldProduct foldOp w,
      Realize E ![w] (omega 0) ∧
      VectorSpaceTable E scalars scalarAdd scalarMul scalarZero one vectors square add zero
        product action ∧
      CombinationSetup E scalars vectors add action alphabet foldProduct foldOp ∧
      ∀ basis, ¬ BasisSpec E w scalars vectors basis scalarZero zero alphabet foldOp := by
  classical
  have notBases : ¬ BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one := by
    intro bases
    exact notChoice (AC_of_some_field_with_bases E model
      ⟨scalars, scalarSquare, scalarAdd, scalarMul, scalarZero, one, field, bases⟩)
  unfold BasesForField at notBases
  push Not at notBases
  exact notBases


/-- The encoded statement that the basis property of some field implies Choice. -/
def someFieldBasesImpliesAC : Sentence :=
  (.ex (.ex (.ex (.ex (.ex (.ex
    ((fieldTable 0 1 2 3 4 5).conj (basesForField 0 1 2 3 4 5))))))) : Sentence).imp AC

/-- Semantic interpretation of the existential-field sentence in every ZF model. -/
theorem realize_someFieldBasesImpliesAC (model : Models E ZF) :
    Realize E Fin.elim0 someFieldBasesImpliesAC := by
  intro witness
  have meaning : ∃ scalars square add mul zero one,
      FieldTable E scalars square add mul zero one ∧
        BasesForField E scalars square add mul zero one := by
    simpa [someFieldBasesImpliesAC, Realize, realize_fieldTable, realize_basesForField,
      Fin.snoc, Fin.castLT, Fin.castPred] using witness
  exact AC_of_some_field_with_bases E model meaning

/-- A finite first-order derivation of the existential-field consequence from ZF. -/
theorem derives_someFieldBasesImpliesAC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 someFieldBasesImpliesAC) := by
  classical
  let sentence := someFieldBasesImpliesAC
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_someFieldBasesImpliesAC member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalFixedFieldConsequences

end

/- InternalTwoField · Frederico Cançado, CC BY 4.0. -/
section

/-!
# A two-element field in arbitrary models of ZF

The finite operation tables are constructed as internal sets. The external
Boolean labels are used only to describe the four entries of each table.
-/

namespace OAI.PartitionConsistency.InternalTwoField

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
  InternalSetOperations InternalWordFold InternalFields InternalGroupTable
  InternalFixedFieldBasis InternalFixedFieldBasisEquivalence InternalFixedFieldConsequences

variable {M : Type*} (E : M → M → Prop)

/-- Every externally finite list of model elements has an internal set of
exactly its entries. -/
theorem exists_listSet (model : Models E ZF) (xs : List M) :
    ∃ S, ∀ x, E x S ↔ x ∈ xs := by
  induction xs with
  | nil =>
    obtain ⟨S, hS⟩ := model emptySet IsZFAxiom.emptySet
    have empty : ∀ x, ¬ E x S := (realize_empty E _ 0).mp hS
    exact ⟨S, fun x => ⟨fun h => (empty x h).elim, fun h => by simp at h⟩⟩
  | cons a xs ih =>
    obtain ⟨S, hS⟩ := ih
    obtain ⟨single, hs⟩ := unorderedPair_exists E model a a
    obtain ⟨T, ht⟩ := exists_binaryUnion E model single S
    refine ⟨T, fun x => (ht x).trans ?_⟩
    rw [hs x, hS x]
    simp

/-- Every Boolean binary operation has an internal operation table on any
specified two distinct internal elements. -/
theorem exists_boolOperation (model : Models E ZF)
    {zero one scalars square : M}
    (different : zero ≠ one)
    (carrier : PairSpec E scalars zero one)
    (cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2))
    (f : Bool → Bool → Bool) :
    ∃ op, Realize E ![op, square, scalars] (mapsTo 0 1 2) ∧
      ∀ a b result, StepValue E op (if a then one else zero) (if b then one else zero) result ↔
        result = (if f a b then one else zero) := by
  classical
  let enc (b : Bool) : M := if b then one else zero
  have encInj : Function.Injective enc := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (different h).elim
    · exact (different h.symm).elim
    · rfl
  have mem (x : M) : E x scalars ↔ ∃ b, enc b = x := by
    rw [carrier x]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    · rintro ⟨b, rfl⟩
      cases b <;> simp [enc]
  let pair (a b : M) : M := Classical.choose (orderedPair_exists E model a b)
  have pairSpec (a b : M) : OrderedPairSpec E (pair a b) a b :=
    Classical.choose_spec (orderedPair_exists E model a b)
  let entry (a b : Bool) : M := pair (pair (enc a) (enc b)) (enc (f a b))
  obtain ⟨op, opSpec⟩ := exists_listSet E model
    [entry false false, entry false true, entry true false, entry true true]
  have entryMem (a b : Bool) : E (entry a b) op := by
    apply (opSpec _).mpr
    cases a <;> cases b <;> simp
  have entryForm (p : M) : E p op ↔ ∃ a b, p = entry a b := by
    rw [opSpec]
    constructor
    · intro h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h
      · exact ⟨false, false, h⟩
      · exact ⟨false, true, h⟩
      · exact ⟨true, false, h⟩
      · exact ⟨true, true, h⟩
    · rintro ⟨a, b, rfl⟩
      cases a <;> cases b <;> simp
  have edges (p r : M) : EdgeSpec E op p r ↔
      ∃ a b, OrderedPairSpec E p (enc a) (enc b) ∧ r = enc (f a b) := by
    constructor
    · rintro ⟨q, hq, ordered⟩
      obtain ⟨a, b, eq⟩ := (entryForm q).mp hq
      subst q
      obtain ⟨hp, hr⟩ := orderedPair_injective E ordered (pairSpec _ _)
      exact ⟨a, b, hp.symm ▸ pairSpec _ _, hr⟩
    · rintro ⟨a, b, hp, rfl⟩
      have pEq : p = pair (enc a) (enc b) :=
        orderedPair_unique E model hp (pairSpec _ _)
      subst p
      exact ⟨entry a b, entryMem a b, pairSpec _ _⟩
  have domain (p : M) : E p square ↔ ∃ a b, OrderedPairSpec E p (enc a) (enc b) := by
    have spec : E p square ↔ ∃ x y, E x scalars ∧ E y scalars ∧ OrderedPairSpec E p x y := by
      simpa using (realize_cartesian E ![square, scalars, scalars] 0 1 2).mp cart p
    rw [spec]
    constructor
    · rintro ⟨x, y, hx, hy, ordered⟩
      obtain ⟨a, rfl⟩ := (mem x).mp hx
      obtain ⟨b, rfl⟩ := (mem y).mp hy
      exact ⟨a, b, ordered⟩
    · rintro ⟨a, b, ordered⟩
      exact ⟨enc a, enc b, (mem _).mpr ⟨a, rfl⟩, (mem _).mpr ⟨b, rfl⟩, ordered⟩
  have opGraph : Realize E ![op, square] (functionOn 0 1) := by
    apply (realize_functionOn E ![op, square] 0 1).mpr
    constructor
    · intro q hq
      obtain ⟨a, b, rfl⟩ := (entryForm q).mp hq
      exact ⟨pair (enc a) (enc b), (domain _).mpr ⟨a, b, pairSpec _ _⟩,
        enc (f a b), pairSpec _ _⟩
    · intro p hp
      obtain ⟨a, b, ordered⟩ := (domain p).mp hp
      refine ⟨enc (f a b), (edges p _).mpr ⟨a, b, ordered, rfl⟩, ?_⟩
      intro r hr
      obtain ⟨a', b', ordered', eq⟩ := (edges p r).mp hr
      obtain ⟨ha, hb⟩ := orderedPair_injective E ordered' ordered
      have ea : a' = a := encInj ha
      have eb : b' = b := encInj hb
      subst a'
      subst b'
      exact eq
  have maps : Realize E ![op, square, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![op, square, scalars] 0 1 2).mpr
      ⟨opGraph, fun p r _ edge => by
        obtain ⟨a, b, _, rfl⟩ := (edges p r).mp edge
        exact (mem _).mpr ⟨f a b, rfl⟩⟩
  refine ⟨op, maps, ?_⟩
  intro a b result
  change StepValue E op (enc a) (enc b) result ↔ result = enc (f a b)
  constructor
  · rintro ⟨p, ordered, edge⟩
    obtain ⟨a', b', ordered', eq⟩ := (edges p result).mp edge
    obtain ⟨ha, hb⟩ := orderedPair_injective E ordered' ordered
    have ea : a' = a := encInj ha
    have eb : b' = b := encInj hb
    subst a'
    subst b'
    exact eq
  · intro eq
    exact ⟨pair (enc a) (enc b), pairSpec _ _,
      (edges _ result).mpr ⟨a, b, pairSpec _ _, eq⟩⟩

/-- Every model of ZF contains a field with exactly two elements. -/
theorem exists_twoField (model : Models E ZF) :
    ∃ scalars square add mul zero one,
      FieldTable E scalars square add mul zero one ∧
        PairSpec E scalars zero one := by
  classical
  obtain ⟨zero, zeroRaw⟩ := model emptySet IsZFAxiom.emptySet
  have empty : ∀ x, ¬ E x zero := (realize_empty E _ 0).mp zeroRaw
  obtain ⟨one, oneSpec⟩ := unorderedPair_exists E model zero zero
  have different : zero ≠ one := by
    intro eq
    exact empty zero (eq.symm ▸ (oneSpec zero).mpr (Or.inl rfl))
  obtain ⟨scalars, carrier⟩ := unorderedPair_exists E model zero one
  obtain ⟨square, cart⟩ := exists_cartesian E model scalars scalars
  let encode (b : Bool) : M := if b then one else zero
  have encode_injective : Function.Injective encode := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (different h).elim
    · exact (different h.symm).elim
    · rfl
  have mem_scalars (x : M) : E x scalars ↔ ∃ b, encode b = x := by
    rw [carrier x]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    · rintro ⟨b, rfl⟩
      cases b <;> simp [encode]
  let operation (f : Bool → Bool → Bool) : M :=
    Classical.choose (exists_boolOperation E model different carrier cart f)
  have operation_maps (f : Bool → Bool → Bool) :
      Realize E ![operation f, square, scalars] (mapsTo 0 1 2) :=
    (Classical.choose_spec (exists_boolOperation E model different carrier cart f)).1
  have operation_value (f : Bool → Bool → Bool) (a b : Bool) (z : M) :
      StepValue E (operation f) (encode a) (encode b) z ↔ z = encode (f a b) :=
    (Classical.choose_spec (exists_boolOperation E model different carrier cart f)).2 a b z
  let addition := operation Bool.xor
  let multiply := operation (fun a b => a && b)
  have add_maps : Realize E ![addition, square, scalars] (mapsTo 0 1 2) := operation_maps _
  have mul_maps : Realize E ![multiply, square, scalars] (mapsTo 0 1 2) := operation_maps _
  have square_cart : Realize E ![square, scalars] (cartesian 0 1 1) :=
    (realize_cartesian E ![square, scalars] 0 1 1).mpr
      ((realize_cartesian E ![square, scalars, scalars] 0 1 2).mp cart)
  have add_group : GroupTable E scalars square addition (encode false) := by
    refine ⟨((mem_scalars _).mpr ⟨false, rfl⟩), square_cart, add_maps, ?_, ?_, ?_⟩
    · intro a b c ab bc x y ha hb hc hab hbc hx hy
      obtain ⟨A, rfl⟩ := mem_scalars a |>.mp ha
      obtain ⟨B, rfl⟩ := mem_scalars b |>.mp hb
      obtain ⟨C, rfl⟩ := mem_scalars c |>.mp hc
      change StepValue E (operation Bool.xor) (encode A) (encode B) ab at hab
      change StepValue E (operation Bool.xor) (encode B) (encode C) bc at hbc
      obtain rfl := (operation_value Bool.xor A B ab).mp hab
      obtain rfl := (operation_value Bool.xor B C bc).mp hbc
      change StepValue E (operation Bool.xor) (encode (Bool.xor A B)) (encode C) x at hx
      change StepValue E (operation Bool.xor) (encode A) (encode (Bool.xor B C)) y at hy
      obtain rfl := (operation_value Bool.xor (Bool.xor A B) C x).mp hx
      obtain rfl := (operation_value Bool.xor A (Bool.xor B C) y).mp hy
      cases A <;> cases B <;> cases C <;> rfl
    · intro a ha
      obtain ⟨A, rfl⟩ := mem_scalars a |>.mp ha
      constructor
      · exact (operation_value Bool.xor false A (encode A)).mpr (by cases A <;> rfl)
      · exact (operation_value Bool.xor A false (encode A)).mpr (by cases A <;> rfl)
    · intro a ha
      obtain ⟨A, rfl⟩ := mem_scalars a |>.mp ha
      refine ⟨encode A, ((mem_scalars _).mpr ⟨A, rfl⟩), ?_, ?_⟩
      · exact (operation_value Bool.xor A A (encode false)).mpr (by cases A <;> rfl)
      · exact (operation_value Bool.xor A A (encode false)).mpr (by cases A <;> rfl)


  have two_field : FieldTable E scalars square addition multiply (encode false) (encode true) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨add_group, ((mem_scalars _).mpr ⟨true, rfl⟩), mul_maps, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a ha
        obtain ⟨A, rfl⟩ := mem_scalars a |>.mp ha
        exact (operation_value (fun x y => x && y) A false (encode false)).mpr
          (by cases A <;> rfl)
      · intro a b l r ha hb hl hr
        obtain ⟨A, rfl⟩ := mem_scalars a |>.mp ha
        obtain ⟨B, rfl⟩ := mem_scalars b |>.mp hb
        obtain rfl := (operation_value Bool.xor A B l).mp hl
        obtain rfl := (operation_value Bool.xor B A r).mp hr
        cases A <;> cases B <;> rfl
      · intro a b c ab bc l r ha hb hc hab hbc hl hr
        obtain ⟨A, rfl⟩ := mem_scalars a |>.mp ha
        obtain ⟨B, rfl⟩ := mem_scalars b |>.mp hb
        obtain ⟨C, rfl⟩ := mem_scalars c |>.mp hc
        obtain rfl := (operation_value (fun x y => x && y) A B ab).mp hab
        obtain rfl := (operation_value (fun x y => x && y) B C bc).mp hbc
        obtain rfl := (operation_value (fun x y => x && y) (A && B) C l).mp hl
        obtain rfl := (operation_value (fun x y => x && y) A (B && C) r).mp hr
        cases A <;> cases B <;> cases C <;> rfl
      · intro a ha
        obtain ⟨A, rfl⟩ := mem_scalars a |>.mp ha
        exact (operation_value (fun x y => x && y) true A (encode A)).mpr (by cases A <;> rfl)
      · intro a b c bc ab ac l r ha hb hc hbc hab hac hl hr
        obtain ⟨A, rfl⟩ := mem_scalars a |>.mp ha
        obtain ⟨B, rfl⟩ := mem_scalars b |>.mp hb
        obtain ⟨C, rfl⟩ := mem_scalars c |>.mp hc
        obtain rfl := (operation_value Bool.xor B C bc).mp hbc
        obtain rfl := (operation_value (fun x y => x && y) A B ab).mp hab
        obtain rfl := (operation_value (fun x y => x && y) A C ac).mp hac
        obtain rfl := (operation_value (fun x y => x && y) A (Bool.xor B C) l).mp hl
        obtain rfl := (operation_value Bool.xor (A && B) (A && C) r).mp hr
        cases A <;> cases B <;> cases C <;> rfl
      · intro a b c ab ac bc l r ha hb hc hab hac hbc hl hr
        obtain ⟨A, rfl⟩ := mem_scalars a |>.mp ha
        obtain ⟨B, rfl⟩ := mem_scalars b |>.mp hb
        obtain ⟨C, rfl⟩ := mem_scalars c |>.mp hc
        obtain rfl := (operation_value Bool.xor A B ab).mp hab
        obtain rfl := (operation_value (fun x y => x && y) A C ac).mp hac
        obtain rfl := (operation_value (fun x y => x && y) B C bc).mp hbc
        obtain rfl := (operation_value (fun x y => x && y) (Bool.xor A B) C l).mp hl
        obtain rfl := (operation_value Bool.xor (A && C) (B && C) r).mp hr
        cases A <;> cases B <;> cases C <;> rfl
    · intro equal
      have impossible : false = true := encode_injective equal
      cases impossible
    · intro a b l r ha hb hl hr
      obtain ⟨A, rfl⟩ := mem_scalars a |>.mp ha
      obtain ⟨B, rfl⟩ := mem_scalars b |>.mp hb
      obtain rfl := (operation_value (fun x y => x && y) A B l).mp hl
      obtain rfl := (operation_value (fun x y => x && y) B A r).mp hr
      cases A <;> cases B <;> rfl
    · intro a ha nonzero
      obtain ⟨A, rfl⟩ := mem_scalars a |>.mp ha
      cases A with
      | false => exact False.elim (nonzero rfl)
      | true =>
        refine ⟨encode true, ((mem_scalars _).mpr ⟨true, rfl⟩), ?_⟩
        exact (operation_value (fun x y => x && y) true true (encode true)).mpr rfl

  exact ⟨scalars, square, addition, multiply, zero, one, two_field, carrier⟩

/-- Choice is equivalent to the existence of one field all of whose vector
spaces admit bases, using the project's internal encodings. -/
theorem someFieldBases_iff_AC (model : Models E ZF) :
    (∃ scalars square add mul zero one,
      FieldTable E scalars square add mul zero one ∧
        BasesForField E scalars square add mul zero one) ↔ Realize E Fin.elim0 AC := by
  constructor
  · exact AC_of_some_field_with_bases E model
  · intro choice
    obtain ⟨scalars, square, add, mul, zero, one, field, _⟩ := exists_twoField E model
    exact ⟨scalars, square, add, mul, zero, one, field, basesForField_of_AC E model choice field⟩

def someFieldBasesIffAC : Sentence :=
  (.ex (.ex (.ex (.ex (.ex (.ex
    ((fieldTable 0 1 2 3 4 5).conj (basesForField 0 1 2 3 4 5))))))) : Sentence).iff AC

theorem realize_someFieldBasesIffAC (model : Models E ZF) :
    Realize E Fin.elim0 someFieldBasesIffAC := by
  have existsMeaning :
      Realize E Fin.elim0
        (.ex (.ex (.ex (.ex (.ex (.ex
          ((fieldTable 0 1 2 3 4 5).conj (basesForField 0 1 2 3 4 5))))))) : Sentence) ↔
        ∃ scalars square add mul zero one,
          FieldTable E scalars square add mul zero one ∧
            BasesForField E scalars square add mul zero one := by
    simp [Realize, realize_fieldTable, realize_basesForField, Fin.snoc, Fin.castLT, Fin.castPred]
  change (Realize E Fin.elim0
      (.ex (.ex (.ex (.ex (.ex (.ex
        ((fieldTable 0 1 2 3 4 5).conj (basesForField 0 1 2 3 4 5))))))) : Sentence) →
      Realize E Fin.elim0 AC) ∧
    (Realize E Fin.elim0 AC → Realize E Fin.elim0
      (.ex (.ex (.ex (.ex (.ex (.ex
        ((fieldTable 0 1 2 3 4 5).conj (basesForField 0 1 2 3 4 5))))))) : Sentence))
  have iff := someFieldBases_iff_AC E model
  exact ⟨fun h => iff.mp (existsMeaning.mp h), fun h => existsMeaning.mpr (iff.mpr h)⟩

/-- First-order ZF derives the existential-field equivalence. -/
theorem derives_someFieldBasesIffAC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 someFieldBasesIffAC) := by
  classical
  let sentence := someFieldBasesIffAC
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_someFieldBasesIffAC member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalTwoField

end

/- InternalEvaluationHomomorphism · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The internal evaluation homomorphism on reduced words

The word fold into an internal group respects concatenation and
cancellation. Restricting its graph to reduced words therefore gives a
first-order group homomorphism for any supplied inverse-compatible
assignment of letter values.
-/

namespace OAI.PartitionConsistency.InternalEvaluationHomomorphism

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalReducedWords InternalWordReduction InternalWordFold InternalWordFoldLaws
open InternalWordMonoid InternalReducedProduct InternalRewriteCongruence InternalWordEvaluationLaws
open InternalGroupTable InternalGroupWordEvaluation InternalGroupEvaluationProduct

variable {M : Type*} (E : M → M → Prop)

def GroupHomomorphism (source target sourceOp targetOp zero unit graph : M) : Prop :=
  Realize E ![graph, source, target] (mapsTo 0 1 2) ∧ EdgeSpec E graph zero unit ∧
    ∀ x y z a b c, StepValue E sourceOp x y z → EdgeSpec E graph x a →
      EdgeSpec E graph y b → EdgeSpec E graph z c → StepValue E targetOp a b c

def groupHomomorphism {n : ℕ} (source target sourceOp targetOp zero unit graph : Fin n) : Formula n :=
  let respects : Formula 13 := (stepValue 2 7 8 9).imp ((edge 6 7 10).imp
    ((edge 6 8 11).imp ((edge 6 9 12).imp (stepValue 3 10 11 12))))
  rename ![source, target, sourceOp, targetOp, zero, unit, graph]
    ((mapsTo 6 0 1).conj ((edge 6 4 5).conj
      (.all (.all (.all (.all (.all (.all respects))))))) : Formula 7)

theorem realize_groupHomomorphism {n : ℕ} (v : Fin n → M)
    (source target sourceOp targetOp zero unit graph : Fin n) :
    Realize E v (groupHomomorphism source target sourceOp targetOp zero unit graph) ↔
      GroupHomomorphism E (v source) (v target) (v sourceOp) (v targetOp) (v zero) (v unit) (v graph) := by
  simp only [groupHomomorphism, GroupHomomorphism, Realize, realize_rename, realize_mapsTo,
    realize_edge, realize_stepValue]
  rfl

theorem exists_evaluationHomomorphism (model : Models E ZF)
    {w alphabet words inverse values reduced sourceOp zero carrier square op unit : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (inverseMap : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (symmetric : ∀ a b, EdgeSpec E inverse a b → EdgeSpec E inverse b a)
    (sourceZero : EmptyWord E w alphabet zero)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (sourceProduct : ∀ a b c, StepValue E sourceOp a b c →
      ReducedProduct E w alphabet words inverse a b c)
    (target : GroupTable E carrier square op unit)
    (assigned : Realize E ![values, alphabet, carrier] (mapsTo 0 1 2))
    (oppositeValues : ∀ a b x y, EdgeSpec E inverse a b → EdgeSpec E values a x →
      EdgeSpec E values b y → StepValue E op x y unit) :
    ∃ graph, Realize E ![reduced, carrier, sourceOp, op, zero, unit, graph] (groupHomomorphism 0 1 2 3 4 5 6) ∧
      ∀ a x y, E x reduced → Realize E ![zero, a, x] (wordAppend 0 1 2) →
        EdgeSpec E values a y → EdgeSpec E graph x y := by
  obtain ⟨product, action, cart, maps, step⟩ := exists_groupLetterAction E model target assigned
  obtain ⟨eval, evalMaps, evalEdges⟩ := exists_wordFoldGraph E model omegaSpec cart maps target.1 wordsSpec
  have evalMap := (realize_mapsTo E ![eval, words, carrier] 0 1 2).mp evalMaps
  have evalOn := (realize_functionOn E ![eval, words] 0 1).mp evalMap.1
  have code := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have sub (x : M) (hx : E x reduced) : E x words :=
    (code x).mpr (wordReduced_code E ((reducedMembers x).mp hx))
  obtain ⟨graph, onReduced, edges⟩ := exists_graphRestriction E model evalMap.1 sub
  have zeroMem := (reducedMembers zero).mpr (emptyWord_reduced E sourceZero)
  have zeroEval : EdgeSpec E eval zero unit := by
    obtain ⟨y, hy, _⟩ := evalOn.2 zero (sub zero zeroMem)
    have fold := ((evalEdges zero y).mp hy).2.2
    obtain ⟨n, f, _, noLetters, pair, _⟩ := sourceZero
    have equal := wordFold_empty_value E noLetters pair fold
    exact equal ▸ hy
  refine ⟨graph, (realize_groupHomomorphism E _ 0 1 2 3 4 5 6).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (realize_mapsTo E ![graph, reduced, carrier] 0 1 2).mpr
      ⟨onReduced, fun x y hx he => evalMap.2 x y (sub x hx) ((edges x y).mp he).2⟩
  · exact (edges zero unit).mpr ⟨zeroMem, zeroEval⟩
  · intro x y z a b c mul fxa fyb fzc
    obtain ⟨xMem, edgeX⟩ := (edges x a).mp fxa
    obtain ⟨yMem, edgeY⟩ := (edges y b).mp fyb
    obtain ⟨zMem, edgeZ⟩ := (edges z c).mp fzc
    obtain ⟨raw, concat, reduction⟩ := sourceProduct x y z mul
    have rawMem := wordConcatenation_mem E concat
    have related := reductionEqual_word_reduction E model omegaSpec wordsSpec inverseMap symmetric rawMem reduction
    obtain ⟨c', foldRaw, foldReduced⟩ := wordFold_respects_reductionEqual E model omegaSpec wordsSpec
      cart maps target.1 (groupLetterAction_undo E target assigned oppositeValues step) related
    have evalReduced := (evalEdges z c').mpr ⟨sub z zMem, wordFold_mem E foldReduced, foldReduced⟩
    obtain ⟨_, _, unique⟩ := evalOn.2 z (sub z zMem)
    have eq := (unique c' evalReduced).trans (unique c edgeZ).symm
    exact eq ▸ wordFold_group_concat E model omegaSpec wordsSpec target assigned cart maps step
      (sub x xMem) (sub y yMem) ((evalEdges x a).mp edgeX).2.2 concat ((evalEdges y b).mp edgeY).2.2 foldRaw

  · intro letter code value hCode append assignedValue
    obtain ⟨y, hy, _⟩ := evalOn.2 code (sub code hCode)
    have hFold := ((evalEdges code y).mp hy).2.2
    have fromZero := wordFold_append_value E model omegaSpec cart maps target.1 append
      ((evalEdges zero unit).mp zeroEval).2.2 hFold
    obtain ⟨_, letterMem, v, hv, unitMul⟩ := (step _ _ _).mp fromZero
    have assignedMap := (realize_mapsTo E ![values, alphabet, carrier] 0 1 2).mp assigned
    obtain ⟨_, _, valueUnique⟩ := ((realize_functionOn E ![values, alphabet] 0 1).mp assignedMap.1).2 letter letterMem
    have valueEq := (valueUnique v hv).trans (valueUnique value assignedValue).symm
    subst v
    have valueMem := assignedMap.2 letter value letterMem assignedValue
    have targetSquare : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
      (realize_cartesian E _ 0 1 2).mpr ((realize_cartesian E ![square, carrier] 0 1 1).mp target.2.1)
    obtain ⟨_, _, productUnique⟩ := existsUnique_stepValue E model targetSquare target.2.2.1 target.1 valueMem
    have eq := (productUnique y ⟨wordFold_mem E hFold, unitMul⟩).trans
      (productUnique value ⟨valueMem, (target.2.2.2.2.1 value valueMem).1⟩).symm
    exact (edges code value).mpr ⟨hCode, eq ▸ hy⟩

end OAI.PartitionConsistency.InternalEvaluationHomomorphism

end

/- InternalNSDetector · Frederico Cançado, CC BY 4.0. -/
section

/-!
# A finite detector for the Nielsen–Schreier argument

We construct the unitriangular group of degree three over the two-element
field inside an arbitrary model of ZF. In coordinates (x,y,z), projecting
to x is a homomorphism. The z coordinate becomes a homomorphism on its
kernel and distinguishes the marker T from its conjugate by A.

All carriers, operation tables and coordinate graphs below are model sets.
The finite external labels only enumerate their entries.
-/

namespace OAI.PartitionConsistency.InternalNSDetector

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalSetOperations InternalWordFold InternalGroupTable InternalEvaluationHomomorphism
  InternalTwoField

variable {M : Type*} (E : M → M → Prop)

private theorem exists_image {ι : Type} [Fintype ι] (model : Models E ZF) (f : ι → M) :
    ∃ S, ∀ x, E x S ↔ ∃ i, f i = x := by
  classical
  obtain ⟨S, hs⟩ := exists_listSet E model ((Finset.univ : Finset ι).toList.map f)
  exact ⟨S, fun x => by simp [hs]⟩

/-- The graph of a map given by a finite table exists in the model. -/
private theorem exists_table {ι : Type} [Fintype ι] (model : Models E ZF)
    {source target : M} (enc out : ι → M) (inj : Function.Injective enc)
    (domain : ∀ x, E x source ↔ ∃ i, enc i = x) (range : ∀ i, E (out i) target) :
    ∃ g, Realize E ![g, source, target] (mapsTo 0 1 2) ∧
      ∀ x y, EdgeSpec E g x y ↔ ∃ i, enc i = x ∧ out i = y := by
  classical
  let entry (i : ι) := Classical.choose (orderedPair_exists E model (enc i) (out i))
  have pair (i : ι) : OrderedPairSpec E (entry i) (enc i) (out i) :=
    Classical.choose_spec (orderedPair_exists E model (enc i) (out i))
  obtain ⟨g, hg⟩ := exists_image E model entry
  have edge (x y : M) : EdgeSpec E g x y ↔ ∃ i, enc i = x ∧ out i = y := by
    constructor
    · rintro ⟨p, hp, op⟩
      obtain ⟨i, rfl⟩ := (hg p).mp hp
      exact ⟨i, orderedPair_injective E (pair i) op⟩
    · rintro ⟨i, rfl, rfl⟩
      exact ⟨entry i, (hg _).mpr ⟨i, rfl⟩, pair i⟩
  have graph : Realize E ![g, source] (functionOn 0 1) := by
    apply (realize_functionOn E ![g, source] 0 1).mpr
    constructor
    · intro p hp
      obtain ⟨i, rfl⟩ := (hg p).mp hp
      exact ⟨enc i, (domain _).mpr ⟨i, rfl⟩, out i, pair i⟩
    · intro x hx
      obtain ⟨i, rfl⟩ := (domain _).mp hx
      refine ⟨out i, (edge _ _).mpr ⟨i, rfl, rfl⟩, ?_⟩
      intro y hy
      obtain ⟨j, same, rfl⟩ := (edge _ _).mp hy
      exact congrArg out (inj same)
  refine ⟨g, (realize_mapsTo E ![g, source, target] 0 1 2).mpr ⟨graph, ?_⟩, edge⟩
  intro x y _ hy
  obtain ⟨i, _, rfl⟩ := (edge x y).mp hy
  exact range i

private theorem exists_binaryTable {ι : Type} [Fintype ι] (model : Models E ZF)
    {carrier : M} (enc : ι → M) (inj : Function.Injective enc)
    (domain : ∀ x, E x carrier ↔ ∃ i, enc i = x) (mul : ι → ι → ι) :
    ∃ square op, Realize E ![square, carrier] (cartesian 0 1 1) ∧
      Realize E ![op, square, carrier] (mapsTo 0 1 2) ∧
      ∀ a b r, StepValue E op (enc a) (enc b) r ↔ r = enc (mul a b) := by
  classical
  obtain ⟨square, hSquare⟩ := exists_cartesian E model carrier carrier
  have cart := (realize_cartesian E ![square, carrier, carrier] 0 1 2).mp hSquare
  let pair (i : ι × ι) := Classical.choose (orderedPair_exists E model (enc i.1) (enc i.2))
  have spec (i : ι × ι) : OrderedPairSpec E (pair i) (enc i.1) (enc i.2) :=
    Classical.choose_spec (orderedPair_exists E model (enc i.1) (enc i.2))
  have pairInj : Function.Injective pair := by
    intro i j h
    obtain ⟨h1, h2⟩ := orderedPair_injective E (spec i) (h.symm ▸ spec j)
    exact Prod.ext (inj h1) (inj h2)
  have pairDomain (p : M) : E p square ↔ ∃ i, pair i = p := by
    constructor
    · intro hp
      obtain ⟨x, y, hx, hy, hxy⟩ := (cart p).mp hp
      obtain ⟨a, rfl⟩ := (domain x).mp hx
      obtain ⟨b, rfl⟩ := (domain y).mp hy
      exact ⟨(a, b), orderedPair_unique E model (spec (a, b)) hxy⟩
    · rintro ⟨i, rfl⟩
      exact (cart _).mpr ⟨_, _, (domain _).mpr ⟨i.1, rfl⟩, (domain _).mpr ⟨i.2, rfl⟩, spec i⟩
  obtain ⟨op, maps, edges⟩ := exists_table E model (target := carrier)
    pair (fun i => enc (mul i.1 i.2)) pairInj pairDomain
    (fun i => (domain _).mpr ⟨mul i.1 i.2, rfl⟩)
  refine ⟨square, op, (realize_cartesian E ![square, carrier] 0 1 1).mpr cart, maps, ?_⟩
  intro a b r
  constructor
  · rintro ⟨p, hp, edge⟩
    obtain ⟨i, rfl, rfl⟩ := (edges _ _).mp edge
    obtain ⟨ha, hb⟩ := orderedPair_injective E (spec i) hp
    exact congrArg₂ (fun u v => enc (mul u v)) (inj ha) (inj hb)
  · rintro rfl
    exact ⟨pair (a, b), spec (a, b), (edges _ _).mpr ⟨(a, b), rfl, rfl⟩⟩

abbrev D8 := Bool × Bool × Bool

def mul (a b : D8) : D8 :=
  (a.1 ^^ b.1, a.2.1 ^^ b.2.1, a.2.2 ^^ b.2.2 ^^ (a.1 && b.2.1))

def inv (a : D8) : D8 :=
  (a.1, a.2.1, a.2.2 ^^ (a.1 && a.2.1))

def ident : D8 := (false, false, false)

private theorem mul_assoc (a b c : D8) : mul (mul a b) c = mul a (mul b c) := by
  simp only [mul, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.xor_assoc]
  have exchange : ∀ a b c d : Bool, (a ^^ (b ^^ (c ^^ d))) = (b ^^ (d ^^ (a ^^ c))) := by decide
  rw [exchange (a.1 && b.2.1) c.2.2 (a.1 && c.2.1) (b.1 && c.2.1)]

private theorem mul_ident (a : D8) : mul ident a = a ∧ mul a ident = a := by
  simp [mul, ident]

private theorem mul_inv (a : D8) : mul (inv a) a = ident ∧ mul a (inv a) = ident := by
  rcases a with ⟨x, y, z⟩
  cases x <;> cases y <;> cases z <;> exact ⟨rfl, rfl⟩

private theorem exists_D8 (model : Models E ZF) {zero one : M} (hne : zero ≠ one) :
    ∃ (enc : D8 → M) (carrier square op : M), GroupTable E carrier square op (enc ident) ∧
      Function.Injective enc ∧ (∀ x, E x carrier ↔ ∃ i, enc i = x) ∧
      ∀ a b r, StepValue E op (enc a) (enc b) r ↔ r = enc (mul a b) := by
  classical
  let bit (x : Bool) := if x then one else zero
  have bitInj : Function.Injective bit := by
    intro x y h
    cases x <;> cases y
    · rfl
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · rfl
  let pair (x y : M) := Classical.choose (orderedPair_exists E model x y)
  have spec (x y : M) : OrderedPairSpec E (pair x y) x y :=
    Classical.choose_spec (orderedPair_exists E model x y)
  have pairInj {x y x' y' : M} (h : pair x y = pair x' y') : x = x' ∧ y = y' :=
    orderedPair_injective E (spec x y) (h.symm ▸ spec x' y')
  let enc (a : D8) := pair (bit a.1) (pair (bit a.2.1) (bit a.2.2))
  have inj : Function.Injective enc := by
    intro a b h
    obtain ⟨hx, hyz⟩ := pairInj h
    obtain ⟨hy, hz⟩ := pairInj hyz
    exact Prod.ext (bitInj hx) (Prod.ext (bitInj hy) (bitInj hz))
  obtain ⟨carrier, domain⟩ := exists_image E model enc
  have mem (a : D8) : E (enc a) carrier := (domain _).mpr ⟨a, rfl⟩
  obtain ⟨square, op, cart, maps, step⟩ := exists_binaryTable E model enc inj domain mul
  refine ⟨enc, carrier, square, op, ⟨mem ident, cart, maps, ?_, ?_, ?_⟩, inj, domain, step⟩
  · intro x y z xy yz l r hx hy hz hxy hyz hl hr
    obtain ⟨a, rfl⟩ := (domain _).mp hx
    obtain ⟨b, rfl⟩ := (domain _).mp hy
    obtain ⟨c, rfl⟩ := (domain _).mp hz
    obtain rfl := (step a b _).mp hxy
    obtain rfl := (step b c _).mp hyz
    rw [(step _ _ _).mp hl, (step _ _ _).mp hr, mul_assoc]
  · intro x hx
    obtain ⟨a, rfl⟩ := (domain _).mp hx
    exact ⟨(step _ _ _).mpr (congrArg enc (mul_ident a).1.symm),
      (step _ _ _).mpr (congrArg enc (mul_ident a).2.symm)⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := (domain _).mp hx
    exact ⟨enc (inv a), mem _, (step _ _ _).mpr (congrArg enc (mul_inv a).2.symm),
      (step _ _ _).mpr (congrArg enc (mul_inv a).1.symm)⟩

/-- An internal group with a homomorphism to the two-element group and a
second coordinate which is multiplicative on the kernel of the first.
The generator outside the distinguished block is sent to the identity e. -/
structure Detector (C add zero one D square op e proj z A T AT q : M) : Prop where
  group : GroupTable E D square op e
  projHom : GroupHomomorphism E D C op add e zero proj
  zMaps : Realize E ![z, D, C] (mapsTo 0 1 2)
  zUnit : EdgeSpec E z e zero
  zMul : ∀ x y w a b c, StepValue E op x y w →
    EdgeSpec E proj x zero → EdgeSpec E proj y zero →
    EdgeSpec E z x a → EdgeSpec E z y b → EdgeSpec E z w c → StepValue E add a b c
  aMem : E A D
  tMem : E T D
  projA : EdgeSpec E proj A one
  projT : EdgeSpec E proj T zero
  zT : EdgeSpec E z T zero
  aa : StepValue E op A A e
  tt : StepValue E op T T e
  atStep : StepValue E op A T AT
  ata : StepValue E op AT A q
  zQ : EdgeSpec E z q one

/-- The detector exists for any specified two-element group with its given
XOR table. The elements A and T are (1,0,0) and (0,1,0), respectively. -/
theorem exists_detector (model : Models E ZF) {C add zero one : M} (hne : zero ≠ one)
    (bits : PairSpec E C zero one)
    (xorStep : ∀ a b : Bool, StepValue E add (if a then one else zero)
      (if b then one else zero) (if Bool.xor a b then one else zero)) :
    ∃ D square op e proj z A T AT q, Detector E C add zero one D square op e proj z A T AT q := by
  let bit (b : Bool) := if b then one else zero
  have bitMem (b : Bool) : E (bit b) C := by
    rw [bits]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨enc, D, square, op, group, inj, domain, step⟩ := exists_D8 E model hne
  obtain ⟨proj, projMaps, projEdges⟩ := exists_table E model
    enc (fun i => bit i.1) inj domain (fun i => bitMem i.1)
  obtain ⟨z, zMaps, zEdges⟩ := exists_table E model
    enc (fun i => bit i.2.2) inj domain (fun i => bitMem i.2.2)
  have first (a : D8) : EdgeSpec E proj (enc a) (bit a.1) :=
    (projEdges _ _).mpr ⟨a, rfl, rfl⟩
  have last (a : D8) : EdgeSpec E z (enc a) (bit a.2.2) :=
    (zEdges _ _).mpr ⟨a, rfl, rfl⟩
  have hom : GroupHomomorphism E D C op add (enc ident) zero proj := by
    refine ⟨projMaps, first ident, ?_⟩
    intro x y w a b c hxy hx hy hw
    obtain ⟨i, rfl, rfl⟩ := (projEdges _ _).mp hx
    obtain ⟨j, rfl, rfl⟩ := (projEdges _ _).mp hy
    obtain ⟨k, rfl, rfl⟩ := (projEdges _ _).mp hw
    obtain rfl := inj ((step _ _ _).mp hxy)
    exact xorStep i.1 j.1
  let A : D8 := (true, false, false)
  let T : D8 := (false, true, false)
  let AT := mul A T
  let q := mul AT A
  refine ⟨D, square, op, enc ident, proj, z, enc A, enc T, enc AT, enc q,
    ⟨group, hom, zMaps, last ident, ?_, (domain _).mpr ⟨A, rfl⟩, (domain _).mpr ⟨T, rfl⟩,
     first A, first T, last T, (step _ _ _).mpr rfl, (step _ _ _).mpr rfl,
     (step _ _ _).mpr rfl, (step _ _ _).mpr rfl, last q⟩⟩
  intro x y w a b c hxy xZero _ hx hy hw
  obtain ⟨i, rfl, rfl⟩ := (zEdges _ _).mp hx
  obtain ⟨j, rfl, rfl⟩ := (zEdges _ _).mp hy
  obtain ⟨k, rfl, rfl⟩ := (zEdges _ _).mp hw
  obtain rfl := inj ((step _ _ _).mp hxy)
  obtain ⟨i', hi, hi'⟩ := (projEdges _ _).mp xZero
  have eq := inj hi
  subst i'
  have iZero : i.1 = false := by
    cases h : i.1
    · rfl
    · rw [h] at hi'
      exact (hne hi'.symm).elim
  change StepValue E add (bit i.2.2) (bit j.2.2)
    (bit (i.2.2 ^^ j.2.2 ^^ (i.1 && j.2.1)))
  rw [iZero, Bool.false_and, Bool.xor_false]
  exact xorStep i.2.2 j.2.2

/-- Any internal homomorphism with image in the first coordinate's kernel
can be composed with z to yield a homomorphism into the two-element group. -/
theorem Detector.exists_zHom (model : Models E ZF)
    {C add zero one D square op e proj z A T AT q H m u f : M}
    (det : Detector E C add zero one D square op e proj z A T AT q)
    (h : GroupHomomorphism E H D m op u e f)
    (zeroImage : ∀ x y, EdgeSpec E f x y → EdgeSpec E proj y zero) :
    ∃ g, GroupHomomorphism E H C m add u zero g ∧
      ∀ x v, EdgeSpec E g x v ↔ E x H ∧ ∃ y, EdgeSpec E f x y ∧ EdgeSpec E z y v := by
  obtain ⟨g, maps, edges⟩ := exists_composition E model h.1 det.zMaps
  have uMem := InternalWordInduction.edge_mem_domain E
    ((realize_mapsTo E ![f, H, D] 0 1 2).mp h.1).1 h.2.1
  refine ⟨g, ⟨maps, (edges _ _).mpr ⟨uMem, e, h.2.1, det.zUnit⟩, ?_⟩, edges⟩
  intro x y w a b c mul hx hy hw
  obtain ⟨_, l, hl, zl⟩ := (edges _ _).mp hx
  obtain ⟨_, r, hr, zr⟩ := (edges _ _).mp hy
  obtain ⟨_, p, hp, zp⟩ := (edges _ _).mp hw
  exact det.zMul l r p a b c (h.2.2 x y w l r p mul hl hr hp)
    (zeroImage _ _ hl) (zeroImage _ _ hr) zl zr zp

/-- The additive group of the internal two-element field, with all four
entries of its operation table identified. -/
theorem exists_xorGroup (model : Models E ZF) :
    ∃ C square add zero one, GroupTable E C square add zero ∧ zero ≠ one ∧
      PairSpec E C zero one ∧ ∀ a b : Bool, StepValue E add
        (if a then one else zero) (if b then one else zero) (if Bool.xor a b then one else zero) := by
  obtain ⟨C, square, add, mul, zero, one, field, pair⟩ := exists_twoField E model
  have group := field.scalarLaws.addGroup
  have hOne := field.scalarLaws.oneIn
  refine ⟨C, square, add, zero, one, group, field.distinct, pair, ?_⟩
  intro a b
  cases a <;> cases b
  · exact (group.2.2.2.2.1 zero group.1).1
  · exact (group.2.2.2.2.1 one hOne).1
  · exact (group.2.2.2.2.1 one hOne).2
  · obtain ⟨v, hv, h, _⟩ := group.2.2.2.2.2 one hOne
    rcases (pair v).mp hv with h0 | h1
    · subst v
      exact (field.distinct (field.scalarLaws.addComm one zero zero one hOne group.1
        h (group.2.2.2.2.1 one hOne).1)).elim
    · subst v
      exact h

end OAI.PartitionConsistency.InternalNSDetector

end

/- InternalInverseWords · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Reversal of internal signed words

A fold starts at the empty word and prepends the inverse of each new letter.
Both the transition and the resulting reversal are internal function graphs.
-/

namespace OAI.PartitionConsistency.InternalInverseWords

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalSetOperations
open InternalWordCodes InternalWordOperations InternalWordFold InternalWordFoldLaws
open InternalWordConcatenation InternalWordReduction InternalWordMonoid

variable {M : Type*} (E : M → M → Prop)

def PrependInverse (w alphabet words inverse zero state letter output : M) : Prop :=
  ∃ opposite singleton, EdgeSpec E inverse letter opposite ∧
    Realize E ![zero, opposite, singleton] (wordAppend 0 1 2) ∧
    WordConcatenation E w alphabet words singleton state output

def prependInverseAtPair {n : ℕ} (w alphabet words inverse zero pair output : Fin n) : Formula n :=
  let body : Formula 11 := (orderedPair 5 7 8).conj ((edge 3 8 9).conj
    ((wordAppend 4 9 10).conj (wordConcatenation 0 1 2 10 7 6)))
  rename ![w, alphabet, words, inverse, zero, pair, output] (.ex (.ex (.ex (.ex body))) : Formula 7)

theorem realize_prependInverseAtPair {n : ℕ} (v : Fin n → M)
    (w alphabet words inverse zero pair output : Fin n) :
    Realize E v (prependInverseAtPair w alphabet words inverse zero pair output) ↔
      ∃ state letter, OrderedPairSpec E (v pair) state letter ∧
        PrependInverse E (v w) (v alphabet) (v words) (v inverse) (v zero) state letter (v output) := by
  simp [prependInverseAtPair, PrependInverse, Realize, realize_orderedPair, realize_edge,
    realize_wordAppend, realize_wordConcatenation, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

theorem existsUnique_prependInverse (model : Models E ZF) {w alphabet words inverse zero state letter : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInverse : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hZero : E zero words) (hState : E state words) (hLetter : E letter alphabet) :
    ∃! value, PrependInverse E w alphabet words inverse zero state letter value := by
  have into := (realize_mapsTo E ![inverse, alphabet, alphabet] 0 1 2).mp hInverse
  obtain ⟨b, hb, uniqueB⟩ := ((realize_functionOn E ![inverse, alphabet] 0 1).mp into.1).2 letter hLetter
  have hbMem := into.2 letter b hLetter hb
  obtain ⟨singleton, hs, append⟩ := exists_append_in_wordSet E model hW hWords hZero hbMem
  obtain ⟨value, concat, uniqueValue⟩ := existsUnique_concatenation E model hW hWords hs hState
  refine ⟨value, ⟨b, singleton, hb, append, concat⟩, ?_⟩
  rintro other ⟨b', singleton', hb', append', concat'⟩
  have eq := uniqueB b' hb'
  subst b'
  have hCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords zero).mp hZero
  obtain ⟨_, _, uniqueAppend⟩ := existsUnique_wordAppend E model hW hCode hbMem
  have same := (uniqueAppend singleton' append').trans (uniqueAppend singleton append).symm
  subst singleton'
  exact uniqueValue other concat'

def InvertingGraph (w alphabet words inverse zero product op : M) : Prop :=
  Realize E ![product, words, alphabet] (cartesian 0 1 2) ∧
    Realize E ![op, product, words] (mapsTo 0 1 2) ∧
    ∀ state letter result, StepValue E op state letter result ↔ E state words ∧ E letter alphabet ∧
      PrependInverse E w alphabet words inverse zero state letter result

theorem exists_invertingGraph (model : Models E ZF) {w alphabet words inverse zero : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInverse : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2)) (hZero : E zero words) :
    ∃ product op, InvertingGraph E w alphabet words inverse zero product op := by
  obtain ⟨product, hProduct⟩ := exists_cartesian E model words alphabet
  have cart := (realize_cartesian E ![product, words, alphabet] 0 1 2).mp hProduct
  let p : Formula 7 := prependInverseAtPair 0 1 2 3 4 5 6
  let env : Fin 5 → M := ![w, alphabet, words, inverse, zero]
  have meaning (pair result : M) : Realize E (Fin.snoc (Fin.snoc env pair) result) p ↔
      ∃ state letter, OrderedPairSpec E pair state letter ∧
        PrependInverse E w alphabet words inverse zero state letter result :=
    realize_prependInverseAtPair E (Fin.snoc (Fin.snoc env pair) result) 0 1 2 3 4 5 6
  obtain ⟨op, func, graph⟩ := exists_functionGraph E model p env product (by
    intro pair hp
    obtain ⟨state, letter, hState, hLetter, ordered⟩ := (cart pair).mp hp
    obtain ⟨r, hr, unique⟩ := existsUnique_prependInverse E model hW hWords hInverse hZero hState hLetter
    refine ⟨r, (meaning pair r).mpr ⟨state, letter, ordered, hr⟩, ?_⟩
    intro other hOther
    obtain ⟨state', letter', ordered', step⟩ := (meaning pair other).mp hOther
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered'
    exact unique other step)
  have edges (pair result : M) : EdgeSpec E op pair result ↔ E pair product ∧
      ∃ state letter, OrderedPairSpec E pair state letter ∧
        PrependInverse E w alphabet words inverse zero state letter result :=
    ((realize_edge E ![op, pair, result] 0 1 2).symm.trans (graph pair result)).trans
      (and_congr_right fun _ => meaning pair result)
  refine ⟨product, op, hProduct, (realize_mapsTo E ![op, product, words] 0 1 2).mpr ⟨func, ?_⟩, ?_⟩
  · intro pair result _ edge
    obtain ⟨_, _, _, _, _, _, _, _, concat⟩ := (edges pair result).mp edge
    exact wordConcatenation_mem E concat
  · intro state letter result
    constructor
    · rintro ⟨pair, ordered, edge⟩
      obtain ⟨hp, s, a, ordered', step⟩ := (edges pair result).mp edge
      obtain ⟨x, y, hx, hy, ordered''⟩ := (cart pair).mp hp
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered'
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered ordered''
      exact ⟨hx, hy, step⟩
    · rintro ⟨hs, ha, step⟩
      obtain ⟨pair, ordered⟩ := orderedPair_exists E model state letter
      exact ⟨pair, ordered, (edges pair result).mpr ⟨(cart pair).mpr ⟨state, letter, hs, ha, ordered⟩,
        state, letter, ordered, step⟩⟩

theorem exists_wordInverseGraph (model : Models E ZF) {w alphabet words inverse zero : M}
    (hW : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInverse : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hZero : EmptyWord E w alphabet zero) :
    ∃ product op graph, InvertingGraph E w alphabet words inverse zero product op ∧
      Realize E ![graph, words, words] (mapsTo 0 1 2) ∧
      ∀ code result, EdgeSpec E graph code result ↔ E code words ∧ E result words ∧
        WordFold E w alphabet op words zero code result := by
  have hz := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords zero).mpr
    (emptyWord_is_wordCode E hZero)
  obtain ⟨product, op, step⟩ := exists_invertingGraph E model hW hWords hInverse hz
  obtain ⟨graph, maps, edges⟩ := exists_wordFoldGraph E model hW step.1 step.2.1 hz hWords
  exact ⟨product, op, graph, step, maps, edges⟩

theorem wordInverse_append_value (model : Models E ZF)
    {w alphabet words inverse zero product op before a after x y : M}
    (hW : Realize E ![w] (omega 0)) (hZero : E zero words)
    (step : InvertingGraph E w alphabet words inverse zero product op)
    (append : Realize E ![before, a, after] (wordAppend 0 1 2))
    (prior : WordFold E w alphabet op words zero before x)
    (later : WordFold E w alphabet op words zero after y) :
    PrependInverse E w alphabet words inverse zero x a y :=
  ((step.2.2 x a y).mp (wordFold_append_value E model hW step.1 step.2.1 hZero append prior later)).2.2

end OAI.PartitionConsistency.InternalInverseWords

end

/- InternalInverseCancellation · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Inverse words cancel inside ZF models

The inverse of an appended word prepends the inverse letter to the inverse
of the earlier word. Model word induction and the two-sided reduction
congruence then give the two cancellation laws.
-/

namespace OAI.PartitionConsistency.InternalInverseCancellation

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold InternalWordFoldLaws
open InternalWordConcatenation InternalWordMonoid InternalWordReduction InternalInverseWords
open InternalRewriteCongruence InternalReductionContexts

variable {M : Type*} (E : M → M → Prop)

private theorem concatenate_singleton (model : Models E ZF)
    {w alphabet words zero left a singleton output : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hEmpty : EmptyWord E w alphabet zero) (hZero : E zero words) (hLeft : E left words) (ha : E a alphabet)
    (hSingleton : Realize E ![zero, a, singleton] (wordAppend 0 1 2))
    (hOutput : Realize E ![left, a, output] (wordAppend 0 1 2)) :
    WordConcatenation E w alphabet words left singleton output :=
  wordConcatenation_append E model hOmega hWords hLeft hZero ha hSingleton
    (wordConcatenation_empty_right E model hOmega hWords hLeft hEmpty) hOutput

/-- The two concatenations of a word with its inverse both reduce to the empty word. -/
theorem wordInverse_cancels (model : Models E ZF)
    {w alphabet words inverse zero product op code inverted right left : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ a b, EdgeSpec E inverse a b → EdgeSpec E inverse b a)
    (hZero : EmptyWord E w alphabet zero) (hStep : InvertingGraph E w alphabet words inverse zero product op)
    (hCode : E code words) (hFold : WordFold E w alphabet op words zero code inverted)
    (hRight : WordConcatenation E w alphabet words code inverted right)
    (hLeft : WordConcatenation E w alphabet words inverted code left) :
    ReductionEqual E w alphabet words inverse right zero ∧ ReductionEqual E w alphabet words inverse left zero := by
  let body : Formula 10 := (wordFold 0 1 5 2 4 6 7).imp ((wordConcatenation 0 1 2 6 7 8).imp
    ((wordConcatenation 0 1 2 7 6 9).imp ((reductionEqual 0 1 2 3 8 4).conj (reductionEqual 0 1 2 3 9 4))))
  let p : Formula 7 := (Formula.mem 6 2).conj (.all (.all (.all body)))
  let params : Fin 6 → M := ![w, alphabet, words, inverse, zero, op]
  have cal (c : M) : Realize E (Fin.snoc params c) p ↔
      E c words ∧ ∀ q r l, WordFold E w alphabet op words zero c q →
        WordConcatenation E w alphabet words c q r → WordConcatenation E w alphabet words q c l →
        ReductionEqual E w alphabet words inverse r zero ∧ ReductionEqual E w alphabet words inverse l zero := by
    simp only [p, body, params, Realize, realize_wordFold, realize_wordConcatenation, realize_reductionEqual]
    rfl
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords
  have hz := (codes zero).mpr (emptyWord_is_wordCode E hZero)
  have all := word_induction E model hOmega p params (by
    intro n c f hn hnEmpty pair maps
    have hEmpty : EmptyWord E w alphabet c := ⟨n, f, hn, hnEmpty, pair, maps⟩
    apply (cal c).mpr
    refine ⟨(codes c).mpr (emptyWord_is_wordCode E hEmpty), ?_⟩
    intro q r l hQ hR hL
    obtain ⟨_, _, unique⟩ := existsUnique_emptyWord (alphabet := alphabet) E model hOmega
    have cq : c = zero := (unique c hEmpty).trans (unique zero hZero).symm
    have qz := wordFold_empty_value E hnEmpty pair hQ
    have rz : r = zero := (wordConcatenation_empty_right_value E (qz.symm ▸ hZero) hR).trans cq
    have lz : l = zero := (wordConcatenation_empty_right_value E hEmpty hL).trans qz
    have refl : ReductionEqual E w alphabet words inverse zero zero :=
      reductionEqual_refl E model hOmega hWords hz
    exact ⟨rz.symm ▸ refl, lz.symm ▸ refl⟩) (by
    intro before a after ha happ ih
    obtain ⟨hBefore, previous⟩ := (cal before).mp ih
    have hAfter := append_mem_wordSet E model hOmega hWords hBefore ha happ
    apply (cal after).mpr
    refine ⟨hAfter, ?_⟩
    intro invAfter r l hInvAfter hR hL
    obtain ⟨invBefore, ⟨hInvBeforeMem, fSpec⟩, _⟩ :=
      existsUnique_wordFold E model hOmega hStep.1 hStep.2.1 hz ((codes before).mp hBefore)
    have hInvBefore := (realize_wordFold E ![w, alphabet, op, words, zero, before, invBefore] 0 1 2 3 4 5 6).mp fSpec
    obtain ⟨b, oneB, hab, hOneB, prepend⟩ := wordInverse_append_value E model hOmega hz hStep happ hInvBefore hInvAfter
    have hb := ((realize_mapsTo E ![inverse, alphabet, alphabet] 0 1 2).mp hInv).2 a b ha hab
    have hOneBMem := append_mem_wordSet E model hOmega hWords hz hb hOneB
    obtain ⟨rBefore, rightBefore, _⟩ := existsUnique_concatenation E model hOmega hWords hBefore hInvBeforeMem
    obtain ⟨lBefore, leftBefore, _⟩ := existsUnique_concatenation E model hOmega hWords hInvBeforeMem hBefore
    obtain ⟨rightReduced, leftReduced⟩ := previous invBefore rBefore lBefore hInvBefore rightBefore leftBefore
    constructor
    · obtain ⟨pairAfter, hPairAfterMem, hPairAfter⟩ := exists_append_in_wordSet E model hOmega hWords hAfter hb
      have afterOneB := concatenate_singleton E model hOmega hWords hZero hz hAfter hb hOneB hPairAfter
      obtain ⟨r', rightPair, _⟩ := existsUnique_concatenation E model hOmega hWords hPairAfterMem hInvBeforeMem
      have same := wordConcatenation_assoc E model hOmega hWords hAfter hOneBMem hInvBeforeMem
        afterOneB rightPair prepend hR
      have cancel := reductionEqual_inverse_pair_in_context E model hOmega hWords hInv hSymm
        hBefore ha hb hab happ hPairAfter hInvBeforeMem rightBefore rightPair
      exact same ▸ reductionEqual_trans E model hOmega hWords (cancel.symm E) rightReduced
    · obtain ⟨leftInside, inside, _⟩ := existsUnique_concatenation E model hOmega hWords hInvBeforeMem hAfter
      have insideAppend := wordConcatenation_append_step E model hOmega hInvBeforeMem happ leftBefore inside
      obtain ⟨oneA, _, hOneA⟩ := exists_append_in_wordSet E model hOmega hWords hz ha
      have insideReduced := reductionEqual_append E model hOmega hWords ha insideAppend hOneA leftReduced
      obtain ⟨pairBA, _, hPairBA⟩ := exists_append_in_wordSet E model hOmega hWords hOneBMem ha
      have oneBA := concatenate_singleton E model hOmega hWords hZero hz hOneBMem ha hOneA hPairBA
      obtain ⟨l', outer, _⟩ := existsUnique_concatenation E model hOmega hWords hOneBMem insideReduced.1
      have same := wordConcatenation_assoc E model hOmega hWords hOneBMem hInvBeforeMem hAfter
        prepend hL inside outer
      have cancelInside := reductionEqual_concat_left E model hOmega hWords hInv hSymm hOneBMem
        insideReduced outer oneBA
      have cancelPair := reductionEqual_inverse_pair E model hOmega hWords hInv hSymm hz hb ha
        (hSymm a b hab) hOneB hPairBA
      exact same.symm ▸ reductionEqual_trans E model hOmega hWords cancelInside (cancelPair.symm E))
  exact ((cal code).mp (all code ((codes code).mp hCode))).2 inverted right left hFold hRight hLeft



end OAI.PartitionConsistency.InternalInverseCancellation

end

/- InternalSignedWordReduction · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Signed letters and their reduction graph inside a ZF model

The signed alphabet is the Cartesian product of two distinct tags with the
generator set. Its inverse changes the tag and preserves the generator.
The already verified cancellation fold then gives an internal reduction graph
for the signed words over any generator set.
-/

namespace OAI.PartitionConsistency.InternalSignedWordReduction

open Formula SetLanguage InternalGraphs InternalSlices InternalSetOperations InternalAntichains
open InternalWordCodes InternalWordReduction

variable {M : Type*} (E : M → M → Prop)

def Opposite (l r p q : M) : Prop := ∃ x,
  (OrderedPairSpec E p l x ∧ OrderedPairSpec E q r x) ∨
    (OrderedPairSpec E p r x ∧ OrderedPairSpec E q l x)

def opposite {n : ℕ} (l r p q : Fin n) : Formula n := rename ![l, r, p, q] (.ex
  (((orderedPair 2 0 4).conj (orderedPair 3 1 4)).disj
    ((orderedPair 2 1 4).conj (orderedPair 3 0 4))) : Formula 4)

theorem realize_opposite {n : ℕ} (v : Fin n → M) (l r p q : Fin n) :
    Realize E v (opposite l r p q) ↔ Opposite E (v l) (v r) (v p) (v q) := by
  simp [opposite, Opposite, Realize, realize_orderedPair, Function.comp_def, Fin.snoc, Fin.castLT]

theorem Opposite.symm {l r p q : M} (h : Opposite E l r p q) : Opposite E l r q p := by
  obtain ⟨x, h | h⟩ := h
  · exact ⟨x, .inr ⟨h.2, h.1⟩⟩
  · exact ⟨x, .inl ⟨h.2, h.1⟩⟩

theorem opposite_ne {l r p q : M} (distinct : l ≠ r) (h : Opposite E l r p q) : p ≠ q := by
  intro same
  subst q
  obtain ⟨x, h | h⟩ := h
  · exact distinct (orderedPair_injective E h.1 h.2).1
  · exact distinct (orderedPair_injective E h.2 h.1).1

def SignedAlphabet (A inverse G : M) : Prop := ∃ l r signed,
  l ≠ r ∧ PairSpec E signed l r ∧ Realize E ![A, signed, G] (cartesian 0 1 2) ∧
    Realize E ![inverse, A, A] (mapsTo 0 1 2) ∧
      ∀ p q, EdgeSpec E inverse p q ↔ E p A ∧ Opposite E l r p q

theorem exists_signedAlphabet (model : Models E ZF) (G : M) : ∃ A inverse, SignedAlphabet E A inverse G := by
  obtain ⟨l, hl⟩ := model emptySet IsZFAxiom.emptySet
  have empty := (realize_empty E _ 0).mp hl
  obtain ⟨r, hr⟩ := unorderedPair_exists E model l l
  have distinct : l ≠ r := fun eq => empty l (eq.symm ▸ (hr l).mpr (.inl rfl))
  obtain ⟨signs, hSigns⟩ := unorderedPair_exists E model l r
  obtain ⟨alphabet, cart⟩ := exists_cartesian E model signs G
  have cartSpec := (realize_cartesian E ![alphabet, signs, G] 0 1 2).mp cart
  let φ : Formula 4 := opposite 0 1 2 3
  have meaning (p q : M) : Realize E (Fin.snoc (Fin.snoc ![l, r] p) q) φ ↔ Opposite E l r p q :=
    realize_opposite E (Fin.snoc (Fin.snoc ![l, r] p) q) 0 1 2 3
  have unique (p : M) (hp : E p alphabet) : ∃! q, Realize E (Fin.snoc (Fin.snoc ![l, r] p) q) φ := by
    obtain ⟨s, x, hS, _, hpPair⟩ := (cartSpec p).mp hp
    rcases (hSigns s).mp hS with el | er
    · subst s
      obtain ⟨q, pairQ⟩ := orderedPair_exists E model r x
      refine ⟨q, (meaning p q).mpr ⟨x, .inl ⟨hpPair, pairQ⟩⟩, ?_⟩
      intro q' hq'
      obtain ⟨x', h | h⟩ := (meaning p q').mp hq'
      · have same := (orderedPair_injective E h.1 hpPair).2
        exact orderedPair_unique E model (same ▸ h.2) pairQ
      · exact (distinct (orderedPair_injective E hpPair h.1).1).elim
    · subst s
      obtain ⟨q, pairQ⟩ := orderedPair_exists E model l x
      refine ⟨q, (meaning p q).mpr ⟨x, .inr ⟨hpPair, pairQ⟩⟩, ?_⟩
      intro q' hq'
      obtain ⟨x', h | h⟩ := (meaning p q').mp hq'
      · exact (distinct (orderedPair_injective E h.1 hpPair).1).elim
      · have same := (orderedPair_injective E h.1 hpPair).2
        exact orderedPair_unique E model (same ▸ h.2) pairQ
  obtain ⟨inverse, graph, hEdges⟩ := exists_functionGraph E model φ ![l, r] alphabet unique
  have spec (p q : M) : EdgeSpec E inverse p q ↔ E p alphabet ∧ Opposite E l r p q :=
    (realize_edge E ![inverse, p, q] 0 1 2).symm.trans ((hEdges p q).trans (and_congr_right fun _ => meaning p q))
  refine ⟨alphabet, inverse, l, r, signs, distinct, hSigns, cart, ?_, spec⟩
  refine (realize_mapsTo E ![inverse, alphabet, alphabet] 0 1 2).mpr ⟨graph, fun p q hp edge => ?_⟩
  obtain ⟨s, generator, _, hGenerator, pair⟩ := (cartSpec p).mp hp
  obtain ⟨x, h | h⟩ := ((spec p q).mp edge).2
  · have same := (orderedPair_injective E h.1 pair).2
    exact (cartSpec q).mpr ⟨r, x, (hSigns r).mpr (.inr rfl), same.symm ▸ hGenerator, h.2⟩
  · have same := (orderedPair_injective E h.1 pair).2
    exact (cartSpec q).mpr ⟨l, x, (hSigns l).mpr (.inl rfl), same.symm ▸ hGenerator, h.2⟩

theorem signedInverse_involutive {A inverse G : M} (signed : SignedAlphabet E A inverse G) {p q : M}
    (edge : EdgeSpec E inverse p q) : EdgeSpec E inverse q p ∧ p ≠ q := by
  obtain ⟨l, r, signs, distinct, _, _, into, spec⟩ := signed
  obtain ⟨hp, opposite⟩ := (spec p q).mp edge
  have hq := ((realize_mapsTo E ![inverse, A, A] 0 1 2).mp into).2 p q hp edge
  exact ⟨(spec q p).mpr ⟨hq, Opposite.symm E opposite⟩, opposite_ne E distinct opposite⟩

theorem exists_signedWordReduction (model : Models E ZF) (G : M) :
    ∃ A inverse w words f, SignedAlphabet E A inverse G ∧ Realize E ![w] (omega 0) ∧
      Realize E ![words, w, A] (wordCodesSet 0 1 2) ∧ Realize E ![f, words, words] (mapsTo 0 1 2) ∧
      ∀ a b, EdgeSpec E f a b ↔ E a words ∧ E b words ∧
        Realize E ![w, A, words, inverse, a, b] (wordReduction 0 1 2 3 4 5) := by
  obtain ⟨A, inverse, hA⟩ := exists_signedAlphabet E model G
  obtain ⟨w, words, hW, spec⟩ := exists_finiteWordCodes E model A
  have codes := (realize_wordCodesSet E ![words, w, A] 0 1 2).mpr spec
  let φ : Formula 6 := (Formula.mem 5 2).conj (wordReduction 0 1 2 3 4 5)
  have atWord (a b : M) : Realize E (Fin.snoc (Fin.snoc ![w, A, words, inverse] a) b) φ ↔
      E b words ∧ Realize E ![w, A, words, inverse, a, b] (wordReduction 0 1 2 3 4 5) := by
    let env : Fin 6 → M := Fin.snoc (Fin.snoc ![w, A, words, inverse] a) b
    have same : env = ![w, A, words, inverse, a, b] := by
      funext i
      fin_cases i <;> rfl
    exact and_congr Iff.rfl (Iff.of_eq (congrArg
      (fun v => Realize E v (wordReduction 0 1 2 3 4 5)) same))
  obtain ⟨f, hF, edges⟩ := exists_functionGraph E model φ ![w, A, words, inverse] words (by
    intro a ha
    obtain ⟨b, hb, unique⟩ := existsUnique_wordReduction (inverse := inverse) E model hW codes ha
    exact ⟨b, (atWord a b).mpr hb, fun c hc => unique c ((atWord a c).mp hc)⟩)
  have exactEdges (a b : M) : EdgeSpec E f a b ↔ E a words ∧ E b words ∧
      Realize E ![w, A, words, inverse, a, b] (wordReduction 0 1 2 3 4 5) :=
    (realize_edge E ![f, a, b] 0 1 2).symm.trans ((edges a b).trans (and_congr_right fun _ => atWord a b))
  exact ⟨A, inverse, w, words, f, hA, hW, codes, (realize_mapsTo E ![f, words, words] 0 1 2).mpr
    ⟨hF, fun a b _ edge => ((exactEdges a b).mp edge).2.1⟩, exactEdges⟩

end OAI.PartitionConsistency.InternalSignedWordReduction

end

/- InternalSignedWordGroup · Frederico Cançado, CC BY 4.0. -/
section

/-!
# The internal group of reduced signed words

Each generator set in a model of ZF has a group of reduced signed words,
with an internal carrier and multiplication graph satisfying a first-order
group predicate. Normal forms represent cancellation equivalence classes.
-/

namespace OAI.PartitionConsistency.InternalSignedWordGroup

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalWordCodes
open InternalWordFold InternalWordConcatenation InternalWordReduction InternalReducedWords
open InternalReducedProduct InternalSignedWordReduction InternalGroupTable InternalRewriteCongruence
open InternalInverseWords InternalInverseCancellation

variable {M : Type*} (E : M → M → Prop)

theorem exists_signedWordGroup (model : Models E ZF) (generators : M) :
    ∃ alphabet inverse w words reduced square op zero,
      SignedAlphabet E alphabet inverse generators ∧ Realize E ![w] (omega 0) ∧
      Realize E ![words, w, alphabet] (wordCodesSet 0 1 2) ∧ EmptyWord E w alphabet zero ∧
      (∀ x, E x reduced ↔ WordReduced E w alphabet inverse x) ∧
      Realize E ![reduced, square, op, zero] (groupTable 0 1 2 3) ∧
      ∀ a b r, StepValue E op a b r ↔ E a reduced ∧ E b reduced ∧
        ReducedProduct E w alphabet words inverse a b r := by
  obtain ⟨alphabet, inverse, w, words, _, signed, hW, hWords, _, _⟩ :=
    exists_signedWordReduction E model generators
  have hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2) := by
    obtain ⟨_, _, _, _, _, _, into, _⟩ := signed
    exact into
  have symm (a b : M) (h : EdgeSpec E inverse a b) : EdgeSpec E inverse b a :=
    (signedInverse_involutive E signed h).1
  obtain ⟨zero, hZero, _⟩ := existsUnique_emptyWord (alphabet := alphabet) E model hW
  obtain ⟨product, step, reversal, graph, reversalMap, edges⟩ := exists_wordInverseGraph E model hW hWords hInv hZero
  have reverseOn := (realize_mapsTo E ![reversal, words, words] 0 1 2).mp reversalMap
  have inverses (x : M) (hx : E x words) : ∃ y, E y words ∧ ∀ xy yx,
      WordConcatenation E w alphabet words x y xy → WordConcatenation E w alphabet words y x yx →
      ReductionEqual E w alphabet words inverse xy zero ∧ ReductionEqual E w alphabet words inverse yx zero := by
    obtain ⟨y, edge, _⟩ := ((realize_functionOn E ![reversal, words] 0 1).mp reverseOn.1).2 x hx
    obtain ⟨_, hy, fold⟩ := (edges x y).mp edge
    exact ⟨y, hy, fun _ _ right left => wordInverse_cancels E model hW hWords hInv symm hZero graph hx fold right left⟩
  obtain ⟨reduced, square, op, group, reducedMembers, products⟩ :=
    exists_groupTable_of_wordInverses E model hW hWords hInv symm hZero inverses
  exact ⟨alphabet, inverse, w, words, reduced, square, op, zero, signed, hW, hWords, hZero,
    reducedMembers, (realize_groupTable E ![reduced, square, op, zero] 0 1 2 3).mpr group, products⟩

end OAI.PartitionConsistency.InternalSignedWordGroup

end

/- InternalWordGenerators · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Generators of the internal signed-word group

The positive letter for each generator gives a reduced word of length one.
Replacement collects the resulting injective generator map in the model.
-/

namespace OAI.PartitionConsistency.InternalWordGenerators

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalSetOperations
open InternalWordCodes InternalWordOperations InternalWordReduction InternalReducedWords InternalWordFold InternalRewriteCongruence
open InternalSignedWordReduction InternalSignedWordGroup InternalGroupTable

variable {M : Type*} (E : M → M → Prop)

theorem no_append_to_emptyWord {w alphabet zero before letter : M}
    (empty : EmptyWord E w alphabet zero)
    (appended : Realize E ![before, letter, zero] (wordAppend 0 1 2)) : False := by
  obtain ⟨n, f, _, hn, pair, _⟩ := empty
  obtain ⟨k, g, m, h, _, next, pair', _, _⟩ :=
    (realize_wordAppend E ![before, letter, zero] 0 1 2).mp appended
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair pair'
  exact hn k ((next k).mpr (.inr rfl))

theorem singletonWord_reduced (model : Models E ZF)
    {w alphabet words inverse zero letter result : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (empty : EmptyWord E w alphabet zero) (letterMem : E letter alphabet)
    (appended : Realize E ![zero, letter, result] (wordAppend 0 1 2)) :
    WordReduced E w alphabet inverse result := by
  have zeroMem := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec zero).mpr
    (emptyWord_is_wordCode E empty)
  have resultMem := wordAppend_mem E model omegaSpec wordsSpec zeroMem letterMem appended
  apply wordReduced_append_of_no_cancel E model omegaSpec wordsSpec
    (emptyWord_reduced E empty) resultMem appended
  rintro ⟨before, _, last, _, inEmpty, _⟩
  exact no_append_to_emptyWord E empty inEmpty

def generatorWord {n : ℕ} (tag zero generator result : Fin n) : Formula n :=
  rename ![tag, zero, generator, result]
    (.ex ((orderedPair 4 0 2).conj (wordAppend 1 4 3)) : Formula 4)

theorem realize_generatorWord {n : ℕ} (v : Fin n → M) (tag zero generator result : Fin n) :
    Realize E v (generatorWord tag zero generator result) ↔
      ∃ letter, OrderedPairSpec E letter (v tag) (v generator) ∧
        Realize E ![v zero, letter, v result] (wordAppend 0 1 2) := by
  simp [generatorWord, Realize, realize_orderedPair, realize_wordAppend, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- Positive one-letter words form an injective internal map of generators. -/
theorem exists_generatorGraph_for_tag (model : Models E ZF)
    {generators w alphabet words inverse zero reduced tag right tags : M}
    (tagSpec : PairSpec E tags tag right)
    (cart : Realize E ![alphabet, tags, generators] (cartesian 0 1 2))
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (empty : EmptyWord E w alphabet zero)
    (members : ∀ word, E word reduced ↔ WordReduced E w alphabet inverse word) :
    ∃ graph, Realize E ![graph, generators, reduced] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E graph x y ↔ E x generators ∧
        Realize E ![tag, zero, x, y] (generatorWord 0 1 2 3)) ∧
      ∀ x y word, EdgeSpec E graph x word → EdgeSpec E graph y word → x = y := by
  have inAlphabet {x letter : M} (hx : E x generators) (pair : OrderedPairSpec E letter tag x) :
      E letter alphabet :=
    ((realize_cartesian E ![alphabet, tags, generators] 0 1 2).mp cart letter).mpr
      ⟨tag, x, (tagSpec tag).mpr (.inl rfl), hx, pair⟩
  let φ : Formula 4 := generatorWord 0 1 2 3
  have meaning (x y : M) :
      Realize E (Fin.snoc (Fin.snoc ![tag, zero] x) y) φ ↔
        ∃ letter, OrderedPairSpec E letter tag x ∧
          Realize E ![zero, letter, y] (wordAppend 0 1 2) :=
    realize_generatorWord E _ 0 1 2 3
  have zeroCode := emptyWord_is_wordCode E empty
  have unique (x : M) (hx : E x generators) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![tag, zero] x) y) φ := by
    obtain ⟨letter, pair⟩ := orderedPair_exists E model tag x
    obtain ⟨y, append, uniq⟩ := existsUnique_wordAppend E model omegaSpec zeroCode (inAlphabet hx pair)
    refine ⟨y, (meaning x y).mpr ⟨letter, pair, append⟩, ?_⟩
    intro z hz
    obtain ⟨other, otherPair, otherAppend⟩ := (meaning x z).mp hz
    exact uniq z (orderedPair_unique E model otherPair pair ▸ otherAppend)
  obtain ⟨graph, domain, edges⟩ := exists_functionGraph E model φ ![tag, zero] generators unique
  have spec (x y : M) : EdgeSpec E graph x y ↔ E x generators ∧
      Realize E ![tag, zero, x, y] (generatorWord 0 1 2 3) := by
    exact ((realize_edge E ![graph, x, y] 0 1 2).symm.trans (edges x y)).trans
      (and_congr_right fun _ => (meaning x y).trans (realize_generatorWord E ![tag, zero, x, y] 0 1 2 3).symm)
  refine ⟨graph, (realize_mapsTo E _ 0 1 2).mpr ⟨domain, ?_⟩, spec, ?_⟩
  · intro x y hx hEdge
    obtain ⟨letter, pair, append⟩ := (realize_generatorWord E ![tag, zero, x, y] 0 1 2 3).mp
      ((spec x y).mp hEdge).2
    exact (members y).mpr (singletonWord_reduced E model omegaSpec wordsSpec empty (inAlphabet hx pair) append)
  · intro x y word gx gy
    obtain ⟨a, pa, ha⟩ := (realize_generatorWord E ![tag, zero, x, word] 0 1 2 3).mp
      ((spec x word).mp gx).2
    obtain ⟨b, pb, hb⟩ := (realize_generatorWord E ![tag, zero, y, word] 0 1 2 3).mp
      ((spec y word).mp gy).2
    obtain ⟨_, eq⟩ := last_append_unique E model zeroCode zeroCode ha hb
    exact (orderedPair_injective E pa (eq.symm ▸ pb)).2

/-- The positive tag supplied by a signed alphabet gives an injective generator graph. -/
theorem exists_generatorGraph (model : Models E ZF)
    {generators w alphabet words inverse zero reduced : M}
    (signed : SignedAlphabet E alphabet inverse generators)
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (empty : EmptyWord E w alphabet zero)
    (members : ∀ word, E word reduced ↔ WordReduced E w alphabet inverse word) :
    ∃ tag graph, Realize E ![graph, generators, reduced] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E graph x y ↔ E x generators ∧
        Realize E ![tag, zero, x, y] (generatorWord 0 1 2 3)) ∧
      ∀ x y word, EdgeSpec E graph x word → EdgeSpec E graph y word → x = y := by
  obtain ⟨tag, right, tags, _, tagSpec, cart, _, _⟩ := signed
  obtain ⟨graph, spec, edges, injective⟩ :=
    exists_generatorGraph_for_tag E model tagSpec cart omegaSpec wordsSpec empty members
  exact ⟨tag, graph, spec, edges, injective⟩

/-- Each internal set injects into its internal group of reduced signed words. -/
theorem exists_signedWordGroup_with_generators (model : Models E ZF) (generators : M) :
    ∃ alphabet inverse w words reduced square op zero tag graph,
      SignedAlphabet E alphabet inverse generators ∧ Realize E ![w] (omega 0) ∧
      Realize E ![words, w, alphabet] (wordCodesSet 0 1 2) ∧ EmptyWord E w alphabet zero ∧
      (∀ x, E x reduced ↔ WordReduced E w alphabet inverse x) ∧
      Realize E ![reduced, square, op, zero] (groupTable 0 1 2 3) ∧
      (∀ a b r, StepValue E op a b r ↔ E a reduced ∧ E b reduced ∧
        InternalReducedProduct.ReducedProduct E w alphabet words inverse a b r) ∧
      Realize E ![graph, generators, reduced] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E graph x y ↔ E x generators ∧
        Realize E ![tag, zero, x, y] (generatorWord 0 1 2 3)) ∧
      ∀ x y word, EdgeSpec E graph x word → EdgeSpec E graph y word → x = y := by
  obtain ⟨alphabet, inverse, w, words, reduced, square, op, zero, signed, omegaSpec, wordsSpec,
    empty, members, group, products⟩ := exists_signedWordGroup E model generators
  obtain ⟨tag, graph, maps, edges, injective⟩ :=
    exists_generatorGraph E model signed omegaSpec wordsSpec empty members
  exact ⟨alphabet, inverse, w, words, reduced, square, op, zero, tag, graph, signed, omegaSpec,
    wordsSpec, empty, members, group, products, maps, edges, injective⟩

end OAI.PartitionConsistency.InternalWordGenerators

end

/- InternalEvaluationUniqueness · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal homomorphisms are determined by their letters

Word induction inside the model proves that agreement on all one-letter
words implies agreement on the reduced carrier. The multiplication step
uses the reduced product of a reduced prefix and a one-letter word.
-/

namespace OAI.PartitionConsistency.InternalEvaluationUniqueness

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalGroupTable InternalWordCodes InternalWordOperations InternalWordInduction
open InternalWordFold InternalWordConcatenation InternalWordReduction InternalWordMonoid
open InternalReducedWords InternalReducedProduct InternalWordGenerators InternalRewriteCongruence
open InternalEvaluationHomomorphism

variable {M : Type*} (E : M → M → Prop)

def graphsAgree : Formula 5 :=
  (Formula.mem 4 0).conj ((Formula.mem 4 1).imp (.all ((edge 2 4 5).iff (edge 3 4 5))))

private theorem realize_graphsAgree (words reduced f g x : M) :
    Realize E (Fin.snoc ![words, reduced, f, g] x) graphsAgree ↔
      E x words ∧ (E x reduced → ∀ y, EdgeSpec E f x y ↔ EdgeSpec E g x y) := by
  simp only [graphsAgree, Realize, realize_edge, ← iff_def]
  rfl

theorem homomorphisms_eq_of_agree_on_letters (model : Models E ZF)
    {w alphabet words inverse reduced sourceOp zero carrier square targetOp unit f g : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (wordsSpec : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (sourceZero : EmptyWord E w alphabet zero)
    (reducedMembers : ∀ x, E x reduced ↔ WordReduced E w alphabet inverse x)
    (productEdge : ∀ a b c, E a reduced → E b reduced →
      ReducedProduct E w alphabet words inverse a b c → StepValue E sourceOp a b c)
    (target : GroupTable E carrier square targetOp unit)
    (hf : GroupHomomorphism E reduced carrier sourceOp targetOp zero unit f)
    (hg : GroupHomomorphism E reduced carrier sourceOp targetOp zero unit g)
    (agreeLetters : ∀ letter code, E letter alphabet → Realize E ![zero, letter, code] (wordAppend 0 1 2) →
      ∀ value, EdgeSpec E f code value ↔ EdgeSpec E g code value) :
    f = g := by
  have codes := (realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp wordsSpec
  have zeroMem := (codes zero).mpr (emptyWord_is_wordCode E sourceZero)
  have zeroReduced := (reducedMembers zero).mpr (emptyWord_reduced E sourceZero)
  have fMap := (realize_mapsTo E ![f, reduced, carrier] 0 1 2).mp hf.1
  have gMap := (realize_mapsTo E ![g, reduced, carrier] 0 1 2).mp hg.1
  have fOn := (realize_functionOn E ![f, reduced] 0 1).mp fMap.1
  have gOn := (realize_functionOn E ![g, reduced] 0 1).mp gMap.1
  have targetSquare : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E _ 0 1 2).mpr ((realize_cartesian E ![square, carrier] 0 1 1).mp target.2.1)
  have allWords := word_induction E model omegaSpec graphsAgree ![words, reduced, f, g] (by
    intro n code graph hn empty pair maps
    have hCode : EmptyWord E w alphabet code := ⟨n, graph, hn, empty, pair, maps⟩
    obtain ⟨_, _, same⟩ := existsUnique_emptyWord (alphabet := alphabet) E model omegaSpec
    have sameCode := (same code hCode).trans (same zero sourceZero).symm
    subst code
    apply (realize_graphsAgree E words reduced f g zero).mpr
    refine ⟨zeroMem, fun _ y => ?_⟩
    obtain ⟨_, _, fUnique⟩ := fOn.2 zero zeroReduced
    obtain ⟨_, _, gUnique⟩ := gOn.2 zero zeroReduced
    exact ⟨fun edge => ((fUnique y edge).trans (fUnique unit hf.2.1).symm).symm ▸ hg.2.1,
      fun edge => ((gUnique y edge).trans (gUnique unit hg.2.1).symm).symm ▸ hf.2.1⟩) (by
    intro before letter after letterMem append old
    obtain ⟨beforeMem, ih⟩ := (realize_graphsAgree E words reduced f g before).mp old
    have afterMem := append_mem_wordSet E model omegaSpec wordsSpec beforeMem letterMem append
    apply (realize_graphsAgree E words reduced f g after).mpr
    refine ⟨afterMem, fun afterReduced y => ?_⟩
    have reduced := (reducedMembers after).mp afterReduced
    have beforeReduced := (reducedMembers before).mpr
      (wordReduced_of_append E ((codes before).mp beforeMem) append reduced)
    obtain ⟨letterWord, hAppend, _⟩ := existsUnique_wordAppend E model omegaSpec
      (emptyWord_is_wordCode E sourceZero) letterMem
    have letterReduced := (reducedMembers letterWord).mpr
      (singletonWord_reduced E model omegaSpec wordsSpec sourceZero letterMem hAppend)
    have concat := wordConcatenation_append E model omegaSpec wordsSpec beforeMem zeroMem letterMem hAppend
      (wordConcatenation_empty_right E model omegaSpec wordsSpec beforeMem sourceZero) append
    obtain ⟨normal, _, hNorm⟩ := exists_wordReduction (inverse := inverse) E model omegaSpec wordsSpec afterMem
    have normalEq := wordReduction_fixes_reduced E model omegaSpec wordsSpec reduced hNorm
    have prod := productEdge before letterWord after beforeReduced letterReduced ⟨after, concat, normalEq ▸ hNorm⟩
    obtain ⟨u₁, fu₁, _⟩ := fOn.2 before beforeReduced
    obtain ⟨u₂, fu₂, _⟩ := fOn.2 letterWord letterReduced
    obtain ⟨a, fa, fUnique⟩ := fOn.2 after afterReduced
    obtain ⟨b, gb, gUnique⟩ := gOn.2 after afterReduced
    have pF := hf.2.2 before letterWord after u₁ u₂ a prod fu₁ fu₂ fa
    have pG := hg.2.2 before letterWord after u₁ u₂ b prod ((ih beforeReduced u₁).mp fu₁)
      ((agreeLetters letter letterWord letterMem hAppend u₂).mp fu₂) gb
    obtain ⟨_, _, productUnique⟩ := existsUnique_stepValue E model targetSquare target.2.2.1
      (fMap.2 before u₁ beforeReduced fu₁) (fMap.2 letterWord u₂ letterReduced fu₂)
    have same := (productUnique a ⟨fMap.2 after a afterReduced fa, pF⟩).trans
      (productUnique b ⟨gMap.2 after b afterReduced gb, pG⟩).symm
    exact ⟨fun edge => ((fUnique y edge).trans same).symm ▸ gb,
      fun edge => ((gUnique y edge).trans same.symm).symm ▸ fa⟩)
  apply functionGraph_ext E model fMap.1 gMap.1
  intro x y
  constructor
  · intro he
    have hx := edge_mem_domain E fMap.1 he
    exact (((realize_graphsAgree E words reduced f g x).mp
      (allWords x (wordReduced_code E ((reducedMembers x).mp hx)))).2 hx y).mp he
  · intro he
    have hx := edge_mem_domain E gMap.1 he
    exact (((realize_graphsAgree E words reduced f g x).mp
      (allWords x (wordReduced_code E ((reducedMembers x).mp hx)))).2 hx y).mpr he

end OAI.PartitionConsistency.InternalEvaluationUniqueness

end

/- InternalSignedLetterValues · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Extending generator values to the signed alphabet

For any internal assignment of generators to an internal group, Replacement
assigns their values to positive letters and their inverses to negative
letters. The resulting signed assignment respects opposite letters.
-/

namespace OAI.PartitionConsistency.InternalSignedLetterValues

open Formula SetLanguage InternalGraphs InternalSlices InternalSetOperations InternalWordFold
open InternalGroupTable InternalSignedWordReduction

variable {M : Type*} (E : M → M → Prop)

/-- Two two-sided inverses of one element in the internal group are equal. -/
theorem groupInverse_unique {carrier square op unit a b c : M}
    (group : GroupTable E carrier square op unit) (ha : E a carrier) (hb : E b carrier) (hc : E c carrier)
    (ba : StepValue E op b a unit) (ac : StepValue E op a c unit) : b = c :=
  (group.2.2.2.1 b a c unit unit c b hb ha hc ba ac
    (group.2.2.2.2.1 c hc).1 (group.2.2.2.2.1 b hb).2).symm

def signedValue : Formula 8 :=
  .ex (((orderedPair 6 0 8).conj (edge 2 8 7)).disj
    ((orderedPair 6 1 8).conj ((Formula.mem 7 3).conj (.ex
      ((edge 2 8 9).conj ((stepValue 4 9 7 5).conj (stepValue 4 7 9 5)))))))

private theorem realize_signedValue (pos neg assigned carrier op unit letter result : M) :
    Realize E (Fin.snoc (Fin.snoc ![pos, neg, assigned, carrier, op, unit] letter) result) signedValue ↔
      ∃ a, (OrderedPairSpec E letter pos a ∧ EdgeSpec E assigned a result) ∨
        (OrderedPairSpec E letter neg a ∧ E result carrier ∧ ∃ v, EdgeSpec E assigned a v ∧
          StepValue E op v result unit ∧ StepValue E op result v unit) := by
  simp [signedValue, Realize, realize_orderedPair, realize_edge, realize_stepValue]

set_option maxHeartbeats 540000 in
/-- A generator assignment determines an internal graph on the alphabet
which sends positive letters to the prescribed values and opposite letters
to inverses. -/
theorem exists_signedLetterValues (model : Models E ZF)
    {pos neg signs alphabet inverse generators assigned carrier square op unit : M}
    (distinct : pos ≠ neg) (signSpec : PairSpec E signs pos neg)
    (alphabetSpec : Realize E ![alphabet, signs, generators] (cartesian 0 1 2))
    (inverseSpec : ∀ p q, EdgeSpec E inverse p q ↔ E p alphabet ∧ Opposite E pos neg p q)
    (group : GroupTable E carrier square op unit)
    (assign : Realize E ![assigned, generators, carrier] (mapsTo 0 1 2)) :
    ∃ values, Realize E ![values, alphabet, carrier] (mapsTo 0 1 2) ∧
      (∀ a p y, OrderedPairSpec E p pos a → EdgeSpec E assigned a y → EdgeSpec E values p y) ∧
      ∀ p q x y, EdgeSpec E inverse p q → EdgeSpec E values p x →
        EdgeSpec E values q y → StepValue E op x y unit := by
  have letters := (realize_cartesian E ![alphabet, signs, generators] 0 1 2).mp alphabetSpec
  have assignMap := (realize_mapsTo E ![assigned, generators, carrier] 0 1 2).mp assign
  have assignOn := (realize_functionOn E ![assigned, generators] 0 1).mp assignMap.1
  have unique (p : M) (hp : E p alphabet) :
      ∃! t, Realize E (Fin.snoc (Fin.snoc ![pos, neg, assigned, carrier, op, unit] p) t) signedValue := by
    obtain ⟨sgn, a, hSign, ha, pair⟩ := (letters p).mp hp
    obtain ⟨v, hv, uniq⟩ := assignOn.2 a ha
    have hvCarrier := assignMap.2 a v ha hv
    rcases (signSpec sgn).mp hSign with isPositive | isNegative
    · subst sgn
      refine ⟨v, (realize_signedValue E pos neg assigned carrier op unit p v).mpr
        ⟨a, .inl ⟨pair, hv⟩⟩, ?_⟩
      intro t ht
      obtain ⟨b, ⟨h, hValue⟩ | ⟨h, _⟩⟩ := (realize_signedValue E pos neg assigned carrier op unit p t).mp ht
      · exact uniq t ((orderedPair_injective E h pair).2 ▸ hValue)
      · exact (distinct (orderedPair_injective E pair h).1).elim
    · subst sgn
      obtain ⟨t, htCarrier, vt, tv⟩ := group.2.2.2.2.2 v hvCarrier
      refine ⟨t, (realize_signedValue E pos neg assigned carrier op unit p t).mpr
        ⟨a, .inr ⟨pair, htCarrier, v, hv, vt, tv⟩⟩, ?_⟩
      intro u hu
      obtain ⟨b, ⟨h, _⟩ | ⟨h, huCarrier, v', hv', _, uv⟩⟩ :=
        (realize_signedValue E pos neg assigned carrier op unit p u).mp hu
      · exact (distinct (orderedPair_injective E h pair).1).elim
      · have vEq := uniq v' ((orderedPair_injective E h pair).2 ▸ hv')
        exact groupInverse_unique E group hvCarrier huCarrier htCarrier (vEq ▸ uv) vt
  obtain ⟨values, onLetters, graph⟩ := exists_functionGraph E model signedValue ![pos, neg, assigned, carrier, op, unit] alphabet unique
  have spec (p t : M) : EdgeSpec E values p t ↔
      E p alphabet ∧ ∃ a, (OrderedPairSpec E p pos a ∧ EdgeSpec E assigned a t) ∨
        (OrderedPairSpec E p neg a ∧ E t carrier ∧ ∃ v, EdgeSpec E assigned a v ∧
          StepValue E op v t unit ∧ StepValue E op t v unit) :=
    ((realize_edge E ![values, p, t] 0 1 2).symm.trans (graph p t)).trans
      (and_congr_right fun _ => realize_signedValue E pos neg assigned carrier op unit p t)
  have generatorMem {sgn p a : M} (hp : E p alphabet) (pair : OrderedPairSpec E p sgn a) : E a generators := by
    obtain ⟨_, b, _, hb, h⟩ := (letters p).mp hp
    exact (orderedPair_injective E h pair).2 ▸ hb
  have positive {a p t : M} (pair : OrderedPairSpec E p pos a) (h : EdgeSpec E values p t) :
      EdgeSpec E assigned a t := by
    obtain ⟨_, b, ⟨hPair, hValue⟩ | ⟨hPair, _⟩⟩ := (spec p t).mp h
    · exact (orderedPair_injective E hPair pair).2 ▸ hValue
    · exact (distinct (orderedPair_injective E pair hPair).1).elim
  have negative {a p t : M} (pair : OrderedPairSpec E p neg a) (h : EdgeSpec E values p t) :
      ∃ v, EdgeSpec E assigned a v ∧ StepValue E op v t unit ∧ StepValue E op t v unit := by
    obtain ⟨_, b, ⟨hPair, _⟩ | ⟨hPair, _, hValue⟩⟩ := (spec p t).mp h
    · exact (distinct (orderedPair_injective E hPair pair).1).elim
    · exact (orderedPair_injective E hPair pair).2 ▸ hValue
  refine ⟨values, (realize_mapsTo E ![values, alphabet, carrier] 0 1 2).mpr ⟨onLetters, ?_⟩, ?_, ?_⟩
  · intro p t hp h
    obtain ⟨_, a, ⟨pair, hValue⟩ | ⟨_, hCarrier, _⟩⟩ := (spec p t).mp h
    · exact assignMap.2 a t (generatorMem hp pair) hValue
    · exact hCarrier
  · intro a p t pair h
    have hIn := InternalWordInduction.edge_mem_domain E assignMap.1 h
    have hp := (letters p).mpr ⟨pos, a, (signSpec pos).mpr (.inl rfl), hIn, pair⟩
    exact (spec p t).mpr ⟨hp, a, .inl ⟨pair, h⟩⟩
  · intro p q x y opposite hP hQ
    obtain ⟨hMem, a, ⟨pp, qq⟩ | ⟨pp, qq⟩⟩ := (inverseSpec p q).mp opposite
    · obtain ⟨z, hZ, zy, _⟩ := negative qq hQ
      obtain ⟨_, _, uniq⟩ := assignOn.2 a (generatorMem hMem pp)
      have eq := (uniq z hZ).trans (uniq x (positive pp hP)).symm
      exact eq ▸ zy
    · obtain ⟨z, hZ, _, xz⟩ := negative pp hP
      obtain ⟨_, _, uniq⟩ := assignOn.2 a (generatorMem hMem pp)
      have eq := (uniq z hZ).trans (uniq y (positive qq hQ)).symm
      exact eq ▸ xz

end OAI.PartitionConsistency.InternalSignedLetterValues

end

/- InternalFreeUniversalProperty · Frederico Cançado, CC BY 4.0. -/
section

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

end

/- InternalFreeGroupExists · Frederico Cançado, CC BY 4.0. -/
section

/-!
# First-order ZF proves that every set generates a free group

The internal free-group construction gives a closed sentence in the
membership language. Countable-model completeness yields a finite formal
derivation from ZF.
-/

namespace OAI.PartitionConsistency.InternalFreeGroupExists

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty

variable {M : Type*} (E : M → M → Prop)

def extendsAsHomomorphism {n : ℕ}
    (source carrier op targetOp zero unit genMap input hom : Fin n) : Formula n :=
  (groupHomomorphism source carrier op targetOp zero unit hom).conj (extendsGeneratorMap genMap input hom)

def extendsUniquely : Formula 11 :=
  .ex ((extendsAsHomomorphism 1 6 3 8 4 9 5 10 11).conj
    (.all ((extendsAsHomomorphism 1 6 3 8 4 9 5 10 12).imp (Formula.equal 12 11))))

def universalProperty : Formula 6 :=
  .all (.all (.all (.all (.all ((groupTable 6 7 8 9).imp
    ((mapsTo 10 0 6).imp extendsUniquely))))))

/-- Existence of a group with the free universal property and an injective
generator map, for each set of generators. -/
def freeGroupsExist : Sentence :=
  .all (.ex (.ex (.ex (.ex (.ex ((groupTable 1 2 3 4).conj
    ((injection 5 0 1).conj universalProperty)))))))

private theorem realize_extendsUniquely
    (generators source square op zero genMap carrier targetSquare targetOp unit assignment : M) :
    Realize E ![generators, source, square, op, zero, genMap, carrier, targetSquare, targetOp, unit, assignment]
      extendsUniquely ↔
      ∃! hom, GroupHomomorphism E source carrier op targetOp zero unit hom ∧
        ExtendsGeneratorMap E genMap assignment hom := by
  simp only [extendsUniquely, extendsAsHomomorphism, Realize, realize_groupHomomorphism,
    realize_extendsGeneratorMap, ExistsUnique]
  rfl

theorem realize_freeGroupsExist (model : Models E ZF) : Realize E Fin.elim0 freeGroupsExist := by
  intro generators
  obtain ⟨source, square, op, zero, genMap, group, inj, universality⟩ :=
    exists_freeGroup_in_model E model generators
  refine ⟨source, square, op, zero, genMap, ?_, ?_, ?_⟩
  · exact (realize_groupTable E _ 1 2 3 4).mpr
      ((realize_groupTable E ![source, square, op, zero] 0 1 2 3).mp group)
  · exact (realize_injection E _ 5 0 1).mpr
      ((realize_injection E ![genMap, generators, source] 0 1 2).mp inj)
  · intro carrier targetSquare targetOp unit targetAssign targetGroup assignment
    have sameTarget : Realize E ![carrier, targetSquare, targetOp, unit] (groupTable 0 1 2 3) :=
      (realize_groupTable E _ 0 1 2 3).mpr ((realize_groupTable E _ 6 7 8 9).mp targetGroup)
    have sameAssignment : Realize E ![targetAssign, generators, carrier] (mapsTo 0 1 2) :=
      (realize_mapsTo E _ 0 1 2).mpr ((realize_mapsTo E _ 10 0 6).mp assignment)
    have extension := (realize_extendsUniquely E generators source square op zero genMap
      carrier targetSquare targetOp unit targetAssign).mpr
      (universality carrier targetSquare targetOp unit targetAssign sameTarget sameAssignment)
    have sameEnv : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 generators)
          source) square) op) zero) genMap) carrier) targetSquare) targetOp) unit) targetAssign : Fin 11 → M) =
        ![generators, source, square, op, zero, genMap, carrier, targetSquare, targetOp, unit, targetAssign] := by
      funext i
      fin_cases i <;> rfl
    exact sameEnv.symm ▸ extension

/-- A finite first-order derivation of the existence of free groups in ZF. -/
theorem derives_freeGroupsExist : ∃ n, Derives (ZF.at n) (rename Fin.elim0 freeGroupsExist) := by
  classical
  let T : Theory := insert freeGroupsExist.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model freeGroupsExist.neg (Set.mem_insert _ _) (realize_freeGroupsExist member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalFreeGroupExists

end

/- InternalFreeRankOne · Frederico Cançado, CC BY 4.0. -/
section

/-!
# An internally free group on one generator

Every ZF model contains a free group on a singleton and its distinguished
nonidentity generator. This is a group-theoretic presentation of an integer
coordinate target; identifying its internal elements with a separately
constructed integer arithmetic has not been formalized here.
-/

namespace OAI.PartitionConsistency.InternalFreeRankOne

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty InternalBlockIndicators

variable {M : Type*} (E : M → M → Prop)

/-- Every ZF model contains a free group on a singleton, and its distinguished
generator is not its identity. -/
theorem exists_freeRankOneGroup (model : Models E ZF) :
    ∃ singleton generator carrier square op unit genMap weight,
      (∀ x, E x singleton ↔ x = generator) ∧
      GroupTable E carrier square op unit ∧
      Realize E ![genMap, singleton, carrier] (injection 0 1 2) ∧
      (∀ target targetSquare targetOp targetOne assignment,
        Realize E ![target, targetSquare, targetOp, targetOne] (groupTable 0 1 2 3) →
        Realize E ![assignment, singleton, target] (mapsTo 0 1 2) →
        ∃! hom, GroupHomomorphism E carrier target op targetOp unit targetOne hom ∧
          ExtendsGeneratorMap E genMap assignment hom) ∧
      EdgeSpec E genMap generator weight ∧ E weight carrier ∧ weight ≠ unit := by
  obtain ⟨generator, raw⟩ := model emptySet IsZFAxiom.emptySet
  obtain ⟨singleton, pair⟩ := unorderedPair_exists E model generator generator
  have single (x : M) : E x singleton ↔ x = generator := by simpa using pair x
  have generatorIn := (single generator).mpr rfl
  obtain ⟨carrier, square, op, unit, genMap, group, inject, universal⟩ :=
    exists_freeGroup_in_model E model singleton
  have groupSpec := (realize_groupTable E _ 0 1 2 3).mp group
  have genMaps := ((realize_injection E ![genMap, singleton, carrier] 0 1 2).mp inject).1
  have genInfo := (realize_mapsTo E ![genMap, singleton, carrier] 0 1 2).mp genMaps
  obtain ⟨weight, genEdge, _⟩ := ((realize_functionOn E ![genMap, singleton] 0 1).mp genInfo.1).2
    generator generatorIn
  have weightIn := genInfo.2 generator weight generatorIn genEdge
  obtain ⟨scalars, scalarSquare, add, mul, zero, one, field, _⟩ := InternalTwoField.exists_twoField E model
  obtain ⟨assignment, assignmentMaps, indicator⟩ := exists_indicator E model
    field.scalarLaws.addGroup.1 field.scalarLaws.oneIn (domain := singleton) (selected := singleton)
  have targetGroup := (realize_groupTable E ![scalars, scalarSquare, add, zero] 0 1 2 3).mpr
    field.scalarLaws.addGroup
  obtain ⟨hom, ⟨homSpec, extension⟩, _⟩ := universal scalars scalarSquare add zero assignment
    targetGroup assignmentMaps
  have assigned := (indicator.2 generator one).mpr ⟨generatorIn, .inl ⟨generatorIn, rfl⟩⟩
  have weightEdge := extension generator weight one genEdge assigned
  have homOn := ((realize_mapsTo E ![hom, carrier, scalars] 0 1 2).mp homSpec.1).1
  have distinct : weight ≠ unit := by
    intro eq
    have mappedUnit : EdgeSpec E hom unit one := eq ▸ weightEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![hom, carrier] 0 1).mp homOn).2 unit groupSpec.1
    exact field.distinct ((unique zero homSpec.2.1).trans (unique one mappedUnit).symm)
  exact ⟨singleton, generator, carrier, square, op, unit, genMap, weight, single, groupSpec,
    inject, universal, genEdge, weightIn, distinct⟩

end OAI.PartitionConsistency.InternalFreeRankOne

end

/- InternalGroupBridge · Frederico Cançado, CC BY 4.0. -/
section

/-! Interpret an internal group table on its external carrier. This is a
metatheoretic interpretation; arbitrary external functions need not be sets in
the model. -/

namespace OAI.PartitionConsistency.InternalGroupBridge

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalWordFold InternalGroupTable

variable {M : Type*} (E : M → M → Prop) (model : Models E ZF)
variable {carrier square op unit : M} (group : GroupTable E carrier square op unit)

abbrev Carrier := {x : M // E x carrier}

include group in
theorem cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
  (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
    ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)

noncomputable def mulOp (a b : Carrier E (carrier := carrier)) : Carrier E (carrier := carrier) :=
  ⟨Classical.choose (existsUnique_stepValue E model (cart E group) group.2.2.1 a.property b.property),
    (Classical.choose_spec (existsUnique_stepValue E model (cart E group) group.2.2.1 a.property b.property)).1.1⟩

theorem mul_spec (a b : Carrier E (carrier := carrier)) : StepValue E op a b (mulOp E model group a b) :=
  (Classical.choose_spec (existsUnique_stepValue E model (cart E group) group.2.2.1 a.property b.property)).1.2

theorem mul_eq (a b c : Carrier E (carrier := carrier)) (h : StepValue E op a b c) :
    mulOp E model group a b = c := by
  apply Subtype.ext
  exact ((Classical.choose_spec (existsUnique_stepValue E model (cart E group) group.2.2.1 a.property b.property)).2
    c ⟨c.property, h⟩).symm

def unitEl : Carrier E (carrier := carrier) := ⟨unit, group.1⟩

noncomputable def invOp (a : Carrier E (carrier := carrier)) : Carrier E (carrier := carrier) :=
  ⟨Classical.choose (group.2.2.2.2.2 a a.property),
    (Classical.choose_spec (group.2.2.2.2.2 a a.property)).1⟩

theorem inverse_spec (a : Carrier E (carrier := carrier)) :
    StepValue E op (invOp E group a) a unit ∧ StepValue E op a (invOp E group a) unit :=
  ⟨(Classical.choose_spec (group.2.2.2.2.2 a a.property)).2.2,
   (Classical.choose_spec (group.2.2.2.2.2 a a.property)).2.1⟩

@[instance_reducible] noncomputable def groupStructure : Group (Carrier E (carrier := carrier)) := by
  letI : Mul (Carrier E (carrier := carrier)) := ⟨mulOp E model group⟩
  letI : Inv (Carrier E (carrier := carrier)) := ⟨invOp E group⟩
  letI : One (Carrier E (carrier := carrier)) := ⟨unitEl E group⟩
  apply Group.ofLeftAxioms
  · intro a b c
    apply Subtype.ext
    exact group.2.2.2.1 a b c _ _ _ _ a.property b.property c.property
      (mul_spec E model group a b) (mul_spec E model group b c)
      (mul_spec E model group (mulOp E model group a b) c)
      (mul_spec E model group a (mulOp E model group b c))
  · intro a
    exact mul_eq E model group _ _ _ (group.2.2.2.2.1 a a.property).1
  · intro a
    exact mul_eq E model group _ _ _ (inverse_spec E group a).1

/-- The interpreted product agrees exactly with the internal multiplication graph. -/
theorem group_mul_spec (a b c : Carrier E (carrier := carrier)) :
    letI := groupStructure E model group
    StepValue E op a b c ↔ a * b = c := by
  change StepValue E op a b c ↔ mulOp E model group a b = c
  exact ⟨mul_eq E model group a b c, fun h => h ▸ mul_spec E model group a b⟩

/-- The interpreted inverse is an internal two-sided inverse. -/
theorem group_inv_spec (a : Carrier E (carrier := carrier)) :
    letI := groupStructure E model group
    StepValue E op (↑(a⁻¹ : Carrier E (carrier := carrier)) : M) a unit ∧
      StepValue E op a (↑(a⁻¹ : Carrier E (carrier := carrier)) : M) unit := by
  exact inverse_spec E group a

end OAI.PartitionConsistency.InternalGroupBridge

end

/- InternalGroupHomKernel · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal kernels of families of group homomorphisms

The common kernel of a set of homomorphisms is an internal subgroup, with
its multiplication inherited from the ambient group. The construction applies
in arbitrary models of ZF.
-/

namespace OAI.PartitionConsistency.InternalGroupHomKernel

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalSubspaceVectorSpace
  InternalFreeUniversalProperty

variable {M : Type*} (E : M → M → Prop)

def commonKernelFormula : Formula 4 :=
  .all ((Formula.mem 4 1).imp (edge 4 3 2))

theorem realize_commonKernelFormula (source family unit x : M) :
    Realize E (Fin.snoc ![source, family, unit] x) commonKernelFormula ↔
      ∀ hom, E hom family → EdgeSpec E hom x unit := by
  simp [commonKernelFormula, Realize, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred]

/-- A family of internal group homomorphisms has a common kernel set. -/
theorem exists_commonKernel (model : Models E ZF) (source family unit : M) :
    ∃ kernel, ∀ x, E x kernel ↔ E x source ∧
      ∀ hom, E hom family → EdgeSpec E hom x unit := by
  obtain ⟨kernel, spec⟩ := (realize_separation E commonKernelFormula).mp
    (model _ (IsZFAxiom.separation commonKernelFormula)) ![source, family, unit] source
  exact ⟨kernel, fun x => (spec x).trans (and_congr_right fun _ =>
    realize_commonKernelFormula E source family unit x)⟩

/-- The common kernel carries the inherited group table in every model of ZF. -/
theorem commonKernel_has_group (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne target targetSquare targetOp targetOne family : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homFamily : ∀ hom, E hom family →
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom) :
    ∃ kernel kernelSquare kernelOp,
      (∀ x, E x kernel ↔ E x source ∧ ∀ hom, E hom family → EdgeSpec E hom x targetOne) ∧
      GroupTable E kernel kernelSquare kernelOp sourceOne ∧
      (∀ a b c, StepValue E kernelOp a b c → StepValue E sourceOp a b c) ∧
      ∀ a b c, E a kernel → E b kernel → StepValue E sourceOp a b c → StepValue E kernelOp a b c := by
  obtain ⟨kernel, kernelSpec⟩ := exists_commonKernel E model source family targetOne
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceGroup.2.1)
  have targetCart : Realize E ![targetSquare, target, target] (cartesian 0 1 2) :=
    (realize_cartesian E ![targetSquare, target, target] 0 1 2).mpr
      ((realize_cartesian E ![targetSquare, target] 0 1 1).mp targetGroup.2.1)
  have sourceResult {a b c : M} (ha : E a source) (hb : E b source)
      (step : StepValue E sourceOp a b c) : E c source := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![sourceSquare, source, source] 0 1 2).mp sourceCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![sourceOp, sourceSquare, source] 0 1 2).mp sourceGroup.2.2.1).2 pair c hp edge
  have subset : ∀ x, E x kernel → E x source := fun x hx => ((kernelSpec x).mp hx).1
  have unitIn : E sourceOne kernel := (kernelSpec sourceOne).mpr
    ⟨sourceGroup.1, fun hom hh => (homFamily hom hh).2.1⟩
  have closed (a b c : M) (ha : E a kernel) (hb : E b kernel)
      (step : StepValue E sourceOp a b c) : E c kernel := by
    have hc := sourceResult (subset a ha) (subset b hb) step
    apply (kernelSpec c).mpr
    refine ⟨hc, ?_⟩
    intro hom hh
    have h := homFamily hom hh
    have hOn := ((realize_mapsTo E ![hom, source, target] 0 1 2).mp h.1).1
    obtain ⟨value, valueEdge, _⟩ := ((realize_functionOn E ![hom, source] 0 1).mp hOn).2 c hc
    have valueIn := ((realize_mapsTo E ![hom, source, target] 0 1 2).mp h.1).2 c value hc valueEdge
    have imageStep := h.2.2 a b c targetOne targetOne value step
      (((kernelSpec a).mp ha).2 hom hh) (((kernelSpec b).mp hb).2 hom hh) valueEdge
    obtain ⟨_, _, productUnique⟩ := existsUnique_stepValue E model targetCart targetGroup.2.2.1 targetGroup.1 targetGroup.1
    have eq := (productUnique value ⟨valueIn, imageStep⟩).trans
      (productUnique targetOne ⟨targetGroup.1, (targetGroup.2.2.2.2.1 targetOne targetGroup.1).1⟩).symm
    exact eq ▸ valueEdge
  have inverseClosed (a : M) (ha : E a kernel) : ∃ b, E b kernel ∧
      StepValue E sourceOp a b sourceOne ∧ StepValue E sourceOp b a sourceOne := by
    obtain ⟨b, hb, ab, ba⟩ := sourceGroup.2.2.2.2.2 a (subset a ha)
    have bKernel : E b kernel := by
      apply (kernelSpec b).mpr
      refine ⟨hb, ?_⟩
      intro hom hh
      have h := homFamily hom hh
      have info := (realize_mapsTo E ![hom, source, target] 0 1 2).mp h.1
      obtain ⟨value, valueEdge, _⟩ := ((realize_functionOn E ![hom, source] 0 1).mp info.1).2 b hb
      have valueIn := info.2 b value hb valueEdge
      have imageStep := h.2.2 a b sourceOne targetOne value targetOne ab
        (((kernelSpec a).mp ha).2 hom hh) valueEdge h.2.1
      obtain ⟨_, _, productUnique⟩ := existsUnique_stepValue E model targetCart targetGroup.2.2.1 targetGroup.1 valueIn
      have eq := (productUnique targetOne ⟨targetGroup.1, imageStep⟩).trans
        (productUnique value ⟨valueIn, (targetGroup.2.2.2.2.1 value valueIn).1⟩).symm
      exact eq ▸ valueEdge
    exact ⟨b, bKernel, ab, ba⟩
  obtain ⟨kernelSquare, kernelOp, kCart, kMaps, forward, backward⟩ :=
    exists_restrictedBinaryOperation E model sourceCart sourceGroup.2.2.1 subset subset closed
  have kGroup : GroupTable E kernel kernelSquare kernelOp sourceOne := by
    refine ⟨unitIn, (realize_cartesian E ![kernelSquare, kernel] 0 1 1).mpr
      ((realize_cartesian E ![kernelSquare, kernel, kernel] 0 1 2).mp kCart), kMaps, ?_, ?_, ?_⟩
    · intro a b c ab bc x y ha hb hc hab hbc hx hy
      exact sourceGroup.2.2.2.1 a b c ab bc x y (subset a ha) (subset b hb) (subset c hc)
        (forward a b ab hab) (forward b c bc hbc) (forward ab c x hx) (forward a bc y hy)
    · intro a ha
      have unit := sourceGroup.2.2.2.2.1 a (subset a ha)
      exact ⟨backward sourceOne a a unitIn ha unit.1, backward a sourceOne a ha unitIn unit.2⟩
    · intro a ha
      obtain ⟨b, hb, ab, ba⟩ := inverseClosed a ha
      exact ⟨b, hb, backward a b sourceOne ha hb ab, backward b a sourceOne hb ha ba⟩
  exact ⟨kernel, kernelSquare, kernelOp, kernelSpec, kGroup, forward, backward⟩

/-- The common kernel is normal: conjugation by an ambient element stays
in the kernel for each internal homomorphism in the family. -/
theorem commonKernel_is_normal (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne target targetSquare targetOp targetOne family kernel : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (homFamily : ∀ hom, E hom family →
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom)
    (kernelSpec : ∀ x, E x kernel ↔ E x source ∧
      ∀ hom, E hom family → EdgeSpec E hom x targetOne)
    {g inverse k intermediate conjugate : M}
    (gIn : E g source) (inverseIn : E inverse source) (kIn : E k kernel)
    (inverseStep : StepValue E sourceOp g inverse sourceOne)
    (firstStep : StepValue E sourceOp g k intermediate)
    (secondStep : StepValue E sourceOp intermediate inverse conjugate) :
    E conjugate kernel := by
  have sourceCart : Realize E ![sourceSquare, source, source] (cartesian 0 1 2) :=
    (realize_cartesian E ![sourceSquare, source, source] 0 1 2).mpr
      ((realize_cartesian E ![sourceSquare, source] 0 1 1).mp sourceGroup.2.1)
  have targetCart : Realize E ![targetSquare, target, target] (cartesian 0 1 2) :=
    (realize_cartesian E ![targetSquare, target, target] 0 1 2).mpr
      ((realize_cartesian E ![targetSquare, target] 0 1 1).mp targetGroup.2.1)
  have resultIn {a b c : M} (ha : E a source) (hb : E b source)
      (step : StepValue E sourceOp a b c) : E c source := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![sourceSquare, source, source] 0 1 2).mp sourceCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![sourceOp, sourceSquare, source] 0 1 2).mp sourceGroup.2.2.1).2 pair c hp edge
  have intermediateIn := resultIn gIn ((kernelSpec k).mp kIn).1 firstStep
  have conjugateIn := resultIn intermediateIn inverseIn secondStep
  apply (kernelSpec conjugate).mpr
  refine ⟨conjugateIn, ?_⟩
  intro hom hh
  have h := homFamily hom hh
  have hMap := (realize_mapsTo E ![hom, source, target] 0 1 2).mp h.1
  have hOn := (realize_functionOn E ![hom, source] 0 1).mp hMap.1
  obtain ⟨gv, gEdge, _⟩ := hOn.2 g gIn
  obtain ⟨iv, inverseEdge, _⟩ := hOn.2 inverse inverseIn
  obtain ⟨mv, intermediateEdge, _⟩ := hOn.2 intermediate intermediateIn
  obtain ⟨cv, conjugateEdge, _⟩ := hOn.2 conjugate conjugateIn
  have gvIn := hMap.2 g gv gIn gEdge
  have ivIn := hMap.2 inverse iv inverseIn inverseEdge
  have mvIn := hMap.2 intermediate mv intermediateIn intermediateEdge
  have cvIn := hMap.2 conjugate cv conjugateIn conjugateEdge
  have inverseImage := h.2.2 g inverse sourceOne gv iv targetOne inverseStep gEdge inverseEdge h.2.1
  have firstImage := h.2.2 g k intermediate gv targetOne mv firstStep gEdge
    (((kernelSpec k).mp kIn).2 hom hh) intermediateEdge
  obtain ⟨_, _, firstUnique⟩ := existsUnique_stepValue E model targetCart targetGroup.2.2.1 gvIn targetGroup.1
  have intermediateEq : mv = gv := (firstUnique mv ⟨mvIn, firstImage⟩).trans
    (firstUnique gv ⟨gvIn, (targetGroup.2.2.2.2.1 gv gvIn).2⟩).symm
  have finalImage := h.2.2 intermediate inverse conjugate mv iv cv secondStep
    intermediateEdge inverseEdge conjugateEdge
  have finalImage' : StepValue E targetOp gv iv cv := by simpa [intermediateEq] using finalImage
  obtain ⟨_, _, finalUnique⟩ := existsUnique_stepValue E model targetCart targetGroup.2.2.1 gvIn ivIn
  have conjugateEq : cv = targetOne := (finalUnique cv ⟨cvIn, finalImage'⟩).trans
    (finalUnique targetOne ⟨targetGroup.1, inverseImage⟩).symm
  exact conjugateEq ▸ conjugateEdge

/-- Formula specifying a homomorphism and its action on free generators. -/
def freeExtensionFormula : Formula 11 :=
  (groupHomomorphism 1 5 2 7 3 8 10).conj (extendsGeneratorMap 4 9 10)

theorem realize_freeExtensionFormula
    (generators source sourceOp sourceOne genMap target targetSquare targetOp targetOne assignment hom : M) :
    Realize E (Fin.snoc (Fin.snoc
      ![generators, source, sourceOp, sourceOne, genMap, target, targetSquare, targetOp, targetOne]
      assignment) hom) freeExtensionFormula ↔
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom ∧
        ExtendsGeneratorMap E genMap assignment hom := by
  simp [freeExtensionFormula, Realize, realize_groupHomomorphism, realize_extendsGeneratorMap]

/-- Every internal family of assignments from free generators to a fixed
internal target group induces, uniformly by Replacement, a family of unique
homomorphisms and an internally presented common kernel. -/
theorem freeGroup_commonKernel_of_assignments (model : Models E ZF)
    {generators assignments target targetSquare targetOp targetOne : M}
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (assignmentsMap : ∀ assignment, E assignment assignments →
      Realize E ![assignment, generators, target] (mapsTo 0 1 2)) :
    ∃ source sourceSquare sourceOp sourceOne genMap homGraph homFamily kernel kernelSquare kernelOp,
      GroupTable E source sourceSquare sourceOp sourceOne ∧
      Realize E ![genMap, generators, source] (injection 0 1 2) ∧
      (∀ carrier targetSquare' targetOp' unit assignment,
        Realize E ![carrier, targetSquare', targetOp', unit] (groupTable 0 1 2 3) →
        Realize E ![assignment, generators, carrier] (mapsTo 0 1 2) →
        ∃! hom, GroupHomomorphism E source carrier sourceOp targetOp' sourceOne unit hom ∧
          ExtendsGeneratorMap E genMap assignment hom) ∧
      Realize E ![homGraph, assignments] (functionOn 0 1) ∧
      (∀ assignment hom, EdgeSpec E homGraph assignment hom ↔ E assignment assignments ∧
        GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom ∧
          ExtendsGeneratorMap E genMap assignment hom) ∧
      (∀ hom, E hom homFamily ↔ ∃ assignment, E assignment assignments ∧ EdgeSpec E homGraph assignment hom) ∧
      (∀ x, E x kernel ↔ E x source ∧ ∀ hom, E hom homFamily → EdgeSpec E hom x targetOne) ∧
      GroupTable E kernel kernelSquare kernelOp sourceOne ∧
      (∀ a b c, StepValue E kernelOp a b c → StepValue E sourceOp a b c) ∧
      (∀ a b c, E a kernel → E b kernel → StepValue E sourceOp a b c → StepValue E kernelOp a b c) ∧
      ∀ g inv k intermediate conjugate, E g source → E inv source → E k kernel →
        StepValue E sourceOp g inv sourceOne → StepValue E sourceOp g k intermediate →
        StepValue E sourceOp intermediate inv conjugate → E conjugate kernel := by
  obtain ⟨source, sourceSquare, sourceOp, sourceOne, genMap, group, genInj, universal⟩ :=
    exists_freeGroup_in_model E model generators
  have sourceGroup := (realize_groupTable E _ 0 1 2 3).mp group
  have targetFormula := (realize_groupTable E ![target, targetSquare, targetOp, targetOne] 0 1 2 3).mpr targetGroup
  let params : Fin 9 → M := ![generators, source, sourceOp, sourceOne, genMap, target, targetSquare, targetOp, targetOne]
  have total (assignment : M) (hAssignment : E assignment assignments) :
      ∃! hom, Realize E (Fin.snoc (Fin.snoc params assignment) hom) freeExtensionFormula := by
    obtain ⟨hom, spec, unique⟩ := universal target targetSquare targetOp targetOne assignment
      targetFormula (assignmentsMap assignment hAssignment)
    refine ⟨hom, ?_, ?_⟩
    · exact (realize_freeExtensionFormula E _ _ _ _ _ _ _ _ _ assignment hom).mpr spec
    · intro other h
      exact unique other ((realize_freeExtensionFormula E _ _ _ _ _ _ _ _ _ assignment other).mp h)
  obtain ⟨homGraph, graphOn, edges⟩ := exists_functionGraph E model freeExtensionFormula params assignments total
  have graphSpec (assignment hom : M) : EdgeSpec E homGraph assignment hom ↔
      E assignment assignments ∧ GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom ∧
        ExtendsGeneratorMap E genMap assignment hom :=
    (realize_edge E ![homGraph, assignment, hom] 0 1 2).symm.trans
      ((edges assignment hom).trans (and_congr_right fun _ =>
        realize_freeExtensionFormula E _ _ _ _ _ _ _ _ _ assignment hom))
  obtain ⟨homFamily, familySpec⟩ := exists_image E model graphOn (fun _ h => h)
  have familyHoms (hom : M) (hh : E hom homFamily) :
      GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne hom := by
    obtain ⟨assignment, _, edge⟩ := (familySpec hom).mp hh
    exact ((graphSpec assignment hom).mp edge).2.1
  obtain ⟨kernel, kernelSquare, kernelOp, kernelSpec, kernelGroup, forward, backward⟩ :=
    commonKernel_has_group E model sourceGroup targetGroup familyHoms
  refine ⟨source, sourceSquare, sourceOp, sourceOne, genMap, homGraph, homFamily, kernel, kernelSquare, kernelOp,
    sourceGroup, genInj, universal, graphOn, graphSpec, familySpec, kernelSpec, kernelGroup, forward, backward, ?_⟩
  intro g inv k intermediate conjugate hg hi hk gi gk conjugation
  exact commonKernel_is_normal E model sourceGroup targetGroup familyHoms kernelSpec hg hi hk gi gk conjugation

end OAI.PartitionConsistency.InternalGroupHomKernel

end

/- InternalGroupConjugation · Frederico Cançado, CC BY 4.0. -/
section

/-! Internal conjugation graphs for normal subgroups. -/

namespace OAI.PartitionConsistency.InternalGroupConjugation

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalSignedLetterValues

variable {M : Type*} (E : M → M → Prop)

def Conjugates (carrier op unit marker g result : M) : Prop :=
  ∃ inverse intermediate, E inverse carrier ∧ StepValue E op g inverse unit ∧
    StepValue E op inverse g unit ∧ StepValue E op g marker intermediate ∧
    StepValue E op intermediate inverse result

def conjugatesFormula : Formula 6 :=
  .ex (.ex ((Formula.mem 6 0).conj ((stepValue 1 4 6 2).conj
    ((stepValue 1 6 4 2).conj ((stepValue 1 4 3 7).conj (stepValue 1 7 6 5))))))

theorem realize_conjugatesFormula (carrier op unit marker g result : M) :
    Realize E (Fin.snoc (Fin.snoc ![carrier, op, unit, marker] g) result) conjugatesFormula ↔
      Conjugates E carrier op unit marker g result := by
  simp [conjugatesFormula, Conjugates, Realize, realize_stepValue, Fin.snoc, Fin.castLT, Fin.castPred]

/-- Conjugation by every element of an internal group is given by an internal
graph. If the marker lies in a supplied normal subgroup, its entire image lies
in that subgroup. -/
theorem exists_conjugationGraph (model : Models E ZF)
    {carrier square op unit marker kernel : M}
    (group : GroupTable E carrier square op unit) (markerIn : E marker kernel)
    (kernelSub : ∀ x, E x kernel → E x carrier)
    (normal : ∀ g inv k intermediate conjugate, E g carrier → E inv carrier → E k kernel →
      StepValue E op g inv unit → StepValue E op g k intermediate →
        StepValue E op intermediate inv conjugate → E conjugate kernel) :
    ∃ graph, Realize E ![graph, carrier, kernel] (mapsTo 0 1 2) ∧
      ∀ g result, EdgeSpec E graph g result ↔ E g carrier ∧ Conjugates E carrier op unit marker g result := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have markerCarrier := kernelSub marker markerIn
  have resultIn {a b c : M} (ha : E a carrier) (hb : E b carrier) (step : StepValue E op a b c) :
      E c carrier := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1).2 pair c hp edge
  have uniqueStep {a b c d : M} (ha : E a carrier) (hb : E b carrier)
      (hc : StepValue E op a b c) (hd : StepValue E op a b d) : c = d := by
    obtain ⟨_, _, unique⟩ := existsUnique_stepValue E model cart group.2.2.1 ha hb
    exact (unique c ⟨resultIn ha hb hc, hc⟩).trans (unique d ⟨resultIn ha hb hd, hd⟩).symm
  have total (g : M) (hg : E g carrier) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![carrier, op, unit, marker] g) result) conjugatesFormula := by
    obtain ⟨inverse, hi, gi, ig⟩ := group.2.2.2.2.2 g hg
    obtain ⟨intermediate, ⟨hm, gm⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hg markerCarrier
    obtain ⟨result, ⟨_, resultStep⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hm hi
    refine ⟨result, (realize_conjugatesFormula E carrier op unit marker g result).mpr
      ⟨inverse, intermediate, hi, gi, ig, gm, resultStep⟩, ?_⟩
    intro other h
    obtain ⟨inverse', intermediate', hi', gi', ig', gm', resultStep'⟩ :=
      (realize_conjugatesFormula E carrier op unit marker g other).mp h
    have invEq := groupInverse_unique E group hg hi' hi ig' gi
    subst inverse'
    have midEq := uniqueStep hg markerCarrier gm' gm
    subst intermediate'
    exact uniqueStep hm hi resultStep' resultStep
  obtain ⟨graph, on, edges⟩ := exists_functionGraph E model conjugatesFormula ![carrier, op, unit, marker] carrier total
  have spec (g result : M) : EdgeSpec E graph g result ↔ E g carrier ∧ Conjugates E carrier op unit marker g result :=
    (realize_edge E ![graph, g, result] 0 1 2).symm.trans
      ((edges g result).trans (and_congr_right fun _ => realize_conjugatesFormula E carrier op unit marker g result))
  refine ⟨graph, (realize_mapsTo E ![graph, carrier, kernel] 0 1 2).mpr ⟨on, ?_⟩, spec⟩
  intro g result hg edge
  obtain ⟨_, inverse, intermediate, hi, gi, _, gm, resultStep⟩ := (spec g result).mp edge
  exact normal g inverse marker intermediate result hg hi markerIn gi gm resultStep

end OAI.PartitionConsistency.InternalGroupConjugation

end

/- InternalGroupInnerHom · Frederico Cançado, CC BY 4.0. -/
section

/-! Inner automorphisms represented by internal function graphs. -/

namespace OAI.PartitionConsistency.InternalGroupInnerHom

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalWordFold
  InternalGroupTable InternalGroupBridge InternalGroupConjugation InternalSignedLetterValues
  InternalEvaluationHomomorphism

variable {M : Type*} (E : M → M → Prop)

def innerFormula : Formula 6 := rename ![0, 1, 2, 4, 3, 5] conjugatesFormula

theorem realize_innerFormula (carrier op unit fixed x result : M) :
    Realize E (Fin.snoc (Fin.snoc ![carrier, op, unit, fixed] x) result) innerFormula ↔
      Conjugates E carrier op unit x fixed result := by
  have env : (Fin.snoc (Fin.snoc ![carrier, op, unit, fixed] x) result) ∘ ![0, 1, 2, 4, 3, 5] =
      Fin.snoc (Fin.snoc ![carrier, op, unit, x] fixed) result := by
    funext i
    fin_cases i <;> rfl
  rw [innerFormula, realize_rename, env, realize_conjugatesFormula]

/-- A raw internal conjugation relation agrees with the interpreted group
operation on its external carrier. -/
theorem conjugates_iff_group (model : Models E ZF) {carrier square op unit : M}
    (group : GroupTable E carrier square op unit) (fixed x result : Carrier E (carrier := carrier)) :
    letI := groupStructure E model group
    Conjugates E carrier op unit x fixed result ↔ result = fixed * x * fixed⁻¹ := by
  let := groupStructure E model group
  constructor
  · rintro ⟨inv, intermediate, invIn, gi, ig, first, last⟩
    let inv' : Carrier E (carrier := carrier) := ⟨inv, invIn⟩
    have midIn : E intermediate carrier := by
      obtain ⟨pair, ordered, edge⟩ := first
      have hp := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp (cart E group) pair).mpr
        ⟨fixed, x, fixed.property, x.property, ordered⟩
      exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1).2 pair intermediate hp edge
    let mid : Carrier E (carrier := carrier) := ⟨intermediate, midIn⟩
    have invEq : inv' = fixed⁻¹ := by
      have mulEq := (group_mul_spec E model group fixed inv' (unitEl E group)).mp gi
      exact (inv_eq_of_mul_eq_one_right mulEq).symm
    have midEq := (group_mul_spec E model group fixed x mid).mp first
    have resultEq := (group_mul_spec E model group mid inv' result).mp last
    exact resultEq.symm.trans (by rw [midEq, invEq])
  · intro eq
    let inv := invOp E group fixed
    let mid := mulOp E model group fixed x
    refine ⟨inv, mid, inv.property, (inverse_spec E group fixed).2,
      (inverse_spec E group fixed).1, mul_spec E model group fixed x, ?_⟩
    have step := mul_spec E model group mid inv
    have same : mulOp E model group mid inv = result := by
      change fixed * x * fixed⁻¹ = result
      exact eq.symm
    exact (congrArg Subtype.val same) ▸ step

/-- Conjugation by a fixed internal element is an internal group homomorphism. -/
theorem exists_innerHom (model : Models E ZF) {carrier square op unit fixed : M}
    (group : GroupTable E carrier square op unit) (fixedIn : E fixed carrier) :
    ∃ hom, GroupHomomorphism E carrier carrier op op unit unit hom ∧
      ∀ x result, EdgeSpec E hom x result ↔ E x carrier ∧ Conjugates E carrier op unit x fixed result := by
  let := groupStructure E model group
  let fixed' : Carrier E (carrier := carrier) := ⟨fixed, fixedIn⟩
  have resultIn {a b c : M} (ha : E a carrier) (hb : E b carrier) (step : StepValue E op a b c) :
      E c carrier := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp (cart E group) pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1).2 pair c hp edge
  have relationResult (x result : M) (hx : E x carrier) (h : Conjugates E carrier op unit x fixed result) :
      E result carrier := by
    obtain ⟨inv, mid, invIn, _, _, first, last⟩ := h
    exact resultIn (resultIn fixedIn hx first) invIn last
  have total (x : M) (hx : E x carrier) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![carrier, op, unit, fixed] x) result) innerFormula := by
    let x' : Carrier E (carrier := carrier) := ⟨x, hx⟩
    let output : Carrier E (carrier := carrier) := fixed' * x' * fixed'⁻¹
    refine ⟨output, (realize_innerFormula E carrier op unit fixed x output).mpr
      ((conjugates_iff_group E model group fixed' x' output).mpr rfl), ?_⟩
    intro other h
    have relation := (realize_innerFormula E carrier op unit fixed x other).mp h
    let other' : Carrier E (carrier := carrier) := ⟨other, relationResult x other hx relation⟩
    have eq := (conjugates_iff_group E model group fixed' x' other').mp relation
    exact congrArg Subtype.val eq
  obtain ⟨hom, on, edges⟩ := exists_functionGraph E model innerFormula ![carrier, op, unit, fixed] carrier total
  have spec (x result : M) : EdgeSpec E hom x result ↔ E x carrier ∧ Conjugates E carrier op unit x fixed result :=
    (realize_edge E ![hom, x, result] 0 1 2).symm.trans
      ((edges x result).trans (and_congr_right fun _ => realize_innerFormula E carrier op unit fixed x result))
  have maps : Realize E ![hom, carrier, carrier] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![hom, carrier, carrier] 0 1 2).mpr
      ⟨on, fun x result hx edge => relationResult x result hx ((spec x result).mp edge).2⟩
  have elementEq (x y : M) (hx : E x carrier) (edge : EdgeSpec E hom x y) :
      let x' : Carrier E (carrier := carrier) := ⟨x, hx⟩
      let y' : Carrier E (carrier := carrier) := ⟨y, (realize_mapsTo E _ 0 1 2).mp maps |>.2 x y hx edge⟩
      y' = fixed' * x' * fixed'⁻¹ := by
    exact (conjugates_iff_group E model group fixed' ⟨x, hx⟩
      ⟨y, (realize_mapsTo E _ 0 1 2).mp maps |>.2 x y hx edge⟩).mp ((spec x y).mp edge).2
  have unitEdge : EdgeSpec E hom unit unit := by
    obtain ⟨y, edge, unique⟩ := ((realize_functionOn E ![hom, carrier] 0 1).mp on).2 unit group.1
    have yEq := elementEq unit y group.1 edge
    have identityEq : fixed' * (⟨unit, group.1⟩ : Carrier E (carrier := carrier)) * fixed'⁻¹ =
        ⟨unit, group.1⟩ := by
      change fixed' * (1 : Carrier E (carrier := carrier)) * fixed'⁻¹ = 1
      simp
    have eq : y = unit := congrArg Subtype.val (yEq.trans identityEq)
    exact eq ▸ edge
  refine ⟨hom, ⟨maps, unitEdge, ?_⟩, spec⟩
  intro x y z a b c sourceStep ex ey ez
  have xIn := ((spec x a).mp ex).1
  have yIn := ((spec y b).mp ey).1
  have zIn := ((spec z c).mp ez).1
  let x' : Carrier E (carrier := carrier) := ⟨x, xIn⟩
  let y' : Carrier E (carrier := carrier) := ⟨y, yIn⟩
  let z' : Carrier E (carrier := carrier) := ⟨z, zIn⟩
  let a' : Carrier E (carrier := carrier) := ⟨a, (realize_mapsTo E _ 0 1 2).mp maps |>.2 x a xIn ex⟩
  let b' : Carrier E (carrier := carrier) := ⟨b, (realize_mapsTo E _ 0 1 2).mp maps |>.2 y b yIn ey⟩
  let c' : Carrier E (carrier := carrier) := ⟨c, (realize_mapsTo E _ 0 1 2).mp maps |>.2 z c zIn ez⟩
  apply (group_mul_spec E model group a' b' c').mpr
  have sourceEq := (group_mul_spec E model group x' y' z').mp sourceStep
  have aEq := elementEq x a xIn ex
  have bEq := elementEq y b yIn ey
  have cEq := elementEq z c zIn ez
  change a' = fixed' * x' * fixed'⁻¹ at aEq
  change b' = fixed' * y' * fixed'⁻¹ at bEq
  change c' = fixed' * z' * fixed'⁻¹ at cEq
  rw [aEq, bEq, cEq, ← sourceEq]
  simp [mul_assoc]

end OAI.PartitionConsistency.InternalGroupInnerHom

end
