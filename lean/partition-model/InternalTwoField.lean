import InternalFixedFieldConsequences
import InternalSetOperations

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
