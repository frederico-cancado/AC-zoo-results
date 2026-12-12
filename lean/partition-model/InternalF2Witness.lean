import InternalFields
import OAI.SetTheory.PartitionConsistency.Logic.GroundModels

/-! An explicit two-element field inside Lean's concrete ZFC membership model.

The result witnesses the field-table encoding, including distinct zero and one.
It does not establish that all vector spaces over this field have internal bases.
-/

open OAI.PartitionConsistency
open Formula SetLanguage InternalGraphs InternalSlices InternalWordFold InternalFields
open InternalGroupTable InternalFunctionVectorSpace

namespace OAI.PartitionConsistency.InternalF2Witness

noncomputable section

abbrev E : ZFSet → ZFSet → Prop := (· ∈ ·)

def encode (b : Bool) : ZFSet := if b then {∅} else ∅

def scalars : ZFSet := ZFSet.range encode

def square : ZFSet := ZFSet.prod scalars scalars

def operation (f : Bool → Bool → Bool) : ZFSet := ZFSet.range fun p : Bool × Bool =>
  ZFSet.pair (ZFSet.pair (encode p.1) (encode p.2)) (encode (f p.1 p.2))

def addition : ZFSet := operation Bool.xor

def multiply : ZFSet := operation (fun a b => a && b)

theorem encode_injective : Function.Injective encode := by
  have h01 : (∅ : ZFSet) ≠ {∅} := by
    intro h
    have mem : (∅ : ZFSet) ∈ ({∅} : ZFSet) := by simp
    rw [← h] at mem
    exact ZFSet.notMem_empty _ mem
  intro a b h
  cases a <;> cases b
  · rfl
  · exact (h01 h).elim
  · exact (h01 h.symm).elim
  · rfl

theorem mem_scalars (x : ZFSet) : x ∈ scalars ↔ ∃ b, encode b = x := ZFSet.mem_range

theorem pair_spec (p a b : ZFSet) :
    OrderedPairSpec E p a b ↔ p = ZFSet.pair a b := by
  have h1 := InternalGraphs.realize_orderedPair E ![p, a, b] 0 1 2
  have h2 := ZFUniverse.realize_orderedPair ![p, a, b] 0 1 2
  exact h1.symm.trans h2

theorem edge_spec (g x y : ZFSet) : EdgeSpec E g x y ↔ ZFSet.pair x y ∈ g := by
  simp only [EdgeSpec, pair_spec, E]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro h
    exact ⟨_, h, rfl⟩

theorem step_spec (g x y z : ZFSet) :
    StepValue E g x y z ↔ ZFSet.pair (ZFSet.pair x y) z ∈ g := by
  simp only [StepValue, pair_spec, edge_spec]
  constructor
  · rintro ⟨p, rfl, hp⟩
    exact hp
  · intro h
    exact ⟨_, rfl, h⟩


theorem square_cart : Realize E ![square, scalars] (cartesian 0 1 1) := by
  apply (InternalSlices.realize_cartesian E ![square, scalars] 0 1 1).mpr
  intro z
  simp [E, square, ZFSet.mem_prod, pair_spec, exists_and_left]

theorem add_step (a b c : Bool) :
    StepValue E addition (encode a) (encode b) (encode c) ↔ Bool.xor a b = c := by
  simp only [step_spec, addition, operation, ZFSet.mem_range, Prod.exists, ZFSet.pair_inj,
    encode_injective.eq_iff]
  simp

theorem mul_step (a b c : Bool) :
    StepValue E multiply (encode a) (encode b) (encode c) ↔ (a && b) = c := by
  simp only [step_spec, multiply, operation, ZFSet.mem_range, Prod.exists, ZFSet.pair_inj,
    encode_injective.eq_iff]
  simp


theorem operation_maps (f : Bool → Bool → Bool) : ZFSet.IsFunc square scalars (operation f) := by
  constructor
  · intro p hp
    obtain ⟨⟨a, b⟩, rfl⟩ := ZFSet.mem_range.mp hp
    apply ZFSet.pair_mem_prod.mpr
    refine ⟨?_, ZFSet.mem_range_self (f a b)⟩
    exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_range_self a, ZFSet.mem_range_self b⟩
  · intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp hp
    obtain ⟨a, rfl⟩ := ZFSet.mem_range.mp hx
    obtain ⟨b, rfl⟩ := ZFSet.mem_range.mp hy
    refine ⟨encode (f a b), ZFSet.mem_range_self (a, b), ?_⟩
    intro z hz
    obtain ⟨⟨a', b'⟩, he⟩ := ZFSet.mem_range.mp hz
    have he' := ZFSet.pair_inj.mp he
    have xy := ZFSet.pair_inj.mp he'.1
    obtain rfl := encode_injective xy.1
    obtain rfl := encode_injective xy.2
    exact he'.2.symm

theorem add_maps : Realize E ![addition, square, scalars] (mapsTo 0 1 2) := by
  exact (ZFUniverse.realize_mapsTo ![addition, square, scalars] 0 1 2).mpr (operation_maps Bool.xor)

theorem mul_maps : Realize E ![multiply, square, scalars] (mapsTo 0 1 2) := by
  exact (ZFUniverse.realize_mapsTo ![multiply, square, scalars] 0 1 2).mpr
    (operation_maps (fun a b => a && b))


theorem operation_value (f : Bool → Bool → Bool) (a b : Bool) (z : ZFSet) :
    StepValue E (operation f) (encode a) (encode b) z ↔ z = encode (f a b) := by
  simp only [step_spec, operation, ZFSet.mem_range, Prod.exists, ZFSet.pair_inj,
    encode_injective.eq_iff]
  simp [eq_comm]


theorem add_group : GroupTable E scalars square addition (encode false) := by
  refine ⟨ZFSet.mem_range_self false, square_cart, add_maps, ?_, ?_, ?_⟩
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
    refine ⟨encode A, ZFSet.mem_range_self A, ?_, ?_⟩
    · exact (operation_value Bool.xor A A (encode false)).mpr (by cases A <;> rfl)
    · exact (operation_value Bool.xor A A (encode false)).mpr (by cases A <;> rfl)


theorem two_field : FieldTable E scalars square addition multiply (encode false) (encode true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨add_group, ZFSet.mem_range_self true, mul_maps, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      refine ⟨encode true, ZFSet.mem_range_self true, ?_⟩
      exact (operation_value (fun x y => x && y) true true (encode true)).mpr rfl

theorem two_field_has_finiteSupportSpace (domain : ZFSet) :
    Realize E ![domain, scalars, square, addition, multiply, encode false, encode true]
      InternalVectorSpaceExistence.finiteVectorExists :=
  field_finiteVectorSpace E ZFUniverse.models_ZF two_field

end

end OAI.PartitionConsistency.InternalF2Witness

#print axioms OAI.PartitionConsistency.InternalF2Witness.two_field
#print axioms OAI.PartitionConsistency.InternalF2Witness.two_field_has_finiteSupportSpace
