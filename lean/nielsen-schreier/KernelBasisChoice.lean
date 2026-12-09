import KernelMarkerClass
import MarkerDecoding

/-!
# Selection from a family using a supplied free kernel basis

The ambient generators are the tagged members of a family, together with one
fresh marker. The block coordinates vanish on the marker. Its own weight is
one, and it vanishes on every tagged generator. From a supplied free basis
of this coordinate kernel, each nonempty block has a unique selected member.
The selected-member relation is defined from the basis and the block index.
The file does not interpret this typed relation as a first-order ZF formula.
-/

namespace ACZoo.NielsenSchreier.FreeWord

universe u v w

/-- Integers written multiplicatively for extending signed-word homomorphisms. -/
private structure AdditiveInteger where
  value : Int

private instance : One AdditiveInteger := ⟨⟨0⟩⟩
private instance : Mul AdditiveInteger := ⟨fun x y => ⟨x.value + y.value⟩⟩
private instance : Inv AdditiveInteger := ⟨fun x => ⟨-x.value⟩⟩

private theorem additiveIntegerLaws : GroupLaws AdditiveInteger where
  assoc x y z := congrArg AdditiveInteger.mk (Int.add_assoc x.value y.value z.value)
  one_mul x := by cases x; exact congrArg AdditiveInteger.mk (Int.zero_add _)
  mul_one x := by cases x; exact congrArg AdditiveInteger.mk (Int.add_zero _)
  inv_mul x := congrArg AdditiveInteger.mk (Int.add_left_neg x.value)
  mul_inv x := congrArg AdditiveInteger.mk (Int.add_right_neg x.value)

namespace FreeGroup

variable {Generator : Type u}

/-- Extend an integer assignment on generators by adding signed letter contributions. -/
def integerWeight (assignment : Generator → Int) : IntegerWeight (FreeGroup Generator) where
  value w := (lift additiveIntegerLaws (fun a => ⟨assignment a⟩) w).value
  one := congrArg AdditiveInteger.value (lift_one additiveIntegerLaws (fun a => ⟨assignment a⟩))
  mul x y := congrArg AdditiveInteger.value (lift_mul additiveIntegerLaws (fun a => ⟨assignment a⟩) x y)
  inv x := congrArg AdditiveInteger.value (lift_inv additiveIntegerLaws (fun a => ⟨assignment a⟩) x)

theorem integerWeight_ofGenerator (assignment : Generator → Int) (a : Generator) :
    (integerWeight assignment).value (ofGenerator a) = assignment a :=
  congrArg AdditiveInteger.value (lift_ofGenerator additiveIntegerLaws (fun a => ⟨assignment a⟩) a)

theorem integerWeight_word (weight : IntegerWeight (FreeGroup Generator)) (word : List (SignedLetter Generator)) :
    (word.map (fun a => weight.value (classOf [a]))).sum = weight.value (classOf word) := by
  induction word with
  | nil => exact weight.one.symm
  | cons a word ih =>
    rw [show a :: word = [a] ++ word from rfl, classOf_append, weight.mul]
    exact congrArg (weight.value (classOf [a]) + ·) ih

/-- A quotient element's unique reduced spelling. -/
def reducedSpelling [DecidableEq Generator] : FreeGroup Generator → List (SignedLetter Generator) :=
  Quotient.lift (normalize SignedLetter.inverse) (fun a b h =>
    (equivalent_iff_normalize_eq SignedLetter.inverse SignedLetter.inverse_inverse a b).mp h)

end FreeGroup

namespace KernelBasisChoice

open CoordinateKernel

variable {Index : Type u} (Family : Index → Type v)

/-- `none` is the fresh marker, and `some ⟨i,a⟩` is the tagged letter for `a` in block `i`. -/
abbrev AmbientLetter := Option (Sigma Family)

abbrev AmbientGroup := FreeGroup (AmbientLetter Family)

def markerWeight : IntegerWeight (AmbientGroup Family) :=
  FreeGroup.integerWeight fun a => match a with
    | none => 1
    | some _ => 0

variable [DecidableEq Index]

def unitProfile (i j : Index) : Int := if j = i then 1 else 0

def coordinate (i : Index) : IntegerWeight (AmbientGroup Family) :=
  FreeGroup.integerWeight fun a => match a with
    | none => 0
    | some p => unitProfile p.1 i

def marker : CoordinateKernel (coordinate Family) :=
  ⟨FreeGroup.ofGenerator none, fun _ => FreeGroup.integerWeight_ofGenerator _ none⟩

theorem marker_weight_one : (markerWeight Family).value (marker Family).val = 1 :=
  FreeGroup.integerWeight_ofGenerator _ none

theorem generator_profile (i : Index) (a : Family i) (j : Index) :
    (coordinate Family j).value (FreeGroup.ofGenerator (some ⟨i, a⟩)) = unitProfile i j :=
  FreeGroup.integerWeight_ofGenerator _ _

def inBlock (i : Index) (letter : SignedLetter (AmbientLetter Family)) : Bool :=
  match letter.1 with
  | none => false
  | some p => decide (i = p.1)

def decodeTag (i : Index) (letter : SignedLetter (AmbientLetter Family)) : Option (Family i) :=
  match letter.1 with
  | none => none
  | some ⟨j, a⟩ => if h : i = j then some (h.symm ▸ a) else none

theorem decodeTag_exists (i : Index) (letter : SignedLetter (AmbientLetter Family))
    (h : inBlock Family i letter) : ∃ a, decodeTag Family i letter = some a := by
  obtain ⟨generator, sign⟩ := letter
  cases generator with
  | none => cases h
  | some tagged =>
    obtain ⟨j, a⟩ := tagged
    have eq : i = j := of_decide_eq_true h
    subst j
    exact ⟨a, by simp [decodeTag]⟩

private def signedCoordinate (i : Index) (letter : SignedLetter (AmbientLetter Family)) : Int :=
  (coordinate Family i).value (FreeGroup.classOf [letter])

private theorem signedCoordinate_inverse (i : Index) (letter : SignedLetter (AmbientLetter Family)) :
    signedCoordinate Family i letter.inverse = -signedCoordinate Family i letter := by
  change (coordinate Family i).value (FreeGroup.classOf [letter])⁻¹ = _
  exact (coordinate Family i).inv (FreeGroup.classOf [letter])

private theorem signedCoordinate_zero_outside (i : Index) (letter : SignedLetter (AmbientLetter Family))
    (h : inBlock Family i letter = false) : signedCoordinate Family i letter = 0 := by
  have generatorZero {g : AmbientLetter Family} (h : inBlock Family i (g, true) = false) :
      (coordinate Family i).value (FreeGroup.ofGenerator g) = 0 := by
    cases g with
    | none => exact FreeGroup.integerWeight_ofGenerator _ none
    | some tagged =>
      obtain ⟨j, a⟩ := tagged
      have ne : i ≠ j := fun eq => by simp [inBlock, eq] at h
      simp [generator_profile, unitProfile, ne]
  obtain ⟨generator, sign⟩ := letter
  cases sign
  · unfold signedCoordinate
    rw [FreeGroup.classOf_negative, (coordinate Family i).inv, generatorZero h, Int.neg_zero]
  · exact generatorZero h

/-- Every coordinate profile has finite support, so the coordinate map lands in the direct sum. -/
theorem profile_finite_support (g : AmbientGroup Family) :
    ∃ support : List Index, ∀ i, i ∉ support → (coordinate Family i).value g = 0 := by
  obtain ⟨word, rfl⟩ := Quotient.exists_rep g
  let tag (letter : SignedLetter (AmbientLetter Family)) : Option Index := letter.1.map Sigma.fst
  refine ⟨word.filterMap tag, fun i hOutside => ?_⟩
  change (coordinate Family i).value (FreeGroup.classOf word) = 0
  rw [← FreeGroup.integerWeight_word (coordinate Family i) word]
  change (word.map (signedCoordinate Family i)).sum = 0
  have letterZero (letter : SignedLetter (AmbientLetter Family)) (h : letter ∈ word) :
      signedCoordinate Family i letter = 0 := by
    apply signedCoordinate_zero_outside
    cases shape : letter.1 with
    | none => simp [inBlock, shape]
    | some p =>
      have ne : i ≠ p.1 := by
        intro eq
        apply hOutside
        exact List.mem_filterMap.mpr ⟨letter, h, by simp [tag, shape, eq]⟩
      simp [inBlock, shape, ne]
  have sumZero (xs : List (SignedLetter (AmbientLetter Family)))
      (zero : ∀ letter ∈ xs, signedCoordinate Family i letter = 0) :
      (xs.map (signedCoordinate Family i)).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.map_cons, List.sum_cons, zero a List.mem_cons_self,
        ih (fun letter h => zero letter (List.mem_cons_of_mem a h)), Int.zero_add]
  exact sumZero word letterZero

variable [DecidableEq (AmbientLetter Family)]

/-- Read the first letter in a block from the prefix of an ambient group's reduced marker word. -/
def decodeClass (i : Index) (q : AmbientGroup Family) : Option (Family i) :=
  ((markerPrefix (FreeGroup.reducedSpelling q)).find? (inBlock Family i)).bind (decodeTag Family i)

theorem decodeClass_exists (i : Index) (q : CoordinateKernel (coordinate Family))
    (h : MarkerClass (marker Family) (unitProfile i) q) : ∃ a, decodeClass Family i q.val = some a := by
  obtain ⟨g, hProfile, rfl⟩ := h
  obtain ⟨word, rfl⟩ := Quotient.exists_rep g
  have hOne := hProfile i
  change (coordinate Family i).value (FreeGroup.classOf word) = unitProfile i i at hOne
  rw [← FreeGroup.integerWeight_word (coordinate Family i) word] at hOne
  have weightOne : (word.map (signedCoordinate Family i)).sum = 1 := by
    change (word.map (fun a => (coordinate Family i).value (FreeGroup.classOf [a]))).sum = 1
    simpa [unitProfile] using hOne
  have markerZero : signedCoordinate Family i (none, true) = 0 :=
    FreeGroup.integerWeight_ofGenerator _ none
  obtain ⟨letter, hLetter, hIn⟩ := marker_decodes_block_letter SignedLetter.inverse (none, true)
    SignedLetter.inverse_inverse (signedCoordinate Family i) (signedCoordinate_inverse Family i)
    markerZero (inBlock Family i) (signedCoordinate_zero_outside Family i) word weightOne
  obtain ⟨a, hDecoded⟩ := decodeTag_exists Family i letter hIn
  refine ⟨a, ?_⟩
  change ((markerPrefix (normalize SignedLetter.inverse
    (conjugateSpelling SignedLetter.inverse word [(none, true)]))).find? (inBlock Family i)).bind
    (decodeTag Family i) = some a
  rw [hLetter]
  exact hDecoded

variable {B : Type w} (basis : Basis B (coordinate Family))

/-- Being the member decoded from the unique least-weight marker word. -/
def SelectsMember (i : Index) (a : Family i) : Prop :=
  ∃ word, basis.SelectsWord (markerWeight Family) (marker Family) (unitProfile i) word ∧
    decodeClass Family i (basis.toKernel (FreeGroup.classOf word)).val = some a

/-- From one supplied free kernel basis, the decoding relation selects a unique member in
every nonempty block. All choices of provisional representatives remain inside the proof. -/
theorem exists_unique_member [DecidableEq B] (nonempty : ∀ i, Nonempty (Family i)) :
    ∀ i, ∃ a, SelectsMember Family basis i a ∧ ∀ b, SelectsMember Family basis i b → b = a := by
  intro i
  obtain ⟨witness⟩ := nonempty i
  have profileInhabited : ∃ g : AmbientGroup Family,
      ∀ j, (coordinate Family j).value g = unitProfile i j :=
    ⟨FreeGroup.ofGenerator (some ⟨i, witness⟩), generator_profile Family i witness⟩
  obtain ⟨word, hWord, hUnique⟩ := basis.exists_unique_selectedWord (markerWeight Family)
    FreeGroup.laws (marker Family) (marker_weight_one Family) (unitProfile i) profileInhabited
  obtain ⟨a, hDecoding⟩ := decodeClass_exists Family i _ hWord.2.1
  refine ⟨a, ⟨word, hWord, hDecoding⟩, ?_⟩
  rintro b ⟨other, hOther, hDecodeOther⟩
  rw [hUnique other hOther, hDecoding] at hDecodeOther
  exact (Option.some.inj hDecodeOther).symm

end KernelBasisChoice
end ACZoo.NielsenSchreier.FreeWord
