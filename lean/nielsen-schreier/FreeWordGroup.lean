import FreeWordConjugacy

/-!
# The free group on signed words

The word presentation used in the Nielsen–Schreier preprint is made into a
group by taking equivalence classes under adjacent inverse cancellation.
This file proves the group laws, identifies conjugacy of classes with the
already verified relation on spellings, and proves the free group's universal
property. The file uses only Lean's core library and `FreeWordConjugacy`.
-/

namespace ACZoo.NielsenSchreier.FreeWord

universe u v

/-- Group laws for the core operations used here. -/
structure GroupLaws (G : Type u) [One G] [Mul G] [Inv G] : Prop where
  assoc : ∀ x y z : G, (x * y) * z = x * (y * z)
  one_mul : ∀ x : G, 1 * x = x
  mul_one : ∀ x : G, x * 1 = x
  inv_mul : ∀ x : G, x⁻¹ * x = 1
  mul_inv : ∀ x : G, x * x⁻¹ = 1

variable {Generator : Type u}

/-- The equivalence relation on signed spellings defining the free group. -/
def signedWordSetoid (Generator : Type u) : Setoid (List (SignedLetter Generator)) where
  r := Equivalent SignedLetter.inverse
  iseqv := ⟨Equivalent.refl, Equivalent.symm, Equivalent.trans⟩

/-- The group of signed words modulo insertion and deletion of inverse pairs. -/
def FreeGroup (Generator : Type u) := Quotient (signedWordSetoid Generator)

namespace FreeGroup

def classOf (word : List (SignedLetter Generator)) : FreeGroup Generator :=
  Quotient.mk (signedWordSetoid Generator) word

theorem classOf_eq_iff {first second : List (SignedLetter Generator)} :
    classOf first = classOf second ↔ Equivalent SignedLetter.inverse first second := by
  change Quotient.mk (signedWordSetoid Generator) first = Quotient.mk (signedWordSetoid Generator) second ↔
    (signedWordSetoid Generator).r first second
  exact ⟨Quotient.exact, Quotient.sound⟩

instance : One (FreeGroup Generator) := ⟨classOf []⟩

instance : Mul (FreeGroup Generator) where
  mul x y := Quotient.liftOn₂ x y (fun a b => classOf (a ++ b)) fun _ _ _ _ ha hb =>
    Quotient.sound (.trans (equivalent_append SignedLetter.inverse ha _) (equivalent_prepend SignedLetter.inverse hb _))

instance : Inv (FreeGroup Generator) where
  inv x := Quotient.liftOn x (fun word => classOf (inverseWord SignedLetter.inverse word)) fun _ _ h =>
    Quotient.sound (equivalent_inverse SignedLetter.inverse SignedLetter.inverse_inverse h)

@[simp] theorem classOf_nil : classOf ([] : List (SignedLetter Generator)) = 1 := rfl

@[simp] theorem classOf_append (left right : List (SignedLetter Generator)) :
    classOf (left ++ right) = classOf left * classOf right := rfl

@[simp] theorem classOf_inverse (word : List (SignedLetter Generator)) :
    classOf (inverseWord SignedLetter.inverse word) = (classOf word)⁻¹ := rfl

private theorem inverse_inverse_word (word : List (SignedLetter Generator)) :
    inverseWord SignedLetter.inverse (inverseWord SignedLetter.inverse word) = word := by
  unfold inverseWord
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  simp [Function.comp_def, SignedLetter.inverse_inverse]

theorem laws : GroupLaws (FreeGroup Generator) where
  assoc x y z := Quotient.inductionOn₃ x y z fun a b c => congrArg classOf (List.append_assoc a b c)
  one_mul x := Quotient.inductionOn x fun _ => rfl
  mul_one x := Quotient.inductionOn x fun a => congrArg classOf (List.append_nil a)
  mul_inv x := Quotient.inductionOn x fun a => Quotient.sound (equivalent_append_inverse SignedLetter.inverse a)
  inv_mul x := Quotient.inductionOn x fun a => by
    change classOf (inverseWord SignedLetter.inverse a ++ a) = classOf []
    apply classOf_eq_iff.mpr
    simpa only [inverse_inverse_word] using equivalent_append_inverse SignedLetter.inverse
      (inverseWord SignedLetter.inverse a)

/-- The positive one-letter word of a generator. -/
def ofGenerator (a : Generator) : FreeGroup Generator := classOf [(a, true)]

theorem classOf_negative (a : Generator) : classOf [(a, false)] = (ofGenerator a)⁻¹ := rfl

theorem ofGenerator_injective [DecidableEq Generator] {a b : Generator}
    (h : ofGenerator a = ofGenerator b) : a = b := by
  have words := (equivalent_iff_normalize_eq SignedLetter.inverse SignedLetter.inverse_inverse
    [(a, true)] [(b, true)]).mp (classOf_eq_iff.mp h)
  have signed : (a, true) = (b, true) := (List.cons.inj words).1
  exact congrArg Prod.fst signed

/-- The conjugacy relation checked on words agrees with conjugacy in the quotient group. -/
theorem conjugate_iff_group (word other : List (SignedLetter Generator)) :
    Conjugate SignedLetter.inverse word other ↔
      ∃ g : FreeGroup Generator, g * classOf word * g⁻¹ = classOf other := by
  constructor
  · rintro ⟨conjugator, h⟩
    exact ⟨classOf conjugator, classOf_eq_iff.mpr h⟩
  · rintro ⟨g, h⟩
    obtain ⟨conjugator, rfl⟩ := Quotient.exists_rep g
    exact ⟨conjugator, classOf_eq_iff.mp h⟩

section UniversalProperty

variable {G : Type v} [One G] [Mul G] [Inv G]

private def value (assignment : Generator → G) (letter : SignedLetter Generator) : G :=
  if letter.2 then assignment letter.1 else (assignment letter.1)⁻¹

private theorem value_cancel (groupLaws : GroupLaws G) (assignment : Generator → G)
    (letter : SignedLetter Generator) :
    value assignment letter * value assignment letter.inverse = 1 := by
  obtain ⟨a, positive⟩ := letter
  cases positive
  · exact groupLaws.inv_mul (assignment a)
  · exact groupLaws.mul_inv (assignment a)

private def evaluate (assignment : Generator → G) (word : List (SignedLetter Generator)) : G :=
  word.foldr (fun a rest => value assignment a * rest) 1

private theorem evaluate_append (groupLaws : GroupLaws G) (assignment : Generator → G)
    (left right : List (SignedLetter Generator)) :
    evaluate assignment (left ++ right) = evaluate assignment left * evaluate assignment right := by
  induction left with
  | nil => exact (groupLaws.one_mul _).symm
  | cons a left ih =>
    change value assignment a * evaluate assignment (left ++ right) =
      (value assignment a * evaluate assignment left) * evaluate assignment right
    rw [ih, groupLaws.assoc]

private theorem equivalent_evaluate (groupLaws : GroupLaws G) (assignment : Generator → G)
    {left right : List (SignedLetter Generator)} (h : Equivalent SignedLetter.inverse left right) :
    evaluate assignment left = evaluate assignment right := by
  induction h with
  | refl => rfl
  | delete before a suffix =>
    rw [evaluate_append groupLaws, evaluate_append groupLaws]
    change evaluate assignment before * (value assignment a *
      (value assignment a.inverse * evaluate assignment suffix)) =
      evaluate assignment before * evaluate assignment suffix
    rw [← groupLaws.assoc (value assignment a), value_cancel groupLaws, groupLaws.one_mul]
  | symm _ ih => exact ih.symm
  | trans _ _ ihLeft ihRight => exact ihLeft.trans ihRight

/-- Fold the assigned values over a signed word. Adjacent inverse cancellation preserves the fold. -/
def lift (groupLaws : GroupLaws G) (assignment : Generator → G) : FreeGroup Generator → G :=
  Quotient.lift (evaluate assignment) (fun _ _ h => equivalent_evaluate groupLaws assignment h)

theorem lift_one (groupLaws : GroupLaws G) (assignment : Generator → G) :
    lift groupLaws assignment 1 = 1 := rfl

theorem lift_mul (groupLaws : GroupLaws G) (assignment : Generator → G) (x y : FreeGroup Generator) :
    lift groupLaws assignment (x * y) = lift groupLaws assignment x * lift groupLaws assignment y :=
  Quotient.inductionOn₂ x y (evaluate_append groupLaws assignment)

theorem lift_ofGenerator (groupLaws : GroupLaws G) (assignment : Generator → G) (a : Generator) :
    lift groupLaws assignment (ofGenerator a) = assignment a :=
  groupLaws.mul_one _

private theorem left_inverse_unique (groupLaws : GroupLaws G) {x y : G} (h : x * y = 1) : x = y⁻¹ := by
  calc
    x = x * 1 := (groupLaws.mul_one x).symm
    _ = x * (y * y⁻¹) := congrArg (x * ·) (groupLaws.mul_inv y).symm
    _ = (x * y) * y⁻¹ := (groupLaws.assoc x y y⁻¹).symm
    _ = 1 * y⁻¹ := congrArg (· * y⁻¹) h
    _ = y⁻¹ := groupLaws.one_mul _

theorem lift_inv (groupLaws : GroupLaws G) (assignment : Generator → G) (x : FreeGroup Generator) :
    lift groupLaws assignment x⁻¹ = (lift groupLaws assignment x)⁻¹ := by
  apply left_inverse_unique groupLaws
  rw [← lift_mul, laws.inv_mul, lift_one]

private theorem agrees_on_words (groupLaws : GroupLaws G) (assignment : Generator → G)
    (map : FreeGroup Generator → G) (mapOne : map 1 = 1) (mapMul : ∀ x y, map (x * y) = map x * map y)
    (mapGenerator : ∀ a, map (ofGenerator a) = assignment a) (word : List (SignedLetter Generator)) :
    map (classOf word) = lift groupLaws assignment (classOf word) := by
  have mapInv (x : FreeGroup Generator) : map x⁻¹ = (map x)⁻¹ := by
    apply left_inverse_unique groupLaws
    rw [← mapMul, laws.inv_mul, mapOne]
  have letterEq (a : SignedLetter Generator) : map (classOf [a]) = value assignment a := by
    obtain ⟨a, positive⟩ := a
    cases positive
    · rw [classOf_negative, mapInv, mapGenerator]; rfl
    · exact mapGenerator a
  induction word with
  | nil => exact mapOne
  | cons a word ih =>
    change map (classOf [a] * classOf word) = value assignment a * lift groupLaws assignment (classOf word)
    rw [mapMul, letterEq, ih]

/-- Every assignment of the generators into a group extends to a unique group homomorphism. -/
theorem existsUnique_hom (groupLaws : GroupLaws G) (assignment : Generator → G) :
    ∃ map : FreeGroup Generator → G,
      (map 1 = 1 ∧ (∀ x y, map (x * y) = map x * map y) ∧ ∀ a, map (ofGenerator a) = assignment a) ∧
      ∀ other : FreeGroup Generator → G,
        (other 1 = 1 ∧ (∀ x y, other (x * y) = other x * other y) ∧
          ∀ a, other (ofGenerator a) = assignment a) → other = map := by
  refine ⟨lift groupLaws assignment,
    ⟨lift_one groupLaws assignment, lift_mul groupLaws assignment, lift_ofGenerator groupLaws assignment⟩, ?_⟩
  rintro map ⟨mapOne, mapMul, mapGenerator⟩
  funext q
  exact Quotient.inductionOn q (agrees_on_words groupLaws assignment map mapOne mapMul mapGenerator)

end UniversalProperty
end FreeGroup
end ACZoo.NielsenSchreier.FreeWord
