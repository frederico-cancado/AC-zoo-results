import KernelBasisChoice
import SchreierRewriting

/-!
# The local surjection criterion for a free kernel

For `r : X → Y`, the ambient group is free on `Option X`. The fresh generator
`none` maps to the identity and each generator `some x` maps to the generator
`r x` of the free group on `Y`. This is the projection on page 3 of the
Nielsen–Schreier preprint. The subgroup in this module is its actual group
kernel.

Both directions are checked for the signed-word quotients. The reverse
direction constructs the canonical section as a unique decoding relation
before using Lean's choice operator to package that relation as a function.
An interpretation of the relation and Replacement within first-order ZF is
separate from this typed result.
-/

namespace ACZoo.NielsenSchreier.FreeWord.LocalSurjection

open Schreier Schreier.Rewriting

universe u v

variable {X : Type u} {Y : Type v} (r : X → Y)

abbrev Ambient (X : Type u) := FreeGroup (Option X)

def generatorImage (x : Option X) : FreeGroup Y :=
  match x with
  | none => 1
  | some a => FreeGroup.ofGenerator (r a)

/-- The free-group homomorphism specified in the manuscript. -/
def projection : Ambient X → FreeGroup Y := FreeGroup.lift FreeGroup.laws (generatorImage r)

theorem projection_one : projection r 1 = 1 := FreeGroup.lift_one _ _

theorem projection_mul (g h : Ambient X) : projection r (g * h) = projection r g * projection r h :=
  FreeGroup.lift_mul _ _ g h

theorem projection_inv (g : Ambient X) : projection r g⁻¹ = (projection r g)⁻¹ := FreeGroup.lift_inv _ _ g

theorem projection_generator (x : Option X) : projection r (FreeGroup.ofGenerator x) = generatorImage r x :=
  FreeGroup.lift_ofGenerator _ _ x

theorem projection_marker : projection r (FreeGroup.ofGenerator none) = 1 := projection_generator r none

private theorem inverse_one {G : Type u} [One G] [Mul G] [Inv G]
    (laws : GroupLaws G) : (1 : G)⁻¹ = 1 := by
  have h := laws.inv_mul 1
  rwa [laws.mul_one] at h

/-- The actual normal subgroup cut out by `projection r`. -/
def kernel : Subgroup (Ambient X) where
  mem g := projection r g = 1
  one := projection_one r
  mul {g h} hg hh := by rw [projection_mul, hg, hh, FreeGroup.laws.one_mul]
  inv {g} hg := by rw [projection_inv, hg, inverse_one FreeGroup.laws]

theorem kernel_normal (g : Ambient X) {h : Ambient X} (hh : (kernel r).mem h) :
    (kernel r).mem (g * h * g⁻¹) := by
  change projection r h = 1 at hh
  change projection r (g * h * g⁻¹) = 1
  rw [projection_mul, projection_mul, projection_inv, hh, FreeGroup.laws.mul_one, FreeGroup.laws.mul_inv]

theorem rightCoset_iff_projection (g h : Ambient X) :
    RightCoset (kernel r) g h ↔ projection r g = projection r h := by
  change projection r (g * h⁻¹) = 1 ↔ projection r g = projection r h
  rw [projection_mul, projection_inv]
  constructor
  · intro same
    have h := congrArg (· * projection r h) same
    simpa only [FreeGroup.laws.assoc, FreeGroup.laws.inv_mul, FreeGroup.laws.one_mul, FreeGroup.laws.mul_one] using h
  · intro same
    rw [same, FreeGroup.laws.mul_inv]

def HasSection : Prop := ∃ sectionMap : Y → X, ∀ y, r (sectionMap y) = y

private def liftLetter (sectionMap : Y → X) (a : SignedLetter Y) : SignedLetter (Option X) :=
  (some (sectionMap a.1), a.2)

private theorem liftLetter_injective {sectionMap : Y → X}
    (sectionLaw : ∀ y, r (sectionMap y) = y) {a b : SignedLetter Y}
    (same : liftLetter sectionMap a = liftLetter sectionMap b) : a = b := by
  have payload := Option.some.inj (congrArg Prod.fst same)
  have tag := (sectionLaw a.1).symm.trans ((congrArg r payload).trans (sectionLaw b.1))
  have sign := congrArg (fun a : SignedLetter (Option X) => a.2) same
  exact Prod.ext tag sign

private theorem reduced_liftWord {sectionMap : Y → X} (sectionLaw : ∀ y, r (sectionMap y) = y)
    {word : List (SignedLetter Y)} (red : Reduced SignedLetter.inverse word) :
    Reduced SignedLetter.inverse (word.map (liftLetter sectionMap)) := by
  induction word with
  | nil => trivial
  | cons a word ih =>
    cases word with
    | nil => trivial
    | cons b word =>
      refine ⟨?_, ih (reduced_tail SignedLetter.inverse red)⟩
      intro cancel
      have equal : liftLetter sectionMap a.inverse = liftLetter sectionMap b := cancel
      exact red.1 (liftLetter_injective r sectionLaw equal)

private theorem projection_liftLetter (sectionMap : Y → X) (sectionLaw : ∀ y, r (sectionMap y) = y)
    (a : SignedLetter Y) : projection r (FreeGroup.classOf [liftLetter sectionMap a]) = FreeGroup.classOf [a] := by
  obtain ⟨a, sign⟩ := a
  cases sign
  · change projection r (FreeGroup.classOf [(some (sectionMap a), false)]) = FreeGroup.classOf [(a, false)]
    rw [FreeGroup.classOf_negative, FreeGroup.classOf_negative, projection_inv, projection_generator]
    simp [generatorImage, sectionLaw]
  · change projection r (FreeGroup.ofGenerator (some (sectionMap a))) = FreeGroup.ofGenerator a
    rw [projection_generator]
    simp [generatorImage, sectionLaw]

private theorem projection_liftWord (sectionMap : Y → X) (sectionLaw : ∀ y, r (sectionMap y) = y)
    (word : List (SignedLetter Y)) :
    projection r (FreeGroup.classOf (word.map (liftLetter sectionMap))) = FreeGroup.classOf word := by
  induction word with
  | nil => exact projection_one r
  | cons a word ih =>
    change projection r (FreeGroup.classOf [liftLetter sectionMap a] *
      FreeGroup.classOf (word.map (liftLetter sectionMap))) = FreeGroup.classOf [a] * FreeGroup.classOf word
    rw [projection_mul, projection_liftLetter r sectionMap sectionLaw, ih]

private theorem reducedSpelling_classOf {A : Type u} [DecidableEq A] {word : List (SignedLetter A)}
    (red : Reduced SignedLetter.inverse word) : FreeGroup.reducedSpelling (FreeGroup.classOf word) = word :=
  normalize_eq_of_reduced SignedLetter.inverse red

private theorem classOf_reducedSpelling {A : Type u} [DecidableEq A] (g : FreeGroup A) :
    FreeGroup.classOf (FreeGroup.reducedSpelling g) = g :=
  Quotient.inductionOn g (fun word => (FreeGroup.classOf_eq_iff.mpr
    (equivalent_normalize SignedLetter.inverse word)).symm)

private theorem reduced_reducedSpelling {A : Type u} [DecidableEq A] (g : FreeGroup A) :
    Reduced SignedLetter.inverse (FreeGroup.reducedSpelling g) :=
  Quotient.inductionOn g (normalize_reduced SignedLetter.inverse)

section GivenSection

variable [DecidableEq Y]

private def liftSpelling (sectionMap : Y → X) (g : Ambient X) : List (SignedLetter (Option X)) :=
  (FreeGroup.reducedSpelling (projection r g)).map (liftLetter sectionMap)

/-- A section lifts each reduced target spelling to a right-coset representative of the kernel. -/
def sectionTransversal (sectionMap : Y → X) (sectionLaw : ∀ y, r (sectionMap y) = y) : Transversal (kernel r) where
  representative g := FreeGroup.classOf (liftSpelling r sectionMap g)
  sameCoset g := (rightCoset_iff_projection r _ _).mpr
    ((projection_liftWord r sectionMap sectionLaw _).trans (classOf_reducedSpelling (projection r g)))
  constant {g h} same := by
    have maps := (rightCoset_iff_projection r g h).mp same
    simp only [liftSpelling, maps]
  normalized := by
    unfold liftSpelling
    rw [projection_one]
    rfl

/-- The lifted spellings are prefix-closed because reduced target spellings are. -/
def sectionPrefixSpelling (sectionMap : Y → X) (sectionLaw : ∀ y, r (sectionMap y) = y) :
    PrefixSpelling (sectionTransversal r sectionMap sectionLaw) where
  spelling := liftSpelling r sectionMap
  represents _ := rfl
  prefix_fixed g before after h := by
    have hMap : (FreeGroup.reducedSpelling (projection r g)).map (liftLetter sectionMap) = before ++ after := h
    obtain ⟨left, right, hTarget, hBefore, _⟩ := List.map_eq_append_iff.mp hMap
    have red := reduced_reducedSpelling (projection r g)
    rw [hTarget] at red
    have redLeft := reduced_head_of_append SignedLetter.inverse red
    change FreeGroup.classOf (liftSpelling r sectionMap (FreeGroup.classOf before)) = FreeGroup.classOf before
    unfold liftSpelling
    rw [← hBefore, projection_liftWord r sectionMap sectionLaw, reducedSpelling_classOf redLeft]

/-- Lifting a reduced target word along the section produces a reduced ambient word. -/
theorem sectionPrefixSpelling_reduced (sectionMap : Y → X) (sectionLaw : ∀ y, r (sectionMap y) = y)
    (g : Ambient X) : Reduced SignedLetter.inverse ((sectionPrefixSpelling r sectionMap sectionLaw).spelling g) :=
  reduced_liftWord r sectionLaw (reduced_reducedSpelling (projection r g))

/-- The section gives a free Schreier basis of the exact kernel, without assuming a well-order on `X`. -/
noncomputable def kernelBasisOfSection (sectionMap : Y → X) (sectionLaw : ∀ y, r (sectionMap y) = y) :
    FreeBasis (kernel r) := by
  classical
  exact freeBasis (sectionTransversal r sectionMap sectionLaw) (sectionPrefixSpelling r sectionMap sectionLaw)

theorem kernel_free_of_section (h : HasSection r) : Nonempty (FreeBasis (kernel r)) := by
  obtain ⟨sectionMap, sectionLaw⟩ := h
  exact ⟨kernelBasisOfSection r sectionMap sectionLaw⟩

end GivenSection

private theorem inverse_unique {G : Type u} [One G] [Mul G] [Inv G]
    (laws : GroupLaws G) {x y : G} (h : x * y = 1) : x = y⁻¹ := by
  calc
    x = x * 1 := (laws.mul_one _).symm
    _ = x * (y * y⁻¹) := congrArg (x * ·) (laws.mul_inv y).symm
    _ = (x * y) * y⁻¹ := (laws.assoc _ _ _).symm
    _ = 1 * y⁻¹ := congrArg (· * y⁻¹) h
    _ = y⁻¹ := laws.one_mul _

private theorem inverse_product {G : Type u} [One G] [Mul G] [Inv G]
    (laws : GroupLaws G) (x y : G) : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
  symm
  apply inverse_unique laws
  rw [laws.assoc, ← laws.assoc x⁻¹ x y, laws.inv_mul, laws.one_mul, laws.inv_mul]

private theorem conjugate_product {G : Type u} [One G] [Mul G] [Inv G]
    (laws : GroupLaws G) (g h x : G) :
    groupConjugate (g * h) x = groupConjugate g (groupConjugate h x) := by
  simp only [groupConjugate, inverse_product laws, laws.assoc]

/-- Conjugating the fresh marker gives a member of the exact normal kernel. -/
def markerConjugate (g : Ambient X) : Member (kernel r) :=
  ⟨groupConjugate g (FreeGroup.ofGenerator none), kernel_normal r g (projection_marker r)⟩

/-- The marker conjugacy class indexed by one generator of the target free group. -/
def MarkerFiber (y : Y) (q : Member (kernel r)) : Prop :=
  ∃ g : Ambient X, projection r g = FreeGroup.ofGenerator y ∧ markerConjugate r g = q

theorem markerFiber_iff_conjugate {y : Y} {g : Ambient X} (hg : projection r g = FreeGroup.ofGenerator y)
    (q : Member (kernel r)) : MarkerFiber r y q ↔
      ∃ k : Member (kernel r), groupConjugate k (markerConjugate r g) = q := by
  constructor
  · rintro ⟨g', hg', rfl⟩
    have hKernel : (kernel r).mem (g' * g⁻¹) :=
      (rightCoset_iff_projection r g' g).mpr (hg'.trans hg.symm)
    refine ⟨⟨g' * g⁻¹, hKernel⟩, Subtype.ext ?_⟩
    change groupConjugate (g' * g⁻¹) (groupConjugate g (FreeGroup.ofGenerator none)) =
      groupConjugate g' (FreeGroup.ofGenerator none)
    rw [← conjugate_product FreeGroup.laws, FreeGroup.laws.assoc g' g⁻¹ g,
      FreeGroup.laws.inv_mul, FreeGroup.laws.mul_one]
  · rintro ⟨k, rfl⟩
    refine ⟨k.val * g, ?_, Subtype.ext ?_⟩
    · have hk : projection r k.val = 1 := k.property
      rw [projection_mul, hk, FreeGroup.laws.one_mul, hg]
    · exact conjugate_product FreeGroup.laws _ _ _

private def markerWeight : IntegerWeight (Ambient X) :=
  FreeGroup.integerWeight fun a => match a with
    | none => 1
    | some _ => 0

private theorem markerWeight_conjugate (g : Ambient X) :
    (markerWeight (X := X)).value (markerConjugate r g).val = 1 :=
  ((markerWeight (X := X)).conjugate g (FreeGroup.ofGenerator none)).trans
    (FreeGroup.integerWeight_ofGenerator _ none)

variable (basis : FreeBasis (kernel r))

private theorem basis_evaluate_inv (x : FreeGroup basis.Alphabet) :
    basis.evaluate x⁻¹ = (basis.evaluate x)⁻¹ := by
  apply inverse_unique member_laws
  rw [← basis.evaluate_mul, FreeGroup.laws.inv_mul, basis.evaluate_one]

private theorem basis_evaluate_conjugate (g x : FreeGroup basis.Alphabet) :
    basis.evaluate (groupConjugate g x) = groupConjugate (basis.evaluate g) (basis.evaluate x) := by
  rw [groupConjugate, basis.evaluate_mul, basis.evaluate_mul, basis_evaluate_inv r basis, groupConjugate]

private theorem basis_conjugate_iff (x y : FreeGroup basis.Alphabet) :
    (∃ k : Member (kernel r), groupConjugate k (basis.evaluate x) = basis.evaluate y) ↔
      ∃ g : FreeGroup basis.Alphabet, groupConjugate g x = y := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨basis.rewrite k, ?_⟩
    have mapped : basis.evaluate (groupConjugate (basis.rewrite k) x) = basis.evaluate y := by
      rw [basis_evaluate_conjugate r basis, basis.evaluate_rewrite, hk]
    exact (basis.rewrite_evaluate _).symm.trans ((congrArg basis.rewrite mapped).trans (basis.rewrite_evaluate _))
  · rintro ⟨g, rfl⟩
    exact ⟨basis.evaluate g, (basis_evaluate_conjugate r basis g x).symm⟩

private def basisWeight (a : SignedLetter basis.Alphabet) : Int :=
  markerWeight.value (basis.evaluate (FreeGroup.classOf [a])).val

private theorem basisWeight_inverse (a : SignedLetter basis.Alphabet) :
    basisWeight r basis a.inverse = -basisWeight r basis a := by
  have h : FreeGroup.classOf [a.inverse] = (FreeGroup.classOf [a])⁻¹ := rfl
  unfold basisWeight
  rw [h, basis_evaluate_inv r basis]
  exact markerWeight.inv (basis.evaluate (FreeGroup.classOf [a])).val

private theorem basisWeight_word (word : List (SignedLetter basis.Alphabet)) :
    (word.map (basisWeight r basis)).sum = markerWeight.value (basis.evaluate (FreeGroup.classOf word)).val := by
  induction word with
  | nil => rw [FreeGroup.classOf_nil, basis.evaluate_one]; exact markerWeight.one.symm
  | cons a word ih =>
    rw [show a :: word = [a] ++ word from rfl,
      FreeGroup.classOf_append, basis.evaluate_mul]
    change basisWeight r basis a + (word.map (basisWeight r basis)).sum =
      markerWeight.value ((basis.evaluate (FreeGroup.classOf [a])).val *
        (basis.evaluate (FreeGroup.classOf word)).val)
    rw [markerWeight.mul, ih]
    rfl

/-- The least-weight cyclically reduced basis word in the marker class for `y`. -/
def SelectsWord (y : Y) (word : List (SignedLetter basis.Alphabet)) : Prop :=
  CyclicallyReduced SignedLetter.inverse word ∧
  MarkerFiber r y (basis.evaluate (FreeGroup.classOf word)) ∧
  ∀ other, CyclicallyReduced SignedLetter.inverse other →
    MarkerFiber r y (basis.evaluate (FreeGroup.classOf other)) →
      ¬ other.map (basisWeight r basis) < word.map (basisWeight r basis)

theorem exists_unique_selectedWord [DecidableEq basis.Alphabet] {y : Y}
    (inhabitedFiber : ∃ x : X, r x = y) :
    ∃ word, SelectsWord r basis y word ∧ ∀ other, SelectsWord r basis y other → other = word := by
  obtain ⟨x, rfl⟩ := inhabitedFiber
  let g := FreeGroup.ofGenerator (some x)
  let initial := markerConjugate r g
  have hg : projection r g = FreeGroup.ofGenerator (r x) := projection_generator r (some x)
  obtain ⟨word, hWord⟩ := Quotient.exists_rep (basis.rewrite initial)
  have hInitial : basis.evaluate (FreeGroup.classOf word) = initial :=
    (congrArg basis.evaluate hWord).trans (basis.evaluate_rewrite initial)
  have hWeight : (word.map (basisWeight r basis)).sum = 1 := by
    rw [basisWeight_word, hInitial]
    exact markerWeight_conjugate r g
  have hClass (w : List (SignedLetter basis.Alphabet)) :
      MarkerFiber r (r x) (basis.evaluate (FreeGroup.classOf w)) ↔ Conjugate SignedLetter.inverse word w := by
    rw [markerFiber_iff_conjugate r hg]
    change (∃ k, groupConjugate k initial = basis.evaluate (FreeGroup.classOf w)) ↔ _
    rw [← hInitial, basis_conjugate_iff r basis]
    exact (FreeGroup.conjugate_iff_group word w).symm
  obtain ⟨least, ⟨hRed, hConj, hMin⟩, unique⟩ := exists_unique_distinguished_conjugate SignedLetter.inverse
    (basisWeight r basis) SignedLetter.inverse_inverse SignedLetter.inverse_ne_self (basisWeight_inverse r basis)
    word hWeight
  refine ⟨least, ⟨hRed, (hClass least).mpr hConj, ?_⟩, ?_⟩
  · intro other hOther hFiber
    exact hMin other hOther ((hClass other).mp hFiber)
  · rintro other ⟨hOther, hFiber, hMinOther⟩
    exact unique other ⟨hOther, (hClass other).mp hFiber, fun z hz hConjZ => hMinOther z hz ((hClass z).mpr hConjZ)⟩

section MarkerDecoding

variable [DecidableEq Y]

private def targetCoordinate (y : Y) : IntegerWeight (FreeGroup Y) :=
  FreeGroup.integerWeight fun z => if z = y then 1 else 0

private def fiberCoordinate (y : Y) : IntegerWeight (Ambient X) where
  value g := (targetCoordinate y).value (projection r g)
  one := by rw [projection_one, (targetCoordinate y).one]
  mul g h := by rw [projection_mul, (targetCoordinate y).mul]
  inv g := by rw [projection_inv, (targetCoordinate y).inv]

private def signedFiberCoordinate (y : Y) (a : SignedLetter (Option X)) : Int :=
  (fiberCoordinate r y).value (FreeGroup.classOf [a])

private theorem signedFiberCoordinate_inverse (y : Y) (a : SignedLetter (Option X)) :
    signedFiberCoordinate r y a.inverse = -signedFiberCoordinate r y a :=
  (fiberCoordinate r y).inv (FreeGroup.classOf [a])

private theorem generator_fiberCoordinate (y : Y) (a : Option X) :
    (fiberCoordinate r y).value (FreeGroup.ofGenerator a) = match a with
      | none => 0
      | some x => if r x = y then 1 else 0 := by
  change (targetCoordinate y).value (projection r (FreeGroup.ofGenerator a)) = _
  rw [projection_generator]
  cases a with
  | none => exact (targetCoordinate y).one
  | some x => exact FreeGroup.integerWeight_ofGenerator _ (r x)

private def inFiber (y : Y) (a : SignedLetter (Option X)) : Bool :=
  match a.1 with
  | none => false
  | some x => decide (r x = y)

private theorem signedFiberCoordinate_zero_outside (y : Y) (a : SignedLetter (Option X))
    (outside : inFiber r y a = false) : signedFiberCoordinate r y a = 0 := by
  have genZero (g : Option X) (h : inFiber r y (g, true) = false) :
      (fiberCoordinate r y).value (FreeGroup.ofGenerator g) = 0 := by
    rw [generator_fiberCoordinate]
    cases g with
    | none => rfl
    | some x =>
      have notIn : r x ≠ y := fun equal => by simp [inFiber, equal] at h
      simp [notIn]
  obtain ⟨g, sign⟩ := a
  cases sign
  · unfold signedFiberCoordinate
    rw [FreeGroup.classOf_negative, (fiberCoordinate r y).inv, genZero g outside, Int.neg_zero]
  · exact genZero g outside

variable [DecidableEq X]

/-- Decode the first signed generator over `y` in the recovered prefix of the ambient marker word. -/
def decodeMember (y : Y) (q : Member (kernel r)) : Option X :=
  ((markerPrefix (FreeGroup.reducedSpelling q.val)).find? (inFiber r y)).bind Prod.fst

theorem decodeMember_exists {y : Y} {q : Member (kernel r)} (h : MarkerFiber r y q) :
    ∃ x, decodeMember r y q = some x ∧ r x = y := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨word, rfl⟩ := Quotient.exists_rep g
  have one : (word.map (signedFiberCoordinate r y)).sum = 1 := by
    change (word.map (fun letter => (fiberCoordinate r y).value (FreeGroup.classOf [letter]))).sum = 1
    rw [FreeGroup.integerWeight_word]
    change (targetCoordinate y).value (projection r (FreeGroup.classOf word)) = 1
    change projection r (FreeGroup.classOf word) = FreeGroup.ofGenerator y at hg
    rw [hg, targetCoordinate, FreeGroup.integerWeight_ofGenerator]
    simp
  have zero : signedFiberCoordinate r y (none, true) = 0 := generator_fiberCoordinate r y none
  obtain ⟨letter, hFound, hIn⟩ := marker_decodes_block_letter SignedLetter.inverse (none, true)
    SignedLetter.inverse_inverse (signedFiberCoordinate r y) (signedFiberCoordinate_inverse r y)
    zero (inFiber r y) (signedFiberCoordinate_zero_outside r y) word one
  obtain ⟨x, sign⟩ := letter
  cases x with
  | none => cases hIn
  | some x =>
    refine ⟨x, ?_, of_decide_eq_true hIn⟩
    change ((markerPrefix (normalize SignedLetter.inverse
      (conjugateSpelling SignedLetter.inverse word [(none, true)]))).find? (inFiber r y)).bind Prod.fst = some x
    rw [hFound]
    rfl

/-- The first member decoded from the unique least-weight marker word in the given free basis. -/
def SelectsMember (y : Y) (x : X) : Prop :=
  ∃ word, SelectsWord r basis y word ∧ decodeMember r y (basis.evaluate (FreeGroup.classOf word)) = some x

/-- The section is specified by a total, single-valued relation from one supplied free basis of
the exact kernel. Its outputs are in the appropriate fibers. -/
theorem exists_unique_selectedMember [DecidableEq basis.Alphabet] (onto : ∀ y, ∃ x, r x = y) :
    ∀ y, ∃ x, SelectsMember r basis y x ∧ r x = y ∧
      ∀ other, SelectsMember r basis y other → other = x := by
  intro y
  obtain ⟨word, hWord, hUnique⟩ := exists_unique_selectedWord r basis (onto y)
  obtain ⟨x, hx, hxFiber⟩ := decodeMember_exists r hWord.2.1
  refine ⟨x, ⟨word, hWord, hx⟩, hxFiber, ?_⟩
  rintro other ⟨otherWord, hOtherWord, hOther⟩
  rw [hUnique otherWord hOtherWord, hx] at hOther
  exact (Option.some.inj hOther).symm

end MarkerDecoding

/-- Package the uniquely defined relation as a function in Lean's metatheory. -/
theorem hasSection_of_freeKernel (onto : ∀ y, ∃ x, r x = y) (free : Nonempty (FreeBasis (kernel r))) :
    HasSection r := by
  classical
  obtain ⟨basis⟩ := free
  have selected := exists_unique_selectedMember r basis onto
  exact ⟨fun y => Classical.choose (selected y), fun y => (Classical.choose_spec (selected y)).2.1⟩

/-- For a surjection, the exact kernel in the manuscript is free precisely when the map has a section. -/
theorem kernel_free_iff_section (onto : ∀ y, ∃ x, r x = y) :
    Nonempty (FreeBasis (kernel r)) ↔ HasSection r := by
  classical
  exact ⟨hasSection_of_freeKernel r onto, kernel_free_of_section r⟩

/-- info: 'ACZoo.NielsenSchreier.FreeWord.LocalSurjection.sectionPrefixSpelling_reduced' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms sectionPrefixSpelling_reduced

/-- info: 'ACZoo.NielsenSchreier.FreeWord.LocalSurjection.exists_unique_selectedMember' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms exists_unique_selectedMember

/--
info: 'ACZoo.NielsenSchreier.FreeWord.LocalSurjection.kernel_free_iff_section' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernel_free_iff_section

end ACZoo.NielsenSchreier.FreeWord.LocalSurjection
