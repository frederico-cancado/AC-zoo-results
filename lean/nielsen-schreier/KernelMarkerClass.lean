import FreeWordGroup
import NielsenSchreierSelection

/-!
# Free kernel bases and marker conjugacy classes

The reverse implication on page 1 of the Nielsen–Schreier preprint uses the
kernel of the block-coordinate map and one supplied free basis of that kernel.
This module constructs the actual normal kernel, transports its marker class
through the supplied free-group isomorphism, and identifies the unique word
of least marker-weight tuple. All data in the selected-word predicate depend
only on the basis, the marker, the coordinates, and the profile.
-/

namespace ACZoo.NielsenSchreier.FreeWord

universe u v w

variable {G : Type u} [One G] [Mul G] [Inv G]

/-- An integer-valued homomorphism with additive codomain. -/
structure IntegerWeight (G : Type u) [One G] [Mul G] [Inv G] where
  value : G → Int
  one : value 1 = 0
  mul : ∀ x y, value (x * y) = value x + value y
  inv : ∀ x, value x⁻¹ = -value x

private theorem inverse_unique (laws : GroupLaws G) {x y : G} (h : x * y = 1) : x = y⁻¹ := by
  calc
    x = x * 1 := (laws.mul_one x).symm
    _ = x * (y * y⁻¹) := congrArg (x * ·) (laws.mul_inv y).symm
    _ = (x * y) * y⁻¹ := (laws.assoc x y y⁻¹).symm
    _ = 1 * y⁻¹ := congrArg (· * y⁻¹) h
    _ = y⁻¹ := laws.one_mul _

private theorem inverse_product (laws : GroupLaws G) (x y : G) : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
  symm
  apply inverse_unique laws
  rw [laws.assoc, ← laws.assoc x⁻¹ x y, laws.inv_mul, laws.one_mul, laws.inv_mul]

def groupConjugate (g x : G) : G := g * x * g⁻¹

private theorem groupConjugate_product (laws : GroupLaws G) (g k x : G) :
    groupConjugate (g * k) x = groupConjugate g (groupConjugate k x) := by
  simp only [groupConjugate, inverse_product laws, laws.assoc]

theorem IntegerWeight.conjugate (weight : IntegerWeight G) (g x : G) :
    weight.value (groupConjugate g x) = weight.value x := by
  rw [groupConjugate, weight.mul, weight.mul, weight.inv]
  omega

variable {Index : Type v}

/-- The intersection of the kernels of the integer coordinate homomorphisms. -/
def CoordinateKernel (coordinate : Index → IntegerWeight G) := {g : G // ∀ i, (coordinate i).value g = 0}

namespace CoordinateKernel

variable (coordinate : Index → IntegerWeight G)

instance : One (CoordinateKernel coordinate) := ⟨⟨1, fun i => (coordinate i).one⟩⟩

instance : Mul (CoordinateKernel coordinate) where
  mul x y := ⟨x.val * y.val, fun i => by rw [(coordinate i).mul, x.property i, y.property i, Int.zero_add]⟩

instance : Inv (CoordinateKernel coordinate) where
  inv x := ⟨x.val⁻¹, fun i => by rw [(coordinate i).inv, x.property i, Int.neg_zero]⟩

theorem laws (ambient : GroupLaws G) : GroupLaws (CoordinateKernel coordinate) where
  assoc x y z := Subtype.ext (ambient.assoc x.val y.val z.val)
  one_mul x := Subtype.ext (ambient.one_mul x.val)
  mul_one x := Subtype.ext (ambient.mul_one x.val)
  inv_mul x := Subtype.ext (ambient.inv_mul x.val)
  mul_inv x := Subtype.ext (ambient.mul_inv x.val)

/-- Ambient conjugation preserves the coordinate kernel. -/
def conjugate (g : G) (x : CoordinateKernel coordinate) : CoordinateKernel coordinate :=
  ⟨groupConjugate g x.val, fun i => ((coordinate i).conjugate g x.val).trans (x.property i)⟩

variable {coordinate}

/-- Marker conjugates of elements with exactly the specified profile. -/
def MarkerClass (marker : CoordinateKernel coordinate) (profile : Index → Int)
    (q : CoordinateKernel coordinate) : Prop :=
  ∃ g : G, (∀ i, (coordinate i).value g = profile i) ∧ conjugate coordinate g marker = q

/-- Two representatives of the same coordinate profile differ by a member of the kernel. -/
theorem markerClass_iff (ambient : GroupLaws G) (marker : CoordinateKernel coordinate)
    (profile : Index → Int) (g : G) (hg : ∀ i, (coordinate i).value g = profile i)
    (q : CoordinateKernel coordinate) : MarkerClass marker profile q ↔
      ∃ k : CoordinateKernel coordinate, groupConjugate k (conjugate coordinate g marker) = q := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    have zero (i : Index) : (coordinate i).value (r * g⁻¹) = 0 := by
      rw [(coordinate i).mul, (coordinate i).inv, hr i, hg i, Int.add_right_neg]
    refine ⟨⟨r * g⁻¹, zero⟩, Subtype.ext ?_⟩
    change groupConjugate (r * g⁻¹) (groupConjugate g marker.val) = groupConjugate r marker.val
    rw [← groupConjugate_product ambient, ambient.assoc r g⁻¹ g, ambient.inv_mul, ambient.mul_one]
  · rintro ⟨k, rfl⟩
    refine ⟨k.val * g, fun i => ?_, Subtype.ext ?_⟩
    · rw [(coordinate i).mul, k.property i, Int.zero_add, hg i]
    · exact groupConjugate_product ambient k.val g marker.val

/-- A supplied free basis, expressed by an isomorphism from the free word group. -/
structure Basis (B : Type w) (coordinate : Index → IntegerWeight G) where
  toKernel : FreeGroup B → CoordinateKernel coordinate
  fromKernel : CoordinateKernel coordinate → FreeGroup B
  to_from : ∀ q, toKernel (fromKernel q) = q
  from_to : ∀ q, fromKernel (toKernel q) = q
  map_one : toKernel 1 = 1
  map_mul : ∀ x y, toKernel (x * y) = toKernel x * toKernel y

variable {B : Type w} (basis : Basis B coordinate)

theorem Basis.map_inv (ambient : GroupLaws G) (x : FreeGroup B) :
    basis.toKernel x⁻¹ = (basis.toKernel x)⁻¹ := by
  apply inverse_unique (laws coordinate ambient)
  rw [← basis.map_mul, FreeGroup.laws.inv_mul, basis.map_one]

theorem Basis.map_conjugate (ambient : GroupLaws G) (g x : FreeGroup B) :
    basis.toKernel (groupConjugate g x) = groupConjugate (basis.toKernel g) (basis.toKernel x) := by
  rw [groupConjugate, basis.map_mul, basis.map_mul, basis.map_inv ambient, groupConjugate]

theorem Basis.conjugate_iff (ambient : GroupLaws G) (x y : FreeGroup B) :
    (∃ k : CoordinateKernel coordinate, groupConjugate k (basis.toKernel x) = basis.toKernel y) ↔
      ∃ g : FreeGroup B, groupConjugate g x = y := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨basis.fromKernel k, ?_⟩
    have mapped : basis.toKernel (groupConjugate (basis.fromKernel k) x) = basis.toKernel y := by
      rw [basis.map_conjugate ambient, basis.to_from, hk]
    exact (basis.from_to _).symm.trans ((congrArg basis.fromKernel mapped).trans (basis.from_to _))
  · rintro ⟨g, rfl⟩
    exact ⟨basis.toKernel g, (basis.map_conjugate ambient g x).symm⟩

variable (markerWeight : IntegerWeight G)

/-- A signed basis letter is weighted by its image under the ambient marker homomorphism. -/
def Basis.letterWeight (letter : SignedLetter B) : Int :=
  markerWeight.value (basis.toKernel (FreeGroup.classOf [letter])).val

theorem Basis.letterWeight_inverse (ambient : GroupLaws G) (letter : SignedLetter B) :
    basis.letterWeight markerWeight letter.inverse = -basis.letterWeight markerWeight letter := by
  have h : FreeGroup.classOf [letter.inverse] = (FreeGroup.classOf [letter])⁻¹ := rfl
  unfold Basis.letterWeight
  rw [h, basis.map_inv ambient]
  exact markerWeight.inv (basis.toKernel (FreeGroup.classOf [letter])).val

theorem Basis.wordWeight (word : List (SignedLetter B)) :
    (word.map (basis.letterWeight markerWeight)).sum =
      markerWeight.value (basis.toKernel (FreeGroup.classOf word)).val := by
  induction word with
  | nil => rw [FreeGroup.classOf_nil, basis.map_one]; exact markerWeight.one.symm
  | cons letter word ih =>
    rw [show letter :: word = [letter] ++ word from rfl,
      FreeGroup.classOf_append, basis.map_mul]
    change basis.letterWeight markerWeight letter + (word.map (basis.letterWeight markerWeight)).sum =
      markerWeight.value ((basis.toKernel (FreeGroup.classOf [letter])).val *
        (basis.toKernel (FreeGroup.classOf word)).val)
    rw [markerWeight.mul, ih]
    rfl

/-- The least-weight cyclic word in the marker class, stated without choosing any
temporary representative of that class in the definition. -/
def Basis.SelectsWord (marker : CoordinateKernel coordinate) (profile : Index → Int)
    (selected : List (SignedLetter B)) : Prop :=
  CyclicallyReduced SignedLetter.inverse selected ∧
  MarkerClass marker profile (basis.toKernel (FreeGroup.classOf selected)) ∧
  ∀ w, CyclicallyReduced SignedLetter.inverse w →
    MarkerClass marker profile (basis.toKernel (FreeGroup.classOf w)) →
    ¬ w.map (basis.letterWeight markerWeight) < selected.map (basis.letterWeight markerWeight)

theorem Basis.exists_unique_selectedWord [DecidableEq B] (ambient : GroupLaws G)
    (marker : CoordinateKernel coordinate) (one : markerWeight.value marker.val = 1)
    (profile : Index → Int) (inhabitedProfile : ∃ g : G, ∀ i, (coordinate i).value g = profile i) :
    ∃ selected, basis.SelectsWord markerWeight marker profile selected ∧
      ∀ other, basis.SelectsWord markerWeight marker profile other → other = selected := by
  obtain ⟨g, hg⟩ := inhabitedProfile
  let representative := conjugate coordinate g marker
  obtain ⟨word, hWord⟩ := Quotient.exists_rep (basis.fromKernel representative)
  have hRepresentative : basis.toKernel (FreeGroup.classOf word) = representative :=
    (congrArg basis.toKernel hWord).trans (basis.to_from representative)
  have hOne : (word.map (basis.letterWeight markerWeight)).sum = 1 := by
    rw [basis.wordWeight, hRepresentative]
    exact (markerWeight.conjugate g marker.val).trans one
  have hClass (w : List (SignedLetter B)) :
      MarkerClass marker profile (basis.toKernel (FreeGroup.classOf w)) ↔
        Conjugate SignedLetter.inverse word w := by
    rw [markerClass_iff ambient marker profile g hg]
    change (∃ k, groupConjugate k representative = basis.toKernel (FreeGroup.classOf w)) ↔ _
    rw [← hRepresentative, basis.conjugate_iff ambient]
    exact (FreeGroup.conjugate_iff_group word w).symm
  obtain ⟨selected, ⟨hCyclic, hConjugate, hMin⟩, hUnique⟩ :=
    exists_unique_distinguished_conjugate SignedLetter.inverse (basis.letterWeight markerWeight)
      SignedLetter.inverse_inverse SignedLetter.inverse_ne_self (basis.letterWeight_inverse markerWeight ambient)
      word hOne
  refine ⟨selected, ⟨hCyclic, (hClass selected).mpr hConjugate, ?_⟩, ?_⟩
  · intro w hw hMarker
    exact hMin w hw ((hClass w).mp hMarker)
  · rintro w ⟨hw, hMarker, hOtherMin⟩
    exact hUnique w ⟨hw, (hClass w).mp hMarker, fun z hz hConj => hOtherMin z hz ((hClass z).mpr hConj)⟩

end CoordinateKernel
end ACZoo.NielsenSchreier.FreeWord
