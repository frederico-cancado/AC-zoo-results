import InternalCardinalNormalForm

/-!
# Canonical ordinal profiles and their internal range

For a given set, the first coordinate is the least ordinal admitting any
ordinal second coordinate in a cardinal normal form. The second coordinate
is then the least ordinal witnessing a normal form for that first coordinate.
Replacement collects the canonical ordered pairs. The computation chooses
ordinal pairs only. The bijections in the cardinal-form formula remain
existential witnesses and are not selected across the family.
-/

namespace OAI.PartitionConsistency.InternalCardinalProfiles

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalOrdinalOrder
open InternalCardinalNormalForm

variable {M : Type*} (E : M → M → Prop)

/-- The first coordinate admits an ordinal second coordinate. -/
def admitsSecond {n : ℕ} (A l r X α : Fin n) : Formula n :=
  rename ![A, l, r, X, α] (.ex ((ordinal 5).conj (cardinalForm 0 1 2 3 4 5)) : Formula 5)

theorem realize_admitsSecond {n : ℕ} (v : Fin n → M) (A l r X α : Fin n) :
    Realize E v (admitsSecond A l r X α) ↔
      ∃ β, Realize E ![β] (ordinal 0) ∧ CardinalForm E (v A) (v l) (v r) (v X) (v α) β := by
  simp only [admitsSecond, realize_rename, Realize]
  refine exists_congr fun β => ?_
  let env : Fin 6 → M := Fin.snoc (v ∘ ![A, l, r, X, α]) β
  exact and_congr (ordinal_normalize E env 5) (realize_cardinalForm E env 0 1 2 3 4 5)

/-- No ordinal admitting a second coordinate is a member of the proposed first coordinate. -/
def noSmallerFirst {n : ℕ} (A l r X α : Fin n) : Formula n :=
  rename ![A, l, r, X, α] (.all ((ordinal 5).imp
    ((admitsSecond 0 1 2 3 5).imp (Formula.mem 5 4).neg)) : Formula 5)

theorem realize_noSmallerFirst {n : ℕ} (v : Fin n → M) (A l r X α : Fin n) :
    Realize E v (noSmallerFirst A l r X α) ↔
      ∀ a, Realize E ![a] (ordinal 0) →
        (∃ b, Realize E ![b] (ordinal 0) ∧ CardinalForm E (v A) (v l) (v r) (v X) a b) → ¬ E a (v α) := by
  simp only [noSmallerFirst, realize_rename, Realize]
  refine forall_congr' fun a => ?_
  let env : Fin 6 → M := Fin.snoc (v ∘ ![A, l, r, X, α]) a
  exact imp_congr (ordinal_normalize E env 5)
    (imp_congr (realize_admitsSecond E env 0 1 2 3 5) Iff.rfl)

/-- No smaller ordinal is a second coordinate for the supplied first coordinate. -/
def noSmallerSecond {n : ℕ} (A l r X α β : Fin n) : Formula n :=
  rename ![A, l, r, X, α, β] (.all ((ordinal 6).imp
    ((cardinalForm 0 1 2 3 4 6).imp (Formula.mem 6 5).neg)) : Formula 6)

theorem realize_noSmallerSecond {n : ℕ} (v : Fin n → M) (A l r X α β : Fin n) :
    Realize E v (noSmallerSecond A l r X α β) ↔
      ∀ b, Realize E ![b] (ordinal 0) → CardinalForm E (v A) (v l) (v r) (v X) (v α) b → ¬ E b (v β) := by
  simp only [noSmallerSecond, realize_rename, Realize]
  refine forall_congr' fun b => ?_
  let env : Fin 7 → M := Fin.snoc (v ∘ ![A, l, r, X, α, β]) b
  exact imp_congr (ordinal_normalize E env 6)
    (imp_congr (realize_cardinalForm E env 0 1 2 3 4 6) Iff.rfl)

/-- The two ordinal coordinates of the canonical profile and their leastness conditions. -/
def CanonicalCoordinates (A l r X α β : M) : Prop :=
  Realize E ![α] (ordinal 0) ∧ Realize E ![β] (ordinal 0) ∧ CardinalForm E A l r X α β ∧
    (∀ a, Realize E ![a] (ordinal 0) →
      (∃ b, Realize E ![b] (ordinal 0) ∧ CardinalForm E A l r X a b) → ¬ E a α) ∧
    ∀ b, Realize E ![b] (ordinal 0) → CardinalForm E A l r X α b → ¬ E b β

def canonicalCoordinates {n : ℕ} (A l r X α β : Fin n) : Formula n :=
  (ordinal α).conj ((ordinal β).conj ((cardinalForm A l r X α β).conj
    ((noSmallerFirst A l r X α).conj (noSmallerSecond A l r X α β))))

theorem realize_canonicalCoordinates {n : ℕ} (v : Fin n → M) (A l r X α β : Fin n) :
    Realize E v (canonicalCoordinates A l r X α β) ↔ CanonicalCoordinates E (v A) (v l) (v r) (v X) (v α) (v β) := by
  simp only [canonicalCoordinates, CanonicalCoordinates, Realize, realize_cardinalForm,
    realize_noSmallerFirst, realize_noSmallerSecond]
  exact and_congr (ordinal_normalize E v α) (and_congr (ordinal_normalize E v β) Iff.rfl)

/-- The canonical ordinal coordinates are coded as a single internal Kuratowski pair. -/
def canonicalProfile {n : ℕ} (A l r X code : Fin n) : Formula n :=
  rename ![A, l, r, X, code] (.ex (.ex ((orderedPair 4 5 6).conj
    (canonicalCoordinates 0 1 2 3 5 6))) : Formula 5)

def CanonicalProfile (A l r X code : M) : Prop :=
  ∃ α β, OrderedPairSpec E code α β ∧ CanonicalCoordinates E A l r X α β

theorem realize_canonicalProfile {n : ℕ} (v : Fin n → M) (A l r X code : Fin n) :
    Realize E v (canonicalProfile A l r X code) ↔ CanonicalProfile E (v A) (v l) (v r) (v X) (v code) := by
  simp only [canonicalProfile, CanonicalProfile, realize_rename, Realize,
    realize_orderedPair, realize_canonicalCoordinates]
  rfl

/-- A cardinal-form witness supplies a unique canonical profile code for the set. -/
theorem existsUnique_canonicalProfile (model : Models E ZF) {A l r X : M}
    (given : ∃ α β, Realize E ![α] (ordinal 0) ∧ Realize E ![β] (ordinal 0) ∧ CardinalForm E A l r X α β) :
    ∃! code, CanonicalProfile E A l r X code := by
  let first : Formula 5 := admitsSecond 0 1 2 3 4
  have firstAt (a : M) : Realize E (Fin.snoc ![A, l, r, X] a) first ↔
      ∃ b, Realize E ![b] (ordinal 0) ∧ CardinalForm E A l r X a b :=
    realize_admitsSecond E (Fin.snoc ![A, l, r, X] a) 0 1 2 3 4
  obtain ⟨α₀, β₀, ordα₀, ordβ₀, form₀⟩ := given
  obtain ⟨α, ⟨ordα, foundα, minimalα⟩, uniqueα⟩ := existsUnique_leastOrdinal E model first ![A, l, r, X]
    ⟨α₀, ordα₀, (firstAt α₀).mpr ⟨β₀, ordβ₀, form₀⟩⟩
  let second : Formula 6 := cardinalForm 0 1 2 3 4 5
  have secondAt (b : M) : Realize E (Fin.snoc ![A, l, r, X, α] b) second ↔ CardinalForm E A l r X α b :=
    realize_cardinalForm E (Fin.snoc ![A, l, r, X, α] b) 0 1 2 3 4 5
  obtain ⟨witness, witnessOrd, witnessForm⟩ := (firstAt α).mp foundα
  obtain ⟨β, ⟨ordβ, foundβ, minimalβ⟩, uniqueβ⟩ := existsUnique_leastOrdinal E model second ![A, l, r, X, α]
    ⟨witness, witnessOrd, (secondAt witness).mpr witnessForm⟩
  obtain ⟨code, pair⟩ := orderedPair_exists E model α β
  refine ⟨code, ⟨α, β, pair, ordα, ordβ, (secondAt β).mp foundβ, ?_, ?_⟩, ?_⟩
  · exact fun a ordA foundA => minimalα a ordA ((firstAt a).mpr foundA)
  · exact fun b ordB foundB => minimalβ b ordB ((secondAt b).mpr foundB)
  · rintro other ⟨a, b, otherPair, ordA, ordB, form, leastA, leastB⟩
    have firstEq : a = α := uniqueα a ⟨ordA, (firstAt a).mpr ⟨b, ordB, form⟩,
      fun c ordC foundC => leastA c ordC ((firstAt c).mp foundC)⟩
    subst a
    have secondEq : b = β := uniqueβ b ⟨ordB, (secondAt b).mpr form,
      fun c ordC foundC => leastB c ordC ((secondAt c).mp foundC)⟩
    subst b
    exact orderedPair_unique E model otherPair pair

/-- Any coordinates decoding the canonical pair have the indicated ordinality and cardinal form. -/
theorem canonicalProfile_coordinates {A l r X code α β : M}
    (h : CanonicalProfile E A l r X code) (pair : OrderedPairSpec E code α β) :
    Realize E ![α] (ordinal 0) ∧ Realize E ![β] (ordinal 0) ∧ CardinalForm E A l r X α β := by
  obtain ⟨a, b, otherPair, ordA, ordB, form, _, _⟩ := h
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair otherPair
  exact ⟨ordA, ordB, form⟩

/-- Replacement and range collection give a surjection from the family onto
its internal set of canonical ordinal pairs. Every graph edge and every range
element have the indicated profile specification. -/
theorem collect_profiles (model : Models E ZF) {A l r family : M}
    (given : ∀ X, E X family → ∃ α β, Realize E ![α] (ordinal 0) ∧
      Realize E ![β] (ordinal 0) ∧ CardinalForm E A l r X α β) :
    ∃ graph profiles, Realize E ![graph, family, profiles] (surjection 0 1 2) ∧
      (∀ X code, EdgeSpec E graph X code ↔ E X family ∧ CanonicalProfile E A l r X code) ∧
      ∀ code, E code profiles → ∃ α β, OrderedPairSpec E code α β ∧
        Realize E ![α] (ordinal 0) ∧ Realize E ![β] (ordinal 0) := by
  let φ : Formula 5 := canonicalProfile 0 1 2 3 4
  let v : Fin 3 → M := ![A, l, r]
  have atCode (X code : M) : Realize E (Fin.snoc (Fin.snoc v X) code) φ ↔ CanonicalProfile E A l r X code :=
    realize_canonicalProfile E (Fin.snoc (Fin.snoc v X) code) 0 1 2 3 4
  obtain ⟨graph, hGraph, hEdges⟩ := exists_functionGraph E model φ v family (by
    intro X hX
    obtain ⟨code, hCode, unique⟩ := existsUnique_canonicalProfile E model (given X hX)
    exact ⟨code, (atCode X code).mpr hCode, fun other h => unique other ((atCode X other).mp h)⟩)
  obtain ⟨profiles, hImage⟩ := exists_image E model (d := family) hGraph (fun _ h => h)
  have hExact (X code : M) : EdgeSpec E graph X code ↔ E X family ∧ CanonicalProfile E A l r X code :=
    ((realize_edge E ![graph, X, code] 0 1 2).symm.trans (hEdges X code)).trans
      (and_congr_right fun _ => atCode X code)
  have hMap : Realize E ![graph, family, profiles] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![graph, family, profiles] 0 1 2).mpr ⟨hGraph,
      fun X code hX h => (hImage code).mpr ⟨X, hX, h⟩⟩
  refine ⟨graph, profiles, (realize_surjection E ![graph, family, profiles] 0 1 2).mpr ⟨hMap, ?_⟩, hExact, ?_⟩
  · exact fun code => (hImage code).mp
  · intro code hCode
    obtain ⟨X, _, h⟩ := (hImage code).mp hCode
    obtain ⟨α, β, pair, ordα, ordβ, _, _, _⟩ := ((hExact X code).mp h).2
    exact ⟨α, β, pair, ordα, ordβ⟩

end OAI.PartitionConsistency.InternalCardinalProfiles
