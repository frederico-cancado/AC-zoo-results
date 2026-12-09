import SchreierGeneration

/-!
# Prefix-closed least coset representatives

From a well-order on the signed alphabet, choose each right coset's least
reduced spelling in length-lexicographic order. This verifies the
prefix-closed representative assertion on page 3 of the Nielsen–Schreier
preprint: replacing a prefix by a better spelling in its own coset would
produce a better spelling of the entire coset, after free reduction.
-/

namespace ACZoo.NielsenSchreier.FreeWord.Schreier

universe u

/-- Compare word length first, then compare their letters lexicographically. -/
def LengthLex {α : Type u} (less : α → α → Prop) (first second : List α) : Prop :=
  first.length < second.length ∨ first.length = second.length ∧ List.Lex less first second

private theorem exists_minimal {α : Type u} {less : α → α → Prop}
    (excludedMiddle : ∀ p : Prop, p ∨ ¬ p) (wellFounded : WellFounded less)
    {P : α → Prop} (inhabited : ∃ a, P a) : ∃ a, P a ∧ ∀ b, P b → ¬ less b a := by
  obtain ⟨a, ha⟩ := inhabited
  induction a using wellFounded.induction with
  | h a ih =>
    rcases excludedMiddle (∃ b, P b ∧ less b a) with ⟨b, hb, hbLess⟩ | minimal
    · exact ih b hbLess hb
    · exact ⟨a, ha, fun b hb hLess => minimal ⟨b, hb, hLess⟩⟩

private theorem exists_lex_min_at_length {α : Type u} {less : α → α → Prop}
    (excludedMiddle : ∀ p : Prop, p ∨ ¬ p) (wellFounded : WellFounded less)
    (n : Nat) (P : List α → Prop) (inhabited : ∃ word, word.length = n ∧ P word) :
    ∃ least, least.length = n ∧ P least ∧
      ∀ word, word.length = n → P word → ¬ List.Lex less word least := by
  induction n generalizing P with
  | zero =>
    obtain ⟨word, hLength, hWord⟩ := inhabited
    obtain rfl := List.eq_nil_iff_length_eq_zero.mpr hLength
    exact ⟨[], rfl, hWord, by intro word hLength' _ h; cases h⟩
  | succ n ih =>
    have headExists : ∃ a, ∃ tail, tail.length = n ∧ P (a :: tail) := by
      obtain ⟨word, hLength, hWord⟩ := inhabited
      cases word with
      | nil => cases hLength
      | cons a tail => exact ⟨a, tail, Nat.succ.inj hLength, hWord⟩
    obtain ⟨a, candidates, minimalHead⟩ := exists_minimal excludedMiddle wellFounded headExists
    obtain ⟨tail, hLength, hWord, minimalTail⟩ := ih (fun rest => P (a :: rest)) candidates
    refine ⟨a :: tail, congrArg Nat.succ hLength, hWord, ?_⟩
    intro other hOtherLength hOther hLess
    cases hLess with
    | nil => cases hOtherLength
    | cons hTail => exact minimalTail _ (Nat.succ.inj hOtherLength) hOther hTail
    | rel hHead => exact minimalHead _ ⟨_, Nat.succ.inj hOtherLength, hOther⟩ hHead

/-- Every inhabited predicate on words has a length-lexicographically least witness. -/
theorem exists_lengthLex_min {α : Type u} {less : α → α → Prop}
    (excludedMiddle : ∀ p : Prop, p ∨ ¬ p) (wellFounded : WellFounded less)
    {P : List α → Prop} (inhabited : ∃ word, P word) :
    ∃ least, P least ∧ ∀ word, P word → ¬ LengthLex less word least := by
  have someLength : ∃ n, ∃ word, word.length = n ∧ P word := by
    obtain ⟨word, hw⟩ := inhabited
    exact ⟨word.length, word, rfl, hw⟩
  obtain ⟨n, candidates, minimalLength⟩ := exists_minimal excludedMiddle Nat.lt_wfRel.wf someLength
  obtain ⟨least, length, hLeast, minimalLex⟩ := exists_lex_min_at_length excludedMiddle wellFounded n P candidates
  refine ⟨least, hLeast, fun word hWord shorter => ?_⟩
  rcases shorter with shorter | ⟨sameLength, lex⟩
  · exact minimalLength word.length ⟨word, rfl, hWord⟩ (length ▸ shorter)
  · exact minimalLex word (sameLength.trans length) hWord lex

private theorem lex_trichotomy {α : Type u} {less : α → α → Prop}
    (total : ∀ a b, less a b ∨ a = b ∨ less b a) (left right : List α) :
    List.Lex less left right ∨ left = right ∨ List.Lex less right left := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => exact .inr (.inl rfl)
    | cons _ _ => exact .inl .nil
  | cons a left ih =>
    cases right with
    | nil => exact .inr (.inr .nil)
    | cons b right =>
      rcases total a b with lt | rfl | gt
      · exact .inl (.rel lt)
      · rcases ih right with lt | eq | gt
        · exact .inl (.cons lt)
        · exact .inr (.inl (congrArg (a :: ·) eq))
        · exact .inr (.inr (.cons gt))
      · exact .inr (.inr (.rel gt))

theorem lengthLex_trichotomy {α : Type u} {less : α → α → Prop}
    (total : ∀ a b, less a b ∨ a = b ∨ less b a) (left right : List α) :
    LengthLex less left right ∨ left = right ∨ LengthLex less right left := by
  rcases Nat.lt_trichotomy left.length right.length with shorter | equal | longer
  · exact .inl (.inl shorter)
  · rcases lex_trichotomy total left right with lt | eq | gt
    · exact .inl (.inr ⟨equal, lt⟩)
    · exact .inr (.inl eq)
    · exact .inr (.inr (.inr ⟨equal.symm, gt⟩))
  · exact .inr (.inr (.inl longer))

private theorem lex_append_right {α : Type u} {less : α → α → Prop} {a b : List α}
    (lex : List.Lex less a b) (sameLength : a.length = b.length) (suffix : List α) :
    List.Lex less (a ++ suffix) (b ++ suffix) := by
  induction lex with
  | nil => cases sameLength
  | cons _ ih => exact .cons (ih (Nat.succ.inj sameLength))
  | rel h => exact .rel h

variable {Generator : Type u}

section Normalization

variable [DecidableEq Generator]

private theorem normalization_step (a : SignedLetter Generator) (word : List (SignedLetter Generator)) :
    normalize SignedLetter.inverse (a :: word) =
      match normalize SignedLetter.inverse word with
      | [] => [a]
      | b :: tail => if a.inverse = b then tail else a :: b :: tail := by
  simp only [normalize, List.foldr_cons]
  split
  · rename_i h
    rw [h]
    rfl
  · rename_i h
    rw [h]
    rfl

private theorem normalize_length_le (word : List (SignedLetter Generator)) :
    (normalize SignedLetter.inverse word).length ≤ word.length := by
  induction word with
  | nil => exact Nat.le_refl 0
  | cons a word ih =>
    rw [normalization_step]
    cases shape : normalize SignedLetter.inverse word with
    | nil => simp
    | cons b tail =>
      rw [shape] at ih
      by_cases cancel : a.inverse = b <;> simp [cancel] at * <;> omega

private theorem normalize_eq_of_length_eq {word : List (SignedLetter Generator)}
    (equal : (normalize SignedLetter.inverse word).length = word.length) :
    normalize SignedLetter.inverse word = word := by
  induction word with
  | nil => rfl
  | cons a word ih =>
    rw [normalization_step] at equal ⊢
    cases shape : normalize SignedLetter.inverse word with
    | nil =>
      simp only [shape, List.length_cons, List.length_nil] at equal
      have size : word.length = 0 := by omega
      obtain rfl := List.eq_nil_iff_length_eq_zero.mpr size
      rfl
    | cons b tail =>
      by_cases cancel : a.inverse = b
      · have bound := normalize_length_le word
        rw [shape] at bound
        simp only [shape, ite_eq_left cancel, List.length_cons] at equal bound
        omega
      · have size : (b :: tail).length = word.length := by
          apply Nat.succ.inj
          simpa only [shape, ite_eq_right cancel, List.length_cons] using equal
        have tailEq := ih (by rw [shape]; exact size)
        simpa only [ite_eq_right cancel] using congrArg (a :: ·) (shape.symm.trans tailEq)

private theorem lengthLex_normalize_append {less : SignedLetter Generator → SignedLetter Generator → Prop}
    {first second : List (SignedLetter Generator)} (better : LengthLex less first second)
    (suffix : List (SignedLetter Generator)) :
    LengthLex less (normalize SignedLetter.inverse (first ++ suffix)) (second ++ suffix) := by
  have bound := normalize_length_le (first ++ suffix)
  rcases better with shorter | ⟨equal, lex⟩
  · exact .inl (Nat.lt_of_le_of_lt bound (by simp only [List.length_append]; omega))
  · rcases Nat.lt_or_eq_of_le bound with shortened | same
    · exact .inl (by simp only [List.length_append] at shortened ⊢; omega)
    · rw [normalize_eq_of_length_eq same]
      exact .inr ⟨by simp [equal], lex_append_right lex equal suffix⟩

end Normalization

/-- Equality of right cosets for the indicated subgroup. -/
def RightCoset (H : Subgroup (FreeGroup Generator)) (x y : FreeGroup Generator) : Prop :=
  H.mem (x * y⁻¹)

private theorem free_left_inv_unique (x y : FreeGroup Generator) (h : x * y = 1) : x = y⁻¹ := by
  let L : GroupLaws (FreeGroup Generator) := FreeGroup.laws
  calc
    x = x * 1 := (L.mul_one _).symm
    _ = x * (y * y⁻¹) := congrArg (x * ·) (L.mul_inv y).symm
    _ = (x * y) * y⁻¹ := (L.assoc _ _ _).symm
    _ = 1 * y⁻¹ := congrArg (· * y⁻¹) h
    _ = y⁻¹ := L.one_mul _

private theorem free_inv_mul_inv (x y : FreeGroup Generator) : (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
  let L : GroupLaws (FreeGroup Generator) := FreeGroup.laws
  symm
  apply free_left_inv_unique
  rw [L.assoc, ← L.assoc x⁻¹ x y, L.inv_mul, L.one_mul, L.inv_mul]

theorem rightCoset_refl (H : Subgroup (FreeGroup Generator)) (x : FreeGroup Generator) : RightCoset H x x := by
  unfold RightCoset
  rw [FreeGroup.laws.mul_inv]
  exact H.one

theorem rightCoset_symm {H : Subgroup (FreeGroup Generator)} {x y : FreeGroup Generator}
    (h : RightCoset H x y) : RightCoset H y x := by
  have hinv := H.inv h
  have cancel : (y⁻¹)⁻¹ = y := (free_left_inv_unique y y⁻¹ (FreeGroup.laws.mul_inv y)).symm
  rw [free_inv_mul_inv, cancel] at hinv
  exact hinv

theorem rightCoset_trans {H : Subgroup (FreeGroup Generator)} {x y z : FreeGroup Generator}
    (hxy : RightCoset H x y) (hyz : RightCoset H y z) : RightCoset H x z := by
  let L : GroupLaws (FreeGroup Generator) := FreeGroup.laws
  have both := H.mul hxy hyz
  rw [L.assoc, ← L.assoc y⁻¹ y z⁻¹, L.inv_mul, L.one_mul] at both
  exact both

theorem rightCoset_mul_right {H : Subgroup (FreeGroup Generator)} {x y : FreeGroup Generator}
    (h : RightCoset H x y) (z : FreeGroup Generator) : RightCoset H (x * z) (y * z) := by
  let L : GroupLaws (FreeGroup Generator) := FreeGroup.laws
  rw [RightCoset, free_inv_mul_inv, L.assoc, ← L.assoc z z⁻¹, L.mul_inv, L.one_mul]
  exact h

/-- A reduced spelling of a coset representative. -/
def Represents (H : Subgroup (FreeGroup Generator)) (coset : FreeGroup Generator)
    (word : List (SignedLetter Generator)) : Prop :=
  Reduced SignedLetter.inverse word ∧ RightCoset H (FreeGroup.classOf word) coset

/-- The canonical representative, defined by length-lexicographic minimality. -/
def LeastSpelling (less : SignedLetter Generator → SignedLetter Generator → Prop)
    (H : Subgroup (FreeGroup Generator)) (coset : FreeGroup Generator)
    (word : List (SignedLetter Generator)) : Prop :=
  Represents H coset word ∧ ∀ other, Represents H coset other → ¬ LengthLex less other word

theorem exists_leastSpelling [DecidableEq Generator] (excludedMiddle : ∀ p : Prop, p ∨ ¬ p)
    {less : SignedLetter Generator → SignedLetter Generator → Prop} (wellFounded : WellFounded less)
    (H : Subgroup (FreeGroup Generator)) (coset : FreeGroup Generator) :
    ∃ word, LeastSpelling less H coset word := by
  apply exists_lengthLex_min excludedMiddle wellFounded
  obtain ⟨word, rfl⟩ := Quotient.exists_rep coset
  have same := FreeGroup.classOf_eq_iff.mpr (equivalent_normalize SignedLetter.inverse word)
  refine ⟨normalize SignedLetter.inverse word, normalize_reduced SignedLetter.inverse word, ?_⟩
  rw [← same]
  exact rightCoset_refl H _

theorem leastSpelling_unique {less : SignedLetter Generator → SignedLetter Generator → Prop}
    (total : ∀ a b, less a b ∨ a = b ∨ less b a) {H : Subgroup (FreeGroup Generator)}
    {coset : FreeGroup Generator} {first second : List (SignedLetter Generator)}
    (hFirst : LeastSpelling less H coset first) (hSecond : LeastSpelling less H coset second) : first = second := by
  rcases lengthLex_trichotomy total first second with cmp | equal | cmp
  · exact (hSecond.2 first hFirst.1 cmp).elim
  · exact equal
  · exact (hFirst.2 second hSecond.1 cmp).elim

theorem leastSpelling_congr {less : SignedLetter Generator → SignedLetter Generator → Prop}
    {H : Subgroup (FreeGroup Generator)} {x y : FreeGroup Generator} {word : List (SignedLetter Generator)}
    (same : RightCoset H x y) (h : LeastSpelling less H x word) : LeastSpelling less H y word :=
  ⟨⟨h.1.1, rightCoset_trans h.1.2 same⟩,
    fun other hOther => h.2 other ⟨hOther.1, rightCoset_trans hOther.2 (rightCoset_symm same)⟩⟩

/-- Every prefix of a least coset spelling is least in its own right coset. -/
theorem leastSpelling_prefix [DecidableEq Generator] {less : SignedLetter Generator → SignedLetter Generator → Prop}
    {H : Subgroup (FreeGroup Generator)} {coset : FreeGroup Generator}
    {prefixWord suffixWord : List (SignedLetter Generator)}
    (h : LeastSpelling less H coset (prefixWord ++ suffixWord)) :
    LeastSpelling less H (FreeGroup.classOf prefixWord) prefixWord := by
  refine ⟨⟨reduced_head_of_append SignedLetter.inverse h.1.1, rightCoset_refl H _⟩, ?_⟩
  intro other hOther better
  let improved := normalize SignedLetter.inverse (other ++ suffixWord)
  have hSame : RightCoset H (FreeGroup.classOf (other ++ suffixWord))
      (FreeGroup.classOf (prefixWord ++ suffixWord)) := by
    rw [FreeGroup.classOf_append, FreeGroup.classOf_append]
    exact rightCoset_mul_right hOther.2 _
  have hClass : FreeGroup.classOf (other ++ suffixWord) = FreeGroup.classOf improved :=
    FreeGroup.classOf_eq_iff.mpr (equivalent_normalize SignedLetter.inverse _)
  have hCandidate : Represents H coset improved :=
    ⟨normalize_reduced SignedLetter.inverse _, rightCoset_trans (hClass ▸ hSame) h.1.2⟩
  exact h.2 improved hCandidate (lengthLex_normalize_append better suffixWord)

/-- A least spelling is the empty word in the identity coset. -/
theorem leastSpelling_identity {less : SignedLetter Generator → SignedLetter Generator → Prop}
    {H : Subgroup (FreeGroup Generator)} {word : List (SignedLetter Generator)}
    (h : LeastSpelling less H 1 word) : word = [] := by
  cases word with
  | nil => rfl
  | cons a tail =>
    exact (h.2 [] ⟨trivial, rightCoset_refl H 1⟩ (.inl (Nat.zero_lt_succ _))).elim

/-- The classical Lean function whose graph is `LeastSpelling`. -/
noncomputable def leastWord [DecidableEq Generator]
    {less : SignedLetter Generator → SignedLetter Generator → Prop} (wellFounded : WellFounded less)
    (H : Subgroup (FreeGroup Generator)) (g : FreeGroup Generator) : List (SignedLetter Generator) :=
  Classical.choose (exists_leastSpelling Classical.em wellFounded H g)

theorem leastWord_spec [DecidableEq Generator]
    {less : SignedLetter Generator → SignedLetter Generator → Prop} (wellFounded : WellFounded less)
    (H : Subgroup (FreeGroup Generator)) (g : FreeGroup Generator) :
    LeastSpelling less H g (leastWord wellFounded H g) :=
  Classical.choose_spec (exists_leastSpelling Classical.em wellFounded H g)

/-- The normalized transversal whose representatives are the least reduced coset spellings. -/
noncomputable def leastTransversal [DecidableEq Generator]
    {less : SignedLetter Generator → SignedLetter Generator → Prop} (wellFounded : WellFounded less)
    (total : ∀ a b, less a b ∨ a = b ∨ less b a) (H : Subgroup (FreeGroup Generator)) : Transversal H where
  representative g := FreeGroup.classOf (leastWord wellFounded H g)
  sameCoset g := (leastWord_spec wellFounded H g).1.2
  constant {g h} same := congrArg FreeGroup.classOf
    (leastSpelling_unique total (leastSpelling_congr same (leastWord_spec wellFounded H g))
      (leastWord_spec wellFounded H h))
  normalized := congrArg FreeGroup.classOf (leastSpelling_identity (leastWord_spec wellFounded H 1))

/-- The chosen spelling of a prefix's coset is the prefix itself. -/
theorem leastTransversal_prefix [DecidableEq Generator]
    {less : SignedLetter Generator → SignedLetter Generator → Prop} (wellFounded : WellFounded less)
    (total : ∀ a b, less a b ∨ a = b ∨ less b a) (H : Subgroup (FreeGroup Generator))
    (g : FreeGroup Generator) (prefixWord suffixWord : List (SignedLetter Generator))
    (split : leastWord wellFounded H g = prefixWord ++ suffixWord) :
    leastWord wellFounded H (FreeGroup.classOf prefixWord) = prefixWord := by
  have whole := leastWord_spec wellFounded H g
  rw [split] at whole
  exact leastSpelling_unique total (leastWord_spec wellFounded H _) (leastSpelling_prefix whole)

/-- info: 'ACZoo.NielsenSchreier.FreeWord.Schreier.exists_leastSpelling' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms exists_leastSpelling

/-- info: 'ACZoo.NielsenSchreier.FreeWord.Schreier.leastSpelling_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms leastSpelling_prefix

/--
info: 'ACZoo.NielsenSchreier.FreeWord.Schreier.leastTransversal_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leastTransversal_prefix

end ACZoo.NielsenSchreier.FreeWord.Schreier
