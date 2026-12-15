import SchreierTransversal

/-!
# Schreier rewriting by oriented coset edges

The alphabet of Schreier edges consists of positive nontrivial edges. An edge
starts at the canonical representative of its right coset. Traversing an edge
backwards records the inverse of the same edge. Freely cancelling adjacent
ambient letters therefore leaves the record unchanged. A prefix-closed
transversal makes the record of each Schreier generator its original edge
symbol, giving inverse group maps between the edge group and the subgroup.
-/

namespace ACZoo.NielsenSchreier.FreeWord.Schreier.Rewriting

universe u

variable {Generator : Type u} {H : Subgroup (FreeGroup Generator)} (T : Transversal H)

private theorem left_inverse_unique {G : Type u} [One G] [Mul G] [Inv G]
    (laws : GroupLaws G) {x y : G} (h : x * y = 1) : x = y⁻¹ := by
  calc
    x = x * 1 := (laws.mul_one _).symm
    _ = x * (y * y⁻¹) := congrArg (x * ·) (laws.mul_inv y).symm
    _ = (x * y) * y⁻¹ := (laws.assoc _ _ _).symm
    _ = 1 * y⁻¹ := congrArg (· * y⁻¹) h
    _ = y⁻¹ := laws.one_mul _

private theorem right_inverse_unique {G : Type u} [One G] [Mul G] [Inv G]
    (laws : GroupLaws G) {x y : G} (h : x * y = 1) : y = x⁻¹ := by
  calc
    y = 1 * y := (laws.one_mul _).symm
    _ = (x⁻¹ * x) * y := congrArg (· * y) (laws.inv_mul x).symm
    _ = x⁻¹ * (x * y) := laws.assoc _ _ _
    _ = x⁻¹ * 1 := congrArg (x⁻¹ * ·) h
    _ = x⁻¹ := laws.mul_one _

private theorem inverse_inverse {G : Type u} [One G] [Mul G] [Inv G]
    (laws : GroupLaws G) (x : G) : (x⁻¹)⁻¹ = x :=
  (left_inverse_unique laws (laws.mul_inv x)).symm

private theorem inverse_one {G : Type u} [One G] [Mul G] [Inv G]
    (laws : GroupLaws G) : (1 : G)⁻¹ = 1 := by
  have h := laws.inv_mul 1
  rwa [laws.mul_one] at h

theorem representative_idempotent (g : FreeGroup Generator) :
    T.representative (T.representative g) = T.representative g :=
  T.constant (T.sameCoset g)

theorem representative_right (g a : FreeGroup Generator) :
    T.representative (T.representative g * a) = T.representative (g * a) :=
  T.constant (rightCoset_mul_right (T.sameCoset g) a)

theorem edgeLabel_representative (g a : FreeGroup Generator) :
    edgeLabel T.representative (T.representative g) a = edgeLabel T.representative g a := by
  simp only [edgeLabel, representative_idempotent T, representative_right T]

/-- A positive Schreier edge indexed by its canonical vertex and its positive generator. -/
abbrev PositiveEdge (T : Transversal H) := {ga : FreeGroup Generator × Generator //
  T.representative ga.1 = ga.1 ∧ edgeLabel T.representative ga.1 (FreeGroup.ofGenerator ga.2) ≠ 1}

-- The only decision needed to record a positive edge is equality in the ambient group.
variable [DecidableEq (FreeGroup Generator)]

/-- A positive traversal records its canonical edge, or the identity if its label is trivial. -/
noncomputable def positiveRecord (g : FreeGroup Generator) (a : Generator) : FreeGroup (PositiveEdge T) := by
  exact if h : edgeLabel T.representative g (FreeGroup.ofGenerator a) = 1 then 1 else
    FreeGroup.ofGenerator ⟨(T.representative g, a), representative_idempotent T g,
      fun h' => h ((edgeLabel_representative T g (FreeGroup.ofGenerator a)).symm.trans h')⟩

omit [DecidableEq (FreeGroup Generator)] in
private theorem edgeLabel_coset {g h : FreeGroup Generator} (same : RightCoset H g h) (a : FreeGroup Generator) :
    edgeLabel T.representative g a = edgeLabel T.representative h a := by
  unfold edgeLabel
  rw [T.constant same, T.constant (rightCoset_mul_right same a)]

theorem positiveRecord_coset {g h : FreeGroup Generator} (same : RightCoset H g h) (a : Generator) :
    positiveRecord T g a = positiveRecord T h a := by
  have labels := edgeLabel_coset T same (FreeGroup.ofGenerator a)
  by_cases trivial : edgeLabel T.representative g (FreeGroup.ofGenerator a) = 1
  · rw [positiveRecord, dite_eq_left trivial, positiveRecord, dite_eq_left (labels.symm.trans trivial)]
  · have nontrivial : edgeLabel T.representative h (FreeGroup.ofGenerator a) ≠ 1 :=
      fun h => trivial (labels.trans h)
    rw [positiveRecord, dite_eq_right trivial, positiveRecord, dite_eq_right nontrivial]
    exact congrArg FreeGroup.ofGenerator (Subtype.ext (Prod.ext (T.constant same) rfl))

private abbrev letterValue (a : SignedLetter Generator) : FreeGroup Generator := FreeGroup.classOf [a]

omit [DecidableEq (FreeGroup Generator)] in
private theorem letterValue_inverse (a : SignedLetter Generator) : letterValue a.inverse = (letterValue a)⁻¹ := rfl

/-- A negative traversal is the inverse symbol of the corresponding positive traversal. -/
noncomputable def stepRecord (g : FreeGroup Generator) (letter : SignedLetter Generator) : FreeGroup (PositiveEdge T) :=
  if letter.2 then positiveRecord T g letter.1
  else (positiveRecord T (g * (FreeGroup.ofGenerator letter.1)⁻¹) letter.1)⁻¹

theorem stepRecord_reverse (g : FreeGroup Generator) (letter : SignedLetter Generator) :
    stepRecord T (g * letterValue letter) letter.inverse = (stepRecord T g letter)⁻¹ := by
  obtain ⟨a, sign⟩ := letter
  cases sign
  · change positiveRecord T (g * (FreeGroup.ofGenerator a)⁻¹) a =
      ((positiveRecord T (g * (FreeGroup.ofGenerator a)⁻¹) a)⁻¹)⁻¹
    exact (inverse_inverse FreeGroup.laws _).symm
  · change (positiveRecord T ((g * FreeGroup.ofGenerator a) * (FreeGroup.ofGenerator a)⁻¹) a)⁻¹ =
      (positiveRecord T g a)⁻¹
    rw [FreeGroup.laws.assoc, FreeGroup.laws.mul_inv, FreeGroup.laws.mul_one]

theorem stepRecord_coset {g h : FreeGroup Generator} (same : RightCoset H g h) (letter : SignedLetter Generator) :
    stepRecord T g letter = stepRecord T h letter := by
  obtain ⟨a, sign⟩ := letter
  cases sign
  · exact congrArg Inv.inv (positiveRecord_coset T (rightCoset_mul_right same (FreeGroup.ofGenerator a)⁻¹) a)
  · exact positiveRecord_coset T same a

/-- The product of edge records along a finite signed-word path. -/
noncomputable def pathRecord (g : FreeGroup Generator) : List (SignedLetter Generator) → FreeGroup (PositiveEdge T)
  | [] => 1
  | a :: word => stepRecord T g a * pathRecord (g * letterValue a) word

theorem pathRecord_append (g : FreeGroup Generator) (before after : List (SignedLetter Generator)) :
    pathRecord T g (before ++ after) =
      pathRecord T g before * pathRecord T (g * FreeGroup.classOf before) after := by
  induction before generalizing g with
  | nil =>
    simp only [List.nil_append, pathRecord, FreeGroup.classOf_nil, FreeGroup.laws.mul_one, FreeGroup.laws.one_mul]
  | cons a before ih =>
    simp only [List.cons_append, pathRecord, ih, FreeGroup.laws.assoc]
    rfl

theorem pathRecord_coset {g h : FreeGroup Generator} (same : RightCoset H g h) (word : List (SignedLetter Generator)) :
    pathRecord T g word = pathRecord T h word := by
  induction word generalizing g h with
  | nil => rfl
  | cons a word ih =>
    rw [pathRecord, pathRecord, stepRecord_coset T same, ih (rightCoset_mul_right same (letterValue a))]

private theorem pathRecord_cancel_head (g : FreeGroup Generator) (a : SignedLetter Generator)
    (after : List (SignedLetter Generator)) : pathRecord T g (a :: a.inverse :: after) = pathRecord T g after := by
  simp only [pathRecord, stepRecord_reverse T, letterValue_inverse, ← FreeGroup.laws.assoc,
    FreeGroup.laws.mul_inv, FreeGroup.laws.one_mul]
  rw [FreeGroup.laws.assoc g, FreeGroup.laws.mul_inv, FreeGroup.laws.mul_one]

theorem pathRecord_cancel (g : FreeGroup Generator) (before : List (SignedLetter Generator))
    (a : SignedLetter Generator) (after : List (SignedLetter Generator)) :
    pathRecord T g (before ++ a :: a.inverse :: after) = pathRecord T g (before ++ after) := by
  rw [pathRecord_append, pathRecord_append, pathRecord_cancel_head]

theorem pathRecord_equivalent (g : FreeGroup Generator) {first second : List (SignedLetter Generator)}
    (same : Equivalent SignedLetter.inverse first second) : pathRecord T g first = pathRecord T g second := by
  induction same with
  | refl => rfl
  | delete before a after => exact pathRecord_cancel T g before a after
  | symm _ ih => exact ih.symm
  | trans _ _ ihLeft ihRight => exact ihLeft.trans ihRight

/-- The edge record depends on the ambient free-group element, not its spelling. -/
noncomputable def record (g : FreeGroup Generator) : FreeGroup Generator → FreeGroup (PositiveEdge T) :=
  Quotient.lift (pathRecord T g) (fun _ _ same => pathRecord_equivalent T g same)

theorem record_one (g : FreeGroup Generator) : record T g 1 = 1 := rfl

theorem record_mul (g x y : FreeGroup Generator) :
    record T g (x * y) = record T g x * record T (g * x) y :=
  Quotient.inductionOn₂ x y (pathRecord_append T g)

theorem record_coset {g h : FreeGroup Generator} (same : RightCoset H g h) (x : FreeGroup Generator) :
    record T g x = record T h x := Quotient.inductionOn x (pathRecord_coset T same)

theorem record_inverse (g x : FreeGroup Generator) : record T (g * x) x⁻¹ = (record T g x)⁻¹ := by
  apply right_inverse_unique FreeGroup.laws
  rw [← record_mul, FreeGroup.laws.mul_inv, record_one]

private theorem positiveRecord_of_label_one (g : FreeGroup Generator) (a : Generator)
    (h : edgeLabel T.representative g (FreeGroup.ofGenerator a) = 1) : positiveRecord T g a = 1 := by
  rw [positiveRecord, dite_eq_left h]

private theorem stepRecord_of_label_one (g : FreeGroup Generator) (a : SignedLetter Generator)
    (h : edgeLabel T.representative g (letterValue a) = 1) : stepRecord T g a = 1 := by
  obtain ⟨a, sign⟩ := a
  cases sign
  · change edgeLabel T.representative g (FreeGroup.ofGenerator a)⁻¹ = 1 at h
    rw [edgeLabel_reverse FreeGroup.laws] at h
    have forward : edgeLabel T.representative (g * (FreeGroup.ofGenerator a)⁻¹) (FreeGroup.ofGenerator a) = 1 := by
      have hi := congrArg Inv.inv h
      rwa [inverse_inverse FreeGroup.laws, inverse_one FreeGroup.laws] at hi
    change (positiveRecord T (g * (FreeGroup.ofGenerator a)⁻¹) a)⁻¹ = 1
    rw [positiveRecord_of_label_one T _ a forward, inverse_one FreeGroup.laws]
  · exact positiveRecord_of_label_one T g a h

/-- Paths whose successive prefixes are fixed representatives have empty edge records. -/
theorem pathRecord_eq_one_of_fixed_prefixes (g : FreeGroup Generator) (word : List (SignedLetter Generator))
    (fixed : ∀ before after, before ++ after = word →
      T.representative (g * FreeGroup.classOf before) = g * FreeGroup.classOf before) :
    pathRecord T g word = 1 := by
  induction word generalizing g with
  | nil => rfl
  | cons a word ih =>
    have gFixed : T.representative g = g := by
      simpa only [FreeGroup.classOf_nil, FreeGroup.laws.mul_one] using fixed [] (a :: word) rfl
    have nextFixed : T.representative (g * letterValue a) = g * letterValue a := fixed [a] word rfl
    have trivial : stepRecord T g a = 1 := by
      apply stepRecord_of_label_one T
      apply (edgeLabel_eq_one_iff FreeGroup.laws _ _ _).mpr
      rw [gFixed, nextFixed]
    have tailFixed (before after : List (SignedLetter Generator)) (shape : before ++ after = word) :
        T.representative ((g * letterValue a) * FreeGroup.classOf before) =
          (g * letterValue a) * FreeGroup.classOf before := by
      rw [FreeGroup.laws.assoc]
      exact fixed (a :: before) after (congrArg (a :: ·) shape)
    rw [pathRecord, trivial, ih (g * letterValue a) tailFixed, FreeGroup.laws.one_mul]

/-- Spellings of a transversal whose prefixes are each fixed by that transversal. -/
structure PrefixSpelling where
  spelling : FreeGroup Generator → List (SignedLetter Generator)
  represents : ∀ g, FreeGroup.classOf (spelling g) = T.representative g
  prefix_fixed : ∀ g before after, spelling g = before ++ after →
    T.representative (FreeGroup.classOf before) = FreeGroup.classOf before

variable {T}

theorem record_representative (tree : PrefixSpelling T) (g : FreeGroup Generator) :
    record T 1 (T.representative g) = 1 := by
  rw [← tree.represents g]
  apply pathRecord_eq_one_of_fixed_prefixes T
  intro before after h
  simpa only [FreeGroup.laws.one_mul] using tree.prefix_fixed g before after h.symm

theorem record_inverse_representative (tree : PrefixSpelling T) (g : FreeGroup Generator) :
    record T (T.representative g) (T.representative g)⁻¹ = 1 := by
  have h := record_inverse T 1 (T.representative g)
  simpa only [FreeGroup.laws.one_mul, record_representative tree g, inverse_one FreeGroup.laws] using h

/-- The least-spelling construction supplies the prefix property needed by the rewriting. -/
noncomputable def leastPrefixSpelling [DecidableEq Generator]
    {less : SignedLetter Generator → SignedLetter Generator → Prop} (wellFounded : WellFounded less)
    (total : ∀ a b, less a b ∨ a = b ∨ less b a) (H : Subgroup (FreeGroup Generator)) :
    PrefixSpelling (leastTransversal wellFounded total H) where
  spelling := leastWord wellFounded H
  represents _ := rfl
  prefix_fixed g before after split :=
    congrArg FreeGroup.classOf (leastTransversal_prefix wellFounded total H g before after split)

private theorem positiveRecord_canonical (edge : PositiveEdge T) :
    positiveRecord T edge.val.1 edge.val.2 = FreeGroup.ofGenerator edge := by
  rw [positiveRecord, dite_eq_right edge.property.2]
  exact congrArg FreeGroup.ofGenerator (Subtype.ext (Prod.ext edge.property.1 rfl))

/-- Rewriting a Schreier generator recovers exactly its defining edge. -/
theorem record_edgeLabel (tree : PrefixSpelling T) (edge : PositiveEdge T) :
    record T 1 (edgeLabel T.representative edge.val.1 (FreeGroup.ofGenerator edge.val.2)) =
      FreeGroup.ofGenerator edge := by
  let g := edge.val.1
  let a := edge.val.2
  let next := T.representative (g * FreeGroup.ofGenerator a)
  have fixed : T.representative g = g := edge.property.1
  change record T 1 (T.representative g * FreeGroup.ofGenerator a * next⁻¹) = FreeGroup.ofGenerator edge
  rw [record_mul, record_mul, record_representative tree, FreeGroup.laws.one_mul,
    FreeGroup.laws.one_mul, FreeGroup.laws.one_mul, fixed]
  have middle : record T g (FreeGroup.ofGenerator a) = FreeGroup.ofGenerator edge := by
    change stepRecord T g (a, true) * (1 : FreeGroup (PositiveEdge T)) = FreeGroup.ofGenerator edge
    rw [FreeGroup.laws.mul_one]
    exact positiveRecord_canonical edge
  have last : record T (g * FreeGroup.ofGenerator a) next⁻¹ = 1 := by
    rw [record_coset T (rightCoset_symm (T.sameCoset (g * FreeGroup.ofGenerator a))) next⁻¹]
    exact record_inverse_representative tree _
  rw [middle, last, FreeGroup.laws.mul_one]

/-- The subgroup itself, with the operations inherited from the ambient group. -/
def Member (H : Subgroup (FreeGroup Generator)) := {g : FreeGroup Generator // H.mem g}

instance : One (Member H) := ⟨⟨1, H.one⟩⟩

instance : Mul (Member H) where
  mul x y := ⟨x.val * y.val, H.mul x.property y.property⟩

instance : Inv (Member H) where
  inv x := ⟨x.val⁻¹, H.inv x.property⟩

omit [DecidableEq (FreeGroup Generator)] in
theorem member_laws : GroupLaws (Member H) where
  assoc x y z := Subtype.ext (FreeGroup.laws.assoc x.val y.val z.val)
  one_mul x := Subtype.ext (FreeGroup.laws.one_mul x.val)
  mul_one x := Subtype.ext (FreeGroup.laws.mul_one x.val)
  inv_mul x := Subtype.ext (FreeGroup.laws.inv_mul x.val)
  mul_inv x := Subtype.ext (FreeGroup.laws.mul_inv x.val)

def evaluateEdge (edge : PositiveEdge T) : Member H :=
  ⟨edgeLabel T.representative edge.val.1 (FreeGroup.ofGenerator edge.val.2),
    edgeLabel_mem FreeGroup.laws T edge.val.1 (FreeGroup.ofGenerator edge.val.2)⟩

variable (T)

/-- Evaluate a word of Schreier edges as a product of elements of `H`. -/
def evaluate : FreeGroup (PositiveEdge T) → Member H :=
  FreeGroup.lift member_laws (evaluateEdge (T := T))

section Evaluation
omit [DecidableEq (FreeGroup Generator)]

theorem evaluate_one : evaluate T 1 = 1 := FreeGroup.lift_one _ _

theorem evaluate_mul (x y : FreeGroup (PositiveEdge T)) : evaluate T (x * y) = evaluate T x * evaluate T y :=
  FreeGroup.lift_mul _ _ x y

theorem evaluate_inv (x : FreeGroup (PositiveEdge T)) : evaluate T x⁻¹ = (evaluate T x)⁻¹ :=
  FreeGroup.lift_inv _ _ x

theorem evaluate_ofGenerator (e : PositiveEdge T) : evaluate T (FreeGroup.ofGenerator e) = evaluateEdge e :=
  FreeGroup.lift_ofGenerator _ _ e

end Evaluation

private theorem evaluate_positiveRecord (g : FreeGroup Generator) (a : Generator) :
    (evaluate T (positiveRecord T g a)).val = edgeLabel T.representative g (FreeGroup.ofGenerator a) := by
  by_cases trivial : edgeLabel T.representative g (FreeGroup.ofGenerator a) = 1
  · rw [positiveRecord_of_label_one T g a trivial, evaluate_one, trivial]
    rfl
  · rw [positiveRecord, dite_eq_right trivial, evaluate_ofGenerator]
    exact edgeLabel_representative T g (FreeGroup.ofGenerator a)

private theorem evaluate_stepRecord (g : FreeGroup Generator) (a : SignedLetter Generator) :
    (evaluate T (stepRecord T g a)).val = edgeLabel T.representative g (letterValue a) := by
  obtain ⟨a, sign⟩ := a
  cases sign
  · let label := FreeGroup.ofGenerator a
    change (evaluate T (positiveRecord T (g * label⁻¹) a)⁻¹).val = edgeLabel T.representative g label⁻¹
    rw [evaluate_inv, edgeLabel_reverse FreeGroup.laws]
    exact congrArg Inv.inv (evaluate_positiveRecord T _ a)
  · exact evaluate_positiveRecord T g a

private theorem evaluate_pathRecord_labels (g : FreeGroup Generator) (word : List (SignedLetter Generator)) :
    (evaluate T (pathRecord T g word)).val =
      wordProduct (pathLabels T.representative g (word.map letterValue)) := by
  induction word generalizing g with
  | nil =>
    change (evaluate T 1).val = 1
    rw [evaluate_one]
    rfl
  | cons a word ih =>
    rw [pathRecord, evaluate_mul, List.map_cons, pathLabels, wordProduct]
    change (evaluate T (stepRecord T g a)).val * (evaluate T (pathRecord T (g * letterValue a) word)).val = _
    rw [evaluate_stepRecord, ih]

omit [DecidableEq (FreeGroup Generator)] in
private theorem wordProduct_letterValue (word : List (SignedLetter Generator)) :
    wordProduct (word.map letterValue) = FreeGroup.classOf word := by
  induction word with
  | nil => rfl
  | cons a word ih =>
    rw [List.map_cons, wordProduct, ih]
    rfl

theorem evaluate_record (g x : FreeGroup Generator) : (evaluate T (record T g x)).val =
    T.representative g * x * (T.representative (g * x))⁻¹ := by
  refine Quotient.inductionOn x (fun word => ?_)
  change (evaluate T (pathRecord T g word)).val = _
  rw [evaluate_pathRecord_labels, pathLabels_telescope FreeGroup.laws, wordProduct_letterValue]
  rfl

/-- Rewriting for subgroup elements begins at the identity coset. -/
noncomputable def rewrite : Member H → FreeGroup (PositiveEdge T) := fun x => record T 1 x.val

theorem rewrite_one : rewrite T 1 = 1 := rfl

omit [DecidableEq (FreeGroup Generator)] in
private theorem rightCoset_one_of_mem {g : FreeGroup Generator} (h : H.mem g) : RightCoset H g 1 := by
  unfold RightCoset
  rwa [inverse_one FreeGroup.laws, FreeGroup.laws.mul_one]

theorem rewrite_mul (x y : Member H) : rewrite T (x * y) = rewrite T x * rewrite T y := by
  change record T 1 (x.val * y.val) = record T 1 x.val * record T 1 y.val
  rw [record_mul, FreeGroup.laws.one_mul, record_coset T (rightCoset_one_of_mem x.property)]

theorem evaluate_rewrite (x : Member H) : evaluate T (rewrite T x) = x := by
  apply Subtype.ext
  change (evaluate T (record T 1 x.val)).val = x.val
  have same : T.representative x.val = 1 := (T.constant (rightCoset_one_of_mem x.property)).trans T.normalized
  rw [evaluate_record, FreeGroup.laws.one_mul, same, T.normalized, inverse_one FreeGroup.laws,
    FreeGroup.laws.one_mul, FreeGroup.laws.mul_one]

theorem rewrite_evaluate (tree : PrefixSpelling T) (x : FreeGroup (PositiveEdge T)) :
    rewrite T (evaluate T x) = x := by
  obtain ⟨map, _, unique⟩ := FreeGroup.existsUnique_hom FreeGroup.laws
    (FreeGroup.ofGenerator (Generator := PositiveEdge T))
  have composite : (fun x => rewrite T (evaluate T x)) = map := by
    apply unique
    refine ⟨by rw [evaluate_one, rewrite_one], ?_, ?_⟩
    · intro x y
      rw [evaluate_mul, rewrite_mul]
    · intro e
      rw [evaluate_ofGenerator]
      exact record_edgeLabel tree e
  have identity : (fun x => x) = map := unique (fun x => x) ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
  exact congrFun (composite.trans identity.symm) x

/-- An explicit group isomorphism exhibiting a free basis of a subgroup. -/
structure FreeBasis (H : Subgroup (FreeGroup Generator)) where
  Alphabet : Type u
  evaluate : FreeGroup Alphabet → Member H
  rewrite : Member H → FreeGroup Alphabet
  evaluate_one : evaluate 1 = 1
  evaluate_mul : ∀ x y, evaluate (x * y) = evaluate x * evaluate y
  rewrite_one : rewrite 1 = 1
  rewrite_mul : ∀ x y, rewrite (x * y) = rewrite x * rewrite y
  evaluate_rewrite : ∀ x, evaluate (rewrite x) = x
  rewrite_evaluate : ∀ x, rewrite (evaluate x) = x

/-- The positive nontrivial Schreier edges of a prefix-closed transversal freely generate `H`. -/
noncomputable def freeBasis (tree : PrefixSpelling T) : FreeBasis H where
  Alphabet := PositiveEdge T
  evaluate := evaluate T
  rewrite := rewrite T
  evaluate_one := evaluate_one T
  evaluate_mul := evaluate_mul T
  rewrite_one := rewrite_one T
  rewrite_mul := rewrite_mul T
  evaluate_rewrite := evaluate_rewrite T
  rewrite_evaluate := rewrite_evaluate T tree

/-- The typed Schreier theorem from a well-ordered signed alphabet with generator and group equality decidable. -/
noncomputable def freeBasisOfWellOrder [DecidableEq Generator]
    {less : SignedLetter Generator → SignedLetter Generator → Prop} (wellFounded : WellFounded less)
    (total : ∀ a b, less a b ∨ a = b ∨ less b a) (H : Subgroup (FreeGroup Generator)) : FreeBasis H :=
  freeBasis (leastTransversal wellFounded total H) (leastPrefixSpelling wellFounded total H)

/-- info: 'ACZoo.NielsenSchreier.FreeWord.Schreier.Rewriting.pathRecord_equivalent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms pathRecord_equivalent

/--
info: 'ACZoo.NielsenSchreier.FreeWord.Schreier.Rewriting.freeBasisOfWellOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms freeBasisOfWellOrder

end ACZoo.NielsenSchreier.FreeWord.Schreier.Rewriting
