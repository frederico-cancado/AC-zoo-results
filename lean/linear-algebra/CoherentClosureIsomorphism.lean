module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Gluing coherent isomorphisms of intermediate fields

This checks the final assembly step in the algebraic-closure part of `T ⇒ U`,
in §5 of Frederico Cançado's *Algebraic closures: existence without uniqueness*
[technical supplement](https://github.com/frederico-cancado/AC-zoo-results/blob/0d56c311f6885c604b1e9357de0648da77491696/articles/2026-10-14-algebraic-closures/algebraic_closures_supplement.tex#L209).

The stages are actual intermediate fields. Directedness, both covering
properties, and compatible local algebra isomorphisms remain hypotheses.
The functional graph of the global isomorphism uses only a coherent graph of
local isomorphisms. A callable `AlgEquiv` additionally takes actual local
isomorphisms and explicit procedures to identify a stage containing a given
source or target element.
-/

public section

namespace ACZoo.CoherentClosureIsomorphism

universe u v w s

variable {K : Type u} {C : Type v} {D : Type w} {I : Type s}
variable [Field K] [Field C] [Field D] [Algebra K C] [Algebra K D] [Preorder I]

/-- A directed matching family covering both ambient fields. -/
structure System (K : Type u) (C : Type v) (D : Type w) (I : Type s)
    [Field K] [Field C] [Field D] [Algebra K C] [Algebra K D] [Preorder I] where
  source : I → IntermediateField K C
  target : I → IntermediateField K D
  source_mono : Monotone source
  target_mono : Monotone target
  upper (i j : I) : ∃ k, i ≤ k ∧ j ≤ k
  cover_source (x : C) : ∃ i, x ∈ source i
  cover_target (y : D) : ∃ i, y ∈ target i

variable (S : System K C D I)

namespace System

abbrev LocalIso (i : I) := S.source i ≃ₐ[K] S.target i

abbrev LocalGraph := (i : I) → S.LocalIso i → Prop

/-- Both inclusions commute with the two stage isomorphisms. -/
def Agrees {i j : I} (h : i ≤ j) (e : S.LocalIso i) (f : S.LocalIso j) : Prop :=
  ∀ x : S.source i,
    IntermediateField.inclusion (S.target_mono h) (e x) =
      f (IntermediateField.inclusion (S.source_mono h) x)

structure Coherent (localIso : S.LocalGraph) : Prop where
  total (i : I) : ∃ e, localIso i e
  unique {i : I} {e f : S.LocalIso i} : localIso i e → localIso i f → e = f
  agrees {i j : I} (h : i ≤ j) {e : S.LocalIso i} {f : S.LocalIso j} :
    localIso i e → localIso j f → S.Agrees h e f

end System

/-- A bijection graph respecting the field operations and the embedded base field. -/
structure IsAlgEquivGraph (K : Type u) (C : Type v) (D : Type w)
    [Field K] [Field C] [Field D] [Algebra K C] [Algebra K D] (r : C → D → Prop) : Prop where
  left_total (x : C) : ∃ y, r x y
  left_unique {x : C} {y y' : D} : r x y → r x y' → y = y'
  right_total (y : D) : ∃ x, r x y
  right_unique {x x' : C} {y : D} : r x y → r x' y → x = x'
  add {x x' : C} {y y' : D} : r x y → r x' y' → r (x + x') (y + y')
  mul {x x' : C} {y y' : D} : r x y → r x' y' → r (x * x') (y * y')
  base (a : K) : r (algebraMap K C a) (algebraMap K D a)

-- Use the field's division-ring projection for inversion. The default typeclass
-- search path through CommGroupWithZero introduces an avoidable Choice dependency.
abbrev fieldInverse {L : Type v} [F : Field L] (a : L) : L :=
  @Inv.inv L (@DivInvMonoid.toInv L (@DivisionRing.toDivInvMonoid L F.toDivisionRing)) a

/-- A subfield predicate with its base-field embedding and closure laws explicit. -/
structure FieldStage (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L] where
  carrier : L → Prop
  add_mem {a b : L} : carrier a → carrier b → carrier (a + b)
  mul_mem {a b : L} : carrier a → carrier b → carrier (a * b)
  neg_mem {a : L} : carrier a → carrier (-a)
  inv_mem {a : L} : carrier a → carrier (fieldInverse a)
  algebraMap_mem (a : K) : carrier (algebraMap K L a)

/-- Data needed to glue two directed unions of subfields. -/
structure CoveredStages (K : Type u) (C : Type v) (D : Type w) (I : Type s)
    [Field K] [Field C] [Field D] [Algebra K C] [Algebra K D] [Preorder I] where
  source : I → FieldStage K C
  target : I → FieldStage K D
  upper (i j : I) : ∃ k, i ≤ k ∧ j ≤ k
  cover_source (x : C) : ∃ i, (source i).carrier x
  cover_target (y : D) : ∃ i, (target i).carrier y

/-- An algebra-isomorphism graph between two explicitly represented subfields. -/
structure IsStageIsoGraph (P : FieldStage K C) (Q : FieldStage K D) (r : C → D → Prop) : Prop where
  belongs {x : C} {y : D} : r x y → P.carrier x ∧ Q.carrier y
  left_total {x : C} : P.carrier x → ∃ y, r x y
  left_unique {x : C} {y y' : D} : r x y → r x y' → y = y'
  right_total {y : D} : Q.carrier y → ∃ x, r x y
  right_unique {x x' : C} {y : D} : r x y → r x' y → x = x'
  add {x x' : C} {y y' : D} : r x y → r x' y' → r (x + x') (y + y')
  mul {x x' : C} {y y' : D} : r x y → r x' y' → r (x * x') (y * y')
  base (a : K) : r (algebraMap K C a) (algebraMap K D a)

/-- The union of the local graphs is a global algebra-isomorphism graph.
Every common upper stage is obtained within a proof (no stage selector is assumed). -/
theorem gluing_of_stageGraphs (stages : CoveredStages K C D I) (r : I → C → D → Prop)
    (valid : ∀ i, IsStageIsoGraph (stages.source i) (stages.target i) (r i))
    (extend : ∀ {i j : I}, i ≤ j → ∀ {x y}, r i x y → r j x y) :
    IsAlgEquivGraph K C D (fun x y => ∃ i, r i x y) where
  left_total x := by
    obtain ⟨i, hi⟩ := stages.cover_source x
    obtain ⟨y, hy⟩ := (valid i).left_total hi
    exact ⟨y, i, hy⟩
  left_unique := by
    rintro x y y' ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨k, hik, hjk⟩ := stages.upper i j
    exact (valid k).left_unique (extend hik hi) (extend hjk hj)
  right_total y := by
    obtain ⟨i, hi⟩ := stages.cover_target y
    obtain ⟨x, hx⟩ := (valid i).right_total hi
    exact ⟨x, i, hx⟩
  right_unique := by
    rintro x x' y ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨k, hik, hjk⟩ := stages.upper i j
    exact (valid k).right_unique (extend hik hi) (extend hjk hj)
  add := by
    rintro x x' y y' ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨k, hik, hjk⟩ := stages.upper i j
    exact ⟨k, (valid k).add (extend hik hi) (extend hjk hj)⟩
  mul := by
    rintro x x' y y' ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨k, hik, hjk⟩ := stages.upper i j
    exact ⟨k, (valid k).mul (extend hik hi) (extend hjk hj)⟩
  base a := by
    obtain ⟨i, _⟩ := stages.cover_source 0
    exact ⟨i, (valid i).base a⟩

private def stageOfIntermediate {L : Type v} [Field L] [Algebra K L]
    (P : IntermediateField K L) : FieldStage K L where
  carrier x := x ∈ P
  add_mem := P.add_mem
  mul_mem := P.mul_mem
  neg_mem := P.neg_mem
  inv_mem := P.inv_mem
  algebraMap_mem := P.algebraMap_mem

private def coveredStages (S : System K C D I) : CoveredStages K C D I where
  source i := stageOfIntermediate (S.source i)
  target i := stageOfIntermediate (S.target i)
  upper := S.upper
  cover_source := S.cover_source
  cover_target := S.cover_target

variable {S}

private def stageGraph (localIso : S.LocalGraph) (i : I) (x : C) (y : D) : Prop :=
  ∃ (e : S.LocalIso i) (hx : x ∈ S.source i), localIso i e ∧ ((e ⟨x, hx⟩ : S.target i) : D) = y

/-- The union of the graphs of the chosen stage isomorphisms. -/
def globalGraph (localIso : S.LocalGraph) (x : C) (y : D) : Prop :=
  ∃ i : I, stageGraph localIso i x y

theorem globalGraph_on_stage {localIso : S.LocalGraph} {i : I} (e : S.LocalIso i)
    (he : localIso i e) (x : S.source i) : globalGraph localIso x (e x) :=
  ⟨i, e, x.property, he, rfl⟩

private theorem stageGraph_valid {localIso : S.LocalGraph} (coherent : S.Coherent localIso) (i : I) :
    IsStageIsoGraph (stageOfIntermediate (S.source i)) (stageOfIntermediate (S.target i))
      (stageGraph localIso i) where
  belongs := by
    rintro x y ⟨e, hx, _, rfl⟩
    exact ⟨hx, (e ⟨x, hx⟩).property⟩
  left_total := by
    intro x hx
    obtain ⟨e, he⟩ := coherent.total i
    exact ⟨_, e, hx, he, rfl⟩
  left_unique := by
    rintro x y y' ⟨e, hx, he, hy⟩ ⟨f, _, hf, hy'⟩
    cases coherent.unique he hf
    exact hy.symm.trans hy'
  right_total := by
    intro y hy
    obtain ⟨e, he⟩ := coherent.total i
    let x := e.symm (⟨y, hy⟩ : S.target i)
    refine ⟨x, e, x.property, he, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  right_unique := by
    rintro x x' y ⟨e, hx, he, hy⟩ ⟨f, hx', hf, hy'⟩
    cases coherent.unique he hf
    exact congrArg Subtype.val (e.injective (Subtype.ext (hy.trans hy'.symm)) :
      (⟨x, hx⟩ : S.source i) = ⟨x', hx'⟩)
  add := by
    rintro x x' y y' ⟨e, hx, he, rfl⟩ ⟨f, hx', hf, rfl⟩
    cases coherent.unique he hf
    exact ⟨e, (S.source i).add_mem hx hx', he, congrArg Subtype.val (e.map_add ⟨x, hx⟩ ⟨x', hx'⟩)⟩
  mul := by
    rintro x x' y y' ⟨e, hx, he, rfl⟩ ⟨f, hx', hf, rfl⟩
    cases coherent.unique he hf
    exact ⟨e, (S.source i).mul_mem hx hx', he, congrArg Subtype.val (e.map_mul ⟨x, hx⟩ ⟨x', hx'⟩)⟩
  base a := by
    obtain ⟨g, hg⟩ := coherent.total i
    refine ⟨g, (S.source i).algebraMap_mem a, hg, ?_⟩
    exact congrArg Subtype.val (g.commutes a)

/-- A coherent graph of Mathlib stage isomorphisms glues to a global algebra-isomorphism graph. -/
theorem globalGraph_isAlgEquiv {localIso : S.LocalGraph} (coherent : S.Coherent localIso) :
    IsAlgEquivGraph K C D (globalGraph localIso) := by
  apply gluing_of_stageGraphs (coveredStages S) (stageGraph localIso) (stageGraph_valid coherent)
  rintro i j h x y ⟨e, hx, he, hy⟩
  obtain ⟨f, hf⟩ := coherent.total j
  refine ⟨f, S.source_mono h hx, hf, ?_⟩
  exact (congrArg Subtype.val (coherent.agrees h he hf ⟨x, hx⟩)).symm.trans hy

/-- Explicit stage selectors and a family of compatible algebra isomorphisms. -/
structure AssemblyData (S : System K C D I) where
  stageIso : (i : I) → S.LocalIso i
  agrees {i j : I} (h : i ≤ j) : S.Agrees h (stageIso i) (stageIso j)
  sourceStage (x : C) : {i : I // x ∈ S.source i}
  targetStage (y : D) : {i : I // y ∈ S.target i}

namespace AssemblyData

variable (data : AssemblyData S)

def localGraph : S.LocalGraph := fun i e => e = data.stageIso i

theorem coherent : S.Coherent data.localGraph where
  total i := ⟨data.stageIso i, rfl⟩
  unique h k := h.trans k.symm
  agrees := by
    intro i j h e f he hf
    change e = data.stageIso i at he
    change f = data.stageIso j at hf
    subst e
    subst f
    exact data.agrees h

def forward (x : C) : D :=
  let i := data.sourceStage x
  data.stageIso i.val ⟨x, i.property⟩

def inverse (y : D) : C :=
  let i := data.targetStage y
  (data.stageIso i.val).symm ⟨y, i.property⟩

theorem forward_mem (x : C) : globalGraph data.localGraph x (data.forward x) :=
  ⟨(data.sourceStage x).val, _, (data.sourceStage x).property, rfl, rfl⟩

theorem inverse_mem (y : D) : globalGraph data.localGraph (data.inverse y) y := by
  let i := data.targetStage y
  exact ⟨i.val, _, _, rfl, congrArg Subtype.val ((data.stageIso i.val).apply_symm_apply ⟨y, i.property⟩)⟩

/-- Assemble a callable global algebra equivalence from the supplied data. -/
def assemble : C ≃ₐ[K] D where
  toFun := data.forward
  invFun := data.inverse
  left_inv x := (globalGraph_isAlgEquiv data.coherent).right_unique
    (data.inverse_mem (data.forward x)) (data.forward_mem x)
  right_inv y := (globalGraph_isAlgEquiv data.coherent).left_unique
    (data.forward_mem (data.inverse y)) (data.inverse_mem y)
  map_mul' x y := (globalGraph_isAlgEquiv data.coherent).left_unique
    (data.forward_mem (x * y)) ((globalGraph_isAlgEquiv data.coherent).mul (data.forward_mem x) (data.forward_mem y))
  map_add' x y := (globalGraph_isAlgEquiv data.coherent).left_unique
    (data.forward_mem (x + y)) ((globalGraph_isAlgEquiv data.coherent).add (data.forward_mem x) (data.forward_mem y))
  commutes' a := (globalGraph_isAlgEquiv data.coherent).left_unique
    (data.forward_mem (algebraMap K C a)) ((globalGraph_isAlgEquiv data.coherent).base a)

theorem assemble_on_stage (i : I) (x : S.source i) : data.assemble x = data.stageIso i x :=
  (globalGraph_isAlgEquiv data.coherent).left_unique (data.forward_mem x)
    (globalGraph_on_stage (data.stageIso i) rfl x)

end AssemblyData

/-- A finite list of monic polynomials, ordered by inclusion of its members. -/
structure PolynomialStage (K : Type u) [Field K] where
  polynomials : List {p : Polynomial K // p.Monic}

namespace PolynomialStage

instance : Preorder (PolynomialStage K) where
  le L M := ∀ p, p ∈ L.polynomials → p ∈ M.polynomials
  le_refl _ _ h := h
  le_trans _ _ _ h k p hp := k p (h p hp)

/-- The set of all roots of the polynomials at this stage. -/
def roots {L : Type v} [Field L] [Algebra K L] (F : PolynomialStage K) : Set L :=
  { x | ∃ p ∈ F.polynomials, Polynomial.aeval x p.val = 0 }

/-- Adjoin all roots of the given finite family inside the supplied field. -/
def generatedField (L : Type v) [Field L] [Algebra K L] (F : PolynomialStage K) :
    IntermediateField K L :=
  IntermediateField.adjoin K F.roots

/-- One polynomial whose roots are exactly the union of the roots at the stage. -/
noncomputable def product (F : PolynomialStage K) : Polynomial K := (F.polynomials.map Subtype.val).prod

theorem product_monic (F : PolynomialStage K) : F.product.Monic := by
  rcases F with ⟨polynomials⟩
  change (polynomials.map Subtype.val).prod.Monic
  induction polynomials with
  | nil => exact Polynomial.monic_one
  | cons p ps ih => exact p.property.mul ih

theorem mem_roots_iff_aeval_product {L : Type v} [Field L] [Algebra K L]
    (F : PolynomialStage K) (x : L) : x ∈ F.roots ↔ Polynomial.aeval x F.product = 0 := by
  rcases F with ⟨polynomials⟩
  change (∃ p ∈ polynomials, Polynomial.aeval x p.val = 0) ↔
    Polynomial.aeval x (polynomials.map Subtype.val).prod = 0
  induction polynomials with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.prod_cons, map_mul, mul_eq_zero, ← ih]
    constructor
    · rintro ⟨q, hq, hqx⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inl hqx
      · exact Or.inr ⟨q, hq, hqx⟩
    · rintro (hp | ⟨q, hq, hqx⟩)
      · exact ⟨p, List.mem_cons_self, hp⟩
      · exact ⟨q, List.mem_cons_of_mem _ hq, hqx⟩

theorem roots_eq_rootSet (L : Type v) [Field L] [Algebra K L] (F : PolynomialStage K) :
    F.roots = F.product.rootSet L := by
  ext x
  exact (F.mem_roots_iff_aeval_product x).trans
    (Polynomial.mem_rootSet_of_ne F.product_monic.ne_zero).symm

/-- In an algebraically closed extension, the stage is a splitting field of its product. -/
theorem generatedField_isSplittingField (L : Type v) [Field L] [Algebra K L] [IsAlgClosed L]
    (F : PolynomialStage K) : F.product.IsSplittingField K (F.generatedField L) := by
  unfold generatedField
  rw [roots_eq_rootSet]
  exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

theorem generatedField_finiteDimensional (L : Type v) [Field L] [Algebra K L] [IsAlgClosed L]
    (F : PolynomialStage K) : FiniteDimensional K (F.generatedField L) := by
  let _ := F.generatedField_isSplittingField L
  exact Polynomial.IsSplittingField.finiteDimensional (F.generatedField L) F.product

/-- A map from a splitting field into any extension has exactly the root-generated range. -/
theorem fieldRange_eq_generatedField {E : Type s} [Field E] [Algebra K E]
    (F : PolynomialStage K) [F.product.IsSplittingField K E] (f : E →ₐ[K] D) :
    f.fieldRange = F.generatedField D := by
  have splits : F.product.IsSplittingField K f.fieldRange :=
    Polynomial.IsSplittingField.of_algEquiv f.fieldRange F.product f.equivFieldRange
  rw [generatedField, roots_eq_rootSet]
  exact (IntermediateField.isSplittingField_iff.mp splits).2

/-- View an embedding of a splitting field as an isomorphism onto the matching stage. -/
noncomputable def equivGeneratedField {E : Type s} [Field E] [Algebra K E]
    (F : PolynomialStage K) [F.product.IsSplittingField K E] (f : E →ₐ[K] D) :
    E ≃ₐ[K] F.generatedField D :=
  f.equivFieldRange.trans (IntermediateField.equivOfEq (F.fieldRange_eq_generatedField f))

@[simp] theorem coe_equivGeneratedField_apply {E : Type s} [Field E] [Algebra K E]
    (F : PolynomialStage K) [F.product.IsSplittingField K E] (f : E →ₐ[K] D) (x : E) :
    (F.equivGeneratedField f x : D) = f x := by
  simp [equivGeneratedField]

theorem generatedField_mono (L : Type v) [Field L] [Algebra K L] :
    Monotone (generatedField L : PolynomialStage K → IntermediateField K L) := by
  intro F G h
  apply IntermediateField.adjoin.mono
  rintro x ⟨p, hp, hpx⟩
  exact ⟨p, h p hp, hpx⟩

theorem upper (F G : PolynomialStage K) : ∃ H, F ≤ H ∧ G ≤ H :=
  ⟨⟨F.polynomials ++ G.polynomials⟩, fun _ hp => List.mem_append_left _ hp,
    fun _ hp => List.mem_append_right _ hp⟩

/-- Any algebraic element lies in the stage for one monic polynomial it satisfies. -/
theorem covers {L : Type v} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (x : L) :
    ∃ F : PolynomialStage K, x ∈ F.generatedField L := by
  obtain ⟨p, hp, hpx⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  let F : PolynomialStage K := ⟨[⟨p, hp⟩]⟩
  have root : x ∈ F.roots := ⟨⟨p, hp⟩, List.mem_cons_self, hpx⟩
  exact ⟨F, IntermediateField.subset_adjoin K F.roots root⟩

/-- The matching root-generated stages cover any two algebraic extensions. -/
def matchingSystem (K : Type u) (C : Type v) (D : Type w)
    [Field K] [Field C] [Field D] [Algebra K C] [Algebra K D]
    [Algebra.IsAlgebraic K C] [Algebra.IsAlgebraic K D] :
    System K C D (PolynomialStage K) where
  source := generatedField C
  target := generatedField D
  source_mono := generatedField_mono C
  target_mono := generatedField_mono D
  upper := upper
  cover_source := covers
  cover_target := covers

/-- A coherent family over the root-generated fields yields the global isomorphism graph. -/
theorem matchingSystem_gluing [Algebra.IsAlgebraic K C] [Algebra.IsAlgebraic K D]
    {localIso : (matchingSystem K C D).LocalGraph} (coherent : (matchingSystem K C D).Coherent localIso) :
    IsAlgEquivGraph K C D (globalGraph localIso) :=
  globalGraph_isAlgEquiv coherent

variable [Algebra.IsAlgebraic K C] [Algebra.IsAlgebraic K D] [IsAlgClosed C]

/-- Any two matching root-generated stages admit a base-field isomorphism. -/
theorem localIso_nonempty [IsAlgClosed D] (F : PolynomialStage K) :
    Nonempty ((matchingSystem K C D).LocalIso F) := by
  change Nonempty (F.generatedField C ≃ₐ[K] F.generatedField D)
  let _ := F.generatedField_isSplittingField C
  let f : F.generatedField C →ₐ[K] D :=
    Polynomial.IsSplittingField.lift (F.generatedField C) F.product (IsAlgClosed.splits _)
  exact ⟨F.equivGeneratedField f⟩

/-- Extend a given stage isomorphism along a containment of polynomial families. -/
theorem exists_extension [IsAlgClosed D] {F G : PolynomialStage K} (h : F ≤ G)
    (e : (matchingSystem K C D).LocalIso F) :
    ∃ g : (matchingSystem K C D).LocalIso G, (matchingSystem K C D).Agrees h e g := by
  have smaller : F.generatedField C ≤ G.generatedField C := generatedField_mono C h
  let low := IntermediateField.restrict smaller
  let iEquiv := IntermediateField.restrictAlgEquiv smaller
  let lowMap : low →ₐ[K] D := (F.generatedField D).val.comp (e.toAlgHom.comp iEquiv.symm.toAlgHom)
  let _ : Algebra.IsAlgebraic K (G.generatedField C) :=
    Algebra.IsAlgebraic.of_injective (G.generatedField C).val (G.generatedField C).val.injective
  let _ : Algebra.IsAlgebraic low (G.generatedField C) :=
    Algebra.IsAlgebraic.tower_top (K := K) low
  obtain ⟨highMap, highRestricts⟩ :=
    IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := K) (L := low) (E := G.generatedField C) lowMap
  let _ := G.generatedField_isSplittingField C
  let g : G.generatedField C ≃ₐ[K] G.generatedField D := G.equivGeneratedField highMap
  refine ⟨g, ?_⟩
  intro x
  apply Subtype.ext
  have eval := congrArg (fun f : low →ₐ[K] D => f (iEquiv x)) highRestricts
  have lifted : algebraMap low (G.generatedField C) (iEquiv x) =
      IntermediateField.inclusion smaller x := rfl
  change highMap (algebraMap low (G.generatedField C) (iEquiv x)) = lowMap (iEquiv x) at eval
  rw [lifted] at eval
  change (e x : D) = (G.equivGeneratedField highMap (IntermediateField.inclusion smaller x) : D)
  rw [coe_equivGeneratedField_apply]
  have low_eval : lowMap (iEquiv x) = (e x : D) := by
    exact congrArg (fun z : F.generatedField C => (e z : D)) (iEquiv.symm_apply_apply x)
  exact low_eval.symm.trans eval.symm

/-- Restrict an isomorphism to the fields at a smaller polynomial stage. -/
noncomputable def restrictIso {F G : PolynomialStage K} (h : F ≤ G)
    (g : (matchingSystem K C D).LocalIso G) : (matchingSystem K C D).LocalIso F := by
  change F.generatedField C ≃ₐ[K] F.generatedField D
  let _ := F.generatedField_isSplittingField C
  let f : F.generatedField C →ₐ[K] D := (G.generatedField D).val.comp
    (g.toAlgHom.comp (IntermediateField.inclusion (generatedField_mono C h)))
  exact F.equivGeneratedField f

theorem restrictIso_agrees {F G : PolynomialStage K} (h : F ≤ G)
    (g : (matchingSystem K C D).LocalIso G) : (matchingSystem K C D).Agrees h (restrictIso h g) g := by
  intro x
  apply Subtype.ext
  rfl

/-- Restriction between any two matching stages is surjective, including inseparable stages. -/
theorem restrictIso_surjective [IsAlgClosed D] {F G : PolynomialStage K} (h : F ≤ G) :
    Function.Surjective (restrictIso h : (matchingSystem K C D).LocalIso G → _) := by
  intro e
  obtain ⟨g, hg⟩ := exists_extension h e
  refine ⟨g, AlgEquiv.ext fun x => ?_⟩
  apply IntermediateField.inclusion_injective (generatedField_mono D h)
  exact (restrictIso_agrees h g x).trans (hg x).symm

/-- The restriction agrees with the identity bonding map of the directed system. -/
theorem restrictIso_refl (F : PolynomialStage K) (e : (matchingSystem K C D).LocalIso F) :
    restrictIso (le_refl F) e = e := by
  refine AlgEquiv.ext fun x => ?_
  have relation := restrictIso_agrees (le_refl F) e x
  exact Subtype.ext (congrArg Subtype.val relation)

/-- Successive restrictions agree with direct restriction. -/
theorem restrictIso_trans {F G H : PolynomialStage K} (hFG : F ≤ G) (hGH : G ≤ H)
    (e : (matchingSystem K C D).LocalIso H) :
    restrictIso hFG (restrictIso hGH e) = restrictIso (le_trans hFG hGH) e := by
  refine AlgEquiv.ext fun x => Subtype.ext ?_
  let xG := IntermediateField.inclusion (generatedField_mono C hFG) x
  let xH := IntermediateField.inclusion (generatedField_mono C hGH) xG
  have h₁ : (restrictIso hFG (restrictIso hGH e) x : D) = (restrictIso hGH e xG : D) :=
    congrArg Subtype.val (restrictIso_agrees hFG (restrictIso hGH e) x)
  have h₂ : (restrictIso hGH e xG : D) = (e xH : D) :=
    congrArg Subtype.val (restrictIso_agrees hGH e xG)
  have h₃ : (restrictIso (le_trans hFG hGH) e x : D) = (e xH : D) :=
    congrArg Subtype.val (restrictIso_agrees (le_trans hFG hGH) e x)
  exact h₁.trans (h₂.trans h₃.symm)

/-- There are finitely many isomorphisms with a finite-dimensional source field. -/
theorem finiteAlgEquiv {E : Type v} {L : Type w} [Field E] [Field L] [Algebra K E] [Algebra K L]
    [FiniteDimensional K E] : Finite (E ≃ₐ[K] L) :=
  Finite.of_injective AlgEquiv.toAlgHom
    (fun {_ _} h => AlgEquiv.ext (fun x => congrArg (fun f : E →ₐ[K] L => f x) h))

theorem localIso_finite (F : PolynomialStage K) : Finite ((matchingSystem K C D).LocalIso F) := by
  change Finite (F.generatedField C ≃ₐ[K] F.generatedField D)
  let _ := F.generatedField_finiteDimensional C
  exact finiteAlgEquiv

omit [Algebra.IsAlgebraic K C] in
theorem localAut_finite (F : PolynomialStage K) : Finite (F.generatedField C ≃ₐ[K] F.generatedField C) := by
  let _ := F.generatedField_finiteDimensional C
  exact finiteAlgEquiv

end PolynomialStage

end ACZoo.CoherentClosureIsomorphism

#print axioms ACZoo.CoherentClosureIsomorphism.globalGraph_isAlgEquiv
#print axioms ACZoo.CoherentClosureIsomorphism.gluing_of_stageGraphs
#print axioms ACZoo.CoherentClosureIsomorphism.AssemblyData.assemble
#print axioms ACZoo.CoherentClosureIsomorphism.AssemblyData.assemble_on_stage
#print axioms ACZoo.CoherentClosureIsomorphism.PolynomialStage.matchingSystem_gluing
#print axioms ACZoo.CoherentClosureIsomorphism.PolynomialStage.generatedField_isSplittingField
#print axioms ACZoo.CoherentClosureIsomorphism.PolynomialStage.generatedField_finiteDimensional
#print axioms ACZoo.CoherentClosureIsomorphism.PolynomialStage.exists_extension
#print axioms ACZoo.CoherentClosureIsomorphism.PolynomialStage.restrictIso_surjective
#print axioms ACZoo.CoherentClosureIsomorphism.PolynomialStage.localIso_finite
