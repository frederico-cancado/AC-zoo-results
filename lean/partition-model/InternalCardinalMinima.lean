import InternalFiniteRanges

/-!
# Minimal cardinalities below the members of a family

A finite internal enumeration has coinitial minimal values for the injection
preorder. The model's omega induction supplies this fact. With a finite
coinitial basis in a family, Separation retains the members that are minimal
in the whole family.
-/

namespace OAI.PartitionConsistency.InternalCardinalMinima

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices
open InternalGraphOperations InternalFiniteSets InternalFiniteRanges InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

def Injects (x y : M) : Prop := ∃ f, Realize E ![f, x, y] (injection 0 1 2)

theorem injects_refl (model : Models E ZF) (x : M) : Injects E x x :=
  exists_inclusion_injection E model (fun _ hx => hx)

theorem injects_trans (model : Models E ZF) {x y z : M}
    (xy : Injects E x y) (yz : Injects E y z) : Injects E x z := by
  obtain ⟨_, f⟩ := xy
  obtain ⟨_, g⟩ := yz
  exact exists_composition_injection E model f g

def Minimal (members : M → Prop) (x : M) : Prop :=
  members x ∧ ∀ y, members y → Injects E y x → Injects E x y

theorem minimal_iff_no_strictly_smaller {members : M → Prop} {x : M} :
    Minimal E members x ↔ members x ∧ ¬ ∃ y, members y ∧ Injects E y x ∧ ¬ Injects E x y := by
  classical
  constructor
  · rintro ⟨hx, min⟩
    exact ⟨hx, fun ⟨y, hy, yx, notXY⟩ => notXY (min y hy yx)⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun y hy yx => by_contra fun notXY => h ⟨y, hy, yx, notXY⟩⟩

private theorem minimal_of_add_one (model : Models E ZF) {old : M → Prop} (a : M)
    (hOld : ∀ x, old x → ∃ m, Minimal E old m ∧ Injects E m x) :
    ∀ x, old x ∨ x = a → ∃ m, Minimal E (fun y => old y ∨ y = a) m ∧ Injects E m x := by
  classical
  rintro x (hx | eq)
  · obtain ⟨m, ⟨hm, min⟩, mx⟩ := hOld x hx
    by_cases am : Injects E a m
    · refine ⟨a, ⟨.inr rfl, ?_⟩, injects_trans E model am mx⟩
      rintro y (hy | eq) ya
      · exact injects_trans E model am (min y hy (injects_trans E model ya am))
      · subst y
        exact injects_refl E model a
    · refine ⟨m, ⟨.inl hm, ?_⟩, mx⟩
      rintro y (hy | eq) ym
      · exact min y hy ym
      · subst y
        exact (am ym).elim
  · subst x
    by_cases candidate : ∃ y, old y ∧ Injects E y a
    · obtain ⟨x, hx, xa⟩ := candidate
      obtain ⟨m, ⟨hm, min⟩, mx⟩ := hOld x hx
      have ma : Injects E m a := injects_trans E model mx xa
      refine ⟨m, ⟨.inl hm, ?_⟩, ma⟩
      rintro y (hy | eq) ym
      · exact min y hy ym
      · subst y
        exact ma
    · refine ⟨a, ⟨.inr rfl, ?_⟩, injects_refl E model a⟩
      rintro y (hy | eq) ya
      · exact (candidate ⟨y, hy, ya⟩).elim
      · subst y
        exact injects_refl E model a

def minimalInRange {n : ℕ} (f d x : Fin n) : Formula n :=
  rename ![f, d, x] (((rangeAt 0 1 2).conj
    (.all (((rangeAt 0 1 3).conj (embeds 3 2)).imp (embeds 2 3)))) : Formula 3)

theorem realize_minimalInRange {n : ℕ} (v : Fin n → M) (f d x : Fin n) :
    Realize E v (minimalInRange f d x) ↔ Minimal E (RangeAt E (v f) (v d)) (v x) := by
  simp only [minimalInRange, Minimal, Injects, Realize, realize_rename, realize_rangeAt,
    realize_embeds, and_imp]
  rfl

def coinitialRangeMinima : Formula 1 := .all ((functionOn 1 0).imp
  (.all ((rangeAt 1 0 2).imp (.ex ((minimalInRange 1 0 3).conj (embeds 3 2))))))

theorem realize_coinitialRangeMinima (d : M) : Realize E (Fin.snoc Fin.elim0 d) coinitialRangeMinima ↔
    ∀ f, Realize E ![f, d] (functionOn 0 1) → ∀ x, RangeAt E f d x →
      ∃ m, Minimal E (RangeAt E f d) m ∧ Injects E m x := by
  simp only [coinitialRangeMinima, Realize, realize_rangeAt, realize_minimalInRange,
    realize_embeds, realize_functionOn, Injects]
  rfl

theorem minima_coinitial_in_finiteRange (model : Models E ZF) {w d f : M}
    (hW : Realize E ![w] (omega 0)) (hD : E d w)
    (graph : Realize E ![f, d] (functionOn 0 1)) (x : M) (hx : RangeAt E f d x) :
    ∃ m, Minimal E (RangeAt E f d) m ∧ Injects E m x := by
  have claim := omega_induction E model hW coinitialRangeMinima Fin.elim0 (by
    intro z _ empty
    apply (realize_coinitialRangeMinima E z).mpr
    rintro g hGraph y ⟨i, hi, _⟩
    exact (empty i hi).elim) (by
    intro i j _ _ succ ih
    apply (realize_coinitialRangeMinima E j).mpr
    intro f' graphF y hy
    obtain ⟨g, a, graphG, added⟩ := exists_succRangeRestriction E model graphF succ
    obtain ⟨m, ⟨hm, min⟩, my⟩ := minimal_of_add_one E model a
      ((realize_coinitialRangeMinima E i).mp ih g graphG) y ((added y).mp hy)
    exact ⟨m, ⟨(added m).mpr hm, fun t ht => min t ((added t).mp ht)⟩, my⟩)
  exact (realize_coinitialRangeMinima E d).mp (claim d hD) f graph x hx

theorem minima_coinitial_in_finiteSet (model : Models E ZF) {s : M}
    (finite : Realize E ![s] finiteFormula) (x : M) (hx : E x s) :
    ∃ m, Minimal E (fun y => E y s) m ∧ Injects E m x := by
  obtain ⟨w, hw, n, hn, f, _, surj⟩ := (realize_finiteFormula E s).mp finite
  have onto := (realize_surjection E ![f, n, s] 0 1 2).mp surj
  have into := (realize_mapsTo E ![f, n, s] 0 1 2).mp onto.1
  have mem (y : M) : RangeAt E f n y → E y s := fun ⟨i, hi, val⟩ => into.2 i y hi val
  obtain ⟨m, ⟨hm, min⟩, mx⟩ := minima_coinitial_in_finiteRange E model hw hn into.1 x (onto.2 x hx)
  exact ⟨m, ⟨mem m hm, fun t ht => min t (onto.2 t ht)⟩, mx⟩

def minimalIn {n : ℕ} (family x : Fin n) : Formula n :=
  rename ![family, x] (((Formula.mem 1 0).conj
    (.all (((Formula.mem 2 0).conj (embeds 2 1)).imp (embeds 1 2)))) : Formula 2)

theorem realize_minimalIn {n : ℕ} (v : Fin n → M) (family x : Fin n) :
    Realize E v (minimalIn family x) ↔ Minimal E (fun y => E y (v family)) (v x) := by
  simp only [minimalIn, Minimal, Injects, Realize, realize_rename, realize_embeds, and_imp]
  rfl

/-- Every nonempty family has an internal finite coinitial set of its globally minimal members. -/
theorem finite_coinitial_minima (model : Models E ZF) (basis : Realize E Fin.elim0 finiteBasis)
    {family : M} (nonempty : ∃ x, E x family) :
    ∃ sample, Realize E ![sample] finiteFormula ∧
      (∀ m, E m sample → Minimal E (fun y => E y family) m) ∧
      ∀ x, E x family → ∃ m, E m sample ∧ Injects E m x := by
  have has : Realize E (Fin.snoc Fin.elim0 family) (SetLanguage.nonempty 0) :=
    (realize_nonempty E _ 0).mpr nonempty
  obtain ⟨small, subSmall, smallFinite, smallCoinitial⟩ := basis family has
  let v : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 family) small
  have sub : ∀ x, E x small → E x family := (realize_subset E v 1 0).mp subSmall
  have finite : Realize E ![small] finiteFormula := (realize_finiteSet E v 1).mp smallFinite
  have lower : ∀ x, E x family → ∃ y, E y small ∧ Injects E y x := (realize_coinitial E v 1 0).mp smallCoinitial
  let p : Formula 2 := minimalIn 0 1
  obtain ⟨sample, spec⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![family] small
  have belongs (m : M) : E m sample ↔ E m small ∧ Minimal E (fun y => E y family) m :=
    (spec m).trans (and_congr_right fun _ => realize_minimalIn E (Fin.snoc ![family] m) 0 1)
  refine ⟨sample, finite_of_subset E model finite (fun m hm => ((belongs m).mp hm).1),
    fun m hm => ((belongs m).mp hm).2, ?_⟩
  intro x hx
  obtain ⟨y, hy, yx⟩ := lower x hx
  obtain ⟨m, ⟨hm, min⟩, my⟩ := minima_coinitial_in_finiteSet E model finite y hy
  have global : Minimal E (fun t => E t family) m := by
    refine ⟨sub m hm, fun t ht tm => ?_⟩
    obtain ⟨u, hu, ut⟩ := lower t ht
    exact injects_trans E model (min u hu (injects_trans E model ut tm)) ut
  exact ⟨m, (belongs m).mpr ⟨hm, global⟩, injects_trans E model my yx⟩

def coinitialMinima : Sentence := .all (.all ((Formula.mem 1 0).imp
  (.ex ((minimalIn 0 2).conj (embeds 2 1)))))

theorem coinitialMinima_of_finiteBasis (model : Models E ZF)
    (basis : Realize E Fin.elim0 finiteBasis) : Realize E Fin.elim0 coinitialMinima := by
  intro family x hx
  obtain ⟨_, _, min, lower⟩ := finite_coinitial_minima E model basis ⟨x, hx⟩
  obtain ⟨m, hm, mx⟩ := lower x hx
  let v : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 family) x) m
  exact ⟨m, (realize_minimalIn E v 0 2).mpr (min m hm), (realize_embeds E v 2 1).mpr mx⟩

end OAI.PartitionConsistency.InternalCardinalMinima
