import InternalCantorBernstein

/-!
# The finite internal set of minimal cardinal classes

Separation forms a member's equivalence class for mutual injections within
the given family. Replacement on a finite coinitial sample of minimal members
collects all minimal classes. This makes no choice of rank or of a global
representative.
-/

namespace OAI.PartitionConsistency.InternalMinimalCardinalClasses

open Formula SetLanguage InternalGraphs InternalAntichains InternalCardinalMinima
open InternalGraphOperations InternalFiniteRanges InternalCantorBernstein InternalPowerSets

variable {M : Type*} (E : M → M → Prop)

def SameCardinal (x y : M) : Prop := Injects E x y ∧ Injects E y x

theorem sameCardinal_refl (model : Models E ZF) (x : M) : SameCardinal E x x :=
  ⟨injects_refl E model x, injects_refl E model x⟩

theorem SameCardinal.symm {x y : M} (h : SameCardinal E x y) : SameCardinal E y x :=
  ⟨h.2, h.1⟩

theorem sameCardinal_trans (model : Models E ZF) {x y z : M}
    (xy : SameCardinal E x y) (yz : SameCardinal E y z) : SameCardinal E x z :=
  ⟨injects_trans E model xy.1 yz.1, injects_trans E model yz.2 xy.2⟩

def sameCardinal {n : ℕ} (x y : Fin n) : Formula n := (embeds x y).conj (embeds y x)

theorem realize_sameCardinal {n : ℕ} (v : Fin n → M) (x y : Fin n) :
    Realize E v (sameCardinal x y) ↔ SameCardinal E (v x) (v y) := by
  exact and_congr (realize_embeds E v x y) (realize_embeds E v y x)

def ClassOf (family x c : M) : Prop := ∀ y, E y c ↔ E y family ∧ SameCardinal E x y

theorem classOf_iff_internal_bijections (model : Models E ZF) {family x c : M} :
    ClassOf E family x c ↔ ∀ y, E y c ↔ E y family ∧ Equinumerous E x y := by
  unfold ClassOf SameCardinal
  apply forall_congr'
  intro y
  exact iff_congr Iff.rfl (and_congr_right fun _ => mutual_injections_iff_bijection E model)

def classOf {n : ℕ} (family x c : Fin n) : Formula n :=
  rename ![family, x, c] (.all ((Formula.mem 3 2).iff
    ((Formula.mem 3 0).conj (sameCardinal 1 3))) : Formula 3)

theorem realize_classOf {n : ℕ} (v : Fin n → M) (family x c : Fin n) :
    Realize E v (classOf family x c) ↔ ClassOf E (v family) (v x) (v c) := by
  simp [classOf, ClassOf, Realize, realize_sameCardinal, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]
  constructor
  · intro h y
    exact ⟨(h y).1, fun hx => (h y).2 hx.1 hx.2⟩
  · intro h y
    exact ⟨(h y).mp, fun hy eq => (h y).mpr ⟨hy, eq⟩⟩

theorem existsUnique_cardinalClass (model : Models E ZF) (family x : M) :
    ∃! c, ClassOf E family x c := by
  let p : Formula 2 := sameCardinal 0 1
  obtain ⟨c, spec⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![x] family
  have eq (y : M) : E y c ↔ E y family ∧ SameCardinal E x y :=
    (spec y).trans (and_congr_right fun _ => realize_sameCardinal E (Fin.snoc ![x] y) 0 1)
  exact ⟨c, eq, fun c' hc' => model_extensionality E model fun y => (hc' y).trans (eq y).symm⟩

theorem classOf_of_sameCardinal (model : Models E ZF) {family x y c : M}
    (xy : SameCardinal E x y) (classX : ClassOf E family x c) : ClassOf E family y c := by
  intro z
  refine (classX z).trans (and_congr_right fun _ => ⟨?_, ?_⟩)
  · exact sameCardinal_trans E model (xy.symm E)
  · exact sameCardinal_trans E model xy

theorem classOf_eq_iff_sameCardinal (model : Models E ZF) {family x y c d : M}
    (hx : E x family) (hxClass : ClassOf E family x c) (hyClass : ClassOf E family y d) :
    c = d ↔ SameCardinal E x y := by
  constructor
  · intro eq
    have hxc := (hxClass x).mpr ⟨hx, sameCardinal_refl E model x⟩
    exact (((hyClass x).mp (eq ▸ hxc)).2).symm E
  · intro h
    exact model_extensionality E model fun z =>
      ((classOf_of_sameCardinal E model h hxClass) z).trans (hyClass z).symm

def representsMinimum {n : ℕ} (family c : Fin n) : Formula n :=
  rename ![family, c] (.ex ((minimalIn 0 2).conj (classOf 0 2 1)) : Formula 2)

theorem realize_representsMinimum {n : ℕ} (v : Fin n → M) (family c : Fin n) :
    Realize E v (representsMinimum family c) ↔
      ∃ x, Minimal E (fun y => E y (v family)) x ∧ ClassOf E (v family) x (v c) := by
  simp [representsMinimum, Realize, realize_minimalIn, realize_classOf,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

theorem exists_finite_minimalCardinalClasses (model : Models E ZF)
    (basis : Realize E Fin.elim0 finiteBasis) (family : M) :
    ∃ classes, Realize E ![classes] finiteFormula ∧
      ∀ c, E c classes ↔ ∃ m, Minimal E (fun y => E y family) m ∧ ClassOf E family m c := by
  classical
  by_cases has : ∃ x, E x family
  · obtain ⟨sample, finite, min, coinitial⟩ := finite_coinitial_minima E model basis has
    let p : Formula 3 := classOf 0 1 2
    have meaning (x c : M) : Realize E (Fin.snoc (Fin.snoc ![family] x) c) p ↔ ClassOf E family x c :=
      realize_classOf E (Fin.snoc (Fin.snoc ![family] x) c) 0 1 2
    obtain ⟨f, hF, edges⟩ := exists_functionGraph E model p ![family] sample (by
      intro x _
      obtain ⟨c, hc, unique⟩ := existsUnique_cardinalClass E model family x
      exact ⟨c, (meaning x c).mpr hc, fun d hd => unique d ((meaning x d).mp hd)⟩)
    have edge' (x c : M) : EdgeSpec E f x c ↔ E x sample ∧ ClassOf E family x c :=
      (realize_edge E ![f, x, c] 0 1 2).symm.trans ((edges x c).trans (and_congr_right fun _ => meaning x c))
    obtain ⟨classes, range⟩ := exists_image E model hF (fun _ h => h)
    refine ⟨classes, finite_image_of_finite_domain E model hF finite range, fun c => ?_⟩
    constructor
    · rintro h
      obtain ⟨m, hm, edge⟩ := (range c).mp h
      exact ⟨m, min m hm, ((edge' m c).mp edge).2⟩
    · rintro ⟨m, hm, classM⟩
      obtain ⟨x, hx, xm⟩ := coinitial m hm.1
      have same : SameCardinal E m x := ⟨hm.2 x (min x hx).1 xm, xm⟩
      exact (range c).mpr ⟨x, hx, (edge' x c).mpr ⟨hx, classOf_of_sameCardinal E model same classM⟩⟩
  · refine ⟨family, empty_is_finite E model (fun x hx => has ⟨x, hx⟩), fun c => ⟨?_, ?_⟩⟩
    · exact fun hx => (has ⟨c, hx⟩).elim
    · rintro ⟨x, hx, _⟩
      exact (has ⟨x, hx.1⟩).elim

def finiteMinimalCardinalClasses : Sentence := .all (.ex ((finiteSet 1).conj
  (.all ((Formula.mem 2 1).iff (representsMinimum 0 2)))))

theorem finiteMinimalCardinalClasses_of_finiteBasis (model : Models E ZF)
    (basis : Realize E Fin.elim0 finiteBasis) : Realize E Fin.elim0 finiteMinimalCardinalClasses := by
  intro family
  obtain ⟨classes, finite, spec⟩ := exists_finite_minimalCardinalClasses E model basis family
  let v : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 family) classes
  refine ⟨classes, (realize_finiteSet E v 1).mpr finite, fun c => ?_⟩
  have equiv := (spec c).trans (realize_representsMinimum E (Fin.snoc v c) 0 2).symm
  exact ⟨equiv.mp, equiv.mpr⟩

end OAI.PartitionConsistency.InternalMinimalCardinalClasses
