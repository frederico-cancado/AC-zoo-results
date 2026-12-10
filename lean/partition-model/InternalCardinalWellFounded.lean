import InternalMinimalCardinalClasses
import InternalFinitePreimages

/-!
# Finite bases, well-foundedness, and antichains of cardinal classes

Classes here are taken inside a given family. The order compares any pair of
representatives, and Cantor–Bernstein identifies the members of each class.
The equivalence therefore does not require simultaneous choices from the
family or a rank convention for cardinal representatives.
-/

namespace OAI.PartitionConsistency.InternalCardinalWellFounded

open Formula SetLanguage InternalGraphs InternalAntichains InternalSetOperations
open InternalCardinalMinima InternalMinimalCardinalClasses InternalFinitePreimages
open InternalGraphOperations InternalSlices

variable {M : Type*} (E : M → M → Prop)

def ClassBelow (c d : M) : Prop := ∃ x, E x c ∧ ∃ y, E y d ∧ Injects E x y

def ClassAntichain (family classes : M) : Prop :=
  (∀ c, E c classes → ∃ x, E x family ∧ ClassOf E family x c) ∧
  ∀ c d, E c classes → E d classes → c ≠ d → ¬ ClassBelow E c d

def classBelow {n : ℕ} (c d : Fin n) : Formula n :=
  rename ![c, d] (.ex ((Formula.mem 2 0).conj (.ex ((Formula.mem 3 1).conj (embeds 2 3)))) : Formula 2)

theorem realize_classBelow {n : ℕ} (v : Fin n → M) (c d : Fin n) :
    Realize E v (classBelow c d) ↔ ClassBelow E (v c) (v d) := by
  simp only [classBelow, ClassBelow, Injects, Realize, realize_rename, realize_embeds]
  rfl

def classAntichain {n : ℕ} (family classes : Fin n) : Formula n :=
  let representable : Formula 2 := .all ((Formula.mem 2 1).imp
    (.ex ((Formula.mem 3 0).conj (classOf 0 3 2))))
  let incomparable : Formula 2 := .all (.all (((Formula.mem 2 1).conj ((Formula.mem 3 1).conj
    (Formula.equal 2 3).neg)).imp (classBelow 2 3).neg))
  rename ![family, classes] (representable.conj incomparable)

theorem realize_classAntichain {n : ℕ} (v : Fin n → M) (family classes : Fin n) :
    Realize E v (classAntichain family classes) ↔ ClassAntichain E (v family) (v classes) := by
  simp only [classAntichain, ClassAntichain, Realize, realize_rename, realize_classOf,
    realize_classBelow, and_imp]
  rfl

def classAntichainsFinite : Sentence := .all (.all ((classAntichain 0 1).imp (finiteSet 1)))

theorem finite_classAntichains_of_finiteBasis (model : Models E ZF)
    (basis : Realize E Fin.elim0 finiteBasis) {family classes : M}
    (chain : ClassAntichain E family classes) : Realize E ![classes] finiteFormula := by
  obtain ⟨u, union⟩ := exists_union E model classes
  have origin (x c : M) (hc : E c classes) (hx : E x c) : E x family ∧ ClassOf E family x c := by
    obtain ⟨m, _, hClass⟩ := chain.1 c hc
    obtain ⟨hxFamily, eq⟩ := (hClass x).mp hx
    exact ⟨hxFamily, classOf_of_sameCardinal E model eq hClass⟩
  have sub (x : M) (hx : E x u) : E x family := by
    obtain ⟨c, hc, hxC⟩ := (union x).mp hx
    exact (origin x c hc hxC).1
  have restrictClass (x c : M) (hc : E c classes) (classX : ClassOf E family x c) : ClassOf E u x c := by
    intro y
    constructor
    · intro hy
      exact ⟨(union y).mpr ⟨c, hc, hy⟩, ((classX y).mp hy).2⟩
    · rintro ⟨hy, same⟩
      exact (classX y).mpr ⟨sub y hy, same⟩
  obtain ⟨minima, finite, minimumClasses⟩ := exists_finite_minimalCardinalClasses E model basis u
  have eq : minima = classes := model_extensionality E model fun c => by
    constructor
    · intro hc
      obtain ⟨m, min, minClass⟩ := (minimumClasses c).mp hc
      obtain ⟨d, hd, hmD⟩ := (union m).mp min.1
      have classD := restrictClass m d hd (origin m d hd hmD).2
      have eq := model_extensionality E model fun y => (minClass y).trans (classD y).symm
      exact eq.symm ▸ hd
    · intro hc
      obtain ⟨x, hx, classX⟩ := chain.1 c hc
      have hxC := (classX x).mpr ⟨hx, sameCardinal_refl E model x⟩
      refine (minimumClasses c).mpr ⟨x, ⟨(union x).mpr ⟨c, hc, hxC⟩, ?_⟩, restrictClass x c hc classX⟩
      intro y hy yx
      obtain ⟨d, hd, hyD⟩ := (union y).mp hy
      by_cases same : d = c
      · exact ((classX y).mp (same ▸ hyD)).2.1
      · exact (chain.2 d c hd hc same ⟨y, hyD, x, hxC, yx⟩).elim
  exact eq ▸ finite

theorem classAntichainsFinite_of_finiteBasis (model : Models E ZF)
    (basis : Realize E Fin.elim0 finiteBasis) : Realize E Fin.elim0 classAntichainsFinite := by
  intro family classes chain
  let v : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 family) classes
  exact (realize_finiteSet E v 1).mpr (finite_classAntichains_of_finiteBasis E model basis
    ((realize_classAntichain E v 0 1).mp chain))

def cardinalWellFounded : Sentence := .all ((SetLanguage.nonempty 0).imp (.ex (minimalIn 0 1)))

theorem cardinalWellFounded_of_coinitialMinima (co : Realize E Fin.elim0 coinitialMinima) :
    Realize E Fin.elim0 cardinalWellFounded := by
  intro family has
  obtain ⟨x, hx⟩ := (realize_nonempty E (Fin.snoc Fin.elim0 family) 0).mp has
  obtain ⟨m, min, _⟩ := co family x hx
  let u : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 family) x) m
  let v : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 family) m
  exact ⟨m, (realize_minimalIn E v 0 1).mpr ((realize_minimalIn E u 0 2).mp min)⟩

theorem coinitialMinima_of_cardinalWellFounded (model : Models E ZF)
    (wf : Realize E Fin.elim0 cardinalWellFounded) : Realize E Fin.elim0 coinitialMinima := by
  intro family x hx
  let p : Formula 2 := embeds 1 0
  obtain ⟨lower, spec⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![x] family
  have lowerAt (y : M) : E y lower ↔ E y family ∧ Injects E y x :=
    (spec y).trans (and_congr_right fun _ => realize_embeds E (Fin.snoc ![x] y) 1 0)
  have has : Realize E (Fin.snoc Fin.elim0 lower) (SetLanguage.nonempty 0) :=
    (realize_nonempty E _ 0).mpr ⟨x, (lowerAt x).mpr ⟨hx, injects_refl E model x⟩⟩
  obtain ⟨m, hm⟩ := wf lower has
  let v : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 family) x) m
  obtain ⟨hmLower, min⟩ := (realize_minimalIn E (Fin.snoc (Fin.snoc Fin.elim0 lower) m) 0 1).mp hm
  obtain ⟨hmFamily, mx⟩ := (lowerAt m).mp hmLower
  exact ⟨m, (realize_minimalIn E v 0 2).mpr ⟨hmFamily, fun y hy ym =>
      min y ((lowerAt y).mpr ⟨hy, injects_trans E model ym mx⟩) ym⟩,
    (realize_embeds E v 2 1).mpr mx⟩

/-- Well-foundedness and finite antichains in each internal set of cardinal
classes give a finite basis. Finite preimage sampling supplies actual members
of the original family once the minimal classes have been shown finite. -/
theorem finiteBasis_of_cardinalWellFounded_and_classAntichainsFinite (model : Models E ZF)
    (wf : Realize E Fin.elim0 cardinalWellFounded)
    (antichains : Realize E Fin.elim0 classAntichainsFinite) : Realize E Fin.elim0 finiteBasis := by
  have co := coinitialMinima_of_cardinalWellFounded E model wf
  intro family _
  let p : Formula 2 := minimalIn 0 1
  obtain ⟨minimal, spec⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) ![family] family
  have minAt (x : M) : E x minimal ↔ Minimal E (fun y => E y family) x := by
    refine ((spec x).trans (and_congr_right fun _ => realize_minimalIn E (Fin.snoc ![family] x) 0 1)).trans ?_
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  let q : Formula 3 := classOf 0 1 2
  have classAt (x c : M) : Realize E (Fin.snoc (Fin.snoc ![family] x) c) q ↔ ClassOf E family x c :=
    realize_classOf E (Fin.snoc (Fin.snoc ![family] x) c) 0 1 2
  obtain ⟨f, hF, hEdges⟩ := exists_functionGraph E model q ![family] minimal (by
    intro x _
    obtain ⟨c, hc, unique⟩ := existsUnique_cardinalClass E model family x
    exact ⟨c, (classAt x c).mpr hc, fun d hd => unique d ((classAt x d).mp hd)⟩)
  have edge' (x c : M) : EdgeSpec E f x c ↔ E x minimal ∧ ClassOf E family x c :=
    (realize_edge E ![f, x, c] 0 1 2).symm.trans ((hEdges x c).trans (and_congr_right fun _ => classAt x c))
  obtain ⟨classes, range⟩ := exists_image E model hF (fun _ h => h)
  have fromMinimal (c : M) (hc : E c classes) :
      ∃ x, Minimal E (fun y => E y family) x ∧ ClassOf E family x c := by
    obtain ⟨x, hx, edgeC⟩ := (range c).mp hc
    exact ⟨x, (minAt x).mp hx, ((edge' x c).mp edgeC).2⟩
  have chain : ClassAntichain E family classes := by
    constructor
    · intro c hc
      obtain ⟨x, min, classX⟩ := fromMinimal c hc
      exact ⟨x, min.1, classX⟩
    · rintro c d hc hd different ⟨x, hxC, y, hyD, xy⟩
      obtain ⟨u, minU, classU⟩ := fromMinimal c hc
      obtain ⟨v, minV, classV⟩ := fromMinimal d hd
      have ux := ((classU x).mp hxC).2
      have vy := ((classV y).mp hyD).2
      have uv := injects_trans E model ux.1 (injects_trans E model xy vy.2)
      have vu := minV.2 u minU.1 uv
      exact different ((classOf_eq_iff_sameCardinal E model minU.1 classU classV).mpr ⟨uv, vu⟩)
  let v : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 family) classes
  have finite : Realize E ![classes] finiteFormula := (realize_finiteSet E v 1).mp
    (antichains family classes ((realize_classAntichain E v 0 1).mpr chain))
  have maps : Realize E ![f, minimal, classes] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![f, minimal, classes] 0 1 2).mpr ⟨hF, fun x c hx hc => (range c).mpr ⟨x, hx, hc⟩⟩
  have onto : Realize E ![f, minimal, classes] (surjection 0 1 2) :=
    (realize_surjection E ![f, minimal, classes] 0 1 2).mpr ⟨maps, fun c => (range c).mp⟩
  obtain ⟨sample, subSample, finiteSample, lifts⟩ := exists_finitePreimageSample E model onto (fun _ h => h) finite
  let w : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 family) sample
  refine ⟨sample, (realize_subset E w 1 0).mpr (fun x hx => ((minAt x).mp (subSample x hx)).1),
    (realize_finiteSet E w 1).mpr finiteSample, (realize_coinitial E w 1 0).mpr ?_⟩
  intro x hx
  obtain ⟨m, hm, mx⟩ := co family x hx
  let u : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 family) x) m
  have minM := (realize_minimalIn E u 0 2).mp hm
  have inMinimal := (minAt m).mpr minM
  obtain ⟨c, edgeC, _⟩ := ((realize_functionOn E ![f, minimal] 0 1).mp hF).2 m inMinimal
  obtain ⟨y, hy, edgeY⟩ := lifts c ((range c).mpr ⟨m, inMinimal, edgeC⟩)
  have classY := ((edge' y c).mp edgeY).2
  have classM := ((edge' m c).mp edgeC).2
  have same := (classOf_eq_iff_sameCardinal E model ((minAt y).mp (subSample y hy)).1 classY classM).mp rfl
  exact ⟨y, hy, injects_trans E model same.1 ((realize_embeds E u 2 1).mp mx)⟩

theorem finiteBasis_iff_cardinalWellFounded_and_classAntichainsFinite (model : Models E ZF) :
    Realize E Fin.elim0 finiteBasis ↔
      Realize E Fin.elim0 cardinalWellFounded ∧ Realize E Fin.elim0 classAntichainsFinite := by
  constructor
  · intro basis
    exact ⟨cardinalWellFounded_of_coinitialMinima E (coinitialMinima_of_finiteBasis E model basis),
      classAntichainsFinite_of_finiteBasis E model basis⟩
  · rintro ⟨wf, finite⟩
    exact finiteBasis_of_cardinalWellFounded_and_classAntichainsFinite E model wf finite

def finiteBasisCharacterization : Sentence := finiteBasis.iff (cardinalWellFounded.conj classAntichainsFinite)

theorem realize_finiteBasisCharacterization (model : Models E ZF) :
    Realize E Fin.elim0 finiteBasisCharacterization := by
  exact ⟨(finiteBasis_iff_cardinalWellFounded_and_classAntichainsFinite E model).mp,
    (finiteBasis_iff_cardinalWellFounded_and_classAntichainsFinite E model).mpr⟩

end OAI.PartitionConsistency.InternalCardinalWellFounded
