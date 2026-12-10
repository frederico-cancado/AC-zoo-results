import InternalGraphOperations
import InternalSetOperations
import InternalCardinalOperations

/-!
# Cantor growth of internal powersets

Images along an internal injection, the singleton graph, and diagonal
Separation give strict powerset growth by internal injection comparison.
-/

namespace OAI.PartitionConsistency.InternalPowerSets

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def PowerSetSpec (a p : M) : Prop := ∀ u, E u p ↔ ∀ x, E x u → E x a

def powerSetOf {n : ℕ} (a p : Fin n) : Formula n :=
  rename ![a, p] (.all ((Formula.mem 2 1).iff (subset 2 0)) : Formula 2)

theorem realize_powerSetOf {n : ℕ} (v : Fin n → M) (a p : Fin n) :
    Realize E v (powerSetOf a p) ↔ PowerSetSpec E (v a) (v p) := by
  simp only [powerSetOf, PowerSetSpec, Realize, realize_rename, realize_subset]
  constructor
  · intro h u
    exact ⟨(h u).1, (h u).2⟩
  · intro h u
    exact ⟨(h u).mp, (h u).mpr⟩

theorem powerSet_unique (model : Models E ZF) {a p q : M}
    (hp : PowerSetSpec E a p) (hq : PowerSetSpec E a q) : p = q :=
  model_extensionality E model fun u => (hp u).trans (hq u).symm

theorem exists_singletonInjection (model : Models E ZF) {a p : M} (spec : PowerSetSpec E a p) :
    ∃ f, Realize E ![f, a, p] (injection 0 1 2) := by
  let φ : Formula 2 := unorderedPair 1 0 0
  have singleton (x u : M) : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) u) φ ↔ PairSpec E u x x :=
    realize_unorderedPair E (Fin.snoc (Fin.snoc Fin.elim0 x) u) 1 0 0
  have total (x : M) (_ : E x a) : ∃! u, Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) u) φ := by
    obtain ⟨u, hu⟩ := unorderedPair_exists E model x x
    refine ⟨u, (singleton x u).mpr hu, fun v hv => ?_⟩
    exact model_extensionality E model fun y => (((singleton x v).mp hv) y).trans (hu y).symm
  obtain ⟨f, graph, edges⟩ := exists_functionGraph E model φ Fin.elim0 a total
  have value (x u : M) (e : EdgeSpec E f x u) : PairSpec E u x x :=
    (singleton x u).mp ((edges x u).mp ((realize_edge E ![f, x, u] 0 1 2).mpr e)).2
  have maps : Realize E ![f, a, p] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![f, a, p] 0 1 2).mpr ⟨graph, fun x u hx edge => (spec u).mpr ?_⟩
    intro y hy
    exact ((value x u edge y).mp hy).elim (fun eq => eq.symm ▸ hx) (fun eq => eq.symm ▸ hx)
  exact ⟨f, (realize_injection E ![f, a, p] 0 1 2).mpr ⟨maps, fun x y u _ _ hx hy =>
    ((value y u hy x).mp ((value x u hx x).mpr (.inl rfl))).elim id id⟩⟩

private def diagonalFormula : Formula 3 := .ex ((Formula.mem 3 1).conj
    ((edge 0 3 2).conj (Formula.mem 2 3).neg))

/-- Diagonal Separation rules out an internal injection of a powerset into
its base. -/
theorem cantor_no_injection (model : Models E ZF) {a p : M} (spec : PowerSetSpec E a p) :
    ¬ ∃ f, Realize E ![f, p, a] (injection 0 1 2) := by
  rintro ⟨f, hF⟩
  have inj := (realize_injection E ![f, p, a] 0 1 2).mp hF
  have into := (realize_mapsTo E ![f, p, a] 0 1 2).mp inj.1
  obtain ⟨d, hd⟩ := (realize_separation E diagonalFormula).mp
    (model _ (IsZFAxiom.separation diagonalFormula)) ![f, p] a
  have diag (x : M) : E x d ↔ E x a ∧ ∃ u, E u p ∧ EdgeSpec E f u x ∧ ¬ E x u := by
    have meaning : Realize E (Fin.snoc ![f, p] x) diagonalFormula ↔
        ∃ u, E u p ∧ EdgeSpec E f u x ∧ ¬ E x u := by
      simp [diagonalFormula, Realize, realize_edge]
    exact (hd x).trans (and_congr_right fun _ => meaning)
  have hp : E d p := (spec d).mpr fun x hx => ((diag x).mp hx).1
  obtain ⟨x, hx, _⟩ := ((realize_functionOn E ![f, p] 0 1).mp into.1).2 d hp
  have paradox (h : E x d) : False := by
    obtain ⟨_, u, hu, val, excluded⟩ := (diag x).mp h
    exact excluded (inj.2 d u x hp hu hx val ▸ h)
  exact paradox ((diag x).mpr ⟨into.2 d x hp hx, d, hp, hx, paradox⟩)

def subsetImage {n : ℕ} (f u v : Fin n) : Formula n := rename ![f, u, v]
  (.all ((Formula.mem 3 2).iff (.ex ((Formula.mem 4 1).conj (edge 0 4 3)))) : Formula 3)

theorem realize_subsetImage {n : ℕ} (env : Fin n → M) (f u v : Fin n) :
    Realize E env (subsetImage f u v) ↔
      ∀ y, E y (env v) ↔ ∃ x, E x (env u) ∧ EdgeSpec E (env f) x y := by
  simp [subsetImage, Realize, realize_edge, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]
  constructor
  · intro h y
    exact ⟨(h y).1, fun ⟨x, hx, value⟩ => (h y).2 x hx value⟩
  · intro h y
    exact ⟨(h y).mp, fun x hx value => (h y).mpr ⟨x, hx, value⟩⟩

/-- Taking the internal images of subsets along an injection gives an
internal injection of powersets. -/
theorem powerSet_imageInjection (model : Models E ZF) {a b p q f : M}
    (hp : PowerSetSpec E a p) (hq : PowerSetSpec E b q)
    (hf : Realize E ![f, a, b] (injection 0 1 2)) :
    ∃ g, Realize E ![g, p, q] (injection 0 1 2) ∧
      ∀ u v, EdgeSpec E g u v → ∀ y, E y v ↔ ∃ x, E x u ∧ EdgeSpec E f x y := by
  have inj := (realize_injection E ![f, a, b] 0 1 2).mp hf
  have maps := (realize_mapsTo E ![f, a, b] 0 1 2).mp inj.1
  have atX := ((realize_functionOn E ![f, a] 0 1).mp maps.1).2
  let φ : Formula 3 := subsetImage 0 1 2
  have spec (u v : M) : Realize E (Fin.snoc (Fin.snoc ![f] u) v) φ ↔
      ∀ y, E y v ↔ ∃ x, E x u ∧ EdgeSpec E f x y :=
    realize_subsetImage E (Fin.snoc (Fin.snoc ![f] u) v) 0 1 2
  have total (u : M) (hu : E u p) : ∃! v, Realize E (Fin.snoc (Fin.snoc ![f] u) v) φ := by
    obtain ⟨v, hv⟩ := exists_image E model maps.1 ((hp u).mp hu)
    exact ⟨v, (spec u v).mpr hv, fun w hw => model_extensionality E model
      fun y => ((spec u w).mp hw y).trans (hv y).symm⟩
  obtain ⟨g, hg, edges⟩ := exists_functionGraph E model φ ![f] p total
  have image (u v : M) (edge : EdgeSpec E g u v) : ∀ y, E y v ↔ ∃ x, E x u ∧ EdgeSpec E f x y :=
    (spec u v).mp ((edges u v).mp ((realize_edge E ![g, u, v] 0 1 2).mpr edge)).2
  have into : Realize E ![g, p, q] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![g, p, q] 0 1 2).mpr ⟨hg, fun u v hu edge => (hq v).mpr ?_⟩
    intro y hy
    obtain ⟨x, hx, edgeF⟩ := (image u v edge y).mp hy
    exact maps.2 x y ((hp u).mp hu x hx) edgeF
  have recovery (u v x y : M) (hu : E u p) (hx : E x a)
      (eg : EdgeSpec E g u v) (ef : EdgeSpec E f x y) : E x u ↔ E y v := by
    refine ⟨fun h => (image u v eg y).mpr ⟨x, h, ef⟩, fun h => ?_⟩
    obtain ⟨z, hz, ez⟩ := (image u v eg y).mp h
    have eq : z = x := inj.2 z x y ((hp u).mp hu z hz) hx ez ef
    exact eq ▸ hz
  refine ⟨g, (realize_injection E ![g, p, q] 0 1 2).mpr ⟨into, ?_⟩, image⟩
  intro u v w hu hv eu ev
  apply model_extensionality E model
  intro x
  constructor
  · intro hx
    have inA := (hp u).mp hu x hx
    obtain ⟨y, ey, _⟩ := atX x inA
    exact (recovery v w x y hv inA ev ey).mpr ((recovery u w x y hu inA eu ey).mp hx)
  · intro hx
    have inA := (hp v).mp hv x hx
    obtain ⟨y, ey, _⟩ := atX x inA
    exact (recovery u w x y hu inA eu ey).mpr ((recovery v w x y hv inA ev ey).mp hx)

theorem powerSet_mono (model : Models E ZF) {a b p q f : M}
    (hp : PowerSetSpec E a p) (hq : PowerSetSpec E b q)
    (hf : Realize E ![f, a, b] (injection 0 1 2)) :
    ∃ g, Realize E ![g, p, q] (injection 0 1 2) := by
  obtain ⟨g, hg, _⟩ := powerSet_imageInjection E model hp hq hf
  exact ⟨g, hg⟩

private def inPreimage : Formula 3 := .ex ((Formula.mem 3 1).conj (edge 0 2 3))

theorem powerSet_bijection (model : Models E ZF) {a b p q f : M}
    (hp : PowerSetSpec E a p) (hq : PowerSetSpec E b q)
    (inject : Realize E ![f, a, b] (injection 0 1 2))
    (surject : Realize E ![f, a, b] (surjection 0 1 2)) :
    ∃ g, Realize E ![g, p, q] (injection 0 1 2) ∧ Realize E ![g, p, q] (surjection 0 1 2) := by
  obtain ⟨g, hG, image⟩ := powerSet_imageInjection E model hp hq inject
  have surj := (realize_surjection E ![f, a, b] 0 1 2).mp surject
  have maps := (realize_mapsTo E ![f, a, b] 0 1 2).mp surj.1
  have evalF := ((realize_functionOn E ![f, a] 0 1).mp maps.1).2
  have gMaps := ((realize_injection E ![g, p, q] 0 1 2).mp hG).1
  have evalG := ((realize_functionOn E ![g, p] 0 1).mp ((realize_mapsTo E ![g, p, q] 0 1 2).mp gMaps).1).2
  refine ⟨g, hG, (realize_surjection E ![g, p, q] 0 1 2).mpr ⟨gMaps, ?_⟩⟩
  intro v hv
  obtain ⟨u, hu⟩ := (realize_separation E inPreimage).mp
    (model _ (IsZFAxiom.separation inPreimage)) ![f, v] a
  have preimage (x : M) : E x u ↔ E x a ∧ ∃ y, E y v ∧ EdgeSpec E f x y := by
    have meaning : Realize E (Fin.snoc ![f, v] x) inPreimage ↔ ∃ y, E y v ∧ EdgeSpec E f x y := by
      simp [inPreimage, Realize, realize_edge]
    exact (hu x).trans (and_congr_right fun _ => meaning)
  have inP := (hp u).mpr fun x hx => ((preimage x).mp hx).1
  obtain ⟨w, hW, _⟩ := evalG u inP
  have same : w = v := model_extensionality E model fun y => by
    constructor
    · intro hy
      obtain ⟨x, hx, ex⟩ := (image u w hW y).mp hy
      obtain ⟨ha, z, hz, ez⟩ := (preimage x).mp hx
      obtain ⟨c, _, unique⟩ := evalF x ha
      have eq := (unique z ez).trans (unique y ex).symm
      exact eq ▸ hz
    · intro hy
      obtain ⟨x, hx, ex⟩ := surj.2 y ((hq v).mp hv y hy)
      exact (image u w hW y).mpr ⟨x, (preimage x).mpr ⟨hx, y, hy, ex⟩, ex⟩
  exact ⟨u, inP, same ▸ hW⟩

def Equinumerous (a b : M) : Prop := ∃ f, Realize E ![f, a, b] (injection 0 1 2) ∧
  Realize E ![f, a, b] (surjection 0 1 2)

def equinumerous {n : ℕ} (a b : Fin n) : Formula n := rename ![a, b]
  (.ex ((injection 2 0 1).conj (surjection 2 0 1)) : Formula 2)

theorem realize_equinumerous {n : ℕ} (v : Fin n → M) (a b : Fin n) :
    Realize E v (equinumerous a b) ↔ Equinumerous E (v a) (v b) := by
  simp only [equinumerous, Equinumerous, realize_rename, Realize]
  apply exists_congr
  intro f
  let env : Fin 3 → M := Fin.snoc (v ∘ ![a, b]) f
  exact and_congr (injection_normalize E env 2 0 1) (surjection_normalize E env 2 0 1)

theorem equinumerous_refl (model : Models E ZF) (a : M) : Equinumerous E a a := by
  let φ : Formula 2 := Formula.equal 0 1
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) φ ↔ x = y := Iff.rfl
  obtain ⟨f, hf, raw⟩ := exists_functionGraph E model φ Fin.elim0 a (by
    intro x _
    exact ⟨x, (meaning x x).mpr rfl, fun y hy => ((meaning x y).mp hy).symm⟩)
  have edges (x y : M) : EdgeSpec E f x y ↔ E x a ∧ x = y :=
    (realize_edge E ![f, x, y] 0 1 2).symm.trans ((raw x y).trans (and_congr_right fun _ => meaning x y))
  have maps : Realize E ![f, a, a] (mapsTo 0 1 2) := (realize_mapsTo E ![f, a, a] 0 1 2).mpr
    ⟨hf, fun x y hx h => ((edges x y).mp h).2 ▸ hx⟩
  exact ⟨f, (realize_injection E ![f, a, a] 0 1 2).mpr ⟨maps, fun x y z _ _ hx hy =>
    ((edges x z).mp hx).2.trans ((edges y z).mp hy).2.symm⟩,
    (realize_surjection E ![f, a, a] 0 1 2).mpr ⟨maps, fun y hy => ⟨y, hy, (edges y y).mpr ⟨hy, rfl⟩⟩⟩⟩

theorem equinumerous_symm (model : Models E ZF) {a b : M} (h : Equinumerous E a b) : Equinumerous E b a := by
  obtain ⟨f, hi, hs⟩ := h
  obtain ⟨g, hi', hs', _⟩ := exists_inverse_bijection E model hi hs
  exact ⟨g, hi', hs'⟩

theorem equinumerous_trans (model : Models E ZF) {a b c : M}
    (h : Equinumerous E a b) (k : Equinumerous E b c) : Equinumerous E a c := by
  obtain ⟨f, hi, hs⟩ := h
  obtain ⟨g, ki, ks⟩ := k
  exact InternalCardinalOperations.exists_composition_bijection E model hi hs ki ks

theorem exists_equinumerous_subset (model : Models E ZF) {a b f : M}
    (hf : Realize E ![f, a, b] (injection 0 1 2)) :
    ∃ u, (∀ y, E y u → E y b) ∧ Equinumerous E a u := by
  have inject := (realize_injection E ![f, a, b] 0 1 2).mp hf
  have maps := (realize_mapsTo E ![f, a, b] 0 1 2).mp inject.1
  obtain ⟨u, image⟩ := exists_image E model maps.1 (fun _ hx => hx)
  have into : Realize E ![f, a, u] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![f, a, u] 0 1 2).mpr ⟨maps.1, fun x y hx h => (image y).mpr ⟨x, hx, h⟩⟩
  refine ⟨u, fun y hy => ?_, f, (realize_injection E ![f, a, u] 0 1 2).mpr ⟨into, inject.2⟩,
    (realize_surjection E ![f, a, u] 0 1 2).mpr ⟨into, fun y => (image y).mp⟩⟩
  obtain ⟨x, hx, h⟩ := (image y).mp hy
  exact maps.2 x y hx h

end OAI.PartitionConsistency.InternalPowerSets
