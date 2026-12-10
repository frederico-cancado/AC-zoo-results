import InternalPowerSets
import InternalOmegaIteration

/-!
# Finite internal powerset iteration

An iteration is an internal function on a model natural number. It starts at
the given set at zero and takes powersets at successive indices. All statements
use the model's own omega, including its externally nonstandard members.
-/

namespace OAI.PartitionConsistency.InternalPowerIteration

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalPowerSets InternalFiniteSets InternalFinitePreimages InternalOmegaInduction
open InternalOrdinalOrder InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def Run (zero initial d f : M) : Prop :=
  Realize E ![f, d] (functionOn 0 1) ∧ (E zero d → EdgeSpec E f zero initial) ∧
    ∀ i j x y, E i d → E j d → SuccessorSpec E j i →
      EdgeSpec E f i x → EdgeSpec E f j y → PowerSetSpec E x y

def run {n : ℕ} (z a d f : Fin n) : Formula n :=
  let step : Formula 8 := (Formula.mem 4 2).imp ((Formula.mem 5 2).imp ((successor 5 4).imp
    ((edge 3 4 6).imp ((edge 3 5 7).imp (powerSetOf 6 7)))))
  rename ![z, a, d, f] ((functionOn 3 2).conj (((Formula.mem 0 2).imp (edge 3 0 1)).conj
    (.all (.all (.all (.all step))))))

theorem realize_run {n : ℕ} (v : Fin n → M) (z a d f : Fin n) :
    Realize E v (run z a d f) ↔ Run E (v z) (v a) (v d) (v f) := by
  simp [run, Run, Realize, realize_functionOn, realize_edge, realize_successor, realize_powerSetOf,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

theorem predecessor_unique (model : Models E ZF) {d i j : M}
    (hi : SuccessorSpec E d i) (hj : SuccessorSpec E d j) : i = j :=
  InternalOmegaIteration.predecessor_unique E model hi hj

theorem successor_mem_omega (model : Models E ZF) {w d s : M}
    (hW : Realize E ![w] (omega 0)) (hd : E d w) (hs : SuccessorSpec E s d) : E s w :=
  InternalOmegaIteration.successor_mem_omega E model hW hd hs

private theorem as_iterationRun {zero initial d f : M} (h : Run E zero initial d f) :
    InternalOmegaIteration.Run E (powerSetOf 0 1) zero initial d f :=
  ⟨h.1, h.2.1, fun _ _ x y hi hj next hx hy =>
    (realize_powerSetOf E ![x, y] 0 1).mpr (h.2.2 _ _ x y hi hj next hx hy)⟩

theorem exists_run (model : Models E ZF) {w zero : M} (hW : Realize E ![w] (omega 0))
    (hZero : EmptySpec E zero) (initial : M) {d : M} (hd : E d w) :
    ∃ f, Run E zero initial d f := by
  obtain ⟨f, h⟩ := InternalOmegaIteration.exists_run E model (powerSetOf 0 1) (by
    intro x
    obtain ⟨y, power⟩ := exists_powerSet E model x
    exact ⟨y, (realize_powerSetOf E ![x, y] 0 1).mpr power⟩) hW hZero initial hd
  exact ⟨f, h.1, h.2.1, fun _ _ x y hi hj next hx hy =>
    (realize_powerSetOf E ![x, y] 0 1).mp (h.2.2 _ _ x y hi hj next hx hy)⟩

def PowerAt (zero initial n value : M) : Prop :=
  ∃ d f, SuccessorSpec E d n ∧ Run E zero initial d f ∧ EdgeSpec E f n value

def powerAt {n : ℕ} (z a k y : Fin n) : Formula n := rename ![z, a, k, y]
  (.ex (.ex ((successor 4 2).conj ((run 0 1 4 5).conj (edge 5 2 3)))) : Formula 4)

theorem realize_powerAt {n : ℕ} (v : Fin n → M) (z a k y : Fin n) :
    Realize E v (powerAt z a k y) ↔ PowerAt E (v z) (v a) (v k) (v y) := by
  simp [powerAt, PowerAt, Realize, realize_successor, realize_run, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

theorem exists_powerAt (model : Models E ZF) {w zero n : M} (hW : Realize E ![w] (omega 0))
    (empty : EmptySpec E zero) (hn : E n w) (initial : M) : ∃ value, PowerAt E zero initial n value := by
  obtain ⟨d, hd, succ⟩ := ((realize_omega E ![w] 0).mp hW).1.2 n hn
  obtain ⟨f, trace⟩ := exists_run E model hW empty initial hd
  obtain ⟨v, edge, _⟩ := ((realize_functionOn E ![f, d] 0 1).mp trace.1).2 n ((succ n).mpr (.inr rfl))
  exact ⟨v, d, f, succ, trace, edge⟩

/-- A first-order relation preserved by powerset is preserved by comparing
the same index of two internal runs. -/
theorem runs_compare (model : Models E ZF) {w zero a b d e f g : M}
    (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hd : E d w) (he : E e w)
    (hf : Run E zero a d f) (hg : Run E zero b e g)
    (r : Formula 2) (initial : Realize E ![a, b] r)
    (step : ∀ x y p q, Realize E ![x, y] r → PowerSetSpec E x p → PowerSetSpec E y q → Realize E ![p, q] r) :
    ∀ k, E k w → E k d → E k e → ∀ u v, EdgeSpec E f k u → EdgeSpec E g k v → Realize E ![u, v] r :=
  InternalOmegaIteration.runs_compare E model (powerSetOf 0 1) hW empty hd he
    (as_iterationRun E hf) (as_iterationRun E hg) r initial
    (fun x y p q before hp hq => step x y p q before
      ((realize_powerSetOf E ![x, p] 0 1).mp hp) ((realize_powerSetOf E ![y, q] 0 1).mp hq))

theorem powerAt_unique (model : Models E ZF) {w zero a n x y : M}
    (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hn : E n w)
    (hx : PowerAt E zero a n x) (hy : PowerAt E zero a n y) : x = y := by
  obtain ⟨d, f, hd, tf, ex⟩ := hx
  obtain ⟨e, g, he, tg, ey⟩ := hy
  have start : Realize E ![a, a] (Formula.equal 0 1) := rfl
  have compare := runs_compare E model hW empty (successor_mem_omega E model hW hn hd)
    (successor_mem_omega E model hW hn he) tf tg (Formula.equal 0 1) start (by
      intro u v p q eq powerP powerQ
      have huv : u = v := eq
      subst v
      exact powerSet_unique E model powerP powerQ)
  exact compare n hn ((hd n).mpr (.inr rfl)) ((he n).mpr (.inr rfl)) x y ex ey

theorem powerAt_mono (model : Models E ZF) {w zero a b n x y f : M}
    (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hn : E n w)
    (hx : PowerAt E zero a n x) (hy : PowerAt E zero b n y)
    (hf : Realize E ![f, a, b] (injection 0 1 2)) : ∃ h, Realize E ![h, x, y] (injection 0 1 2) := by
  obtain ⟨d, F, hd, tf, ex⟩ := hx
  obtain ⟨e, G, he, tg, ey⟩ := hy
  have start := (realize_embeds E ![a, b] 0 1).mpr ⟨f, hf⟩
  have compare := runs_compare E model hW empty (successor_mem_omega E model hW hn hd)
    (successor_mem_omega E model hW hn he) tf tg (embeds 0 1) start (by
      intro u v p q old hp hq
      obtain ⟨f', hf'⟩ := (realize_embeds E ![u, v] 0 1).mp old
      exact (realize_embeds E ![p, q] 0 1).mpr (powerSet_mono E model hp hq hf'))
  exact (realize_embeds E ![x, y] 0 1).mp (compare n hn ((hd n).mpr (.inr rfl)) ((he n).mpr (.inr rfl)) x y ex ey)

private def growsThrough : Formula 3 :=
  let step : Formula 6 := ((edge 0 3 4).conj (edge 0 2 5)).imp ((embeds 4 5).conj (embeds 5 4).neg)
  ((Formula.mem 2 1).imp (.all (((Formula.mem 3 1).conj (Formula.mem 3 2)).imp (.all (.all step)))))

private theorem realize_growsThrough (f d j : M) :
    Realize E (Fin.snoc ![f, d] j) growsThrough ↔ E j d →
      ∀ i, E i d → E i j → ∀ x y, EdgeSpec E f i x → EdgeSpec E f j y →
        (∃ g, Realize E ![g, x, y] (injection 0 1 2)) ∧ ¬ ∃ g, Realize E ![g, y, x] (injection 0 1 2) := by
  simp only [growsThrough, Realize, realize_edge, realize_embeds, and_imp]
  constructor <;> intro h hj i hi lt x y ex ey <;> exact h hj i hi lt x y ex ey

theorem run_grows (model : Models E ZF) {w zero a d f : M} (hW : Realize E ![w] (omega 0))
    (hd : E d w) (trace : Run E zero a d f) :
    ∀ j, E j w → E j d → ∀ i, E i d → E i j → ∀ x y, EdgeSpec E f i x → EdgeSpec E f j y →
      (∃ g, Realize E ![g, x, y] (injection 0 1 2)) ∧ ¬ ∃ g, Realize E ![g, y, x] (injection 0 1 2) := by
  have eval := ((realize_functionOn E ![f, d] 0 1).mp trace.1).2
  have all := omega_induction E model hW growsThrough ![f, d] (by
    intro z _ hz
    apply (realize_growsThrough E f d z).mpr
    intro _ i _ lt
    exact (hz i lt).elim) (by
    intro k j _ _ succ ih
    apply (realize_growsThrough E f d j).mpr
    intro hj i hi lt x y ex ey
    have kj : E k j := (succ k).mpr (.inr rfl)
    have kd : E k d := ordinal_transitive E (ordinal_of_omega_mem E model hW hd) hj kj
    obtain ⟨u, eu, unique⟩ := eval k kd
    have powers := trace.2.2 k j u y kd hj succ eu ey
    have growth := exists_singletonInjection E model powers
    have strict := cantor_no_injection E model powers
    rcases (succ i).mp lt with old | eq
    · obtain ⟨⟨f', hF'⟩, _⟩ := (realize_growsThrough E f d k).mp ih kd i hi old x u ex eu
      obtain ⟨g', hG'⟩ := growth
      exact ⟨exists_composition_injection E model hF' hG', fun ⟨reverse, hReverse⟩ =>
        strict (exists_composition_injection E model hReverse hF')⟩
    · subst i
      have same := (unique u eu).trans (unique x ex).symm
      exact same ▸ And.intro growth strict)
  exact fun j hj => (realize_growsThrough E f d j).mp (all j hj)

theorem powerAt_strict_growth (model : Models E ZF) {w zero a i j x y : M}
    (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hj : E j w) (lt : E i j)
    (xValue : PowerAt E zero a i x) (yValue : PowerAt E zero a j y) :
    (∃ g, Realize E ![g, x, y] (injection 0 1 2)) ∧ ¬ ∃ g, Realize E ![g, y, x] (injection 0 1 2) := by
  have hi := ordinal_transitive E (InternalOmegaBounds.omega_is_ordinal E model hW) hj lt
  obtain ⟨d, F, hd, traceF, ex⟩ := xValue
  obtain ⟨e, G, he, traceG, ey⟩ := yValue
  have inE := (he i).mpr (.inl lt)
  obtain ⟨u, eu, _⟩ := ((realize_functionOn E ![G, e] 0 1).mp traceG.1).2 i inE
  have start : Realize E ![a, a] (Formula.equal 0 1) := rfl
  have compare := runs_compare E model hW empty (successor_mem_omega E model hW hi hd)
    (successor_mem_omega E model hW hj he) traceF traceG (Formula.equal 0 1) start (by
      intro l r p q eq hp hq
      have eLR : l = r := eq
      subst r
      exact powerSet_unique E model hp hq)
  have same : x = u := compare i hi ((hd i).mpr (.inr rfl)) inE x u ex eu
  subst u
  exact run_grows E model hW (successor_mem_omega E model hW hj he) traceG
    j hj ((he j).mpr (.inr rfl)) i inE lt x y eu ey

theorem powerAt_zero (model : Models E ZF) {w zero a : M} (hW : Realize E ![w] (omega 0))
    (empty : EmptySpec E zero) (hz : E zero w) : PowerAt E zero a zero a := by
  obtain ⟨u, d, f, hd, trace, _⟩ := exists_powerAt E model hW empty hz a
  exact ⟨d, f, hd, trace, trace.2.1 ((hd zero).mpr (.inr rfl))⟩

theorem powerAt_step (model : Models E ZF) {w zero a n k x p : M}
    (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hn : E n w)
    (succ : SuccessorSpec E k n) (hx : PowerAt E zero a n x) (hp : PowerSetSpec E x p) :
    PowerAt E zero a k p := by
  have hk := successor_mem_omega E model hW hn succ
  obtain ⟨d, f, hd, traceF, ex⟩ := hx
  obtain ⟨q, e, g, he, traceG, eq⟩ := exists_powerAt E model hW empty hk a
  have nK := (succ n).mpr (.inr rfl)
  have nE := (he n).mpr (.inl nK)
  have kE := (he k).mpr (.inr rfl)
  obtain ⟨v, ev, _⟩ := ((realize_functionOn E ![g, e] 0 1).mp traceG.1).2 n nE
  have start : Realize E ![a, a] (Formula.equal 0 1) := rfl
  have compare := runs_compare E model hW empty (successor_mem_omega E model hW hn hd)
    (successor_mem_omega E model hW hk he) traceF traceG (Formula.equal 0 1) start (by
      intro u v p q hEq hp hq
      have same : u = v := hEq
      subst v
      exact powerSet_unique E model hp hq)
  have same : x = v := compare n hn ((hd n).mpr (.inr rfl)) nE x v ex ev
  have powerQ := traceG.2.2 n k v q nE kE succ ev eq
  exact ⟨e, g, he, traceG, (powerSet_unique E model powerQ (same ▸ hp)) ▸ eq⟩

theorem powerAt_bijection (model : Models E ZF) {w zero a b n x y : M}
    (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hn : E n w)
    (hx : PowerAt E zero a n x) (hy : PowerAt E zero b n y)
    (equiv : Equinumerous E a b) : Equinumerous E x y := by
  obtain ⟨d, F, hd, tf, ex⟩ := hx
  obtain ⟨e, G, he, tg, ey⟩ := hy
  have start := (realize_equinumerous E ![a, b] 0 1).mpr equiv
  have compare := runs_compare E model hW empty (successor_mem_omega E model hW hn hd)
    (successor_mem_omega E model hW hn he) tf tg (equinumerous 0 1) start (by
      intro u v p q old hp hq
      obtain ⟨f, hi, hs⟩ := (realize_equinumerous E ![u, v] 0 1).mp old
      exact (realize_equinumerous E ![p, q] 0 1).mpr (powerSet_bijection E model hp hq hi hs))
  exact (realize_equinumerous E ![x, y] 0 1).mp
    (compare n hn ((hd n).mpr (.inr rfl)) ((he n).mpr (.inr rfl)) x y ex ey)

private def shiftClaim : Formula 4 :=
  .all (.all ((successor 4 3).imp ((powerAt 0 2 3 5).imp (powerAt 0 1 4 5))))

private theorem realize_shiftClaim (zero a first n : M) :
    Realize E (Fin.snoc ![zero, a, first] n) shiftClaim ↔
      ∀ k y, SuccessorSpec E k n → PowerAt E zero first n y → PowerAt E zero a k y := by
  simp only [shiftClaim, Realize, realize_successor, realize_powerAt]
  rfl

theorem powerAt_shift (model : Models E ZF) {w zero a first n k y : M}
    (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hz : E zero w)
    (hn : E n w) (succ : SuccessorSpec E k n)
    (hFirst : PowerSetSpec E a first) (fromFirst : PowerAt E zero first n y) : PowerAt E zero a k y := by
  have all := omega_induction E model hW shiftClaim ![zero, a, first] (by
    intro z _ hzEmpty
    have eq : z = zero := model_extensionality E model fun x =>
      ⟨fun hx => (hzEmpty x hx).elim, fun hx => (empty x hx).elim⟩
    subst z
    apply (realize_shiftClaim E zero a first zero).mpr
    intro next v hNext hV
    have firstZero := powerAt_zero E model hW empty hz (a := first)
    have same := powerAt_unique E model hW empty hz hV firstZero
    subst v
    exact powerAt_step E model hW empty hz hNext (powerAt_zero E model hW empty hz) hFirst) (by
    intro i j hi hj next ih
    apply (realize_shiftClaim E zero a first j).mpr
    intro b v hB hV
    obtain ⟨x, powerX⟩ := exists_powerAt E model hW empty hi first
    obtain ⟨p, hP⟩ := exists_powerSet E model x
    have powerP := powerAt_step E model hW empty hi next powerX hP
    have same := powerAt_unique E model hW empty hj hV powerP
    subst v
    have prior := (realize_shiftClaim E zero a first i).mp ih j x next powerX
    exact powerAt_step E model hW empty hj hB prior hP)
  exact (realize_shiftClaim E zero a first n).mp (all n hn) k y succ fromFirst

end OAI.PartitionConsistency.InternalPowerIteration
