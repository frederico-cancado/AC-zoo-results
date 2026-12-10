import InternalPowerSets
import InternalOmegaBounds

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
    (hi : SuccessorSpec E d i) (hj : SuccessorSpec E d j) : i = j := by
  classical
  by_contra different
  have iJ : E i j := ((hj i).mp ((hi i).mpr (.inr rfl))).resolve_right different
  have jI : E j i := ((hi j).mp ((hj j).mpr (.inr rfl))).resolve_right (fun h => different h.symm)
  obtain ⟨p, hp⟩ := unorderedPair_exists E model i j
  have iP := (hp i).mpr (.inl rfl)
  have jP := (hp j).mpr (.inr rfl)
  obtain ⟨m, hm, minimal⟩ := InternalOrdinalBounds.foundation_minimal E model ⟨i, iP⟩
  rcases (hp m).mp hm with eq | eq
  · exact minimal j jP (eq.symm ▸ jI)
  · exact minimal i iP (eq.symm ▸ iJ)

theorem successor_mem_omega (model : Models E ZF) {w d s : M}
    (hW : Realize E ![w] (omega 0)) (hd : E d w) (hs : SuccessorSpec E s d) : E s w := by
  obtain ⟨s', hs', next⟩ := ((realize_omega E ![w] 0).mp hW).1.2 d hd
  have eq : s' = s := model_extensionality E model fun x => (next x).trans (hs x).symm
  exact eq ▸ hs'

theorem exists_run (model : Models E ZF) {w zero : M} (hW : Realize E ![w] (omega 0))
    (hZero : EmptySpec E zero) (initial : M) {d : M} (hd : E d w) :
    ∃ f, Run E zero initial d f := by
  let φ : Formula 3 := .ex (run 0 1 2 3)
  have meaning (n : M) : Realize E (Fin.snoc ![zero, initial] n) φ ↔ ∃ f, Run E zero initial n f := by
    refine exists_congr fun f => ?_
    exact realize_run E (Fin.snoc (Fin.snoc ![zero, initial] n) f) 0 1 2 3
  apply (meaning d).mp
  apply omega_induction E model hW φ ![zero, initial] _ _ d hd
  · intro n _ emptyN
    apply (meaning n).mpr
    exact ⟨n, (realize_functionOn E ![n, n] 0 1).mpr
      ⟨fun x hx => (emptyN x hx).elim, fun x hx => (emptyN x hx).elim⟩, fun h => (emptyN zero h).elim,
      fun i _ _ _ hi => (emptyN i hi).elim⟩
  · intro n s hn _ hs ih
    apply (meaning s).mpr
    obtain ⟨f, graph, hInitial, hStep⟩ := (meaning n).mp ih
    have applyF := ((realize_functionOn E ![f, n] 0 1).mp graph).2
    have next : ∃ y, (n = zero → y = initial) ∧ ∀ i x, SuccessorSpec E n i →
        EdgeSpec E f i x → PowerSetSpec E x y := by
      rcases omega_zero_or_successor E model hW hn with empty | ⟨i, _, hi⟩
      · exact ⟨initial, fun _ => rfl, fun i _ succ _ => (empty i ((succ i).mpr (.inr rfl))).elim⟩
      · have inN := (hi i).mpr (.inr rfl)
        obtain ⟨x, ex, unique⟩ := applyF i inN
        obtain ⟨y, power⟩ := exists_powerSet E model x
        refine ⟨y, fun eq => (hZero i (eq ▸ inN)).elim, fun j u hj eu => ?_⟩
        have same := predecessor_unique E model hj hi
        subst j
        exact (unique u eu).symm ▸ power
    obtain ⟨y, atZero, atNext⟩ := next
    obtain ⟨g, hg, edges⟩ := exists_extendedGraph E model graph (mem_irrefl E model n) hs
    have old (i u : M) (hi : E i n) (eg : EdgeSpec E g i u) : EdgeSpec E f i u := by
      rcases (edges i u).mp eg with h | h
      · exact (mem_irrefl E model n (h.1 ▸ hi)).elim
      · exact h.2
    refine ⟨g, hg, ?_, ?_⟩
    · intro hz
      rcases (hs zero).mp hz with hzN | eq
      · exact (edges zero initial).mpr (.inr ⟨hzN, hInitial hzN⟩)
      · exact (edges zero initial).mpr (.inl ⟨eq, (atZero eq.symm).symm⟩)
    · intro i j u v _ hj succ eu ev
      have ij := (succ i).mpr (.inr rfl)
      rcases (hs j).mp hj with hjN | eq
      · have hiN := ordinal_transitive E (ordinal_of_omega_mem E model hW hn) hjN ij
        exact hStep i j u v hiN hjN succ (old i u hiN eu) (old j v hjN ev)
      · subst j
        have same : v = y := ((edges n v).mp ev).elim And.right (fun h => (mem_irrefl E model n h.1).elim)
        exact same.symm ▸ atNext i u succ (old i u ij eu)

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

private def relationAt (r : Formula 2) : Formula 5 :=
  ((Formula.mem 4 2).conj (Formula.mem 4 3)).imp
    (.all (.all (((edge 0 4 5).conj (edge 1 4 6)).imp (rename ![5, 6] r))))

private theorem realize_relationAt (r : Formula 2) (f g d e k : M) :
    Realize E (Fin.snoc ![f, g, d, e] k) (relationAt r) ↔
      E k d → E k e → ∀ u v, EdgeSpec E f k u → EdgeSpec E g k v → Realize E ![u, v] r := by
  have env (u v : M) : Fin.snoc (Fin.snoc (Fin.snoc ![f, g, d, e] k) u) v ∘ ![5, 6] = ![u, v] := by
    funext i
    fin_cases i <;> simp
  simp only [relationAt, Realize, realize_edge, realize_rename, and_imp, env]
  rfl

/-- A first-order relation preserved by powerset is preserved by comparing
the same index of two internal runs. -/
theorem runs_compare (model : Models E ZF) {w zero a b d e f g : M}
    (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hd : E d w) (he : E e w)
    (hf : Run E zero a d f) (hg : Run E zero b e g)
    (r : Formula 2) (initial : Realize E ![a, b] r)
    (step : ∀ x y p q, Realize E ![x, y] r → PowerSetSpec E x p → PowerSetSpec E y q → Realize E ![p, q] r) :
    ∀ k, E k w → E k d → E k e → ∀ u v, EdgeSpec E f k u → EdgeSpec E g k v → Realize E ![u, v] r := by
  have applyF := ((realize_functionOn E ![f, d] 0 1).mp hf.1).2
  have applyG := ((realize_functionOn E ![g, e] 0 1).mp hg.1).2
  have all := omega_induction E model hW (relationAt r) ![f, g, d, e] (by
    intro z _ hz
    apply (realize_relationAt E r f g d e z).mpr
    have same : z = zero := model_extensionality E model fun x =>
      ⟨fun hx => (hz x hx).elim, fun hx => (empty x hx).elim⟩
    subst z
    intro hD hE u v hu hv
    obtain ⟨x, _, xUnique⟩ := applyF zero hD
    obtain ⟨y, _, yUnique⟩ := applyG zero hE
    have left := (xUnique a (hf.2.1 hD)).trans (xUnique u hu).symm
    have right := (yUnique b (hg.2.1 hE)).trans (yUnique v hv).symm
    exact right ▸ left ▸ initial) (by
    intro i j _ _ next ih
    apply (realize_relationAt E r f g d e j).mpr
    intro jD jE u v hu hv
    have hiJ := (next i).mpr (.inr rfl)
    have iD := ordinal_transitive E (ordinal_of_omega_mem E model hW hd) jD hiJ
    have iE := ordinal_transitive E (ordinal_of_omega_mem E model hW he) jE hiJ
    obtain ⟨x, hx, _⟩ := applyF i iD
    obtain ⟨y, hy, _⟩ := applyG i iE
    exact step x y u v ((realize_relationAt E r f g d e i).mp ih iD iE x y hx hy)
      (hf.2.2 i j x u iD jD next hx hu) (hg.2.2 i j y v iE jE next hy hv))
  exact fun k hk => (realize_relationAt E r f g d e k).mp (all k hk)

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
