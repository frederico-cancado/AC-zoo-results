import InternalPowerIteration
import InternalOmegaBounds

/-!
# The internal finite bound on powerset-root depths

Each root can be represented by a subset of the target. Separation inside
its powerset gives the set of these representatives. A finite coinitial
basis of that set bounds all depths by strict Cantor growth.
-/

namespace OAI.PartitionConsistency.InternalPowerRootBounds

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalSetOperations
open InternalPowerSets InternalPowerIteration InternalGraphOperations InternalOmegaBounds InternalFinitePreimages
open InternalOrdinalOrder InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

def RootAt (zero target a n : M) : Prop :=
  ∃ value, PowerAt E zero a n value ∧ Equinumerous E value target

def rootAt {n : ℕ} (z target a depth : Fin n) : Formula n := rename ![z, target, a, depth]
  (.ex ((powerAt 0 2 3 4).conj (equinumerous 4 1)) : Formula 4)

theorem realize_rootAt {n : ℕ} (v : Fin n → M) (z target a depth : Fin n) :
    Realize E v (rootAt z target a depth) ↔ RootAt E (v z) (v target) (v a) (v depth) := by
  simp [rootAt, RootAt, Realize, realize_powerAt, realize_equinumerous, Function.comp_def, Fin.snoc, Fin.castLT]

theorem rootAt_zero (model : Models E ZF) {w zero X : M} (hW : Realize E ![w] (omega 0))
    (empty : EmptySpec E zero) (hz : E zero w) : RootAt E zero X X zero :=
  ⟨X, powerAt_zero E model hW empty hz, equinumerous_refl E model X⟩

/-- An injection of roots reverses the weak comparison of their depths. -/
theorem not_deeper_of_injection (model : Models E ZF) {w zero X a b n m f : M}
    (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hn : E n w) (hm : E m w)
    (ha : RootAt E zero X a n) (hb : RootAt E zero X b m)
    (inject : Realize E ![f, a, b] (injection 0 1 2)) : ¬ E n m := by
  intro lt
  obtain ⟨x, atX, g, toX, fromAll⟩ := ha
  obtain ⟨y, atY, h, toY, _⟩ := hb
  obtain ⟨v, hv⟩ := exists_powerAt E model hW empty hn b
  obtain ⟨j, monotone⟩ := powerAt_mono E model hW empty hn atX hv inject
  obtain ⟨back, fromX, _, _⟩ := exists_inverse_bijection E model toX fromAll
  obtain ⟨middle, toSmall⟩ := exists_composition_injection E model toY fromX
  exact (powerAt_strict_growth E model hW empty hm lt hv atY).2
    (exists_composition_injection E model toSmall monotone)

theorem root_depth_unique (model : Models E ZF) {w zero X a n m : M}
    (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hn : E n w) (hm : E m w)
    (ha : RootAt E zero X a n) (hb : RootAt E zero X a m) : n = m := by
  obtain ⟨f, hf⟩ := exists_inclusion_injection E model (a := a) (b := a) (fun _ h => h)
  rcases ordinal_trichotomy E model (ordinal_of_omega_mem E model hW hn) (ordinal_of_omega_mem E model hW hm) with
    eq | lt | gt
  · exact eq
  · exact (not_deeper_of_injection E model hW empty hn hm ha hb hf lt).elim
  · exact (not_deeper_of_injection E model hW empty hm hn hb ha hf gt).elim

theorem exists_subset_root (model : Models E ZF) {w zero X a n : M}
    (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hz : E zero w) (hn : E n w)
    (root : RootAt E zero X a n) : ∃ u, (∀ y, E y u → E y X) ∧ RootAt E zero X u n := by
  obtain ⟨b, hB, congruent⟩ := root
  have zeroValue := powerAt_zero E model hW empty hz (a := a)
  have link : ∃ f, Realize E ![f, a, b] (injection 0 1 2) := by
    rcases ordinal_comparable E ![w] 0 (omega_is_ordinal E model hW) hz hn with eq | lt | impossible
    · subst n
      have same := powerAt_unique E model hW empty hz hB zeroValue
      subst b
      exact exists_inclusion_injection E model (fun _ h => h)
    · exact (powerAt_strict_growth E model hW empty hn lt zeroValue hB).1
    · exact (empty n impossible).elim
  obtain ⟨f, hf⟩ := link
  have targetMap := congruent
  obtain ⟨g, hg, _⟩ := targetMap
  obtain ⟨h, hh⟩ := exists_composition_injection E model hf hg
  obtain ⟨u, subset, congruentRoot⟩ := exists_equinumerous_subset E model hh
  obtain ⟨v, powerV⟩ := exists_powerAt E model hW empty hn u
  have values := powerAt_bijection E model hW empty hn powerV hB (equinumerous_symm E model congruentRoot)
  exact ⟨u, subset, v, powerV, equinumerous_trans E model values congruent⟩

private def representativeRoot : Formula 4 := .ex ((Formula.mem 4 0).conj (rootAt 1 2 3 4))

private theorem realize_representativeRoot (w zero X a : M) :
    Realize E (Fin.snoc ![w, zero, X] a) representativeRoot ↔
      ∃ n, E n w ∧ RootAt E zero X a n := by
  simp only [representativeRoot, Realize, realize_rootAt]
  rfl

private def depthOf : Formula 5 := (Formula.mem 4 0).conj (rootAt 1 2 3 4)

private theorem realize_depthOf (w zero X a n : M) :
    Realize E (Fin.snoc (Fin.snoc ![w, zero, X] a) n) depthOf ↔
      E n w ∧ RootAt E zero X a n := by
  simp only [depthOf, Realize, realize_rootAt]
  rfl

/-- The report's uniform depth bound for a fixed target, with a strict upper
bound in the internal omega. -/
theorem exists_rootDepthBound (model : Models E ZF) (basis : Realize E Fin.elim0 finiteBasis)
    {w zero : M} (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hz : E zero w) (X : M) :
    ∃ bound, E bound w ∧ ∀ a n, E n w → RootAt E zero X a n → E n bound := by
  obtain ⟨p, powers⟩ := exists_powerSet E model X
  obtain ⟨family, hFamily⟩ := (realize_separation E representativeRoot).mp
    (model _ (IsZFAxiom.separation representativeRoot)) ![w, zero, X] p
  have member (a : M) : E a family ↔ E a p ∧ ∃ k, E k w ∧ RootAt E zero X a k :=
    (hFamily a).trans (and_congr_right fun _ => realize_representativeRoot E w zero X a)
  have XIn : E X family := (member X).mpr ⟨(powers X).mpr (fun _ hx => hx), zero, hz,
    rootAt_zero E model hW empty hz⟩
  have nonempty := (realize_nonempty E (Fin.snoc Fin.elim0 family) 0).mpr ⟨X, XIn⟩
  obtain ⟨R, sub, fin, coinitial⟩ := basis family nonempty
  let env : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 family) R
  have finiteR : Realize E ![R] finiteFormula := (realize_finiteSet E env 1).mp fin
  have incR := (realize_subset E env 1 0).mp sub
  obtain ⟨w', hw', k, hk, enum, _, enumSurj⟩ := (realize_finiteFormula E R).mp finiteR
  have same : w' = w := by
    have first := (realize_omega E ![w'] 0).mp hw'
    have second := (realize_omega E ![w] 0).mp hW
    exact model_extensionality E model fun x => ⟨first.2 w second.1 x, second.2 w' first.1 x⟩
  subst w'
  obtain ⟨depth, depthGraph, depthEdges⟩ := exists_functionGraph E model depthOf ![w, zero, X] R (by
    intro a ha
    obtain ⟨_, n, hn, root⟩ := (member a).mp (incR a ha)
    refine ⟨n, (realize_depthOf E w zero X a n).mpr ⟨hn, root⟩, fun j hJ => ?_⟩
    obtain ⟨hj, rj⟩ := (realize_depthOf E w zero X a j).mp hJ
    exact root_depth_unique E model hW empty hj hn rj root)
  have hDepth (y j : M) (edge : EdgeSpec E depth y j) : E j w ∧ RootAt E zero X y j :=
    (realize_depthOf E w zero X y j).mp ((depthEdges y j).mp
      ((realize_edge E ![depth, y, j] 0 1 2).mpr edge)).2
  have mapsDepth := (realize_mapsTo E ![depth, R, w] 0 1 2).mpr
    ⟨depthGraph, fun a n _ he => (hDepth a n he).1⟩
  have enumMaps := ((realize_surjection E ![enum, k, R] 0 1 2).mp enumSurj).1
  obtain ⟨composite, into, eval⟩ := exists_composition E model enumMaps mapsDepth
  obtain ⟨bound, hBound, strictBound⟩ := exists_bound_for_omegaMap E model hW hk into
  refine ⟨bound, hBound, fun a n hn root => ?_⟩
  obtain ⟨u, subset, rootU⟩ := exists_subset_root E model hW empty hz hn root
  have uFamily := (member u).mpr ⟨(powers u).mpr subset, n, hn, rootU⟩
  obtain ⟨y, hy, inc⟩ := (realize_coinitial E env 1 0).mp coinitial u uFamily
  obtain ⟨j, atJ, _⟩ := ((realize_functionOn E ![depth, R] 0 1).mp depthGraph).2 y hy
  obtain ⟨hj, rootY⟩ := hDepth y j atJ
  obtain ⟨i, hi, atY⟩ := ((realize_surjection E ![enum, k, R] 0 1 2).mp enumSurj).2 y hy
  have jBound := strictBound i j hi ((eval i j).mpr ⟨hi, y, atY, atJ⟩)
  rcases ordinal_comparable E ![w] 0 (omega_is_ordinal E model hW) hj hn with eq | gt | lt
  · exact eq ▸ jBound
  · obtain ⟨f, hf⟩ := inc
    exact (not_deeper_of_injection E model hW empty hj hn rootY rootU hf gt).elim
  · exact ordinal_transitive E (ordinal_of_omega_mem E model hW hBound) jBound lt

private def occursAsDepth : Formula 3 := .ex (rootAt 0 1 3 2)

private def strictUpperBound : Formula 2 := .all ((Formula.mem 2 0).imp (Formula.mem 2 1))

theorem exists_greatest_rootDepth (model : Models E ZF) (basis : Realize E Fin.elim0 finiteBasis)
    {w zero : M} (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hz : E zero w) (X : M) :
    ∃ n a, E n w ∧ RootAt E zero X a n ∧
      ∀ m b, E m w → RootAt E zero X b m → E m n ∨ m = n := by
  obtain ⟨bound, hBound, bounded⟩ := exists_rootDepthBound E model basis hW empty hz X
  obtain ⟨D, hD⟩ := (realize_separation E occursAsDepth).mp
    (model _ (IsZFAxiom.separation occursAsDepth)) ![zero, X] w
  have depths (n : M) : E n D ↔ E n w ∧ ∃ a, RootAt E zero X a n := by
    have meaning : Realize E (Fin.snoc ![zero, X] n) occursAsDepth ↔ ∃ a, RootAt E zero X a n := by
      simp only [occursAsDepth, Realize, realize_rootAt]
      rfl
    exact (hD n).trans (and_congr_right fun _ => meaning)
  obtain ⟨S, hS⟩ := (realize_separation E strictUpperBound).mp
    (model _ (IsZFAxiom.separation strictUpperBound)) ![D] w
  have bounds (u : M) : E u S ↔ E u w ∧ ∀ n, E n D → E n u := hS u
  have bIn : E bound S := (bounds bound).mpr ⟨hBound, fun n hn => by
    obtain ⟨hWn, a, ha⟩ := (depths n).mp hn
    exact bounded a n hWn ha⟩
  obtain ⟨s, hs, minimal⟩ := (realize_membershipWellFounded E ![w] 0).mp (omega_is_ordinal E model hW).2.2
    S (fun x hx => ((bounds x).mp hx).1) ⟨bound, bIn⟩
  obtain ⟨hsW, hDepth⟩ := (bounds s).mp hs
  have depthZero := (depths zero).mpr ⟨hz, X, rootAt_zero E model hW empty hz⟩
  rcases InternalOmegaInduction.omega_zero_or_successor E model hW hsW with emptyS | ⟨n, hn, next⟩
  · exact (emptyS zero (hDepth zero depthZero)).elim
  · have nDepth : E n D := by
      classical
      by_contra absent
      have nS : E n S := (bounds n).mpr ⟨hn, fun l hl => ((next l).mp (hDepth l hl)).resolve_right
        (fun eq => absent (eq ▸ hl))⟩
      exact minimal n nS ((next n).mpr (.inr rfl))
    obtain ⟨_, a, root⟩ := (depths n).mp nDepth
    exact ⟨n, a, hn, root, fun m b hm hb => (next m).mp (hDepth m ((depths m).mpr ⟨hm, b, hb⟩))⟩

theorem exists_terminal_root (model : Models E ZF) (basis : Realize E Fin.elim0 finiteBasis)
    {w zero : M} (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hz : E zero w) (X : M) :
    ∃ n a, E n w ∧ RootAt E zero X a n ∧ ¬ ∃ b p, PowerSetSpec E b p ∧ Equinumerous E p a := by
  obtain ⟨n, a, hn, root, greatest⟩ := exists_greatest_rootDepth E model basis hW empty hz X
  refine ⟨n, a, hn, root, ?_⟩
  rintro ⟨b, p, powerP, equivalent⟩
  obtain ⟨k, hk, next⟩ := ((realize_omega E ![w] 0).mp hW).1.2 n hn
  obtain ⟨x, powerX, cardX⟩ := root
  obtain ⟨y, powerY⟩ := exists_powerAt E model hW empty hn p
  have shifted := powerAt_shift E model hW empty hz hn next powerP powerY
  have cardY := powerAt_bijection E model hW empty hn powerY powerX equivalent
  have deeper : RootAt E zero X b k := ⟨y, shifted, equinumerous_trans E model cardY cardX⟩
  have nk : E n k := (next n).mpr (.inr rfl)
  rcases greatest k b hk deeper with lt | eq
  · exact InternalFiniteSets.mem_irrefl E model k
      (ordinal_transitive E (ordinal_of_omega_mem E model hW hk) nk lt)
  · exact InternalFiniteSets.mem_irrefl E model k (eq.symm ▸ nk)

theorem no_uniformRootDepthBound (model : Models E ZF) {w zero : M} (hW : Realize E ![w] (omega 0))
    (empty : EmptySpec E zero) {bound : M} (hb : E bound w) :
    ∃ target a depth, E depth w ∧ E bound depth ∧ RootAt E zero target a depth := by
  obtain ⟨n, hn, next⟩ := ((realize_omega E ![w] 0).mp hW).1.2 bound hb
  obtain ⟨target, value⟩ := exists_powerAt E model hW empty hn zero
  exact ⟨target, zero, n, hn, (next bound).mpr (.inr rfl), target, value, equinumerous_refl E model target⟩

private def boundedDepths {n : ℕ} (w z target : Fin n) : Formula n :=
  let everyRoot : Formula 6 := ((Formula.mem 5 0).conj (rootAt 1 2 4 5)).imp (Formula.mem 5 3)
  rename ![w, z, target] (.ex ((Formula.mem 3 0).conj (.all (.all everyRoot))) : Formula 3)

private def hasTerminalRoot {n : ℕ} (w z target : Fin n) : Formula n :=
  let fromPower : Formula 7 := (powerSetOf 5 6).conj (equinumerous 6 4)
  let terminal : Formula 5 := (Formula.ex (Formula.ex fromPower)).neg
  rename ![w, z, target] (.ex (.ex ((Formula.mem 3 0).conj ((rootAt 1 2 4 3).conj
    terminal))) : Formula 3)

/-- The internal formulation of the fixed-target depth bound and the
existence of a terminal powerset root. -/
def powerRootPrinciple : Sentence := .all (.all (.all
  (((omega 0).conj ((empty 1).conj (Formula.mem 1 0))).imp
    ((boundedDepths 0 1 2).conj (hasTerminalRoot 0 1 2)))))

theorem realize_powerRootPrinciple (model : Models E ZF) (basis : Realize E Fin.elim0 finiteBasis) :
    Realize E Fin.elim0 powerRootPrinciple := by
  intro w zero X input
  let env : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 w) zero) X
  have hW : Realize E ![w] (omega 0) :=
    (realize_omega E ![w] 0).mpr ((realize_omega E env 0).mp input.1)
  have empty := (realize_empty E env 1).mp input.2.1
  have hz : E zero w := input.2.2
  change Realize E env (boundedDepths 0 1 2) ∧ Realize E env (hasTerminalRoot 0 1 2)
  constructor
  · obtain ⟨bound, hBound, bounded⟩ := exists_rootDepthBound E model basis hW empty hz X
    simp only [boundedDepths, Realize, realize_rename, realize_rootAt]
    exact ⟨bound, hBound, fun a n both => bounded a n both.1 both.2⟩
  · obtain ⟨n, a, hn, root, terminal⟩ := exists_terminal_root E model basis hW empty hz X
    simp only [hasTerminalRoot, Realize, realize_rename, realize_rootAt, realize_powerSetOf, realize_equinumerous]
    exact ⟨n, a, hn, root, terminal⟩

def powerRootImplication : Sentence := finiteBasis.imp powerRootPrinciple

theorem derives_powerRootImplication : ∃ n, Derives (ZF.at n) (rename Fin.elim0 powerRootImplication) := by
  classical
  let T : Theory := insert powerRootImplication.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model powerRootImplication.neg (Set.mem_insert _ _) (realize_powerRootPrinciple member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalPowerRootBounds
