import InternalFullChoiceGraphs
import InternalHartogs
import InternalOrdinalRecursion
import InternalSetOperations

/-!
# Connected partial transversals in a model of ZF with Choice

Starting at the root, add an adjacent vertex in an unrepresented class.
One internal choice function on the nonempty subsets of the carrier makes
the recursion deterministic. Hartogs' theorem supplies a stage where the
construction stops. Induction below this stage uses the model's own
well-order property, so external well-foundedness is unnecessary.
-/

namespace OAI.PartitionConsistency.InternalNSTree

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalOrdinalRecursion InternalCardinalMinima InternalHartogs
open InternalOrdinalOrder InternalOrdinalBounds InternalLexicographicOrder InternalFullChoiceGraphs

variable {M : Type*} (E : M → M → Prop)

/-- A possible next representative, using the root and the range of the history. -/
private def Candidate (root rel adj history y : M) : Prop :=
  (EdgeSpec E adj root y ∨ ∃ i x, EdgeSpec E history i x ∧ EdgeSpec E adj x y) ∧
    ¬ EdgeSpec E rel y root ∧ ∀ i x, EdgeSpec E history i x → ¬ EdgeSpec E rel y x

private def candidate {n : ℕ} (root rel adj history y : Fin n) : Formula n :=
  rename ![root, rel, adj, history, y]
    (((edge 2 0 4).disj (.ex (.ex ((edge 3 5 6).conj (edge 2 6 4))))).conj
      ((edge 1 4 0).neg.conj (.all (.all ((edge 3 5 6).imp (edge 1 4 6).neg)))) : Formula 5)

private theorem realize_candidate {n : ℕ} (v : Fin n → M) (root rel adj history y : Fin n) :
    Realize E v (candidate root rel adj history y) ↔
      Candidate E (v root) (v rel) (v adj) (v history) (v y) := by
  simp only [candidate, Candidate, realize_rename, Realize, realize_edge]
  rfl

private def Step (carrier root rel adj selector history y : M) : Prop :=
  ∃ options, (∀ x, E x options ↔ E x carrier ∧ Candidate E root rel adj history x) ∧
    (((∃ x, E x options) ∧ EdgeSpec E selector options y) ∨
      ((¬ ∃ x, E x options) ∧ y = root))

private def step : Formula 8 :=
  .ex ((.all ((Formula.mem 9 8).iff ((Formula.mem 9 0).conj (candidate 1 2 3 6 9))) : Formula 9).conj
    (((nonempty 8).conj (edge 4 8 7)).disj
      ((nonempty 8).neg.conj (Formula.equal 7 1))))

private theorem realize_step (carrier root rel adj selector i history y : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc ![carrier, root, rel, adj, selector] i) history) y) step ↔
      Step E carrier root rel adj selector history y := by
  simp only [step, Step, Realize, realize_candidate, realize_nonempty, realize_edge]
  exact exists_congr fun _ => and_congr (forall_congr' fun _ => iff_def.symm) Iff.rfl

private def Selector (carrier selector : M) : Prop :=
  ∀ s, (∀ x, E x s → E x carrier) → (∃ x, E x s) →
    ∃ y, E y s ∧ EdgeSpec E selector s y ∧ ∀ z, EdgeSpec E selector s z → z = y

private theorem exists_selector (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    (carrier : M) : ∃ selector, Selector E carrier selector := by
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model carrier
  let p : Formula 1 := nonempty 0
  obtain ⟨family, familyRaw⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) Fin.elim0 power
  have familySpec (a : M) : E a family ↔ (∀ x, E x a → E x carrier) ∧ ∃ x, E x a := by
    rw [familyRaw a, powerSpec a, realize_nonempty]
    rfl
  obtain ⟨selector, graph, select⟩ := (realize_AC_model E).mp choice family
    (fun a ha => ((familySpec a).mp ha).2)
  refine ⟨selector, fun s hsub hne => ?_⟩
  have hs := (familySpec s).mpr ⟨hsub, hne⟩
  obtain ⟨y, hy, mem⟩ := select s hs
  obtain ⟨_, _, uniq⟩ := graph.2 s hs
  exact ⟨y, mem, hy, fun z hz => (uniq z hz).trans (uniq y hy).symm⟩

private theorem step_total (model : Models E ZF) {carrier selector : M}
    (select : Selector E carrier selector) (root rel adj history : M) :
    ∃! y, Step E carrier root rel adj selector history y := by
  let p : Formula 5 := candidate 0 1 2 3 4
  obtain ⟨options, raw⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) ![root, rel, adj, history] carrier
  have spec (x : M) : E x options ↔ E x carrier ∧ Candidate E root rel adj history x :=
    (raw x).trans (and_congr_right fun _ => realize_candidate E _ 0 1 2 3 4)
  have fixed (z : M) (hz : Step E carrier root rel adj selector history z) :
      ((∃ x, E x options) ∧ EdgeSpec E selector options z) ∨
      ((¬ ∃ x, E x options) ∧ z = root) := by
    obtain ⟨other, otherSpec, out⟩ := hz
    have same := model_extensionality E model (fun x => (otherSpec x).trans (spec x).symm)
    exact same ▸ out
  by_cases h : ∃ x, E x options
  · obtain ⟨y, _, edgeY, uniq⟩ := select options (fun x hx => ((spec x).mp hx).1) h
    refine ⟨y, ⟨options, spec, .inl ⟨h, edgeY⟩⟩, fun z hz => ?_⟩
    exact (fixed z hz).elim (fun out => uniq z out.2) (fun out => (out.1 h).elim)
  · refine ⟨root, ⟨options, spec, .inr ⟨h, rfl⟩⟩, fun z hz => ?_⟩
    exact (fixed z hz).elim (fun out => (h out.1).elim) And.right

/-- The recursion either adds a fresh neighbor or signals exhaustion with the root. -/
private theorem exists_run (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    (carrier root rel adj bound : M) (ord : Realize E ![bound] (ordinal 0)) :
    ∃ graph, Realize E ![graph, bound] (functionOn 0 1) ∧
      ∀ i y, E i bound → EdgeSpec E graph i y → ∃ history, History E graph i history ∧
        ((E y carrier ∧ Candidate E root rel adj history y) ∨
          (y = root ∧ ∀ z, E z carrier → ¬ Candidate E root rel adj history z)) := by
  obtain ⟨selector, select⟩ := exists_selector E model choice carrier
  obtain ⟨graph, run⟩ := exists_ordinalRecursion E model step ![carrier, root, rel, adj, selector]
    (fun i history => by
      obtain ⟨y, hy, uniq⟩ := step_total E model select root rel adj history
      exact ⟨y, (realize_step E carrier root rel adj selector i history y).mpr hy,
        fun z hz => uniq z ((realize_step E carrier root rel adj selector i history z).mp hz)⟩) ord
  refine ⟨graph, run.1, fun i y hi hy => ?_⟩
  obtain ⟨history, hh, hstep⟩ := run.2 i y hi hy
  obtain ⟨options, spec, out⟩ := (realize_step E carrier root rel adj selector i history y).mp hstep
  refine ⟨history, hh, ?_⟩
  rcases out with ⟨hne, edgeY⟩ | ⟨hempty, same⟩
  · obtain ⟨z, hz, _, uniq⟩ := select options (fun x hx => ((spec x).mp hx).1) hne
    exact .inl ((spec y).mp ((uniq y edgeY).symm ▸ hz))
  · exact .inr ⟨same, fun z hz h => hempty ⟨z, (spec z).mpr ⟨hz, h⟩⟩⟩

/-- The history at the first stop, with all earlier choices fresh. -/
private theorem stopped_run (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    (carrier root rel adj : M) (rootIn : E root carrier)
    (refl : ∀ x, E x carrier → EdgeSpec E rel x x) :
    ∃ cutoff graph, Realize E ![cutoff] (ordinal 0) ∧
      Realize E ![graph, cutoff] (functionOn 0 1) ∧
      (∀ y, E y carrier → ¬ Candidate E root rel adj graph y) ∧
      ∀ i y, E i cutoff → EdgeSpec E graph i y → E y carrier ∧
        ∃ prior, History E graph i prior ∧ Candidate E root rel adj prior y := by
  obtain ⟨bound, ord, noInj, _⟩ := exists_least_nonembedding_ordinal E model carrier
  obtain ⟨run, onBound, rule⟩ := exists_run E model choice carrier root rel adj bound ord
  have nonroot (i y : M) (hi : E i bound) (edgeY : EdgeSpec E run i y) (diff : y ≠ root) :
      E y carrier ∧ ∃ prior, History E run i prior ∧ Candidate E root rel adj prior y := by
    obtain ⟨prior, hp, good⟩ := rule i y hi edgeY
    obtain ⟨hy, cand⟩ := good.resolve_right (fun bad => diff bad.1)
    exact ⟨hy, prior, hp, cand⟩
  have reached : ∃ i, E i bound ∧ EdgeSpec E run i root := by
    by_contra none
    have valid (i y : M) (hi : E i bound) (hy : EdgeSpec E run i y) :=
      nonroot i y hi hy (fun eq => none ⟨i, hi, eq ▸ hy⟩)
    have fresh (i j y : M) (hj : E j bound) (lt : E i j)
        (ei : EdgeSpec E run i y) (ej : EdgeSpec E run j y) : False := by
      obtain ⟨hy, prior, hp, cand⟩ := valid j y hj ej
      exact cand.2.2 i y ((hp.2 i y).mpr ⟨lt, ei⟩) (refl y hy)
    apply noInj
    refine ⟨run, (realize_injection E ![run, bound, carrier] 0 1 2).mpr ⟨?_, ?_⟩⟩
    · exact (realize_mapsTo E ![run, bound, carrier] 0 1 2).mpr
        ⟨onBound, fun i y hi hy => (valid i y hi hy).1⟩
    · intro i j y hi hj ei ej
      rcases ordinal_comparable E ![bound] 0 ord hi hj with same | lt | gt
      · exact same
      · exact (fresh i j y hj lt ei ej).elim
      · exact (fresh j i y hi gt ej ei).elim
  let p : Formula 3 := edge 0 2 1
  obtain ⟨stops, raw⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) ![run, root] bound
  have stopped (i : M) : E i stops ↔ E i bound ∧ EdgeSpec E run i root :=
    (raw i).trans (and_congr_right fun _ => realize_edge E _ 0 2 1)
  obtain ⟨i, hi⟩ := reached
  obtain ⟨cutoff, hcutoff, least⟩ := foundation_minimal E model ⟨i, (stopped i).mpr hi⟩
  obtain ⟨hc, atRoot⟩ := (stopped cutoff).mp hcutoff
  obtain ⟨graph, history, result⟩ := rule cutoff root hc atRoot
  have exhausted := result.resolve_left (fun good => good.2.2.1 (refl root rootIn))
  have cutOrd := ordinal_of_mem E model ord hc
  refine ⟨cutoff, graph, cutOrd, history.1, exhausted.2, fun j y hj edgeY => ?_⟩
  have hj' := ordinal_transitive E ord hc hj
  have ey := ((history.2 j y).mp edgeY).2
  obtain ⟨hy, prior, hp, cand⟩ := nonroot j y hj' ey
    (fun eq => least j ((stopped j).mpr ⟨hj', eq ▸ ey⟩) hj)
  refine ⟨hy, prior, ⟨hp.1, fun k x => ?_⟩, cand⟩
  rw [hp.2, history.2]
  exact ⟨fun h => ⟨h.1, ordinal_transitive E cutOrd hj h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- A maximal connected partial transversal. Each neighbor of a representative is
already represented. Connectivity means induction for every internal subset. -/
theorem exists_tree (model : Models E ZF) (choice : Realize E Fin.elim0 AC)
    (carrier root rel adj : M) (rootIn : E root carrier)
    (refl : ∀ x, E x carrier → EdgeSpec E rel x x)
    (symm : ∀ x y, E x carrier → E y carrier → EdgeSpec E rel x y → EdgeSpec E rel y x) :
    ∃ reps, (∀ x, E x reps → E x carrier) ∧ E root reps ∧
      (∀ x y, E x reps → E y reps → EdgeSpec E rel x y → x = y) ∧
      (∀ x y, E x reps → E y carrier → EdgeSpec E adj x y →
        ∃ r, E r reps ∧ EdgeSpec E rel y r) ∧
      (∀ S, E root S →
        (∀ x y, E x reps → E y reps → E x S → EdgeSpec E adj x y → E y S) →
        ∀ x, E x reps → E x S) := by
  obtain ⟨cutoff, graph, ord, onCutoff, exhausted, valid⟩ :=
    stopped_run E model choice carrier root rel adj rootIn refl
  let p : Formula 3 := (Formula.equal 2 0).disj (.ex (edge 1 3 2))
  obtain ⟨reps, raw⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) ![root, graph] carrier
  have spec (x : M) : E x reps ↔ E x carrier ∧ (x = root ∨ ∃ i, EdgeSpec E graph i x) := by
    rw [raw x]
    simp only [p, Realize, realize_edge]
    rfl
  have sub (x : M) (hx : E x reps) : E x carrier := ((spec x).mp hx).1
  have base : E root reps := (spec root).mpr ⟨rootIn, .inl rfl⟩
  have domain {i x : M} (h : EdgeSpec E graph i x) :=
    InternalWordInduction.edge_mem_domain E onCutoff h
  have mem (i x : M) (h : EdgeSpec E graph i x) : E x reps :=
    (spec x).mpr ⟨(valid i x (domain h) h).1, .inr ⟨i, h⟩⟩
  have notRoot (i x : M) (h : EdgeSpec E graph i x) : ¬ EdgeSpec E rel x root := by
    obtain ⟨_, _, _, cand⟩ := valid i x (domain h) h
    exact cand.2.1
  have fresh (i j x y : M) (ex : EdgeSpec E graph i x) (ey : EdgeSpec E graph j y)
      (lt : E i j) : ¬ EdgeSpec E rel y x := by
    obtain ⟨_, _, prior, cand⟩ := valid j y (domain ey) ey
    exact cand.2.2 i x ((prior.2 i x).mpr ⟨lt, ex⟩)
  refine ⟨reps, sub, base, ?_, ?_, ?_⟩
  · intro x y hx hy same
    have flip := symm x y (sub x hx) (sub y hy) same
    rcases ((spec x).mp hx).2 with rfl | ⟨i, ex⟩ <;>
      rcases ((spec y).mp hy).2 with rfl | ⟨j, ey⟩
    · rfl
    · exact (notRoot j y ey flip).elim
    · exact (notRoot i x ex same).elim
    · rcases ordinal_comparable E ![cutoff] 0 ord (domain ex) (domain ey) with eq | lt | gt
      · subst j
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![graph, cutoff] 0 1).mp onCutoff).2 i (domain ex)
        exact (unique x ex).trans (unique y ey).symm
      · exact (fresh i j x y ex ey lt flip).elim
      · exact (fresh j i y x ey ex gt same).elim
  · intro x y hx hy adjXY
    by_contra none
    apply exhausted y hy
    refine ⟨?_, fun h => none ⟨root, base, h⟩, fun i r hr h => none ⟨r, mem i r hr, h⟩⟩
    rcases ((spec x).mp hx).2 with eq | ⟨i, hi⟩
    · exact .inl (eq ▸ adjXY)
    · exact .inr ⟨i, x, hi, adjXY⟩
  · intro S hroot closed
    let q : Formula 3 := .all ((edge 0 2 3).imp (Formula.mem 3 1))
    have meaning (i : M) : Realize E (Fin.snoc ![graph, S] i) q ↔
        ∀ x, EdgeSpec E graph i x → E x S := by
      simp only [q, Realize, realize_edge]
      rfl
    have minimum := (realize_membershipWellFounded E ![cutoff] 0).mp ord.2.2
    have all := internal_wellOrder_induction E model minimum q ![graph, S] (by
      intro i hi ih
      apply (meaning i).mpr
      intro y ey
      obtain ⟨_, _, prior, cand⟩ := valid i y hi ey
      rcases cand.1 with direct | ⟨j, x, ex, stepXY⟩
      · exact closed root y base (mem i y ey) hroot direct
      · obtain ⟨lt, edgeX⟩ := (prior.2 j x).mp ex
        exact closed x y (mem j x edgeX) (mem i y ey)
          ((meaning j).mp (ih j (domain edgeX) lt) x edgeX) stepXY)
    intro x hx
    rcases ((spec x).mp hx).2 with eq | ⟨i, ex⟩
    · exact eq.symm ▸ hroot
    · exact (meaning i).mp (all i (domain ex)) x ex

end OAI.PartitionConsistency.InternalNSTree
