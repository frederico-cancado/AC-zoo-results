import InternalNSDependence
import InternalCodedFiniteSupports

/-!
# Extracting canonical finite supports without choice

An input is essential if some single-coordinate change changes the output.
Every determining set contains all essential inputs. If the output at the
empty set differs from that at a particular fiber, at least one input in
that fiber is essential. The last step uses induction in the model's omega.
-/

namespace OAI.PartitionConsistency.InternalNSEssential

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalNSGeneration InternalSetOperations InternalFiniteSets InternalFiniteRanges
  InternalOmegaInduction InternalNSDependence InternalCodedFiniteSupports

variable {M : Type*} (E : M → M → Prop)

private def closedRanges : Formula 3 :=
  let rangeEq : Formula 5 := .all ((Formula.mem 5 4).iff (rangeAt 3 2 5))
  .all ((functionOn 3 2).imp (.all ((subset 4 0).imp (rangeEq.imp (Formula.mem 4 1)))))

private theorem realize_closedRanges (U good n : M) :
    Realize E (Fin.snoc ![U, good] n) closedRanges ↔
      ∀ f, Realize E ![f, n] (functionOn 0 1) → ∀ s,
        (∀ x, E x s → E x U) → (∀ x, E x s ↔ RangeAt E f n x) → E s good := by
  simp only [closedRanges, Realize, realize_functionOn, realize_subset, realize_rangeAt]
  exact forall_congr' fun _ => imp_congr_right fun _ => forall_congr' fun _ =>
    imp_congr_right fun _ => imp_congr (forall_congr' fun _ => iff_def.symm) Iff.rfl

/-- Internal induction over finite subsets of a fixed carrier. -/
theorem finite_adjoin_induction (model : Models E ZF) {U good s : M}
    (base : ∀ z, EmptySpec E z → E z good)
    (step : ∀ a b x, E a good → E x U → (∀ y, E y b ↔ E y a ∨ y = x) → E b good)
    (finite : Realize E ![s] finiteFormula) (sub : ∀ x, E x s → E x U) : E s good := by
  obtain ⟨w, hw, n, hn, f, _, onto⟩ := (realize_finiteFormula E s).mp finite
  have surj := (realize_surjection E ![f, n, s] 0 1 2).mp onto
  have maps := (realize_mapsTo E ![f, n, s] 0 1 2).mp surj.1
  have claim : ∀ k, E k w → Realize E (Fin.snoc ![U, good] k) closedRanges :=
    omega_induction E model hw closedRanges ![U, good] (by
      intro z _ empty
      apply (realize_closedRanges E U good z).mpr
      intro h _ r _ spec
      apply base
      intro x hx
      obtain ⟨i, hi, _⟩ := (spec x).mp hx
      exact empty i hi) (by
      intro i j _ _ succ ih
      apply (realize_closedRanges E U good j).mpr
      intro h graph r inU spec
      obtain ⟨g, a, onG, added⟩ := exists_succRangeRestriction E model graph succ
      obtain ⟨old, oldSpec⟩ := exists_image E model onG (fun _ hx => hx)
      have ins (x : M) : E x r ↔ E x old ∨ x = a :=
        (spec x).trans ((added x).trans (or_congr (oldSpec x).symm Iff.rfl))
      have oldGood := (realize_closedRanges E U good i).mp ih g onG old
        (fun x hx => inU x ((ins x).mpr (.inl hx))) oldSpec
      exact step old r a oldGood (inU a ((ins a).mpr (.inr rfl))) ins)
  apply (realize_closedRanges E U good n).mp (claim n hn) f maps.1 s sub
  exact fun x => ⟨fun hx => surj.2 x hx, fun ⟨i, hi, e⟩ => maps.2 i x hi e⟩

def Essential (family q a : M) : Prop :=
  ∃ S T f g v, EdgeSpec E family S f ∧ EdgeSpec E family T g ∧
    (∀ b, b ≠ a → (E b S ↔ E b T)) ∧ EdgeSpec E f q v ∧ ¬ EdgeSpec E g q v

private def off {n : ℕ} (S T a : Fin n) : Formula n :=
  rename ![S, T, a] (.all ((Formula.equal 3 2).neg.imp
    ((Formula.mem 3 0).iff (Formula.mem 3 1))) : Formula 3)

private theorem realize_off {n : ℕ} (v : Fin n → M) (S T a : Fin n) :
    Realize E v (off S T a) ↔ ∀ b, b ≠ v a → (E b (v S) ↔ E b (v T)) := by
  simp only [off, Realize, realize_rename]
  exact forall_congr' fun _ => imp_congr_right fun _ => iff_def.symm

def essential {n : ℕ} (family q a : Fin n) : Formula n :=
  let body : Formula 8 := (edge 0 3 5).conj ((edge 0 4 6).conj ((off 3 4 2).conj
    ((edge 5 1 7).conj (edge 6 1 7).neg)))
  rename ![family, q, a] (.ex (.ex (.ex (.ex (.ex body)))))

theorem realize_essential {n : ℕ} (v : Fin n → M) (family q a : Fin n) :
    Realize E v (essential family q a) ↔ Essential E (v family) (v q) (v a) := by
  simp only [essential, Essential, realize_rename, Realize, realize_edge, realize_off]
  rfl

theorem essential_finite (model : Models E ZF) {family q s : M}
    (dep : Determined E family q) (sub : ∀ a, E a s → Essential E family q a) :
    Realize E ![s] finiteFormula := by
  obtain ⟨F, fin, determines⟩ := dep
  apply finite_of_subset E model fin
  intro a ha
  obtain ⟨S, T, f, g, v, hf, hg, same, hv, ne⟩ := sub a ha
  by_contra h
  exact ne (determines S T f g v hf hg (fun b hb => same b (fun eq => h (eq ▸ hb))) hv)

private def goodFormula : Formula 4 := .ex ((edge 0 3 4).conj (edge 4 1 2))

theorem essential_meets (model : Models E ZF) {X P family q U z v f g : M}
    (power : ∀ S, E S P ↔ ∀ a, E a S → E a X)
    (total : ∀ S, E S P → ∃ k, EdgeSpec E family S k)
    (dep : Determined E family q) (sub : ∀ x, E x U → E x X)
    (empty : EmptySpec E z) (start : EdgeSpec E family z f) (finish : EdgeSpec E family U g)
    (yes : EdgeSpec E f q v) (no : ¬ EdgeSpec E g q v) :
    ∃ a, E a U ∧ Essential E family q a := by
  classical
  by_contra none
  obtain ⟨F, finite, determines⟩ := dep
  obtain ⟨R, cut⟩ := (realize_separation E (Formula.mem 1 0 : Formula 2)).mp
    (model _ (IsZFAxiom.separation _)) ![U] F
  have inter (x : M) : E x R ↔ E x F ∧ E x U := cut x
  have finR := finite_of_subset E model finite (fun x hx => ((inter x).mp hx).1)
  obtain ⟨good, raw⟩ := (realize_separation E goodFormula).mp
    (model _ (IsZFAxiom.separation goodFormula)) ![family, q, v] P
  have spec (S : M) : E S good ↔ E S P ∧ ∃ k, EdgeSpec E family S k ∧ EdgeSpec E k q v := by
    simp only [goodFormula, Realize, realize_edge] at raw
    exact raw S
  have base (b : M) (hb : EmptySpec E b) : E b good := by
    have eq : b = z := model_extensionality E model fun x =>
      ⟨fun hx => (hb x hx).elim, fun hx => (empty x hx).elim⟩
    subst b
    exact (spec z).mpr ⟨(power z).mpr (fun a ha => (empty a ha).elim), f, start, yes⟩
  have step (S T a : M) (hS : E S good) (ha : E a U)
      (ins : ∀ y, E y T ↔ E y S ∨ y = a) : E T good := by
    obtain ⟨sp, k, hk, kv⟩ := (spec S).mp hS
    have tp : E T P := (power T).mpr fun b hb =>
      ((ins b).mp hb).elim ((power S).mp sp b) (fun eq => eq.symm ▸ sub a ha)
    obtain ⟨l, hl⟩ := total T tp
    refine (spec T).mpr ⟨tp, l, hl, ?_⟩
    by_contra bad
    exact none ⟨a, ha, S, T, k, l, v, hk, hl,
      fun b ne => by rw [ins b, or_iff_left ne], kv, bad⟩
  have goodR := finite_adjoin_induction E model base step finR (fun x hx => ((inter x).mp hx).2)
  obtain ⟨_, k, hk, kv⟩ := (spec R).mp goodR
  exact no (determines R U k g v hk finish (fun a ha => (inter a).trans (and_iff_right ha)) kv)

private def Selected (r conj family i a : M) : Prop :=
  ∃ b q, EdgeSpec E r b i ∧ EdgeSpec E conj b q ∧ Essential E family q a

private def selected {n : ℕ} (r conj family i a : Fin n) : Formula n :=
  rename ![r, conj, family, i, a] (.ex (.ex ((edge 0 5 3).conj
    ((edge 1 5 6).conj (essential 2 6 4)))) : Formula 5)

private theorem realize_selected {n : ℕ} (v : Fin n → M) (r conj family i a : Fin n) :
    Realize E v (selected r conj family i a) ↔
      Selected E (v r) (v conj) (v family) (v i) (v a) := by
  simp only [selected, Selected, Realize, realize_rename, realize_edge, realize_essential]
  rfl

private def supportFormula : Formula 6 :=
  .all ((Formula.mem 6 5).iff ((Formula.mem 6 0).conj (selected 1 2 3 4 6)))

private theorem realize_supportFormula (X r conj family i s : M) :
    Realize E (Fin.snoc (Fin.snoc ![X, r, conj, family] i) s) supportFormula ↔
      ∀ a, E a s ↔ E a X ∧ Selected E r conj family i a := by
  simp only [supportFormula, Realize, realize_selected]
  exact forall_congr' fun _ => iff_def.symm

/-- Assemble the canonical sets by Replacement. Existence of a representative
is used one fiber at a time to verify finiteness and nonemptiness. -/
theorem exists_supports (model : Models E ZF) {X Y r H conj family : M}
    (surj : Realize E ![r, X, Y] (surjection 0 1 2))
    (maps : Realize E ![conj, X, H] (mapsTo 0 1 2))
    (dep : ∀ q, E q H → Determined E family q)
    (same : ∀ a b i q p S k v, EdgeSpec E r a i → EdgeSpec E r b i →
      EdgeSpec E conj a q → EdgeSpec E conj b p → EdgeSpec E family S k →
      EdgeSpec E k q v → EdgeSpec E k p v)
    (meets : ∀ a i q, EdgeSpec E r a i → EdgeSpec E conj a q →
      ∃ b, EdgeSpec E r b i ∧ Essential E family q b) :
    ∃ supports, FiniteSupportWitness E X Y r supports := by
  have onto := (realize_surjection E ![r, X, Y] 0 1 2).mp surj
  let params := ![X, r, conj, family]
  have total (i : M) (_ : E i Y) :
      ∃! s, Realize E (Fin.snoc (Fin.snoc params i) s) supportFormula := by
    obtain ⟨s, raw⟩ := (realize_separation E (selected 0 1 2 3 4 : Formula 5)).mp
      (model _ (IsZFAxiom.separation _)) ![r, conj, family, i] X
    have spec (a : M) : E a s ↔ E a X ∧ Selected E r conj family i a :=
      (raw a).trans (and_congr Iff.rfl (realize_selected E _ 0 1 2 3 4))
    refine ⟨s, (realize_supportFormula E X r conj family i s).mpr spec, ?_⟩
    intro t ht
    have ht' := (realize_supportFormula E X r conj family i t).mp ht
    exact model_extensionality E model fun a => (ht' a).trans (spec a).symm
  obtain ⟨supports, on, edges⟩ := exists_functionGraph E model supportFormula params Y total
  have spec (i s : M) (edge : EdgeSpec E supports i s) :
      ∀ a, E a s ↔ E a X ∧ Selected E r conj family i a :=
    (realize_supportFormula E X r conj family i s).mp
      (((edges i s).mp ((realize_edge E ![supports, i, s] 0 1 2).mpr edge)).2)
  refine ⟨supports, on, ?_, ?_⟩
  · intro i s hi edge
    obtain ⟨a, ha, ai⟩ := onto.2 i hi
    obtain ⟨q, aq⟩ := val E maps ha
    refine ⟨essential_finite E model (dep q (ran E maps aq)) ?_,
      fun x hx => ((spec i s edge x).mp hx).1⟩
    intro x hx
    obtain ⟨_, b, p, bi, bp, S, T, f, g, v, hf, hg, agree, yes, no⟩ :=
      (spec i s edge x).mp hx
    exact ⟨S, T, f, g, v, hf, hg, agree, same b a i p q S f v bi ai bp aq hf yes,
      fun h => no (same a b i q p T g v ai bi aq bp hg h)⟩
  · intro i s hi edge
    obtain ⟨a, ha, ai⟩ := onto.2 i hi
    obtain ⟨q, aq⟩ := val E maps ha
    obtain ⟨b, bi, sensitive⟩ := meets a i q ai aq
    exact ⟨b, (spec i s edge b).mpr ⟨dom E onto.1 bi, a, q, ai, aq, sensitive⟩, bi⟩

end OAI.PartitionConsistency.InternalNSEssential
