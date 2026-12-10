import InternalOmegaBounds

/-!
# Sequential iteration inside the model's omega

A total first-order transition gives runs on all finite internal ordinals.
The comparison principle handles equality or other preserved invariants
without an assumption that the membership model is externally well-founded.
-/

namespace OAI.PartitionConsistency.InternalOmegaIteration

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFinitePreimages InternalOmegaInduction InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

def Run (transition : Formula 2) (zero initial d f : M) : Prop :=
  Realize E ![f, d] (functionOn 0 1) ∧ (E zero d → EdgeSpec E f zero initial) ∧
    ∀ i j x y, E i d → E j d → SuccessorSpec E j i →
      EdgeSpec E f i x → EdgeSpec E f j y → Realize E ![x, y] transition

def run {n : ℕ} (transition : Formula 2) (z a d f : Fin n) : Formula n :=
  let step : Formula 8 := (Formula.mem 4 2).imp ((Formula.mem 5 2).imp ((successor 5 4).imp
    ((edge 3 4 6).imp ((edge 3 5 7).imp (rename ![6, 7] transition)))))
  rename ![z, a, d, f] ((functionOn 3 2).conj (((Formula.mem 0 2).imp (edge 3 0 1)).conj
    (.all (.all (.all (.all step))))))

theorem realize_run {n : ℕ} (transition : Formula 2) (v : Fin n → M) (z a d f : Fin n) :
    Realize E v (run transition z a d f) ↔ Run E transition (v z) (v a) (v d) (v f) := by
  let params := v ∘ ![z, a, d, f]
  have env (i j x y : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params i) j) x) y ∘ ![6, 7] = ![x, y] := by
    funext k
    fin_cases k <;> rfl
  simp only [run, Run, realize_rename, Realize, realize_edge, realize_successor]
  change
    (Realize E params (functionOn 3 2) ∧ (E (v z) (v d) → EdgeSpec E (v f) (v z) (v a)) ∧
      ∀ i j x y, E i (v d) → E j (v d) → SuccessorSpec E j i → EdgeSpec E (v f) i x →
        EdgeSpec E (v f) j y →
        Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params i) j) x) y ∘ ![6, 7]) transition) ↔ _
  simp only [env]
  exact and_congr ((realize_functionOn E params 3 2).trans
    (realize_functionOn E ![v f, v d] 0 1).symm) Iff.rfl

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

theorem exists_run (model : Models E ZF) (step : Formula 2)
    (total : ∀ x, ∃ y, Realize E ![x, y] step) {w zero : M} (hW : Realize E ![w] (omega 0))
    (hZero : EmptySpec E zero) (initial : M) {d : M} (hd : E d w) :
    ∃ f, Run E step zero initial d f := by
  let φ : Formula 3 := .ex (run step 0 1 2 3)
  have meaning (n : M) : Realize E (Fin.snoc ![zero, initial] n) φ ↔ ∃ f, Run E step zero initial n f := by
    refine exists_congr fun f => ?_
    exact realize_run E step (Fin.snoc (Fin.snoc ![zero, initial] n) f) 0 1 2 3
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
        EdgeSpec E f i x → Realize E ![x, y] step := by
      rcases omega_zero_or_successor E model hW hn with empty | ⟨i, _, hi⟩
      · exact ⟨initial, fun _ => rfl, fun i _ succ _ => (empty i ((succ i).mpr (.inr rfl))).elim⟩
      · have inN := (hi i).mpr (.inr rfl)
        obtain ⟨x, ex, unique⟩ := applyF i inN
        obtain ⟨y, nextValue⟩ := total x
        refine ⟨y, fun eq => (hZero i (eq ▸ inN)).elim, fun j u hj eu => ?_⟩
        have same := predecessor_unique E model hj hi
        subst j
        exact (unique u eu).symm ▸ nextValue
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

/-- A first-order invariant preserved by a single step holds between two runs at a common index. -/
theorem runs_compare (model : Models E ZF) (transition : Formula 2) {w zero a b d e f g : M}
    (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hd : E d w) (he : E e w)
    (hf : Run E transition zero a d f) (hg : Run E transition zero b e g)
    (r : Formula 2) (initial : Realize E ![a, b] r)
    (step : ∀ x y p q, Realize E ![x, y] r → Realize E ![x, p] transition → Realize E ![y, q] transition → Realize E ![p, q] r) :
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

private def IterationAt (transition : Formula 2) (w zero initial i x : M) : Prop :=
  ∃ d f, E d w ∧ E i d ∧ Run E transition zero initial d f ∧ EdgeSpec E f i x

private def iterationAt (transition : Formula 2) : Formula 5 :=
  .ex (.ex ((Formula.mem 5 0).conj ((Formula.mem 3 5).conj
    ((run transition 1 2 5 6).conj (edge 6 3 4)))))

private theorem realize_iterationAt (transition : Formula 2) (w zero initial i x : M) :
    Realize E (Fin.snoc (Fin.snoc ![w, zero, initial] i) x) (iterationAt transition) ↔
      IterationAt E transition w zero initial i x := by
  simp only [iterationAt, IterationAt, Realize, realize_run, realize_edge]
  rfl

/-- Replacement assembles the values of a uniquely determined sequential
iteration into one graph on the model's entire omega. -/
theorem exists_iterationGraph (model : Models E ZF) (transition : Formula 2)
    (total : ∀ x, ∃! y, Realize E ![x, y] transition)
    {w zero : M} (omegaSpec : Realize E ![w] (omega 0))
    (zeroMem : E zero w) (empty : EmptySpec E zero) (initial : M) :
    ∃ graph, Run E transition zero initial w graph := by
  have atUnique {i a b : M} (hi : E i w)
      (aAt : IterationAt E transition w zero initial i a)
      (bAt : IterationAt E transition w zero initial i b) : a = b := by
    obtain ⟨d, F, hd, hID, runF, fEdge⟩ := aAt
    obtain ⟨e, G, he, hIE, runG, gEdge⟩ := bAt
    exact runs_compare E model transition omegaSpec empty hd he runF runG (Formula.equal 0 1) rfl (by
      intro x y p q eq hP hQ
      change x = y at eq
      subst y
      obtain ⟨_, _, unique⟩ := total x
      exact (unique p hP).trans (unique q hQ).symm) i hi hID hIE a b fEdge gEdge
  have existsAt (i : M) (hi : E i w) :
      ∃! x, Realize E (Fin.snoc (Fin.snoc ![w, zero, initial] i) x) (iterationAt transition) := by
    obtain ⟨d, hD, succ⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 i hi
    obtain ⟨f, trace⟩ := exists_run E model transition (fun x => (total x).exists) omegaSpec empty initial hD
    have iMem := (succ i).mpr (.inr rfl)
    obtain ⟨x, hx, _⟩ := ((realize_functionOn E ![f, d] 0 1).mp trace.1).2 i iMem
    have witness : IterationAt E transition w zero initial i x := ⟨d, f, hD, iMem, trace, hx⟩
    exact ⟨x, (realize_iterationAt E transition w zero initial i x).mpr witness, fun y hy =>
      atUnique hi ((realize_iterationAt E transition w zero initial i y).mp hy) witness⟩
  obtain ⟨graph, onOmega, edges⟩ := exists_functionGraph E model (iterationAt transition) ![w, zero, initial] w existsAt
  have spec (i x : M) : EdgeSpec E graph i x ↔ E i w ∧ IterationAt E transition w zero initial i x :=
    ((realize_edge E ![graph, i, x] 0 1 2).symm.trans (edges i x)).trans
      (and_congr_right fun _ => realize_iterationAt E transition w zero initial i x)
  refine ⟨graph, onOmega, fun _ => ?_, ?_⟩
  · obtain ⟨d, hD, next⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 zero zeroMem
    obtain ⟨f, trace⟩ := exists_run E model transition (fun x => (total x).exists) omegaSpec empty initial hD
    have inD := (next zero).mpr (.inr rfl)
    exact (spec zero initial).mpr ⟨zeroMem, d, f, hD, inD, trace, trace.2.1 inD⟩
  · intro i j x y hi hj succ hX hY
    obtain ⟨d, hd, next⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 j hj
    obtain ⟨f, trace⟩ := exists_run E model transition (fun x => (total x).exists) omegaSpec empty initial hd
    have jD := (next j).mpr (.inr rfl)
    have iD := ordinal_transitive E (ordinal_of_omega_mem E model omegaSpec hd) jD ((succ i).mpr (.inr rfl))
    have values := (realize_functionOn E ![f, d] 0 1).mp trace.1
    obtain ⟨a, ha, _⟩ := values.2 i iD
    obtain ⟨b, hb, _⟩ := values.2 j jD
    have left := atUnique hi ((spec i x).mp hX).2 ⟨d, f, hd, iD, trace, ha⟩
    have right := atUnique hj ((spec j y).mp hY).2 ⟨d, f, hd, jD, trace, hb⟩
    exact left.symm ▸ right.symm ▸ trace.2.2 i j a b iD jD succ ha hb

end OAI.PartitionConsistency.InternalOmegaIteration
