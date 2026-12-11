import InternalWordInduction
import InternalWellOrderRecursion

/-!
# Definable recursion on internal ordinals

The successor and limit stages are handled uniformly by applying a definable
step to the graph of preceding values. All objects are internal to the model,
which may be externally ill-founded. This infrastructure supports the
enumeration in Section 4 of Frederico Cançado's fixed-field bases preprint.
-/

namespace OAI.PartitionConsistency.InternalOrdinalRecursion

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets InternalWordOperations
open InternalLexicographicOrder InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

/-- An internal graph restricted to a given domain. -/
def History (graph domain history : M) : Prop :=
  Realize E ![history, domain] (functionOn 0 1) ∧
    ∀ x y, EdgeSpec E history x y ↔ E x domain ∧ EdgeSpec E graph x y

def historyOf {n : ℕ} (graph domain history : Fin n) : Formula n :=
  rename ![graph, domain, history] ((functionOn 2 1).conj
    (.all (.all ((edge 2 3 4).iff ((Formula.mem 3 1).conj (edge 0 3 4))))) : Formula 3)

theorem realize_historyOf {n : ℕ} (env : Fin n → M) (graph domain history : Fin n) :
    Realize E env (historyOf graph domain history) ↔ History E (env graph) (env domain) (env history) := by
  simp only [historyOf, History, realize_rename, Realize, realize_edge]
  refine and_congr ((realize_functionOn E (env ∘ ![graph, domain, history]) 2 1).trans
    (realize_functionOn E ![env history, env domain] 0 1).symm) ?_
  exact forall_congr' fun _ => forall_congr' fun _ => iff_def.symm

theorem history_unique (model : Models E ZF) {graph domain h k : M}
    (first : History E graph domain h) (second : History E graph domain k) : h = k :=
  functionGraph_ext E model first.1 second.1 fun x y => (first.2 x y).trans (second.2 x y).symm

theorem exists_history (model : Models E ZF) {graph domain segment : M}
    (graphOn : Realize E ![graph, domain] (functionOn 0 1))
    (subset : ∀ x, E x segment → E x domain) :
    ∃! history, History E graph segment history := by
  obtain ⟨h, on, edges⟩ := exists_graphRestriction E model graphOn subset
  exact ⟨h, ⟨on, edges⟩, fun k hk => history_unique E model hk ⟨on, edges⟩⟩

/-- A recursive run applies the first-order step to the complete graph of
values at indices below the current ordinal. -/
def Run {n : ℕ} (step : Formula (n + 3)) (params : Fin n → M) (graph domain : M) : Prop :=
  Realize E ![graph, domain] (functionOn 0 1) ∧
    ∀ i y, E i domain → EdgeSpec E graph i y →
      ∃ h, History E graph i h ∧ Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step

def run {n : ℕ} (step : Formula (n + 3)) : Formula (n + 2) :=
  let graph : Fin (n + 5) := (Fin.last (n + 1)).castSucc.castSucc.castSucc
  let index : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let value : Fin (n + 5) := (Fin.last (n + 3)).castSucc
  let prior : Fin (n + 5) := Fin.last (n + 4)
  let stepParams : Fin (n + 3) → Fin (n + 5) :=
    Fin.snoc (Fin.snoc (Fin.snoc
      (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc) index) prior) value
  let premise : Formula (n + 4) :=
    (Formula.mem (Fin.last (n + 2)).castSucc (Fin.last n).castSucc.castSucc.castSucc).conj
      (edge (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 2)).castSucc (Fin.last (n + 3)))
  let body : Formula (n + 5) := (historyOf graph index prior).conj (rename stepParams step)
  (functionOn (Fin.last (n + 1)) (Fin.last n).castSucc).conj
    (.all (.all (premise.imp (.ex body))))

theorem realize_run {n : ℕ} (step : Formula (n + 3)) (params : Fin n → M) (domain graph : M) :
    Realize E (Fin.snoc (Fin.snoc params domain) graph) (run step) ↔ Run E step params graph domain := by
  have stepEnv (i y h : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params domain) graph) i) y) h ∘
        Fin.snoc (Fin.snoc (Fin.snoc
          (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc.castSucc)
          ((Fin.last (n + 2)).castSucc.castSucc)) (Fin.last (n + 4)))
          ((Fin.last (n + 3)).castSucc) = Fin.snoc (Fin.snoc (Fin.snoc params i) h) y := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc]
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc]
        · simp only [Function.comp_apply, Fin.snoc_castSucc]
  simp only [run, Run, Realize, realize_historyOf, realize_edge, realize_rename, stepEnv,
    Fin.snoc_last, Fin.snoc_castSucc]
  have graphEq : Realize E (Fin.snoc (Fin.snoc params domain) graph)
      (functionOn (Fin.last (n + 1)) (Fin.last n).castSucc) ↔
      Realize E ![graph, domain] (functionOn 0 1) := by
    rw [realize_functionOn, realize_functionOn]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    rfl
  refine and_congr graphEq ?_
  exact forall_congr' fun _ => forall_congr' fun _ => ⟨fun h hi he => h ⟨hi, he⟩, fun h pair => h pair.1 pair.2⟩

private def agreementAt : Formula 5 := .all (.all
  ((((Formula.mem 4 0).conj (Formula.mem 4 1)).conj
    ((edge 2 4 5).conj (edge 3 4 6))).imp (Formula.equal 5 6)))

private theorem realize_agreementAt (s t f g x : M) :
    Realize E (Fin.snoc ![s, t, f, g] x) agreementAt ↔
      ∀ y z, E x s → E x t → EdgeSpec E f x y → EdgeSpec E g x z → y = z := by
  simp [agreementAt, Realize, realize_edge, and_imp]

/-- Two runs of a single-valued step agree throughout their common ordinal
initial segment. The induction uses only the model's own well-ordering. -/
theorem runs_agree {n : ℕ} (model : Models E ZF) (step : Formula (n + 3)) (params : Fin n → M)
    (unique : ∀ i h, ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step)
    {s t f g : M} (ordS : Realize E ![s] (ordinal 0)) (ordT : Realize E ![t] (ordinal 0))
    (runF : Run E step params f s) (runG : Run E step params g t) :
    ∀ i y z, E i s → E i t → EdgeSpec E f i y → EdgeSpec E g i z → y = z := by
  have minimum := (realize_membershipWellFounded E ![s] 0).mp ordS.2.2
  have fValues := ((realize_functionOn E ![f, s] 0 1).mp runF.1).2
  have gValues := ((realize_functionOn E ![g, t] 0 1).mp runG.1).2
  have all := internal_wellOrder_induction E model minimum agreementAt ![s, t, f, g] (by
    intro i hiS earlier
    apply (realize_agreementAt E s t f g i).mpr
    intro y z _ hiT edgeY edgeZ
    obtain ⟨hf, hfSpec, stepY⟩ := runF.2 i y hiS edgeY
    obtain ⟨hg, hgSpec, stepZ⟩ := runG.2 i z hiT edgeZ
    have sameHistory : hf = hg := by
      apply functionGraph_ext E model hfSpec.1 hgSpec.1
      intro j v
      rw [hfSpec.2 j v, hgSpec.2 j v]
      refine and_congr_right fun before => ⟨?_, ?_⟩
      · intro fj
        have jS := ordinal_transitive E ordS hiS before
        have jT := ordinal_transitive E ordT hiT before
        obtain ⟨w, gw, _⟩ := gValues j jT
        have eq := (realize_agreementAt E s t f g j).mp (earlier j jS before)
          v w jS jT fj gw
        exact eq.symm ▸ gw
      · intro gj
        have jS := ordinal_transitive E ordS hiS before
        have jT := ordinal_transitive E ordT hiT before
        obtain ⟨w, fw, _⟩ := fValues j jS
        have eq := (realize_agreementAt E s t f g j).mp (earlier j jS before)
          w v jS jT fw gj
        exact eq ▸ fw
    subst hg
    obtain ⟨_, _, only⟩ := unique i hf
    exact (only y stepY).trans (only z stepZ).symm)
  intro i y z hiS hiT edgeY edgeZ
  exact (realize_agreementAt E s t f g i).mp (all i hiS) y z hiS hiT edgeY edgeZ

/-- A value is realized by a recursive run through its index. -/
def LocalValue {n : ℕ} (step : Formula (n + 3)) (params : Fin n → M) (index value : M) : Prop :=
  ∃ domain graph, SuccessorSpec E domain index ∧ Run E step params graph domain ∧
    EdgeSpec E graph index value

def localValue {n : ℕ} (step : Formula (n + 3)) : Formula (n + 2) :=
  let index : Fin (n + 4) := (Fin.last n).castSucc.castSucc.castSucc
  let value : Fin (n + 4) := (Fin.last (n + 1)).castSucc.castSucc
  let domain : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let graph : Fin (n + 4) := Fin.last (n + 3)
  let runParams : Fin (n + 2) → Fin (n + 4) :=
    Fin.snoc (Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc) domain) graph
  .ex (.ex ((successor domain index).conj ((rename runParams (run step)).conj (edge graph index value))))

theorem realize_localValue {n : ℕ} (step : Formula (n + 3)) (params : Fin n → M) (index value : M) :
    Realize E (Fin.snoc (Fin.snoc params index) value) (localValue step) ↔
      LocalValue E step params index value := by
  have env (domain graph : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params index) value) domain) graph ∘
        Fin.snoc (Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (n + 2)).castSucc) (Fin.last (n + 3)) =
        Fin.snoc (Fin.snoc params domain) graph := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [Function.comp_apply, Fin.snoc_last]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc]
      · simp only [Function.comp_apply, Fin.snoc_castSucc]
  simp only [localValue, LocalValue, Realize, realize_successor, realize_rename, env,
    realize_run, realize_edge, Fin.snoc_last, Fin.snoc_castSucc]

/-- The value produced at an ordinal is independent of the local run. -/
theorem localValue_unique {n : ℕ} (model : Models E ZF) (step : Formula (n + 3)) (params : Fin n → M)
    (unique : ∀ i h, ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step)
    {i y z : M} (ordI : Realize E ![i] (ordinal 0))
    (first : LocalValue E step params i y) (second : LocalValue E step params i z) : y = z := by
  obtain ⟨d, f, nextD, runF, edgeF⟩ := first
  obtain ⟨e, g, nextE, runG, edgeG⟩ := second
  exact runs_agree E model step params unique (ordinal_successor E model ordI nextD)
    (ordinal_successor E model ordI nextE) runF runG i y z
    ((nextD i).mpr (.inr rfl)) ((nextE i).mpr (.inr rfl)) edgeF edgeG

/-- Replacement assembles all local recursive values into a graph on an
ordinal. Agreement of local runs verifies its recursive equation. -/
theorem assemble_run {n : ℕ} (model : Models E ZF) (step : Formula (n + 3)) (params : Fin n → M)
    (unique : ∀ i h, ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step)
    {domain : M} (ord : Realize E ![domain] (ordinal 0))
    (has : ∀ i, E i domain → ∃ y, LocalValue E step params i y) :
    ∃ graph, Run E step params graph domain := by
  have total (i : M) (hi : E i domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc params i) y) (localValue step) := by
    obtain ⟨y, hy⟩ := has i hi
    refine ⟨y, (realize_localValue E step params i y).mpr hy, fun z hz => ?_⟩
    exact localValue_unique E model step params unique (ordinal_of_mem E model ord hi)
      ((realize_localValue E step params i z).mp hz) hy
  obtain ⟨f, fOn, fEdges⟩ := exists_functionGraph E model (localValue step) params domain total
  have edgeSpec (i y : M) : EdgeSpec E f i y ↔ E i domain ∧ LocalValue E step params i y :=
    ((realize_edge E ![f, i, y] 0 1 2).symm.trans (fEdges i y)).trans
      (and_congr_right fun _ => realize_localValue E step params i y)
  have fValues := ((realize_functionOn E ![f, domain] 0 1).mp fOn).2
  refine ⟨f, fOn, ?_⟩
  intro i y hi edgeY
  obtain ⟨d, g, nextD, runG, edgeG⟩ := ((edgeSpec i y).mp edgeY).2
  have ordI := ordinal_of_mem E model ord hi
  have ordD := ordinal_successor E model ordI nextD
  have iD := (nextD i).mpr (.inr rfl)
  obtain ⟨h, hSpec, value⟩ := runG.2 i y iD edgeG
  refine ⟨h, ⟨hSpec.1, ?_⟩, value⟩
  intro j v
  rw [hSpec.2 j v]
  refine and_congr_right fun before => ⟨?_, ?_⟩
  · intro gEdge
    have jDomain := ordinal_transitive E ord hi before
    obtain ⟨w, fEdge, _⟩ := fValues j jDomain
    obtain ⟨e, k, nextE, runK, kEdge⟩ := ((edgeSpec j w).mp fEdge).2
    have jD := (nextD j).mpr (.inl before)
    have jE := (nextE j).mpr (.inr rfl)
    have same := runs_agree E model step params unique ordD
      (ordinal_successor E model (ordinal_of_mem E model ordI before) nextE)
      runG runK j v w jD jE gEdge kEdge
    exact same.symm ▸ fEdge
  · intro fEdge
    obtain ⟨e, k, nextE, runK, kEdge⟩ := ((edgeSpec j v).mp fEdge).2
    have jD := (nextD j).mpr (.inl before)
    obtain ⟨w, gEdge, _⟩ := ((realize_functionOn E ![g, d] 0 1).mp runG.1).2 j jD
    have same := runs_agree E model step params unique ordD
      (ordinal_successor E model (ordinal_of_mem E model ordI before) nextE)
      runG runK j w v jD ((nextE j).mpr (.inr rfl)) gEdge kEdge
    exact same ▸ gEdge

/-- Extend a run by one index using its entire preceding graph as input. -/
theorem extend_run {n : ℕ} (model : Models E ZF) (step : Formula (n + 3)) (params : Fin n → M)
    (total : ∀ i h, ∃ y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step)
    {i g : M} (ordI : Realize E ![i] (ordinal 0)) (old : Run E step params g i) :
    ∃ y, LocalValue E step params i y := by
  obtain ⟨d, next⟩ := InternalFiniteSets.exists_adjoin E model i i
  obtain ⟨y, chosen⟩ := total i g
  obtain ⟨f, fOn, edges⟩ := exists_extendedGraph E model old.1 (mem_irrefl E model i) next (b := y)
  have oldEdge (j v : M) (hj : E j i) : EdgeSpec E f j v ↔ EdgeSpec E g j v := by
    constructor
    · intro h
      exact ((edges j v).mp h).elim
        (fun same => (mem_irrefl E model i (same.1 ▸ hj)).elim) And.right
    · intro h
      exact (edges j v).mpr (.inr ⟨hj, h⟩)
  have prior : History E f i g := by
    refine ⟨old.1, fun j v => ⟨?_, ?_⟩⟩
    · intro edge
      have hj := edge_mem_domain E old.1 edge
      exact ⟨hj, (oldEdge j v hj).mpr edge⟩
    · rintro ⟨hj, edge⟩
      exact (oldEdge j v hj).mp edge
  refine ⟨y, d, f, next, ⟨fOn, ?_⟩, (edges i y).mpr (.inl ⟨rfl, rfl⟩)⟩
  intro j v hj edge
  rcases (next j).mp hj with previous | same
  · have oldV := (oldEdge j v previous).mp edge
    obtain ⟨history, historySpec, selected⟩ := old.2 j v previous oldV
    refine ⟨history, ⟨historySpec.1, ?_⟩, selected⟩
    intro k u
    rw [historySpec.2 k u]
    exact and_congr_right fun earlier =>
      (oldEdge k u (ordinal_transitive E ordI previous earlier)).symm
  · subst j
    have vEq : v = y := ((edges i v).mp edge).elim And.right
      (fun h => (mem_irrefl E model i h.1).elim)
    subst v
    exact ⟨g, prior, chosen⟩

/-- Arbitrary definable, single-valued recursion on an internal ordinal.
Separation supplies ordinal induction, and Replacement assembles the values
at limit stages. -/
theorem exists_ordinalRecursion {n : ℕ} (model : Models E ZF) (step : Formula (n + 3))
    (params : Fin n → M)
    (total : ∀ i h, ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step)
    {bound : M} (ord : Realize E ![bound] (ordinal 0)) :
    ∃ graph, Run E step params graph bound := by
  let φ : Formula (n + 1) := .ex (localValue step)
  have meaning (i : M) : Realize E (Fin.snoc params i) φ ↔
      ∃ y, LocalValue E step params i y :=
    exists_congr fun y => realize_localValue E step params i y
  have minimum := (realize_membershipWellFounded E ![bound] 0).mp ord.2.2
  have all := internal_wellOrder_induction E model minimum φ params (by
    intro i hi induction
    have ordI := ordinal_of_mem E model ord hi
    obtain ⟨g, runG⟩ := assemble_run E model step params total ordI (by
      intro j hj
      exact (meaning j).mp (induction j (ordinal_transitive E ord hi hj) hj))
    exact (meaning i).mpr (extend_run E model step params (fun i h => (total i h).exists) ordI runG))
  exact assemble_run E model step params total ord (fun i hi => (meaning i).mp (all i hi))

end OAI.PartitionConsistency.InternalOrdinalRecursion
