import InternalLexicographicOrder
import InternalGraphOperations
import InternalFiniteSets

/-!
# Recursion on an internally well-ordered domain

The recursive value at an element is the set of values at its predecessors.
The induction principles below use Separation to form an internal set of
counterexamples. They require no externally well-founded relation.
-/

namespace OAI.PartitionConsistency.InternalWellOrderRecursion

open Formula SetLanguage InternalGraphs InternalGraphOperations InternalLexicographicOrder InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

/-- The recursive equation for a graph on one internal domain. -/
def RecOn (before : M → M → Prop) (f domain : M) : Prop :=
  Realize E ![f, domain] (functionOn 0 1) ∧
    ∀ x y, E x domain → EdgeSpec E f x y → ∀ z,
      E z y ↔ ∃ w, E w domain ∧ before w x ∧ EdgeSpec E f w z

/-- An internal initial segment of the ambient domain. -/
def Downward (before : M → M → Prop) (domain s : M) : Prop :=
  (∀ x, E x s → E x domain) ∧
    ∀ x w, E x s → E w domain → before w x → E w s

/-- Encode the recursive equation in the original first-order language. -/
def recursionOn {n m : ℕ} (r : Formula (n + 2)) (params : Fin n → Fin m)
    (f d : Fin m) : Formula m :=
  let x : Fin (m + 4) := (Fin.last m).castSucc.castSucc.castSucc
  let z : Fin (m + 4) := (Fin.last (m + 2)).castSucc
  let w : Fin (m + 4) := Fin.last (m + 3)
  let predecessor : Formula (m + 4) := relation r
    (fun i => (params i).castSucc.castSucc.castSucc.castSucc) w x
  let values : Formula (m + 3) := (Formula.mem (Fin.last (m + 2)) (Fin.last (m + 1)).castSucc).iff
    (.ex ((Formula.mem w d.castSucc.castSucc.castSucc.castSucc).conj
      (predecessor.conj (edge f.castSucc.castSucc.castSucc.castSucc w z))))
  (functionOn f d).conj (.all (.all
    (((Formula.mem (Fin.last m).castSucc d.castSucc.castSucc).conj
      (edge f.castSucc.castSucc (Fin.last m).castSucc (Fin.last (m + 1)))).imp (.all values))))

theorem realize_recursionOn {n m : ℕ} (r : Formula (n + 2)) (params : Fin n → Fin m)
    (v : Fin m → M) (f d : Fin m) : Realize E v (recursionOn r params f d) ↔
      RecOn E (fun x y => Realize E (Fin.snoc (Fin.snoc (v ∘ params) x) y) r) (v f) (v d) := by
  have env (x y z w : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v x) y) z) w ∘
      (fun i => (params i).castSucc.castSucc.castSucc.castSucc) = v ∘ params := by
    funext i
    simp only [Function.comp_apply, Fin.snoc_castSucc]
  simp only [recursionOn, RecOn, Realize, realize_edge, realize_relation, env,
    Fin.snoc_last, Fin.snoc_castSucc, and_imp]
  refine and_congr ((realize_functionOn E v f d).trans
    (realize_functionOn E ![v f, v d] 0 1).symm) ?_
  exact forall_congr' (fun _ => forall_congr' (fun _ =>
    imp_congr_right (fun _ => imp_congr_right (fun _ => forall_congr' (fun _ => iff_def.symm)))))

/-- Encode the value of an agreement test at one argument. -/
private def agreementAt : Formula 5 := .all (.all
  ((((Formula.mem 4 0).conj (Formula.mem 4 1)).conj
    ((edge 2 4 5).conj (edge 3 4 6))).imp (Formula.equal 5 6)))

private theorem realize_agreementAt (s t f g x : M) :
    Realize E (Fin.snoc ![s, t, f, g] x) agreementAt ↔
    ∀ y z, E x s → E x t → EdgeSpec E f x y → EdgeSpec E g x z → y = z := by
  simp [agreementAt, Realize, realize_edge, and_imp]

/-- Two internal recursive graphs on downward closed domains have the same
value at every shared argument. -/
theorem recOn_agrees (model : Models E ZF) {domain s t f g : M} {before : M → M → Prop}
    (minimum : ∀ a, (∀ x, E x a → E x domain) → (∃ x, E x a) →
      ∃ m, E m a ∧ ∀ w, E w a → ¬ before w m)
    (hs : Downward E before domain s) (ht : Downward E before domain t)
    (hf : RecOn E before f s) (hg : RecOn E before g t) :
    ∀ x y z, E x s → E x t → EdgeSpec E f x y → EdgeSpec E g x z → y = z := by
  have valuesF := ((realize_functionOn E ![f, s] 0 1).mp hf.1).2
  have valuesG := ((realize_functionOn E ![g, t] 0 1).mp hg.1).2
  have all := internal_wellOrder_induction E model minimum agreementAt ![s, t, f, g] (by
    intro x _ ih
    apply (realize_agreementAt E s t f g x).mpr
    intro y z hxS hxT hY hZ
    have agrees (w a b : M) (hwS : E w s) (hwT : E w t) (hBefore : before w x)
        (hF : EdgeSpec E f w a) (hG : EdgeSpec E g w b) : a = b :=
      (realize_agreementAt E s t f g w).mp (ih w (hs.1 w hwS) hBefore) a b hwS hwT hF hG
    refine model_extensionality E model fun a => ⟨?_, ?_⟩
    · intro ha
      obtain ⟨w, hwS, hBefore, hF⟩ := (hf.2 x y hxS hY a).mp ha
      have hwT := ht.2 x w hxT (hs.1 w hwS) hBefore
      obtain ⟨b, hG, _⟩ := valuesG w hwT
      have eq := agrees w a b hwS hwT hBefore hF hG
      exact (hg.2 x z hxT hZ a).mpr ⟨w, hwT, hBefore, eq.symm ▸ hG⟩
    · intro ha
      obtain ⟨w, hwT, hBefore, hG⟩ := (hg.2 x z hxT hZ a).mp ha
      have hwS := hs.2 x w hxS (ht.1 w hwT) hBefore
      obtain ⟨b, hF, _⟩ := valuesF w hwS
      have eq := agrees w b a hwS hwT hBefore hF hG
      exact (hf.2 x y hxS hY a).mpr ⟨w, hwS, hBefore, eq ▸ hF⟩)
  intro x y z hxS hxT hY hZ
  exact (realize_agreementAt E s t f g x).mp (all x (hs.1 x hxS)) y z hxS hxT hY hZ

/-- The initial segment through `x`, including `x` itself. -/
def Through (before : M → M → Prop) (domain x s : M) : Prop :=
  ∀ z, E z s ↔ E z domain ∧ (before z x ∨ z = x)

private def throughSegment {n m : ℕ} (r : Formula (n + 2)) (params : Fin n → Fin m)
    (domain x s : Fin m) : Formula m :=
  let z : Fin (m + 1) := Fin.last m
  .all ((Formula.mem z s.castSucc).iff ((Formula.mem z domain.castSucc).conj
    ((relation r (fun i => (params i).castSucc) z x.castSucc).disj (Formula.equal z x.castSucc))))

private theorem realize_throughSegment {n m : ℕ} (r : Formula (n + 2)) (params : Fin n → Fin m)
    (v : Fin m → M) (domain x s : Fin m) : Realize E v (throughSegment r params domain x s) ↔
      Through E (fun x y => Realize E (Fin.snoc (Fin.snoc (v ∘ params) x) y) r)
        (v domain) (v x) (v s) := by
  have env (z : M) : Fin.snoc v z ∘ (fun i => (params i).castSucc) = v ∘ params := by
    funext i
    simp only [Function.comp_apply, Fin.snoc_castSucc]
  simp only [throughSegment, Through, Realize, realize_relation, env, Fin.snoc_last, Fin.snoc_castSucc]
  exact forall_congr' fun _ => iff_def.symm

/-- A local solution through `x` assigns `y` to `x`. -/
def LocalValue (before : M → M → Prop) (domain x y : M) : Prop :=
  ∃ s f, Through E before domain x s ∧ RecOn E before f s ∧ EdgeSpec E f x y

def localValue {n : ℕ} (r : Formula (n + 2)) : Formula (n + 3) :=
  let params (i : Fin n) : Fin (n + 5) := i.castSucc.castSucc.castSucc.castSucc.castSucc
  let domain : Fin (n + 5) := (Fin.last n).castSucc.castSucc.castSucc.castSucc
  let x : Fin (n + 5) := (Fin.last (n + 1)).castSucc.castSucc.castSucc
  let y : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let s : Fin (n + 5) := (Fin.last (n + 3)).castSucc
  let f : Fin (n + 5) := Fin.last (n + 4)
  .ex (.ex ((throughSegment r params domain x s).conj ((recursionOn r params f s).conj (edge f x y))))

private theorem realize_localValue {n : ℕ} (r : Formula (n + 2)) (v : Fin n → M)
    {before : M → M → Prop} (meaning : ∀ x y, Realize E (Fin.snoc (Fin.snoc v x) y) r ↔ before x y)
    (domain x y : M) : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v domain) x) y) (localValue r) ↔
      LocalValue E before domain x y := by
  have env (s f : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v domain) x) y) s) f ∘
      (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc.castSucc) = v := by
    funext i
    simp only [Function.comp_apply, Fin.snoc_castSucc]
  have orderEq : (fun a b => Realize E (Fin.snoc (Fin.snoc v a) b) r) = before := by
    funext a b
    exact propext (meaning a b)
  simp only [localValue, LocalValue, Realize, realize_throughSegment, realize_recursionOn,
    realize_edge, env, orderEq, Fin.snoc_last, Fin.snoc_castSucc]

private theorem exists_predecessorSegments {n : ℕ} (model : Models E ZF)
    (r : Formula (n + 2)) (v : Fin n → M) {before : M → M → Prop}
    (meaning : ∀ x y, Realize E (Fin.snoc (Fin.snoc v x) y) r ↔ before x y) (domain top : M) :
    ∃ d s, (∀ z, E z d ↔ E z domain ∧ before z top) ∧ Through E before domain top s := by
  let φ : Formula (n + 2) := relation r (fun i => i.castSucc.castSucc)
    (Fin.last (n + 1)) (Fin.last n).castSucc
  let ψ : Formula (n + 2) := φ.disj (Formula.equal (Fin.last (n + 1)) (Fin.last n).castSucc)
  have below (z : M) : Realize E (Fin.snoc (Fin.snoc v top) z) φ ↔ before z top := by
    have env : Fin.snoc (Fin.snoc v top) z ∘ (fun i : Fin n => i.castSucc.castSucc) = v := by
      funext i
      simp only [Function.comp_apply, Fin.snoc_castSucc]
    simp only [φ, realize_relation, env, Fin.snoc_last, Fin.snoc_castSucc, meaning]
  obtain ⟨d, hd⟩ := (realize_separation E φ).mp (model _ (IsZFAxiom.separation φ)) (Fin.snoc v top) domain
  obtain ⟨s, hs⟩ := (realize_separation E ψ).mp (model _ (IsZFAxiom.separation ψ)) (Fin.snoc v top) domain
  exact ⟨d, s, fun z => (hd z).trans (and_congr_right fun _ => below z), fun z =>
    (hs z).trans (and_congr_right fun _ => by
      simp only [ψ, Realize, below, Fin.snoc_last, Fin.snoc_castSucc])⟩

private theorem through_downward {before : M → M → Prop} {domain x s : M}
    (hx : E x domain)
    (trans : ∀ a b c, E a domain → E b domain → E c domain → before a b → before b c → before a c)
    (segment : Through E before domain x s) : Downward E before domain s := by
  refine ⟨fun y hy => ((segment y).mp hy).1, ?_⟩
  intro y w hy hw beforeWY
  obtain ⟨hyDomain, below | same⟩ := (segment y).mp hy
  · exact (segment w).mpr ⟨hw, .inl (trans w y x hw hyDomain hx beforeWY below)⟩
  · exact (segment w).mpr ⟨hw, .inl (same ▸ beforeWY)⟩

private theorem agrees_localValue (model : Models E ZF) {domain s f x y z : M} {before : M → M → Prop}
    (minimum : ∀ a, (∀ x, E x a → E x domain) → (∃ x, E x a) →
      ∃ m, E m a ∧ ∀ w, E w a → ¬ before w m)
    (trans : ∀ a b c, E a domain → E b domain → E c domain → before a b → before b c → before a c)
    (hs : Downward E before domain s) (hf : RecOn E before f s)
    (hx : E x s) (hy : EdgeSpec E f x y) (hz : LocalValue E before domain x z) : y = z := by
  obtain ⟨t, g, ht, hg, hZ⟩ := hz
  have hxDomain := hs.1 x hx
  exact recOn_agrees E model minimum hs (through_downward E hxDomain trans ht) hf hg x y z hx
    ((ht x).mpr ⟨hxDomain, .inr rfl⟩) hy hZ

/-- Collect compatible local values over a downward closed set by Replacement. -/
private theorem assemble_recursive (model : Models E ZF) {n : ℕ} (r : Formula (n + 2)) (v : Fin n → M)
    {before : M → M → Prop} {domain s : M}
    (meaning : ∀ x y, Realize E (Fin.snoc (Fin.snoc v x) y) r ↔ before x y)
    (minimum : ∀ a, (∀ x, E x a → E x domain) → (∃ x, E x a) →
      ∃ m, E m a ∧ ∀ w, E w a → ¬ before w m)
    (trans : ∀ a b c, E a domain → E b domain → E c domain → before a b → before b c → before a c)
    (hs : Downward E before domain s)
    (has : ∀ x, E x s → ∃ y, LocalValue E before domain x y) : ∃ f, RecOn E before f s := by
  have spec (x y : M) := realize_localValue E r v meaning domain x y
  have total (x : M) (hx : E x s) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc v domain) x) y) (localValue r) := by
    obtain ⟨y, hy⟩ := has x hx
    refine ⟨y, (spec x y).mpr hy, fun z hz => ?_⟩
    obtain ⟨d, g, hd, hg, hY⟩ := hy
    have hxD := hs.1 x hx
    have hxd := (hd x).mpr ⟨hxD, .inr rfl⟩
    exact (agrees_localValue E model minimum trans (through_downward E hxD trans hd) hg hxd hY
      ((spec x z).mp hz)).symm
  obtain ⟨f, hf, hEdges⟩ := exists_functionGraph E model (localValue r) (Fin.snoc v domain) s total
  have edges (x y : M) : EdgeSpec E f x y ↔ E x s ∧ LocalValue E before domain x y :=
    (realize_edge E ![f, x, y] 0 1 2).symm.trans ((hEdges x y).trans (and_congr_right fun _ => spec x y))
  refine ⟨f, hf, ?_⟩
  intro x y hx hY z
  obtain ⟨d, g, hd, hg, hGY⟩ := ((edges x y).mp hY).2
  have hxD := hs.1 x hx
  have hxd := (hd x).mpr ⟨hxD, .inr rfl⟩
  have downD := through_downward E hxD trans hd
  have valuesF := ((realize_functionOn E ![f, s] 0 1).mp hf).2
  have valuesG := ((realize_functionOn E ![g, d] 0 1).mp hg.1).2
  constructor
  · intro hz
    obtain ⟨w, hwd, hBefore, hG⟩ := (hg.2 x y hxd hGY z).mp hz
    have hws := hs.2 x w hx (downD.1 w hwd) hBefore
    obtain ⟨b, hF, _⟩ := valuesF w hws
    have same := agrees_localValue E model minimum trans downD hg hwd hG ((edges w b).mp hF).2
    exact ⟨w, hws, hBefore, same.symm ▸ hF⟩
  · rintro ⟨w, hws, hBefore, hF⟩
    have hwd := downD.2 x w hxd (hs.1 w hws) hBefore
    obtain ⟨b, hG, _⟩ := valuesG w hwd
    have same := agrees_localValue E model minimum trans downD hg hwd hG ((edges w z).mp hF).2
    exact (hg.2 x y hxd hGY z).mpr ⟨w, hwd, hBefore, same ▸ hG⟩

/-- Adjoin the set of all predecessor values as the value at the next point. -/
private theorem extend_recursive (model : Models E ZF) {domain x d s g : M} {before : M → M → Prop}
    (hx : E x domain)
    (irrefl : ∀ a, E a domain → ¬ before a a)
    (trans : ∀ a b c, E a domain → E b domain → E c domain → before a b → before b c → before a c)
    (hd : ∀ z, E z d ↔ E z domain ∧ before z x)
    (hs : Through E before domain x s) (hg : RecOn E before g d) :
    ∃ y, LocalValue E before domain x y := by
  have noTop : ¬ E x d := fun h => irrefl x hx ((hd x).mp h).2
  have addDomain (w : M) : E w s ↔ E w d ∨ w = x := by
    constructor
    · intro hw
      obtain ⟨hwD, earlier | equal⟩ := (hs w).mp hw
      · exact .inl ((hd w).mpr ⟨hwD, earlier⟩)
      · exact .inr equal
    · rintro (hw | same)
      · obtain ⟨hwD, earlier⟩ := (hd w).mp hw
        exact (hs w).mpr ⟨hwD, .inl earlier⟩
      · subst w
        exact (hs x).mpr ⟨hx, .inr rfl⟩
  obtain ⟨y, range⟩ := exists_image E model hg.1 (fun _ h => h)
  obtain ⟨f, hf, addEdges⟩ := exists_extendedGraph E model hg.1 noTop addDomain (b := y)
  have old (w b : M) (hw : E w d) : EdgeSpec E f w b ↔ EdgeSpec E g w b := by
    constructor
    · intro hwB
      rcases (addEdges w b).mp hwB with ⟨equal, _⟩ | ⟨_, edge⟩
      · exact (noTop (equal ▸ hw)).elim
      · exact edge
    · exact fun edge => (addEdges w b).mpr (.inr ⟨hw, edge⟩)
  refine ⟨y, s, f, hs, ⟨hf, ?_⟩, (addEdges x y).mpr (.inl ⟨rfl, rfl⟩)⟩
  intro t b ht htB z
  rcases (addDomain t).mp ht with htOld | same
  · have htD := (hd t).mp htOld
    have htG := (old t b htOld).mp htB
    refine ((hg.2 t b htOld htG z)).trans ⟨?_, ?_⟩
    · rintro ⟨w, hw, hBefore, edge⟩
      exact ⟨w, (addDomain w).mpr (.inl hw), hBefore, (old w z hw).mpr edge⟩
    · rintro ⟨w, hw, hBefore, edge⟩
      have hwD := ((hs w).mp hw).1
      have hwd := (hd w).mpr ⟨hwD, trans w t x hwD htD.1 hx hBefore htD.2⟩
      exact ⟨w, hwd, hBefore, (old w z hwd).mp edge⟩
  · subst t
    have eq : b = y := ((addEdges x b).mp htB).elim And.right (fun h => (noTop h.1).elim)
    subst b
    refine (range z).trans ⟨?_, ?_⟩
    · rintro ⟨w, hw, hEdge⟩
      exact ⟨w, (addDomain w).mpr (.inl hw), ((hd w).mp hw).2, (old w z hw).mpr hEdge⟩
    · rintro ⟨w, hw, earlier, hEdge⟩
      have hwd := (hd w).mpr ⟨((hs w).mp hw).1, earlier⟩
      exact ⟨w, hwd, (old w z hwd).mp hEdge⟩

/-- Internal well-founded recursion, using Separation for induction and
Replacement for the predecessor graphs and for the final graph. -/
theorem exists_recursiveGraph {n : ℕ} (model : Models E ZF) {domain : M}
    {before : M → M → Prop} (r : Formula (n + 2)) (v : Fin n → M)
    (meaning : ∀ x y, Realize E (Fin.snoc (Fin.snoc v x) y) r ↔ before x y)
    (irrefl : ∀ a, E a domain → ¬ before a a)
    (trans : ∀ a b c, E a domain → E b domain → E c domain → before a b → before b c → before a c)
    (minimum : ∀ a, (∀ x, E x a → E x domain) → (∃ x, E x a) →
      ∃ m, E m a ∧ ∀ w, E w a → ¬ before w m) :
    ∃ f, Realize E ![f, domain] (functionOn 0 1) ∧
      ∀ x y, E x domain → EdgeSpec E f x y → ∀ z,
        E z y ↔ ∃ w, E w domain ∧ before w x ∧ EdgeSpec E f w z := by
  let good : Formula (n + 2) := .ex (localValue r)
  have spec (x : M) : Realize E (Fin.snoc (Fin.snoc v domain) x) good ↔
      ∃ y, LocalValue E before domain x y :=
    exists_congr fun y => realize_localValue E r v meaning domain x y
  have all := internal_wellOrder_induction E model minimum good (Fin.snoc v domain) (by
    intro x hx ih
    obtain ⟨d, s, hd, hs⟩ := exists_predecessorSegments E model r v meaning domain x
    have downward : Downward E before domain d := by
      refine ⟨fun w hw => ((hd w).mp hw).1, ?_⟩
      intro y w hy hw hBefore
      obtain ⟨hyD, hyx⟩ := (hd y).mp hy
      exact (hd w).mpr ⟨hw, trans w y x hw hyD hx hBefore hyx⟩
    obtain ⟨g, hg⟩ := assemble_recursive E model r v meaning minimum trans downward (fun w hw => by
      obtain ⟨hwD, hwx⟩ := (hd w).mp hw
      exact (spec w).mp (ih w hwD hwx))
    exact (spec x).mpr (extend_recursive E model hx irrefl trans hd hs hg))
  exact assemble_recursive E model r v meaning minimum trans ⟨fun _ h => h, fun _ _ _ h _ => h⟩
    (fun x hx => (spec x).mp (all x hx))

end OAI.PartitionConsistency.InternalWellOrderRecursion
