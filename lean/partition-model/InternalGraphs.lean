import OAI.SetTheory.PartitionConsistency.Logic.GroundModels

/-!
# Definable function graphs in arbitrary models of ZF

Replacement collects the ordered-pair outputs of a first-order formula. The
result satisfies the original set language's `functionOn` formula and its
`edge` relation. The proof also applies to externally ill-founded membership
structures. In particular, it does not use a choice or comprehension principle
for arbitrary metatheoretic functions on the domain of a model.
-/

namespace OAI.PartitionConsistency.InternalGraphs

open Formula SetLanguage

variable {M : Type*} (E : M → M → Prop)

/-- Membership specification of an internal unordered pair. -/
def PairSpec (pair left right : M) : Prop :=
  ∀ z, E z pair ↔ z = left ∨ z = right

/-- Membership specification of an internal Kuratowski pair. -/
def OrderedPairSpec (pair first second : M) : Prop :=
  ∃ singleton doubleton, PairSpec E singleton first first ∧
    PairSpec E doubleton first second ∧ PairSpec E pair singleton doubleton

/-- Membership of an internal Kuratowski pair in a graph. -/
def EdgeSpec (graph first second : M) : Prop :=
  ∃ pair, E pair graph ∧ OrderedPairSpec E pair first second

theorem realize_unorderedPair {n : ℕ} (v : Fin n → M) (pair left right : Fin n) :
    Realize E v (unorderedPair pair left right) ↔ PairSpec E (v pair) (v left) (v right) := by
  simp [unorderedPair, Realize, Fin.snoc, Fin.castPred, Fin.castLT, PairSpec, ← iff_def]

theorem realize_orderedPair {n : ℕ} (v : Fin n → M) (pair first second : Fin n) :
    Realize E v (orderedPair pair first second) ↔ OrderedPairSpec E (v pair) (v first) (v second) := by
  simp [orderedPair, Realize, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT,
    realize_unorderedPair, OrderedPairSpec]

theorem realize_edge {n : ℕ} (v : Fin n → M) (graph first second : Fin n) :
    Realize E v (edge graph first second) ↔ EdgeSpec E (v graph) (v first) (v second) := by
  simp [edge, Realize, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, realize_orderedPair, EdgeSpec]

theorem realize_functionOn {n : ℕ} (v : Fin n → M) (graph domain : Fin n) :
    Realize E v (functionOn graph domain) ↔
      (∀ pair, E pair (v graph) → ∃ x, E x (v domain) ∧ ∃ y, OrderedPairSpec E pair x y) ∧
      ∀ x, E x (v domain) → ∃! y, EdgeSpec E (v graph) x y := by
  simp [functionOn, Realize, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT,
    realize_orderedPair, realize_edge, ExistsUnique]

theorem model_extensionality (model : Models E ZF) {a b : M} (same : ∀ x, E x a ↔ E x b) : a = b := by
  have axiomTrue := model extensionality IsZFAxiom.extensionality
  have axiomSemantic : ∀ a b : M, (∀ x, (E x a → E x b) ∧ (E x b → E x a)) → a = b := by
    simpa [extensionality, Realize, Fin.snoc, Fin.castPred, Fin.castLT] using axiomTrue
  exact axiomSemantic a b fun x => ⟨(same x).mp, (same x).mpr⟩

theorem unorderedPair_exists (model : Models E ZF) (x y : M) : ∃ pair, PairSpec E pair x y := by
  have axiomTrue := model pairing IsZFAxiom.pairing
  simpa [pairing, Realize, realize_unorderedPair, Fin.snoc, Fin.castPred, Fin.castLT] using axiomTrue x y

theorem unorderedPair_unique (model : Models E ZF) {pair other x y : M}
    (h : PairSpec E pair x y) (h' : PairSpec E other x y) : pair = other :=
  model_extensionality E model fun z => (h z).trans (h' z).symm

theorem orderedPair_exists (model : Models E ZF) (x y : M) : ∃ pair, OrderedPairSpec E pair x y := by
  obtain ⟨singleton, hSingleton⟩ := unorderedPair_exists E model x x
  obtain ⟨doubleton, hDoubleton⟩ := unorderedPair_exists E model x y
  obtain ⟨pair, hPair⟩ := unorderedPair_exists E model singleton doubleton
  exact ⟨pair, singleton, doubleton, hSingleton, hDoubleton, hPair⟩

theorem orderedPair_unique (model : Models E ZF) {pair other x y : M}
    (h : OrderedPairSpec E pair x y) (h' : OrderedPairSpec E other x y) : pair = other := by
  obtain ⟨s, d, hs, hd, hp⟩ := h
  obtain ⟨s', d', hs', hd', hp'⟩ := h'
  have eqS := unorderedPair_unique E model hs hs'
  have eqD := unorderedPair_unique E model hd hd'
  exact unorderedPair_unique E model hp (eqS.symm ▸ eqD.symm ▸ hp')

/-- A set satisfying the Kuratowski specification cannot encode two different pairs. -/
theorem orderedPair_injective {pair x y x' y' : M}
    (h : OrderedPairSpec E pair x y) (h' : OrderedPairSpec E pair x' y') : x = x' ∧ y = y' := by
  obtain ⟨s, d, hs, hd, hp⟩ := h
  obtain ⟨s', d', hs', hd', hp'⟩ := h'
  have firstEq : x = x' := by
    have hm := (hp' s).mp ((hp s).mpr (.inl rfl))
    have hx' : E x' s := hm.elim
      (fun e => e ▸ (hs' x').mpr (.inl rfl)) (fun e => e ▸ (hd' x').mpr (.inl rfl))
    exact (((hs x').mp hx').elim id id).symm
  subst x'
  have hyy' : y = x ∨ y = y' := by
    have hy := (hd y).mpr (.inr rfl)
    rcases (hp' d).mp ((hp d).mpr (.inr rfl)) with eq | eq
    · exact .inl (((hs' y).mp (eq ▸ hy)).elim id id)
    · exact (hd' y).mp (eq ▸ hy)
  have hy'y : y' = x ∨ y' = y := by
    have hy := (hd' y').mpr (.inr rfl)
    rcases (hp d').mp ((hp' d').mpr (.inr rfl)) with eq | eq
    · exact .inl (((hs y').mp (eq ▸ hy)).elim id id)
    · exact (hd y').mp (eq ▸ hy)
  refine ⟨rfl, hyy'.elim ?_ id⟩
  intro hyx
  exact hy'y.elim (fun hy'x => hyx.trans hy'x.symm) Eq.symm

/-- Ordinarily the output variable of Replacement is `y`. Here its output is
the internal pair `(x,y)` for the unique `y` satisfying `p(params,x,y)`. -/
def pairOutput {n : ℕ} (p : Formula (n + 2)) : Formula (n + 2) :=
  let x : Fin (n + 3) := (Fin.last n).castSucc.castSucc
  let pair : Fin (n + 3) := (Fin.last (n + 1)).castSucc
  let y : Fin (n + 3) := Fin.last (n + 2)
  .ex ((relation p (fun i => i.castSucc.castSucc.castSucc) x y).conj (orderedPair pair x y))

theorem realize_pairOutput {n : ℕ} (p : Formula (n + 2)) (v : Fin n → M) (x pair : M) :
    Realize E (Fin.snoc (Fin.snoc v x) pair) (pairOutput p) ↔
      ∃ y, Realize E (Fin.snoc (Fin.snoc v x) y) p ∧ OrderedPairSpec E pair x y := by
  simp only [pairOutput, Realize, realize_relation, realize_orderedPair, Fin.snoc_last, Fin.snoc_castSucc]
  have same (y : M) : Fin.snoc (Fin.snoc (Fin.snoc v x) pair) y ∘
      (fun i : Fin n => i.castSucc.castSucc.castSucc) = v := by
    funext i
    simp
  simp only [same]

/-- A first-order relation total and single-valued on a model element has an
internal graph whose domain and edges satisfy the original model formulas. -/
theorem exists_functionGraph {n : ℕ} (model : Models E ZF) (p : Formula (n + 2))
    (v : Fin n → M) (a : M)
    (total : ∀ x, E x a → ∃! y, Realize E (Fin.snoc (Fin.snoc v x) y) p) :
    ∃ f, Realize E (![f, a] : Fin 2 → M) (functionOn 0 1) ∧
      ∀ x y, Realize E (![f, x, y] : Fin 3 → M) (edge 0 1 2) ↔
        E x a ∧ Realize E (Fin.snoc (Fin.snoc v x) y) p := by
  have output := (realize_replacement E (pairOutput p)).mp
    (model _ (IsZFAxiom.replacement (pairOutput p))) v a
  have functional (x : M) (hx : E x a) :
      ∃ pair, Realize E (Fin.snoc (Fin.snoc v x) pair) (pairOutput p) ∧
        ∀ other, Realize E (Fin.snoc (Fin.snoc v x) other) (pairOutput p) → other = pair := by
    obtain ⟨y, hy, hUnique⟩ := total x hx
    obtain ⟨pair, hPair⟩ := orderedPair_exists E model x y
    refine ⟨pair, (realize_pairOutput E p v x pair).mpr ⟨y, hy, hPair⟩, ?_⟩
    intro other hOther
    obtain ⟨z, hz, hOrdered⟩ := (realize_pairOutput E p v x other).mp hOther
    have eq := hUnique z hz
    exact orderedPair_unique E model (eq ▸ hOrdered) hPair
  obtain ⟨f, hGraph⟩ := output functional
  have specification (x y : M) : EdgeSpec E f x y ↔ E x a ∧ Realize E (Fin.snoc (Fin.snoc v x) y) p := by
    constructor
    · rintro ⟨pair, hMember, hPair⟩
      obtain ⟨x', hx', hOutput⟩ := (hGraph pair).mp hMember
      obtain ⟨y', hy', hPair'⟩ := (realize_pairOutput E p v x' pair).mp hOutput
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hPair'
      exact ⟨hx', hy'⟩
    · intro ⟨hx, hy⟩
      obtain ⟨pair, hPair⟩ := orderedPair_exists E model x y
      exact ⟨pair, (hGraph pair).mpr ⟨x, hx, (realize_pairOutput E p v x pair).mpr ⟨y, hy, hPair⟩⟩, hPair⟩
  refine ⟨f, (realize_functionOn E ![f, a] 0 1).mpr ⟨?_, ?_⟩, fun x y => ?_⟩
  · intro pair hMember
    obtain ⟨x, hx, hOutput⟩ := (hGraph pair).mp hMember
    obtain ⟨y, _, hPair⟩ := (realize_pairOutput E p v x pair).mp hOutput
    exact ⟨x, hx, y, hPair⟩
  · intro x hx
    obtain ⟨y, hy, hUnique⟩ := total x hx
    exact ⟨y, (specification x y).mpr ⟨hx, hy⟩, fun z hz => hUnique z ((specification x z).mp hz).2⟩
  · exact (realize_edge E ![f, x, y] 0 1 2).trans (specification x y)

end OAI.PartitionConsistency.InternalGraphs
