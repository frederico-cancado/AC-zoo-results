module

public import ACZoo.Foundations

@[expose] public section

/- InternalGraphs · Frederico Cançado, CC BY 4.0. -/
section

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

end

/- InternalAntichains · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Finite bases and nonempty cardinal antichains inside ZF

From the October 7 report, §2, Corollary `antichain`. This file uses
first-order internal injections and finite sets. It proves the implication
from the finite-basis principle in arbitrary models of ZF.
-/

namespace OAI.PartitionConsistency.InternalAntichains

open Formula SetLanguage

def inductiveSet {n : ℕ} (a : Fin n) : Formula n :=
  rename ![a] (((Formula.ex ((Formula.mem 1 0).conj (empty 1))).conj
    (.all ((Formula.mem 1 0).imp (.ex ((Formula.mem 2 0).conj (successor 2 1)))))) : Formula 1)

/-- The internal set of natural numbers, as the least inductive set. -/
def omega {n : ℕ} (a : Fin n) : Formula n :=
  rename ![a] ((inductiveSet 0).conj
    (.all ((inductiveSet 1).imp (subset 0 1))) : Formula 1)

/-- Finiteness witnessed by an internal bijection with a member of omega. -/
def finiteFormula : Formula 1 :=
  .ex ((omega 1).conj (.ex ((Formula.mem 2 1).conj
    (.ex ((injection 3 2 0).conj (surjection 3 2 0))))))

def finiteSet {n : ℕ} (a : Fin n) : Formula n :=
  rename ![a] finiteFormula

def embeds {n : ℕ} (a b : Fin n) : Formula n :=
  rename ![a, b] (.ex (injection 2 0 1) : Formula 2)

def coinitial {n : ℕ} (basis family : Fin n) : Formula n :=
  rename ![basis, family]
    (.all ((Formula.mem 2 1).imp (.ex ((Formula.mem 3 0).conj (embeds 3 2)))) : Formula 2)

def finiteBasis : Sentence :=
  .all ((nonempty 0).imp (.ex ((subset 1 0).conj ((finiteSet 1).conj (coinitial 1 0)))))

def antichain {n : ℕ} (family : Fin n) : Formula n :=
  rename ![family] (.all (.all (((Formula.mem 1 0).conj ((Formula.mem 2 0).conj
    (Formula.equal 1 2).neg)).imp (embeds 1 2).neg)) : Formula 1)

def nonemptyAntichainsFinite : Sentence :=
  .all (((nonempty 0).conj (antichain 0)).imp (finiteSet 0))

def antichainsFinite : Sentence :=
  .all ((antichain 0).imp (finiteSet 0))

universe u
variable {M : Type u} (E : M → M → Prop)

def EmptySpec (a : M) : Prop := ∀ x, ¬ E x a

def SuccessorSpec (b a : M) : Prop := ∀ x, E x b ↔ E x a ∨ x = a

def InductiveSpec (a : M) : Prop :=
  (∃ zero, E zero a ∧ EmptySpec E zero) ∧
  ∀ x, E x a → ∃ next, E next a ∧ SuccessorSpec E next x

theorem realize_empty {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (empty a) ↔ EmptySpec E (v a) := by
  simp [empty, Realize, Fin.snoc, Fin.castLT, EmptySpec]

theorem realize_successor {n : ℕ} (v : Fin n → M) (a b : Fin n) :
    Realize E v (successor a b) ↔ SuccessorSpec E (v a) (v b) := by
  simp [successor, Realize, Fin.snoc, Fin.castPred, Fin.castLT, SuccessorSpec, ← iff_def]

theorem realize_inductiveSet {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (inductiveSet a) ↔ InductiveSpec E (v a) := by
  simp [inductiveSet, Realize, InductiveSpec, realize_empty, realize_successor,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

theorem realize_nonempty {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (nonempty a) ↔ ∃ x, E x (v a) := by
  simp [nonempty, Realize, Fin.snoc, Fin.castLT]

theorem realize_subset {n : ℕ} (v : Fin n → M) (a b : Fin n) :
    Realize E v (subset a b) ↔ ∀ x, E x (v a) → E x (v b) := by
  simp [subset, Realize, Fin.snoc, Fin.castPred, Fin.castLT]

theorem realize_omega {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (omega a) ↔ InductiveSpec E (v a) ∧
      ∀ b, InductiveSpec E b → ∀ x, E x (v a) → E x b := by
  simp [omega, Realize, realize_inductiveSet, realize_subset, Function.comp_def, Fin.snoc]

private def inAllInductive : Formula 1 :=
  .all ((inductiveSet 1).imp (Formula.mem 0 1))

theorem exists_omega (model : Models E ZF) :
    ∃ a, InductiveSpec E a ∧ ∀ b, InductiveSpec E b → ∀ x, E x a → E x b := by
  have infinityTrue := model infinity IsZFAxiom.infinity
  have hasInductive : ∃ a, InductiveSpec E a := by
    simpa [infinity, Realize, InductiveSpec, realize_empty, realize_successor,
      Fin.snoc, Fin.castPred, Fin.castLT] using infinityTrue
  obtain ⟨a, ha⟩ := hasInductive
  obtain ⟨w, hw⟩ := (SetLanguage.realize_separation E inAllInductive).mp
    (model _ (IsZFAxiom.separation _)) Fin.elim0 a
  have mem (x : M) : E x w ↔ E x a ∧ ∀ b, InductiveSpec E b → E x b := by
    simpa [inAllInductive, Realize, realize_inductiveSet, Fin.snoc, Fin.castPred,
      Fin.castLT] using hw x
  refine ⟨w, ⟨?_, ?_⟩, fun b hb x hx => ((mem x).mp hx).2 b hb⟩
  · obtain ⟨z, hz, emptyZ⟩ := ha.1
    refine ⟨z, (mem z).mpr ⟨hz, ?_⟩, emptyZ⟩
    intro b hb
    obtain ⟨z', hz', emptyZ'⟩ := hb.1
    have eq : z = z' := InternalGraphs.model_extensionality E model fun x =>
      ⟨fun hx => False.elim (emptyZ x hx), fun hx => False.elim (emptyZ' x hx)⟩
    exact eq.symm ▸ hz'
  · intro x hx
    obtain ⟨s, hs, successorS⟩ := ha.2 x ((mem x).mp hx).1
    refine ⟨s, (mem s).mpr ⟨hs, ?_⟩, successorS⟩
    intro b hb
    obtain ⟨s', hs', successorS'⟩ := hb.2 x (((mem x).mp hx).2 b hb)
    have eq : s = s' := InternalGraphs.model_extensionality E model fun y =>
      (successorS y).trans (successorS' y).symm
    exact eq.symm ▸ hs'

private theorem mapsTo_of_empty {n : ℕ} (v : Fin n → M) (f a b : Fin n)
    (graphEmpty : EmptySpec E (v f)) (domainEmpty : EmptySpec E (v a)) :
    Realize E v (mapsTo f a b) := by
  rw [mapsTo, realize_rename]
  refine ⟨(InternalGraphs.realize_functionOn E (v ∘ ![f, a, b]) 0 1).mpr ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    exact False.elim (graphEmpty x hx)
  · intro x hx
    exact False.elim (domainEmpty x hx)
  · intro x _ hx _
    exact False.elim (domainEmpty x hx)

private theorem emptyInjectionAux (a w z : M) (emptyZ : EmptySpec E z) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc ![a] w) z) z) (injection 3 2 0) := by
  rw [injection, realize_rename]
  refine ⟨mapsTo_of_empty E _ 0 1 2 emptyZ emptyZ, ?_⟩
  intro x _ _ hx
  exact False.elim (emptyZ x hx)

private theorem emptySurjectionAux (a w z : M)
    (emptyZ : EmptySpec E z) (emptyA : EmptySpec E a) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc ![a] w) z) z) (surjection 3 2 0) := by
  rw [surjection, realize_rename]
  refine ⟨mapsTo_of_empty E _ 0 1 2 emptyZ emptyZ, ?_⟩
  intro y hy
  exact False.elim (emptyA y hy)

theorem empty_is_finite (model : Models E ZF) {a : M} (ha : EmptySpec E a) :
    Realize E ![a] finiteFormula := by
  obtain ⟨w, hw, least⟩ := exists_omega E model
  obtain ⟨z, hz, emptyZ⟩ := hw.1
  let v1 : Fin 1 → M := ![a]
  let v2 : Fin 2 → M := Fin.snoc v1 w
  let v3 : Fin 3 → M := Fin.snoc v2 z
  let v4 : Fin 4 → M := Fin.snoc v3 z
  have omegaW : Realize E v2 (omega 1) := by
    apply (realize_omega E v2 1).mpr
    exact ⟨hw, least⟩
  have inj : Realize E v4 (injection 3 2 0) := by
    exact emptyInjectionAux E a w z emptyZ
  have sur : Realize E v4 (surjection 3 2 0) := by
    exact emptySurjectionAux E a w z emptyZ ha
  have inside : Realize E v4 ((injection 3 2 0).conj (surjection 3 2 0)) := ⟨inj, sur⟩
  have last : Realize E v3 (.ex ((injection 3 2 0).conj (surjection 3 2 0))) := ⟨z, inside⟩
  have middle : Realize E v3 ((Formula.mem 2 1).conj
      (.ex ((injection 3 2 0).conj (surjection 3 2 0)))) := ⟨hz, last⟩
  have before : Realize E v2 ((omega 1).conj (.ex ((Formula.mem 2 1).conj
      (.ex ((injection 3 2 0).conj (surjection 3 2 0)))))) := ⟨omegaW, z, middle⟩
  change Realize E v1 finiteFormula
  exact ⟨w, before⟩

theorem realize_finiteSet {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (finiteSet a) ↔ Realize E ![v a] finiteFormula := by
  unfold finiteSet
  rw [realize_rename]
  have env : v ∘ ![a] = ![v a] := by funext i; fin_cases i; rfl
  rw [env]

theorem realize_embeds {n : ℕ} (v : Fin n → M) (a b : Fin n) :
    Realize E v (embeds a b) ↔ ∃ f, Realize E ![f, v a, v b] (injection 0 1 2) := by
  simp only [embeds, realize_rename, Realize]
  apply exists_congr
  intro f
  simp only [injection, realize_rename]
  have env : Fin.snoc (v ∘ ![a, b]) f ∘ ![2, 0, 1] = ![f, v a, v b] ∘ ![0, 1, 2] := by
    funext i
    fin_cases i <;> rfl
  rw [env]

theorem realize_coinitial {n : ℕ} (v : Fin n → M) (basis family : Fin n) :
    Realize E v (coinitial basis family) ↔ ∀ x, E x (v family) →
      ∃ y, E y (v basis) ∧ ∃ f, Realize E ![f, y, x] (injection 0 1 2) := by
  simp [coinitial, Realize, realize_embeds, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

theorem realize_antichain {n : ℕ} (v : Fin n → M) (family : Fin n) :
    Realize E v (antichain family) ↔ ∀ x y, E x (v family) → E y (v family) → x ≠ y →
      ¬ ∃ f, Realize E ![f, x, y] (injection 0 1 2) := by
  simp [antichain, Realize, realize_embeds, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT,
    and_imp]

/-- Under the finite-basis sentence, every nonempty internal antichain is
itself finite. No external enumeration of the model's finite sets is used. -/
theorem finiteAntichains_of_finiteBasis (model : Models E ZF)
    (basis : Realize E Fin.elim0 finiteBasis) : Realize E Fin.elim0 nonemptyAntichainsFinite := by
  change ∀ f : M, _ at basis ⊢
  intro family both
  obtain ⟨small, subset, finite, lower⟩ := basis family both.1
  have includeSmall := (realize_subset E _ _ _).mp subset
  have lowerMember := (realize_coinitial E _ _ _).mp lower
  have unrelated := (realize_antichain E _ _).mp both.2
  have same : small = family := InternalGraphs.model_extensionality E model fun x => by
    refine ⟨includeSmall x, ?_⟩
    intro hx
    obtain ⟨y, hy, embedding⟩ := lowerMember x hx
    by_contra outside
    exact unrelated y x (includeSmall y hy) hx (fun same => outside (same ▸ hy)) embedding
  have smallFinite : Realize E ![small] finiteFormula :=
    (realize_finiteSet E (Fin.snoc (Fin.snoc Fin.elim0 family) small) 1).mp finite
  rw [same] at smallFinite
  exact (realize_finiteSet E (Fin.snoc Fin.elim0 family) 0).mpr smallFinite

theorem antichainsFinite_of_finiteBasis (model : Models E ZF)
    (basis : Realize E Fin.elim0 finiteBasis) : Realize E Fin.elim0 antichainsFinite := by
  change ∀ family : M, _
  intro family h
  by_cases inhabited : ∃ x, E x family
  · exact finiteAntichains_of_finiteBasis E model basis family
      ⟨(realize_nonempty E (Fin.snoc Fin.elim0 family) 0).mpr inhabited, h⟩
  · exact (realize_finiteSet E (Fin.snoc Fin.elim0 family) 0).mpr
      (empty_is_finite E model fun x hx => inhabited ⟨x, hx⟩)

end OAI.PartitionConsistency.InternalAntichains

end

/- InternalSlices · Frederico Cançado, CC BY 4.0. -/
section

/-!
# First appearances in an internal ordinal-indexed presentation

This file checks the slicing step in the October 7 report. Separation defines
each slice and Replacement collects the slices in an internal graph. The
ordinal's internal well-foundedness guarantees a unique first index. Each
nonempty slice is an internal image of the generator and hence, under the
homogeneous-image hypothesis, admits a bijection if it is not well-orderable.
-/

namespace OAI.PartitionConsistency.InternalSlices

open Formula SetLanguage InternalGraphs InternalAntichains

variable {M : Type*} (E : M → M → Prop)

theorem realize_productMember {n : ℕ} (v : Fin n → M) (a b z : Fin n) :
    Realize E v (productMember a b z) ↔
      ∃ x y, E x (v a) ∧ E y (v b) ∧ OrderedPairSpec E (v z) x y := by
  simp [productMember, Realize, realize_orderedPair, Function.comp_def, Fin.snoc,
    Fin.castPred, Fin.castLT, and_assoc]

theorem realize_cartesian {n : ℕ} (v : Fin n → M) (c a b : Fin n) :
    Realize E v (cartesian c a b) ↔
      ∀ z, E z (v c) ↔ ∃ x y, E x (v a) ∧ E y (v b) ∧ OrderedPairSpec E z x y := by
  simp [cartesian, Realize, realize_productMember, Function.comp_def, Fin.snoc,
    Fin.castPred, Fin.castLT]
  constructor
  · intro h z
    exact ⟨(h z).1, fun ⟨x, hx, y, hy, pair⟩ => (h z).2 x hx y hy pair⟩
  · intro h z
    exact ⟨(h z).mp, fun x hx y hy pair => (h z).mpr ⟨x, hx, y, hy, pair⟩⟩

theorem realize_mapsTo {n : ℕ} (v : Fin n → M) (f d r : Fin n) :
    Realize E v (mapsTo f d r) ↔
      Realize E ![v f, v d] (functionOn 0 1) ∧
      ∀ x y, E x (v d) → EdgeSpec E (v f) x y → E y (v r) := by
  simp [mapsTo, Realize, realize_functionOn, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

theorem realize_surjection {n : ℕ} (v : Fin n → M) (f d r : Fin n) :
    Realize E v (surjection f d r) ↔
      Realize E ![v f, v d, v r] (mapsTo 0 1 2) ∧
      ∀ y, E y (v r) → ∃ x, E x (v d) ∧ EdgeSpec E (v f) x y := by
  simp [surjection, Realize, realize_mapsTo, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

theorem realize_membershipWellFounded {n : ℕ} (v : Fin n → M) (o : Fin n) :
    Realize E v (membershipWellFounded o) ↔
      ∀ b, (∀ x, E x b → E x (v o)) → (∃ x, E x b) →
        ∃ m, E m b ∧ ∀ x, E x b → ¬ E x m := by
  simp [membershipWellFounded, Realize, realize_subset, realize_nonempty,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, and_imp]

theorem ordinal_comparable {n : ℕ} (v : Fin n → M) (o : Fin n)
    (h : Realize E v (ordinal o)) {x y : M} (hx : E x (v o)) (hy : E y (v o)) :
    x = y ∨ E x y ∨ E y x := by
  have hlin := h.2.1
  unfold membershipLinear at hlin
  rw [realize_rename] at hlin
  exact hlin.2.2 x y hx hy

/-- An element `x` in the image of `A × {i}` under `f`. -/
def hit {n : ℕ} (f A i x : Fin n) : Formula n :=
  rename ![f, A, i, x] (.ex (.ex ((Formula.mem 4 1).conj
    ((orderedPair 5 4 2).conj (edge 0 5 3)))) : Formula 4)

def Hit (f A i x : M) : Prop :=
  ∃ a p, E a A ∧ OrderedPairSpec E p a i ∧ EdgeSpec E f p x

theorem realize_hit {n : ℕ} (v : Fin n → M) (f A i x : Fin n) :
    Realize E v (hit f A i x) ↔ Hit E (v f) (v A) (v i) (v x) := by
  simp [hit, Hit, Realize, realize_orderedPair, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

def firstHit {n : ℕ} (f A i x : Fin n) : Formula n :=
  rename ![f, A, i, x] ((hit 0 1 2 3).conj
    (.all ((Formula.mem 4 2).imp (hit 0 1 4 3).neg)) : Formula 4)

def FirstHit (f A i x : M) : Prop := Hit E f A i x ∧ ∀ j, E j i → ¬ Hit E f A j x

theorem realize_firstHit {n : ℕ} (v : Fin n → M) (f A i x : Fin n) :
    Realize E v (firstHit f A i x) ↔ FirstHit E (v f) (v A) (v i) (v x) := by
  simp [firstHit, FirstHit, Realize, realize_hit, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

def sliceSet {n : ℕ} (f A X i T : Fin n) : Formula n :=
  rename ![f, A, X, i, T] (.all ((Formula.mem 5 4).iff
    ((Formula.mem 5 2).conj (firstHit 0 1 3 5))) : Formula 5)

theorem realize_sliceSet {n : ℕ} (v : Fin n → M) (f A X i T : Fin n) :
    Realize E v (sliceSet f A X i T) ↔
      ∀ x, E x (v T) ↔ E x (v X) ∧ FirstHit E (v f) (v A) (v i) x := by
  simp [sliceSet, Realize, realize_firstHit, Function.comp_def, Fin.snoc,
    Fin.castPred, Fin.castLT]
  constructor
  · intro h x
    exact ⟨(h x).1, fun ⟨inX, least⟩ => (h x).2 inX least⟩
  · intro h x
    exact ⟨(h x).mp, fun inX least => (h x).mpr ⟨inX, least⟩⟩

theorem exists_slice (model : Models E ZF) (f A X i : M) :
    ∃ T, ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x := by
  let φ : Formula 4 := firstHit 0 1 2 3
  obtain ⟨T, spec⟩ := (SetLanguage.realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![f, A, i] X
  exact ⟨T, fun x => (spec x).trans (and_congr_right fun _ =>
    realize_firstHit E (Fin.snoc ![f, A, i] x) 0 1 2 3)⟩

/-- Replacement forms the family of first-appearance slices as an internal graph. -/
theorem exists_sliceFamily (model : Models E ZF) (f A X eta : M) :
    ∃ G, Realize E ![G, eta] (functionOn 0 1) ∧ ∀ i T,
      EdgeSpec E G i T ↔ E i eta ∧ (∀ x, E x T ↔ E x X ∧ FirstHit E f A i x) := by
  let φ : Formula 5 := sliceSet 0 1 2 3 4
  have spec (i T : M) : Realize E (Fin.snoc (Fin.snoc ![f, A, X] i) T) φ ↔
      ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x :=
    realize_sliceSet E (Fin.snoc (Fin.snoc ![f, A, X] i) T) 0 1 2 3 4
  obtain ⟨G, function, graph⟩ := exists_functionGraph E model φ ![f, A, X] eta (by
    intro i _
    obtain ⟨T, hT⟩ := exists_slice E model f A X i
    refine ⟨T, (spec i T).mpr hT, fun S hS => ?_⟩
    exact model_extensionality E model fun x => (((spec i S).mp hS) x).trans (hT x).symm)
  exact ⟨G, function, fun i T => (realize_edge E ![G, i, T] 0 1 2).symm.trans
    ((graph i T).trans (and_congr_right fun _ => spec i T))⟩

/-- Each element is hit at a unique least internal index. -/
theorem existsUnique_firstHit (model : Models E ZF) {f A X eta C x : M}
    (hOrd : Realize E ![eta] (ordinal 0))
    (hCart : Realize E ![C, A, eta] (cartesian 0 1 2))
    (hSurj : Realize E ![f, C, X] (surjection 0 1 2)) (hx : E x X) :
    ∃! i, E i eta ∧ FirstHit E f A i x := by
  let φ : Formula 4 := hit 0 1 3 2
  obtain ⟨B, hB⟩ := (SetLanguage.realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![f, A, x] eta
  have spec (i : M) : E i B ↔ E i eta ∧ Hit E f A i x :=
    (hB i).trans (and_congr_right fun _ => realize_hit E (Fin.snoc ![f, A, x] i) 0 1 3 2)
  have surj := (realize_surjection E ![f, C, X] 0 1 2).mp hSurj
  obtain ⟨p, hp, edge⟩ := surj.2 x hx
  obtain ⟨a, i, ha, hi, hPair⟩ := ((realize_cartesian E ![C, A, eta] 0 1 2).mp hCart p).mp hp
  obtain ⟨m, hm, hmin⟩ := (realize_membershipWellFounded E ![eta] 0).mp hOrd.2.2 B
    (fun j hj => ((spec j).mp hj).1) ⟨i, (spec i).mpr ⟨hi, a, p, ha, hPair, edge⟩⟩
  have hm' := (spec m).mp hm
  refine ⟨m, ⟨hm'.1, hm'.2, ?_⟩, ?_⟩
  · intro j hj hitJ
    have hTrans : Realize E ![eta] (transitiveSet 0) := hOrd.1
    have trans : ∀ s t, E s eta → E t s → E t eta := by
      unfold transitiveSet at hTrans
      rw [realize_rename] at hTrans
      exact hTrans
    exact hmin j ((spec j).mpr ⟨trans m j hm'.1 hj, hitJ⟩) hj
  · intro j hj
    rcases ordinal_comparable E ![eta] 0 hOrd hj.1 hm'.1 with eq | lt | gt
    · exact eq
    · exact (hmin j ((spec j).mpr ⟨hj.1, hj.2.1⟩) lt).elim
    · exact (hj.2.2 m gt hm'.2).elim

/-- Read the presentation at `i` and redirect values outside `T` to `t ∈ T`. -/
def redirect : Formula 6 :=
  .ex (.ex ((orderedPair 6 4 1).conj ((edge 0 6 7).conj
    (((Formula.mem 7 2).conj (Formula.equal 5 7)).disj
      ((Formula.mem 7 2).neg.conj (Formula.equal 5 3))))))

theorem realize_redirect (f i T t a y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, i, T, t] a) y) redirect ↔
      ∃ p z, OrderedPairSpec E p a i ∧ EdgeSpec E f p z ∧
        ((E z T ∧ y = z) ∨ (¬ E z T ∧ y = t)) := by
  simp [redirect, Realize, realize_orderedPair, realize_edge, Fin.snoc, Fin.castPred, Fin.castLT]

/-- A nonempty first-appearance slice is an internal surjective image of `A`. -/
theorem exists_surjectionToSlice (model : Models E ZF) {f A X eta C i T t : M}
    (hCart : Realize E ![C, A, eta] (cartesian 0 1 2))
    (hSurj : Realize E ![f, C, X] (surjection 0 1 2))
    (hi : E i eta) (hT : ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x) (ht : E t T) :
    ∃ g, Realize E ![g, A, T] (surjection 0 1 2) := by
  classical
  have cart := (realize_cartesian E ![C, A, eta] 0 1 2).mp hCart
  have maps := (realize_surjection E ![f, C, X] 0 1 2).mp hSurj |>.1
  have function := (realize_mapsTo E ![f, C, X] 0 1 2).mp maps |>.1
  have rawTotal (a : M) (ha : E a A) :
      ∃! z, ∃ p, OrderedPairSpec E p a i ∧ EdgeSpec E f p z := by
    obtain ⟨p, hp⟩ := orderedPair_exists E model a i
    have hpC := (cart p).mpr ⟨a, i, ha, hi, hp⟩
    obtain ⟨z, hz, unique⟩ := ((realize_functionOn E ![f, C] 0 1).mp function).2 p hpC
    refine ⟨z, ⟨p, hp, hz⟩, ?_⟩
    rintro w ⟨q, hq, hw⟩
    exact unique w (orderedPair_unique E model hq hp ▸ hw)
  have selected (a : M) (ha : E a A) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, i, T, t] a) y) redirect := by
    obtain ⟨z, ⟨p, hp, edge⟩, unique⟩ := rawTotal a ha
    refine ⟨if E z T then z else t, (realize_redirect E f i T t a _).mpr ⟨p, z, hp, edge, ?_⟩, ?_⟩
    · by_cases hz : E z T
      · exact .inl ⟨hz, by simp [hz]⟩
      · exact .inr ⟨hz, by simp [hz]⟩
    · intro y hy
      obtain ⟨q, w, hq, edge', hMem⟩ := (realize_redirect E f i T t a y).mp hy
      have eq := unique w ⟨q, hq, edge'⟩
      subst w
      exact hMem.elim (fun h => h.2.trans (by simp [h.1])) (fun h => h.2.trans (by simp [h.1]))
  obtain ⟨g, graph, follows⟩ := exists_functionGraph E model redirect ![f, i, T, t] A selected
  have edge (a y : M) := realize_edge E ![g, a, y] 0 1 2
  refine ⟨g, (realize_surjection E ![g, A, T] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · refine (realize_mapsTo E ![g, A, T] 0 1 2).mpr ⟨graph, fun a y _ hy => ?_⟩
    obtain ⟨_, _, _, _, hMem⟩ := (realize_redirect E f i T t a y).mp ((follows a y).mp ((edge a y).mpr hy)).2
    exact hMem.elim (fun h => h.2.symm ▸ h.1) (fun h => h.2.symm ▸ ht)
  · intro y hy
    obtain ⟨a, p, ha, hp, hyEdge⟩ := ((hT y).mp hy).2.1
    exact ⟨a, ha, (edge a y).mp ((follows a y).mpr ⟨ha,
      (realize_redirect E f i T t a y).mpr ⟨p, y, hp, hyEdge, .inl ⟨hy, rfl⟩⟩⟩)⟩

/-- Renaming the free variables of an internal surjection keeps its realization. -/
theorem surjection_normalize {n : ℕ} (v : Fin n → M) (f a b : Fin n) :
    Realize E v (surjection f a b) ↔ Realize E ![v f, v a, v b] (surjection 0 1 2) := by
  simp only [surjection, realize_rename]
  have environment : v ∘ ![f, a, b] = ![v f, v a, v b] ∘ ![0, 1, 2] := by
    funext j
    fin_cases j <;> rfl
  rw [environment]

theorem injection_normalize {n : ℕ} (v : Fin n → M) (f a b : Fin n) :
    Realize E v (injection f a b) ↔ Realize E ![v f, v a, v b] (injection 0 1 2) := by
  simp only [injection, realize_rename]
  have environment : v ∘ ![f, a, b] = ![v f, v a, v b] ∘ ![0, 1, 2] := by
    funext j
    fin_cases j <;> rfl
  rw [environment]

theorem wellorderable_normalize {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (wellorderable a) ↔ Realize E ![v a] (wellorderable 0) := by
  simp only [wellorderable, realize_rename]
  have environment : v ∘ ![a] = ![v a] ∘ ![0] := by
    funext j
    fin_cases j
    rfl
  rw [environment]

theorem realize_homogeneousImages (A : M) :
    Realize E ![A] homogeneousImages ↔ ∀ T g,
      Realize E ![g, A, T] (surjection 0 1 2) → ¬ Realize E ![T] (wellorderable 0) →
      ∃ b, Realize E ![b, A, T] (surjection 0 1 2) ∧
        Realize E ![b, A, T] (injection 0 1 2) := by
  simp only [homogeneousImages, Realize]
  apply forall_congr'
  intro T
  apply forall_congr'
  intro g
  simp only [surjection_normalize E (Fin.snoc (Fin.snoc ![A] T) g) 2 0 1,
    wellorderable_normalize E (Fin.snoc (Fin.snoc ![A] T) g) 1]
  have equiv (b : M) := surjection_normalize E (Fin.snoc (Fin.snoc (Fin.snoc ![A] T) g) b) 3 0 1
  have equiv' (b : M) := injection_normalize E (Fin.snoc (Fin.snoc (Fin.snoc ![A] T) g) b) 3 0 1
  simp only [equiv, equiv', and_imp]
  rfl

/-- Each non-well-orderable nonempty first-appearance slice admits an internal
bijection with the generator, using its single-slice surjection. -/
theorem exists_bijectionToSlice (model : Models E ZF) {f A X eta C i T t : M}
    (hImages : Realize E ![A] homogeneousImages)
    (hCart : Realize E ![C, A, eta] (cartesian 0 1 2))
    (hSurj : Realize E ![f, C, X] (surjection 0 1 2))
    (hi : E i eta) (hT : ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x) (ht : E t T)
    (hNotWO : ¬ Realize E ![T] (wellorderable 0)) :
    ∃ b, Realize E ![b, A, T] (surjection 0 1 2) ∧
      Realize E ![b, A, T] (injection 0 1 2) := by
  obtain ⟨g, h⟩ := exists_surjectionToSlice E model hCart hSurj hi hT ht
  exact (realize_homogeneousImages E A).mp hImages T g h hNotWO

end OAI.PartitionConsistency.InternalSlices

end

/- InternalGraphOperations · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Composition of internal graph maps

These operations build first-order definable graphs by Replacement. The input
and output graphs are sets in the model, including when the model is not
well-founded externally.
-/

namespace OAI.PartitionConsistency.InternalGraphOperations

open Formula SetLanguage InternalGraphs InternalSlices

variable {M : Type*} (E : M → M → Prop)

theorem realize_injection {n : ℕ} (v : Fin n → M) (f a b : Fin n) :
    Realize E v (injection f a b) ↔
      Realize E ![v f, v a, v b] (mapsTo 0 1 2) ∧
      ∀ x y z, E x (v a) → E y (v a) →
        EdgeSpec E (v f) x z → EdgeSpec E (v f) y z → x = y := by
  simp [injection, Realize, realize_mapsTo, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT, and_imp]

def composition : Formula 4 := .ex ((edge 0 2 4).conj (edge 1 4 3))

theorem realize_composition (f g x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, g] x) y) composition ↔
      ∃ z, EdgeSpec E f x z ∧ EdgeSpec E g z y := by
  simp [composition, Realize, realize_edge]

/-- Compose two actual internal function graphs. -/
theorem exists_composition (model : Models E ZF) {f g a b c : M}
    (hf : Realize E ![f, a, b] (mapsTo 0 1 2))
    (hg : Realize E ![g, b, c] (mapsTo 0 1 2)) :
    ∃ h, Realize E ![h, a, c] (mapsTo 0 1 2) ∧
      ∀ x y, EdgeSpec E h x y ↔ E x a ∧ ∃ z, EdgeSpec E f x z ∧ EdgeSpec E g z y := by
  have mapF := (realize_mapsTo E ![f, a, b] 0 1 2).mp hf
  have mapG := (realize_mapsTo E ![g, b, c] 0 1 2).mp hg
  have functionF := ((realize_functionOn E ![f, a] 0 1).mp mapF.1).2
  have functionG := ((realize_functionOn E ![g, b] 0 1).mp mapG.1).2
  have total (x : M) (hx : E x a) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, g] x) y) composition := by
    obtain ⟨z, hz, uniqueZ⟩ := functionF x hx
    obtain ⟨y, hy, uniqueY⟩ := functionG z (mapF.2 x z hx hz)
    refine ⟨y, (realize_composition E f g x y).mpr ⟨z, hz, hy⟩, ?_⟩
    intro y' h'
    obtain ⟨z', hz', hy'⟩ := (realize_composition E f g x y').mp h'
    exact uniqueY y' (uniqueZ z' hz' ▸ hy')
  obtain ⟨h, hh, hEdge⟩ := exists_functionGraph E model composition ![f, g] a total
  have edgeSpec (x y : M) : EdgeSpec E h x y ↔ E x a ∧ ∃ z, EdgeSpec E f x z ∧ EdgeSpec E g z y :=
    (realize_edge E ![h, x, y] 0 1 2).symm.trans
      ((hEdge x y).trans (and_congr_right fun _ => realize_composition E f g x y))
  refine ⟨h, (realize_mapsTo E ![h, a, c] 0 1 2).mpr ⟨hh, ?_⟩, edgeSpec⟩
  intro x y hx hy
  obtain ⟨_, z, hF, hG⟩ := (edgeSpec x y).mp hy
  exact mapG.2 z y (mapF.2 x z hx hF) hG

theorem exists_composition_injection (model : Models E ZF) {f g a b c : M}
    (hf : Realize E ![f, a, b] (injection 0 1 2))
    (hg : Realize E ![g, b, c] (injection 0 1 2)) :
    ∃ h, Realize E ![h, a, c] (injection 0 1 2) := by
  have injF := (realize_injection E ![f, a, b] 0 1 2).mp hf
  have injG := (realize_injection E ![g, b, c] 0 1 2).mp hg
  have mapF := (realize_mapsTo E ![f, a, b] 0 1 2).mp injF.1
  obtain ⟨h, hh, edge⟩ := exists_composition E model injF.1 injG.1
  refine ⟨h, (realize_injection E ![h, a, c] 0 1 2).mpr ⟨hh, ?_⟩⟩
  intro x y w hx hy hxw hyw
  obtain ⟨_, u, hxu, huw⟩ := (edge x w).mp hxw
  obtain ⟨_, v, hyv, hvw⟩ := (edge y w).mp hyw
  have same := injG.2 u v w (mapF.2 x u hx hxu) (mapF.2 y v hy hyv) huw hvw
  exact injF.2 x y u hx hy hxu (same.symm ▸ hyv)

theorem exists_composition_surjection (model : Models E ZF) {f g a b c : M}
    (hf : Realize E ![f, a, b] (surjection 0 1 2))
    (hg : Realize E ![g, b, c] (surjection 0 1 2)) :
    ∃ h, Realize E ![h, a, c] (surjection 0 1 2) := by
  have surF := (realize_surjection E ![f, a, b] 0 1 2).mp hf
  have surG := (realize_surjection E ![g, b, c] 0 1 2).mp hg
  obtain ⟨h, hh, edge⟩ := exists_composition E model surF.1 surG.1
  refine ⟨h, (realize_surjection E ![h, a, c] 0 1 2).mpr ⟨hh, fun y hy => ?_⟩⟩
  obtain ⟨z, hz, hzy⟩ := surG.2 y hy
  obtain ⟨x, hx, hxz⟩ := surF.2 z hz
  exact ⟨x, hx, (edge x y).mpr ⟨hx, z, hxz, hzy⟩⟩

/-- Invert an internal bijection by collecting its reversed edges. -/
theorem exists_inverse_bijection (model : Models E ZF) {f a b : M}
    (hf : Realize E ![f, a, b] (injection 0 1 2))
    (hs : Realize E ![f, a, b] (surjection 0 1 2)) :
    ∃ g, Realize E ![g, b, a] (injection 0 1 2) ∧ Realize E ![g, b, a] (surjection 0 1 2) ∧
      ∀ y x, EdgeSpec E g y x ↔ E y b ∧ E x a ∧ EdgeSpec E f x y := by
  let φ : Formula 4 := (Formula.mem 3 1).conj (edge 0 3 2)
  have spec (y x : M) : Realize E (Fin.snoc (Fin.snoc ![f, a] y) x) φ ↔ E x a ∧ EdgeSpec E f x y := by
    simp [φ, Realize, realize_edge, Fin.snoc, Fin.castLT]
  have injF := (realize_injection E ![f, a, b] 0 1 2).mp hf
  have surF := (realize_surjection E ![f, a, b] 0 1 2).mp hs
  have mapF := (realize_mapsTo E ![f, a, b] 0 1 2).mp injF.1
  have functionF := ((realize_functionOn E ![f, a] 0 1).mp mapF.1).2
  obtain ⟨g, hg, edge⟩ := exists_functionGraph E model φ ![f, a] b (by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := surF.2 y hy
    refine ⟨x, (spec y x).mpr ⟨hx, hxy⟩, fun x' h' => ?_⟩
    obtain ⟨hx', hxy'⟩ := (spec y x').mp h'
    exact injF.2 x' x y hx' hx hxy' hxy)
  have edgeSpec (y x : M) : EdgeSpec E g y x ↔ E y b ∧ E x a ∧ EdgeSpec E f x y :=
    (realize_edge E ![g, y, x] 0 1 2).symm.trans ((edge y x).trans (and_congr_right fun _ => spec y x))
  have maps : Realize E ![g, b, a] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![g, b, a] 0 1 2).mpr ⟨hg, fun y x _ h => ((edgeSpec y x).mp h).2.1⟩
  refine ⟨g, (realize_injection E ![g, b, a] 0 1 2).mpr ⟨maps, ?_⟩,
    (realize_surjection E ![g, b, a] 0 1 2).mpr ⟨maps, ?_⟩, edgeSpec⟩
  · intro y z x _ _ hy hz
    obtain ⟨expected, _, unique⟩ := functionF x ((edgeSpec y x).mp hy).2.1
    exact (unique y ((edgeSpec y x).mp hy).2.2).trans (unique z ((edgeSpec z x).mp hz).2.2).symm
  · intro x hx
    obtain ⟨y, hy, _⟩ := functionF x hx
    have h := mapF.2 x y hx hy
    exact ⟨y, h, (edgeSpec y x).mpr ⟨h, hx, hy⟩⟩

/-- An inclusion of internal sets has its identity-on-elements injection graph. -/
theorem exists_inclusion_injection (model : Models E ZF) {a b : M}
    (sub : ∀ x, E x a → E x b) : ∃ f, Realize E ![f, a, b] (injection 0 1 2) := by
  let φ : Formula 2 := Formula.equal 0 1
  have spec (x y : M) : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) φ ↔ x = y := by
    rfl
  obtain ⟨f, hf, hEdges⟩ := exists_functionGraph E model φ Fin.elim0 a (by
    intro x _
    exact ⟨x, (spec x x).mpr rfl, fun y hy => ((spec x y).mp hy).symm⟩)
  have edgeSpec (x y : M) : EdgeSpec E f x y ↔ E x a ∧ x = y :=
    (realize_edge E ![f, x, y] 0 1 2).symm.trans ((hEdges x y).trans (and_congr_right fun _ => spec x y))
  refine ⟨f, (realize_injection E ![f, a, b] 0 1 2).mpr
    ⟨(realize_mapsTo E ![f, a, b] 0 1 2).mpr ⟨hf, fun x y hx hy => ?_⟩, ?_⟩⟩
  · exact ((edgeSpec x y).mp hy).2 ▸ sub x hx
  · intro x y z _ _ hX hY
    exact ((edgeSpec x z).mp hX).2.trans ((edgeSpec y z).mp hY).2.symm

/-- Replacement takes the image of any internal subset of a function's domain. -/
theorem exists_image (model : Models E ZF) {f a d : M}
    (hFunc : Realize E ![f, a] (functionOn 0 1)) (sub : ∀ x, E x d → E x a) :
    ∃ image, ∀ y, E y image ↔ ∃ x, E x d ∧ EdgeSpec E f x y := by
  let φ : Formula 3 := edge 0 1 2
  have spec (x y : M) : Realize E (Fin.snoc (Fin.snoc ![f] x) y) φ ↔ EdgeSpec E f x y :=
    realize_edge E (Fin.snoc (Fin.snoc ![f] x) y) 0 1 2
  have total := ((realize_functionOn E ![f, a] 0 1).mp hFunc).2
  obtain ⟨image, hImage⟩ := (SetLanguage.realize_replacement E φ).mp
    (model _ (IsZFAxiom.replacement φ)) ![f] d (by
      intro x hx
      obtain ⟨y, hy, unique⟩ := total x (sub x hx)
      exact ⟨y, (spec x y).mpr hy, fun z hz => unique z ((spec x z).mp hz)⟩)
  refine ⟨image, fun y => (hImage y).trans ?_⟩
  exact exists_congr fun x => and_congr_right fun _ => spec x y

/-- Restrict a function graph to an internal subset of its domain. -/
theorem exists_graphRestriction (model : Models E ZF) {f a d : M}
    (graph : Realize E ![f, a] (functionOn 0 1)) (sub : ∀ x, E x d → E x a) :
    ∃ g, Realize E ![g, d] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E g x y ↔ E x d ∧ EdgeSpec E f x y := by
  let φ : Formula 3 := edge 0 1 2
  have spec (x y : M) : Realize E (Fin.snoc (Fin.snoc ![f] x) y) φ ↔ EdgeSpec E f x y :=
    realize_edge E (Fin.snoc (Fin.snoc ![f] x) y) 0 1 2
  have total := ((realize_functionOn E ![f, a] 0 1).mp graph).2
  obtain ⟨g, hg, hG⟩ := exists_functionGraph E model φ ![f] d (by
    intro x hx
    obtain ⟨y, hy, unique⟩ := total x (sub x hx)
    exact ⟨y, (spec x y).mpr hy, fun z hz => unique z ((spec x z).mp hz)⟩)
  exact ⟨g, hg, fun x y => (realize_edge E ![g, x, y] 0 1 2).symm.trans
    ((hG x y).trans (and_congr_right fun _ => spec x y))⟩

theorem injection_of_codomain_subset {f a b c : M}
    (injective : Realize E ![f, a, b] (injection 0 1 2)) (sub : ∀ x, E x b → E x c) :
    Realize E ![f, a, c] (injection 0 1 2) := by
  have inj := (realize_injection E ![f, a, b] 0 1 2).mp injective
  have map := (realize_mapsTo E ![f, a, b] 0 1 2).mp inj.1
  exact (realize_injection E ![f, a, c] 0 1 2).mpr
    ⟨(realize_mapsTo E ![f, a, c] 0 1 2).mpr ⟨map.1, fun x y hx hy => sub y (map.2 x y hx hy)⟩, inj.2⟩

end OAI.PartitionConsistency.InternalGraphOperations

end

/- InternalOrdinalOrder · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Comparison of internal ordinals

All well-foundedness here refers to subsets in the model. This is the
comparison needed to minimize internal ordinal witnesses.
-/

namespace OAI.PartitionConsistency.InternalOrdinalOrder

open Formula SetLanguage InternalGraphs InternalSlices

variable {M : Type*} (E : M → M → Prop)

theorem ordinal_transitive {a : M} (h : Realize E ![a] (ordinal 0)) {x y : M}
    (hy : E y a) (hxy : E x y) : E x a := by
  have trans : Realize E ![a] (transitiveSet 0) := h.1
  unfold transitiveSet at trans
  rw [realize_rename] at trans
  exact trans y x hy hxy

/-- The first ordinal element outside an internal set. -/
theorem exists_minimal_difference (model : Models E ZF) {a b : M}
    (ordA : Realize E ![a] (ordinal 0)) (witness : ∃ x, E x a ∧ ¬ E x b) :
    ∃ m, E m a ∧ ¬ E m b ∧ ∀ x, E x m → E x b := by
  classical
  let φ : Formula 2 := (Formula.mem 1 0).neg
  obtain ⟨d, diff⟩ := (SetLanguage.realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![b] a
  have spec (m : M) : E m d ↔ E m a ∧ ¬ E m b := diff m
  have wf := (realize_membershipWellFounded E ![a] 0).mp ordA.2.2
  obtain ⟨u, hu⟩ := witness
  obtain ⟨m, hm, least⟩ := wf d (fun x hx => ((spec x).mp hx).1) ⟨u, (spec u).mpr hu⟩
  have hm' := (spec m).mp hm
  refine ⟨m, hm'.1, hm'.2, fun x hx => ?_⟩
  by_contra outside
  exact least x ((spec x).mpr ⟨ordinal_transitive E ordA hm'.1 hx, outside⟩) hx

theorem ordinal_subset_total (model : Models E ZF) {a b : M}
    (ordA : Realize E ![a] (ordinal 0)) (ordB : Realize E ![b] (ordinal 0)) :
    (∀ x, E x a → E x b) ∨ (∀ x, E x b → E x a) := by
  classical
  by_contra bothFail
  have failA : ¬ ∀ x, E x a → E x b := fun h => bothFail (.inl h)
  have failB : ¬ ∀ x, E x b → E x a := fun h => bothFail (.inr h)
  push Not at failA failB
  obtain ⟨u, huA, huB, smallU⟩ := exists_minimal_difference E model ordA failA
  obtain ⟨v, hvB, hvA, smallV⟩ := exists_minimal_difference E model ordB failB
  have inclusion {a b u v : M} (ordA : Realize E ![a] (ordinal 0))
      (ordB : Realize E ![b] (ordinal 0)) (huA : E u a) (hvB : E v b) (hvA : ¬ E v a)
      (smallU : ∀ x, E x u → E x b) : ∀ x, E x u → E x v := by
    intro x hx
    have hxA := ordinal_transitive E ordA huA hx
    rcases ordinal_comparable E ![b] 0 ordB (smallU x hx) hvB with eq | lt | gt
    · exact (hvA (eq ▸ hxA)).elim
    · exact lt
    · exact (hvA (ordinal_transitive E ordA hxA gt)).elim
  have uv : u = v := model_extensionality E model fun x =>
    ⟨inclusion ordA ordB huA hvB hvA smallU x, inclusion ordB ordA hvB huA huB smallV x⟩
  exact huB (uv.symm ▸ hvB)

theorem ordinal_eq_or_mem_of_subset (model : Models E ZF) {a b : M}
    (ordA : Realize E ![a] (ordinal 0)) (ordB : Realize E ![b] (ordinal 0))
    (sub : ∀ x, E x a → E x b) : a = b ∨ E a b := by
  classical
  by_cases contains : ∀ x, E x b → E x a
  · exact .inl (model_extensionality E model fun x => ⟨sub x, contains x⟩)
  · push Not at contains
    obtain ⟨m, hmB, hmA, least⟩ := exists_minimal_difference E model ordB contains
    have same : a = m := model_extensionality E model fun x => by
      refine ⟨fun hx => ?_, least x⟩
      rcases ordinal_comparable E ![b] 0 ordB (sub x hx) hmB with eq | lt | gt
      · exact (hmA (eq ▸ hx)).elim
      · exact lt
      · exact (hmA (ordinal_transitive E ordA hx gt)).elim
    exact .inr (same.symm ▸ hmB)

theorem ordinal_trichotomy (model : Models E ZF) {a b : M}
    (ordA : Realize E ![a] (ordinal 0)) (ordB : Realize E ![b] (ordinal 0)) :
    a = b ∨ E a b ∨ E b a := by
  rcases ordinal_subset_total E model ordA ordB with left | right
  · exact (ordinal_eq_or_mem_of_subset E model ordA ordB left).elim .inl (fun h => .inr (.inl h))
  · exact (ordinal_eq_or_mem_of_subset E model ordB ordA right).elim
      (fun eq => .inl eq.symm) (fun h => .inr (.inr h))

/-- A definable class of internal ordinals with any witness has a unique least
member. Only Separation below one witness and the model's ordinal order enter
the proof. -/
theorem existsUnique_leastOrdinal {n : ℕ} (model : Models E ZF)
    (p : Formula (n + 1)) (v : Fin n → M)
    (witness : ∃ a, Realize E ![a] (ordinal 0) ∧ Realize E (Fin.snoc v a) p) :
    ∃! a, Realize E ![a] (ordinal 0) ∧ Realize E (Fin.snoc v a) p ∧
      ∀ b, Realize E ![b] (ordinal 0) → Realize E (Fin.snoc v b) p → ¬ E b a := by
  classical
  obtain ⟨a, ordA, ha⟩ := witness
  let φ : Formula (n + 1) := (ordinal (Fin.last n)).conj p
  obtain ⟨D, hD⟩ := (SetLanguage.realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) v a
  have ord (x : M) : Realize E (Fin.snoc v x) (ordinal (Fin.last n)) ↔
      Realize E ![x] (ordinal 0) := by
    have env : Fin.snoc v x ∘ ![Fin.last n] = ![x] ∘ ![0] := by
      funext j
      fin_cases j
      change (Fin.snoc v x : Fin (n + 1) → M) (Fin.last n) = x
      simp only [Fin.snoc_last]
    simp only [ordinal, transitiveSet, membershipLinear, membershipWellFounded, Realize,
      realize_rename, env]
  have spec (x : M) : E x D ↔ E x a ∧ Realize E ![x] (ordinal 0) ∧ Realize E (Fin.snoc v x) p :=
    (hD x).trans (and_congr_right fun _ => and_congr_left fun _ => ord x)
  have least : ∃ m, Realize E ![m] (ordinal 0) ∧ Realize E (Fin.snoc v m) p ∧
      ∀ b, Realize E ![b] (ordinal 0) → Realize E (Fin.snoc v b) p → ¬ E b m := by
    by_cases has : ∃ x, E x D
    · obtain ⟨m, hm, minimal⟩ := (realize_membershipWellFounded E ![a] 0).mp ordA.2.2 D
        (fun x hx => ((spec x).mp hx).1) has
      obtain ⟨hmA, hmOrd, hmP⟩ := (spec m).mp hm
      refine ⟨m, hmOrd, hmP, fun b hb hp before => ?_⟩
      exact minimal b ((spec b).mpr ⟨ordinal_transitive E ordA hmA before, hb, hp⟩) before
    · exact ⟨a, ordA, ha, fun b hb hp before => has ⟨b, (spec b).mpr ⟨before, hb, hp⟩⟩⟩
  obtain ⟨m, hm, hP, minimal⟩ := least
  refine ⟨m, ⟨hm, hP, minimal⟩, fun b hb => ?_⟩
  rcases ordinal_trichotomy E model hb.1 hm with eq | lt | gt
  · exact eq
  · exact (minimal b hb.1 hb.2.1 lt).elim
  · exact (hb.2.2 m hm hP gt).elim

end OAI.PartitionConsistency.InternalOrdinalOrder

end

/- InternalSetOperations · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Bounded constructions in the internal set language

These constructions supply internal bounds for families of graphs. They apply
in arbitrary models of ZF, using the model's Union, Power Set and Separation.
-/

namespace OAI.PartitionConsistency.InternalSetOperations

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices

variable {M : Type*} (E : M → M → Prop)

theorem exists_union (model : Models E ZF) (a : M) :
    ∃ u, ∀ x, E x u ↔ ∃ y, E y a ∧ E x y := by
  have axiomTrue := model union IsZFAxiom.union
  have atA : Realize E (Fin.snoc Fin.elim0 a) (.ex (.all
    ((Formula.mem 2 1).iff (.ex ((Formula.mem 3 0).conj (Formula.mem 2 3)))))) := axiomTrue a
  obtain ⟨u, hu⟩ := atA
  exact ⟨u, fun x => ⟨(hu x).1, (hu x).2⟩⟩

theorem exists_powerSet (model : Models E ZF) (a : M) :
    ∃ p, ∀ x, E x p ↔ ∀ y, E y x → E y a := by
  have axiomTrue := model powerSet IsZFAxiom.powerSet
  have atA : Realize E (Fin.snoc Fin.elim0 a) (.ex (.all
    ((Formula.mem 2 1).iff (subset 2 0)))) := axiomTrue a
  obtain ⟨p, hp⟩ := atA
  exact ⟨p, fun x => Iff.trans ⟨(hp x).1, (hp x).2⟩ (realize_subset E _ 2 0)⟩

theorem exists_binaryUnion (model : Models E ZF) (a b : M) :
    ∃ u, ∀ x, E x u ↔ E x a ∨ E x b := by
  obtain ⟨pair, hp⟩ := unorderedPair_exists E model a b
  obtain ⟨u, hu⟩ := exists_union E model pair
  refine ⟨u, fun x => (hu x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, hx⟩
    rcases (hp y).mp hy with h | h
    · exact .inl (h ▸ hx)
    · exact .inr (h ▸ hx)
  · intro hx
    exact hx.elim (fun ha => ⟨a, (hp a).mpr (.inl rfl), ha⟩)
      (fun hb => ⟨b, (hp b).mpr (.inr rfl), hb⟩)

theorem exists_cartesian (model : Models E ZF) (a b : M) :
    ∃ c, Realize E ![c, a, b] (cartesian 0 1 2) := by
  obtain ⟨u, hu⟩ := exists_binaryUnion E model a b
  obtain ⟨p, hp⟩ := exists_powerSet E model u
  obtain ⟨q, hq⟩ := exists_powerSet E model p
  let φ : Formula 3 := productMember 0 1 2
  obtain ⟨c, hc⟩ := (SetLanguage.realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![a, b] q
  refine ⟨c, (realize_cartesian E ![c, a, b] 0 1 2).mpr fun z => ?_⟩
  have specification := realize_productMember E (Fin.snoc ![a, b] z) 0 1 2
  refine ⟨fun hz => specification.mp ((hc z).mp hz).2, ?_⟩
  intro pair
  refine (hc z).mpr ⟨?_, specification.mpr pair⟩
  obtain ⟨x, y, hx, hy, s, d, hs, hd, hz⟩ := pair
  have xs := (hu x).mpr (.inl hx)
  have ys := (hu y).mpr (.inr hy)
  have sing : E s p := (hp s).mpr fun t ht => ((hs t).mp ht).elim (· ▸ xs) (· ▸ xs)
  have doub : E d p := (hp d).mpr fun t ht => ((hd t).mp ht).elim (· ▸ xs) (· ▸ ys)
  exact (hq z).mpr fun t ht => ((hz t).mp ht).elim (· ▸ sing) (· ▸ doub)

/-- Every function from `A` into a subset of `X` belongs to the internal
powerset of `A × X`, independently of the size of its codomain. -/
theorem graph_mem_cartesianPowerSet {f A T X C P : M}
    (hMaps : Realize E ![f, A, T] (mapsTo 0 1 2))
    (hSub : ∀ x, E x T → E x X)
    (hCart : Realize E ![C, A, X] (cartesian 0 1 2))
    (hPower : ∀ z, E z P ↔ ∀ v, E v z → E v C) : E f P := by
  have maps := (realize_mapsTo E ![f, A, T] 0 1 2).mp hMaps
  have form := (realize_functionOn E ![f, A] 0 1).mp maps.1
  have elements := (realize_cartesian E ![C, A, X] 0 1 2).mp hCart
  refine (hPower f).mpr fun p hp => ?_
  obtain ⟨a, ha, z, hPair⟩ := form.1 p hp
  exact (elements p).mpr ⟨a, z, ha, hSub z (maps.2 a z ha ⟨p, hp, hPair⟩), hPair⟩

end OAI.PartitionConsistency.InternalSetOperations

end

/- InternalOrdinalBounds · Frederico Cançado, CC BY 4.0. -/
section

/-!
# An internal ordinal bound for a set of internal ordinals

The union is transitive by the transitivity of its members, linearly ordered
by comparison of internal ordinals, and internally well-founded by Foundation.
-/

namespace OAI.PartitionConsistency.InternalOrdinalBounds

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalOrdinalOrder InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

theorem realize_transitiveSet {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (transitiveSet a) ↔ ∀ x y, E x (v a) → E y x → E y (v a) := by
  unfold transitiveSet
  rw [realize_rename]
  rfl

theorem realize_membershipLinear {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (membershipLinear a) ↔
      (∀ x, E x (v a) → ¬ E x x) ∧
      (∀ x y z, E x (v a) → E y (v a) → E z (v a) → E x y → E y z → E x z) ∧
      (∀ x y, E x (v a) → E y (v a) → x = y ∨ E x y ∨ E y x) := by
  simp only [membershipLinear, Realize, realize_rename, and_imp]
  rfl

theorem foundation_minimal (model : Models E ZF) {a : M} (has : ∃ x, E x a) :
    ∃ m, E m a ∧ ∀ w, E w a → ¬ E w m := by
  have φ := model foundation IsZFAxiom.foundation
  have one := φ a
  obtain ⟨m, hm, least⟩ := one ((realize_nonempty E (Fin.snoc Fin.elim0 a) 0).mpr has)
  exact ⟨m, hm, fun w hw hwm => least w hwm hw⟩

theorem ordinal_of_transitive_linear (model : Models E ZF) {x : M}
    (trans : Realize E ![x] (transitiveSet 0)) (linear : Realize E ![x] (membershipLinear 0)) :
    Realize E ![x] (ordinal 0) :=
  ⟨trans, linear, (realize_membershipWellFounded E ![x] 0).mpr fun _ _ has => foundation_minimal E model has⟩

theorem ordinal_of_mem (model : Models E ZF) {a x : M}
    (ordinalA : Realize E ![a] (ordinal 0)) (hx : E x a) :
    Realize E ![x] (ordinal 0) := by
  have linear := (realize_membershipLinear E ![a] 0).mp ordinalA.2.1
  have memA (y : M) (hy : E y x) := ordinal_transitive E ordinalA hx hy
  apply ordinal_of_transitive_linear E model
  · refine (realize_transitiveSet E ![x] 0).mpr fun y z hy hz => ?_
    exact linear.2.1 z y x (ordinal_transitive E ordinalA (memA y hy) hz) (memA y hy) hx hz hy
  · exact (realize_membershipLinear E ![x] 0).mpr
      ⟨fun y hy => linear.1 y (memA y hy),
        fun y z w hy hz hw => linear.2.1 y z w (memA y hy) (memA z hz) (memA w hw),
        fun y z hy hz => linear.2.2 y z (memA y hy) (memA z hz)⟩

/-- The union of a model set of ordinals is an ordinal containing every
element of every ordinal in the family. -/
theorem exists_ordinalBound (model : Models E ZF) {family : M}
    (allOrdinal : ∀ a, E a family → Realize E ![a] (ordinal 0)) :
    ∃ bound, Realize E ![bound] (ordinal 0) ∧
      (∀ x, E x bound ↔ ∃ a, E a family ∧ E x a) := by
  obtain ⟨u, hU⟩ := exists_union E model family
  have each (x : M) (hx : E x u) : Realize E ![x] (ordinal 0) := by
    obtain ⟨a, ha, hxa⟩ := (hU x).mp hx
    exact ordinal_of_mem E model (allOrdinal a ha) hxa
  refine ⟨u, ordinal_of_transitive_linear E model ?_ ?_, hU⟩
  · refine (realize_transitiveSet E ![u] 0).mpr fun x y hx hy => ?_
    obtain ⟨a, ha, hxa⟩ := (hU x).mp hx
    exact (hU y).mpr ⟨a, ha, ordinal_transitive E (allOrdinal a ha) hxa hy⟩
  · refine (realize_membershipLinear E ![u] 0).mpr ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, hxa⟩ := (hU x).mp hx
      exact ((realize_membershipLinear E ![a] 0).mp (allOrdinal a ha).2.1).1 x hxa
    · intro x y z _ _ hz hxy hyz
      exact ordinal_transitive E (each z hz) hyz hxy
    · intro x y hx hy
      exact ordinal_trichotomy E model (each x hx) (each y hy)

end OAI.PartitionConsistency.InternalOrdinalBounds

end

/- InternalFiniteSets · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Adjoining one element to an internal finite set

The proof extends the original enumeration by one new edge at the internal
successor of its domain. It works for lengths in the model's own omega.
-/

namespace OAI.PartitionConsistency.InternalFiniteSets

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalOrdinalBounds InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

theorem exists_adjoin (model : Models E ZF) (a x : M) :
    ∃ b, ∀ y, E y b ↔ E y a ∨ y = x := by
  obtain ⟨single, hsingle⟩ := unorderedPair_exists E model x x
  obtain ⟨b, hb⟩ := exists_binaryUnion E model a single
  exact ⟨b, fun y => by rw [hb y, hsingle y, or_self]⟩

theorem mem_irrefl (model : Models E ZF) (x : M) : ¬ E x x := by
  intro hx
  obtain ⟨s, hs⟩ := unorderedPair_exists E model x x
  have hxs := (hs x).mpr (.inl rfl)
  obtain ⟨m, hm, hmin⟩ := foundation_minimal E model ⟨x, hxs⟩
  have eq := ((hs m).mp hm).elim id id
  exact hmin x hxs (eq.symm ▸ hx)

theorem ordinal_successor (model : Models E ZF) {a b : M}
    (ha : Realize E ![a] (ordinal 0)) (successor : SuccessorSpec E b a) :
    Realize E ![b] (ordinal 0) := by
  have transA := (realize_transitiveSet E ![a] 0).mp ha.1
  have linearA := (realize_membershipLinear E ![a] 0).mp ha.2.1
  apply ordinal_of_transitive_linear E model
  · refine (realize_transitiveSet E ![b] 0).mpr fun x y hb hy => (successor y).mpr (.inl ?_)
    exact ((successor x).mp hb).elim (fun hx => transA x y hx hy) (fun eq => eq ▸ hy)
  · refine (realize_membershipLinear E ![b] 0).mpr ⟨fun x _ => mem_irrefl E model x, ?_, ?_⟩
    · intro x y z _ _ hz hxy hyz
      rcases (successor z).mp hz with old | newest
      · have hy := transA z y old hyz
        exact linearA.2.1 x y z (transA y x hy hxy) hy old hxy hyz
      · subst z
        exact transA y x hyz hxy
    · intro x y hx hy
      rcases (successor x).mp hx with oldX | newX <;> rcases (successor y).mp hy with oldY | newY
      · exact linearA.2.2 x y oldX oldY
      · exact .inr (.inl (newY.symm ▸ oldX))
      · exact .inr (.inr (newX.symm ▸ oldY))
      · exact .inl (newX.trans newY.symm)

/-- An internal set of ordinals is contained in an ordinal. -/
theorem exists_ordinalCover (model : Models E ZF) {s : M}
    (members : ∀ x, E x s → Realize E ![x] (ordinal 0)) :
    ∃ a, Realize E ![a] (ordinal 0) ∧ ∀ x, E x s → E x a := by
  obtain ⟨u, hU, bound⟩ := exists_ordinalBound E model members
  obtain ⟨a, hA⟩ := exists_adjoin E model u u
  refine ⟨a, ordinal_successor E model hU hA, fun x hx => ?_⟩
  have sub (y : M) (hy : E y x) := (bound y).mpr ⟨x, hx, hy⟩
  rcases InternalOrdinalOrder.ordinal_eq_or_mem_of_subset E model (members x hx) hU sub with eq | lt
  · exact (hA x).mpr (.inr eq)
  · exact (hA x).mpr (.inl lt)

def addedEdge : Formula 5 :=
  ((Formula.equal 3 1).conj (Formula.equal 4 2)).disj
    ((Formula.equal 3 1).neg.conj (edge 0 3 4))

theorem realize_addedEdge (f a b x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, a, b] x) y) addedEdge ↔
      (x = a ∧ y = b) ∨ (x ≠ a ∧ EdgeSpec E f x y) := by
  simp only [addedEdge, Realize, realize_edge]
  rfl

/-- Extend an internal graph by prescribing a value at one fresh argument. -/
theorem exists_extendedGraph (model : Models E ZF) {f d d' a b : M}
    (hf : Realize E ![f, d] (functionOn 0 1)) (ha : ¬ E a d)
    (adjoin : ∀ x, E x d' ↔ E x d ∨ x = a) :
    ∃ g, Realize E ![g, d'] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E g x y ↔ (x = a ∧ y = b) ∨ (E x d ∧ EdgeSpec E f x y) := by
  classical
  have single := ((realize_functionOn E ![f, d] 0 1).mp hf).2
  have total (x : M) (hx : E x d') :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, a, b] x) y) addedEdge := by
    by_cases same : x = a
    · exact ⟨b, (realize_addedEdge E f a b x b).mpr (.inl ⟨same, rfl⟩), fun y hy =>
        ((realize_addedEdge E f a b x y).mp hy).elim And.right (fun h => (h.1 same).elim)⟩
    · have old := ((adjoin x).mp hx).resolve_right same
      obtain ⟨y, hy, hyUnique⟩ := single x old
      refine ⟨y, (realize_addedEdge E f a b x y).mpr (.inr ⟨same, hy⟩), fun z hz => ?_⟩
      exact ((realize_addedEdge E f a b x z).mp hz).elim (fun h => (same h.1).elim)
        (fun h => hyUnique z h.2)
  obtain ⟨g, hg, hEdges⟩ := exists_functionGraph E model addedEdge ![f, a, b] d' total
  refine ⟨g, hg, fun x y => ?_⟩
  have meaning : Realize E ![g, x, y] (edge 0 1 2) ↔ EdgeSpec E g x y :=
    realize_edge E ![g, x, y] 0 1 2
  rw [← meaning, hEdges, realize_addedEdge E f a b x y, adjoin x]
  constructor
  · rintro ⟨hx, fresh | old⟩
    · exact .inl fresh
    · exact .inr ⟨hx.resolve_right old.1, old.2⟩
  · rintro (fresh | old)
    · exact ⟨.inr fresh.1, .inl fresh⟩
    · exact ⟨.inl old.1, .inr ⟨fun eq => ha (eq ▸ old.1), old.2⟩⟩

theorem realize_finiteFormula (a : M) : Realize E ![a] finiteFormula ↔
    ∃ w, Realize E ![w] (omega 0) ∧ ∃ n, E n w ∧ ∃ f,
      Realize E ![f, n, a] (injection 0 1 2) ∧ Realize E ![f, n, a] (surjection 0 1 2) := by
  change (∃ w, Realize E (Fin.snoc ![a] w) (omega 1) ∧ ∃ n, E n w ∧ ∃ f,
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc ![a] w) n) f) (injection 3 2 0) ∧
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc ![a] w) n) f) (surjection 3 2 0)) ↔ _
  apply exists_congr
  intro w
  refine and_congr ((realize_omega E _ 1).trans (realize_omega E ![w] 0).symm) ?_
  apply exists_congr
  intro n
  refine and_congr Iff.rfl ?_
  apply exists_congr
  intro f
  exact and_congr (injection_normalize E _ 3 2 0) (surjection_normalize E _ 3 2 0)

theorem adjoin_is_finite (model : Models E ZF) {s t b : M}
    (hs : Realize E ![s] finiteFormula) (hb : ¬ E b s)
    (add : ∀ y, E y t ↔ E y s ∨ y = b) : Realize E ![t] finiteFormula := by
  obtain ⟨w, hw, n, hn, f, hi, hs⟩ := (realize_finiteFormula E s).mp hs
  obtain ⟨n', hn', addN⟩ := ((realize_omega E ![w] 0).mp hw).1.2 n hn
  have iffInj := (realize_injection E ![f, n, s] 0 1 2).mp hi
  have iffSurj := (realize_surjection E ![f, n, s] 0 1 2).mp hs
  have maps := (realize_mapsTo E ![f, n, s] 0 1 2).mp iffInj.1
  obtain ⟨g, hg, edges⟩ := exists_extendedGraph E model maps.1 (mem_irrefl E model n) addN
  have function : Realize E ![g, n', t] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![g, n', t] 0 1 2).mpr ⟨hg, fun x y _ h => ?_⟩
    rcases (edges x y).mp h with h | h
    · exact (add y).mpr (.inr h.2)
    · exact (add y).mpr (.inl (maps.2 x y h.1 h.2))
  refine (realize_finiteFormula E t).mpr ⟨w, hw, n', hn', g, ?_, ?_⟩
  · refine (realize_injection E ![g, n', t] 0 1 2).mpr ⟨function, fun x y z _ _ hx hy => ?_⟩
    rcases (edges x z).mp hx with hX | hX <;> rcases (edges y z).mp hy with hY | hY
    · exact hX.1.trans hY.1.symm
    · exact (hb (hX.2 ▸ maps.2 y z hY.1 hY.2)).elim
    · exact (hb (hY.2 ▸ maps.2 x z hX.1 hX.2)).elim
    · exact iffInj.2 x y z hX.1 hY.1 hX.2 hY.2
  · refine (realize_surjection E ![g, n', t] 0 1 2).mpr ⟨function, fun y hy => ?_⟩
    rcases (add y).mp hy with old | new
    · obtain ⟨x, hx, val⟩ := iffSurj.2 y old
      exact ⟨x, (addN x).mpr (.inl hx), (edges x y).mpr (.inr ⟨hx, val⟩)⟩
    · exact ⟨n, (addN n).mpr (.inr rfl), (edges n y).mpr (.inl ⟨rfl, new⟩)⟩

end OAI.PartitionConsistency.InternalFiniteSets

end

/- InternalOmegaInduction · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Induction over the omega of an arbitrary model of ZF

Separation forms the internal subset satisfying a first-order formula. A
base case and a successor step make it inductive, so least inductiveness
puts every internal natural number in the subset.
-/

namespace OAI.PartitionConsistency.InternalOmegaInduction

open Formula SetLanguage InternalAntichains

variable {M : Type*} (E : M → M → Prop)

/-- Induction over the internal omega, with any first-order formula and internal parameters. -/
theorem omega_induction {n : ℕ} (model : Models E ZF) {w : M} (hOmega : Realize E ![w] (omega 0))
    (p : Formula (n + 1)) (v : Fin n → M)
    (base : ∀ z, E z w → EmptySpec E z → Realize E (Fin.snoc v z) p)
    (step : ∀ i j, E i w → E j w → SuccessorSpec E j i →
      Realize E (Fin.snoc v i) p → Realize E (Fin.snoc v j) p) :
    ∀ i, E i w → Realize E (Fin.snoc v i) p := by
  obtain ⟨good, hGood⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) v w
  obtain ⟨hInd, hLeast⟩ := (realize_omega E ![w] 0).mp hOmega
  have goodInductive : InductiveSpec E good := by
    constructor
    · obtain ⟨z, hz, hzEmpty⟩ := hInd.1
      exact ⟨z, (hGood z).mpr ⟨hz, base z hz hzEmpty⟩, hzEmpty⟩
    · intro i hi
      obtain ⟨inOmega, hiP⟩ := (hGood i).mp hi
      obtain ⟨j, hj, successor⟩ := hInd.2 i inOmega
      exact ⟨j, (hGood j).mpr ⟨hj, step i j inOmega hj successor hiP⟩, successor⟩
  exact fun i hi => ((hGood i).mp (hLeast good goodInductive i hi)).2

/-- The indicated number is zero or the successor of another member of `w`. -/
def zeroOrSuccessor {n : ℕ} (w number : Fin n) : Formula n :=
  rename ![w, number] ((empty 1).disj (.ex ((Formula.mem 2 0).conj (successor 1 2))) : Formula 2)

theorem realize_zeroOrSuccessor {n : ℕ} (v : Fin n → M) (w number : Fin n) :
    Realize E v (zeroOrSuccessor w number) ↔
      EmptySpec E (v number) ∨ ∃ before, E before (v w) ∧ SuccessorSpec E (v number) before := by
  simp [zeroOrSuccessor, Realize, realize_empty, realize_successor, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- Every internal natural number is zero or has an internal natural predecessor. -/
theorem omega_zero_or_successor (model : Models E ZF) {w number : M}
    (hOmega : Realize E ![w] (omega 0)) (hNumber : E number w) :
    EmptySpec E number ∨ ∃ before, E before w ∧ SuccessorSpec E number before := by
  let p : Formula 2 := zeroOrSuccessor 0 1
  have atNumber (i : M) : Realize E (Fin.snoc ![w] i) p ↔
      EmptySpec E i ∨ ∃ before, E before w ∧ SuccessorSpec E i before :=
    realize_zeroOrSuccessor E (Fin.snoc ![w] i) 0 1
  refine (atNumber number).mp (omega_induction E model hOmega p ![w] ?_ ?_ number hNumber)
  · exact fun i _ emptyI => (atNumber i).mpr (.inl emptyI)
  · exact fun i j hi _ succJ _ => (atNumber j).mpr (.inr ⟨i, hi, succJ⟩)

end OAI.PartitionConsistency.InternalOmegaInduction

end

/- InternalFiniteChoice · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Choice from finite definable families in models of ZF

Selection on a successor of a model natural number extends selection on the
predecessor by one edge. Internal omega induction proves the bounded first-order
selection assertion for every internal finite length.
-/

namespace OAI.PartitionConsistency.InternalFiniteChoice

open Formula SetLanguage InternalGraphs InternalAntichains InternalFiniteSets InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

def finiteSelectClaim {n : ℕ} (p : Formula (n + 2)) : Formula (n + 2) :=
  let dom : Fin (n + 3) := (Fin.last (n + 1)).castSucc
  let i : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let x : Fin (n + 4) := Fin.last (n + 3)
  let bound : Fin (n + 4) := (Fin.last n).castSucc.castSucc.castSucc
  let offered : Formula (n + 2) := .all ((Formula.mem (Fin.last (n + 2)) dom).imp
    (.ex ((Formula.mem x bound).conj (relation p (fun j => j.castSucc.castSucc.castSucc.castSucc) i x))))
  let dom' : Fin (n + 5) := dom.castSucc.castSucc
  let f' : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let i' : Fin (n + 5) := (Fin.last (n + 3)).castSucc
  let x' : Fin (n + 5) := Fin.last (n + 4)
  let picked : Formula (n + 2) := .ex ((functionOn (Fin.last (n + 2)) dom).conj
    (.all (.all ((Formula.mem i' dom').imp ((edge f' i' x').imp
      ((Formula.mem x' bound.castSucc).conj
        (relation p (fun j => j.castSucc.castSucc.castSucc.castSucc.castSucc) i' x')))))))
  offered.imp picked

theorem realize_finiteSelectClaim {n : ℕ} (p : Formula (n + 2)) (v : Fin n → M) (bound d : M) :
    Realize E (Fin.snoc (Fin.snoc v bound) d) (finiteSelectClaim p) ↔
      (∀ i, E i d → ∃ x, E x bound ∧ Realize E (Fin.snoc (Fin.snoc v i) x) p) →
      ∃ f, Realize E ![f, d] (functionOn 0 1) ∧
        ∀ i x, E i d → EdgeSpec E f i x → E x bound ∧ Realize E (Fin.snoc (Fin.snoc v i) x) p := by
  have offered (i x : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v bound) d) i) x ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j
    simp
  have picked (f i x : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v bound) d) f) i) x ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j
    simp
  simp only [finiteSelectClaim, Realize, realize_relation, realize_functionOn, realize_edge,
    Fin.snoc_castSucc, Fin.snoc_last, offered, picked]
  rfl

theorem exists_bounded_finiteChoiceGraph {n : ℕ} (model : Models E ZF) {w d bound : M}
    (hW : Realize E ![w] (omega 0)) (hd : E d w) (p : Formula (n + 2)) (v : Fin n → M)
    (candidates : ∀ i, E i d → ∃ y, E y bound ∧ Realize E (Fin.snoc (Fin.snoc v i) y) p) :
    ∃ f, Realize E ![f, d] (functionOn 0 1) ∧
      ∀ i x, E i d → EdgeSpec E f i x → E x bound ∧ Realize E (Fin.snoc (Fin.snoc v i) x) p := by
  apply (realize_finiteSelectClaim E p v bound d).mp _ candidates
  apply omega_induction E model hW (finiteSelectClaim p) (Fin.snoc v bound) _ _ d hd
  · intro z _ hz
    apply (realize_finiteSelectClaim E p v bound z).mpr
    intro _
    exact ⟨z, (realize_functionOn E ![z, z] 0 1).mpr
      ⟨fun i hi => (hz i hi).elim, fun i hi => (hz i hi).elim⟩, fun i _ hi => (hz i hi).elim⟩
  · intro i j _ _ succ ih
    apply (realize_finiteSelectClaim E p v bound j).mpr
    intro c
    obtain ⟨f, hf, selects⟩ := (realize_finiteSelectClaim E p v bound i).mp ih
      (fun x hx => c x ((succ x).mpr (.inl hx)))
    obtain ⟨y, hy⟩ := c i ((succ i).mpr (.inr rfl))
    obtain ⟨g, hg, edges⟩ := exists_extendedGraph E model hf (mem_irrefl E model i) succ
    refine ⟨g, hg, fun x b _ hb => ?_⟩
    rcases (edges x b).mp hb with ⟨rfl, rfl⟩ | ⟨hx, old⟩
    · exact hy
    · exact selects x b hx old

end OAI.PartitionConsistency.InternalFiniteChoice

end

/- InternalFinitePreimages · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Finite preimage samples inside models of ZF

A finite target subset has an internal enumeration by a member of omega.
Finite choice selects a preimage at each index. Distinct enumerated target
values give distinct chosen preimages, so the image of that selection is finite.
-/

namespace OAI.PartitionConsistency.InternalFinitePreimages

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalFiniteSets InternalOmegaInduction InternalFiniteChoice
open InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)

theorem empty_is_ordinal (model : Models E ZF) {x : M} (h : EmptySpec E x) :
    Realize E ![x] (ordinal 0) := by
  apply ordinal_of_transitive_linear E model
  · exact (realize_transitiveSet E ![x] 0).mpr fun y _ hy _ => (h y hy).elim
  · exact (realize_membershipLinear E ![x] 0).mpr
      ⟨fun y hy => (h y hy).elim, fun y _ _ hy => (h y hy).elim, fun y _ hy => (h y hy).elim⟩

theorem ordinal_of_omega_mem (model : Models E ZF) {w n : M}
    (hw : Realize E ![w] (omega 0)) (hn : E n w) : Realize E ![n] (ordinal 0) := by
  have env (x : M) : (Fin.snoc Fin.elim0 x : Fin 1 → M) = ![x] := by
    funext i
    fin_cases i
    rfl
  rw [← env n]
  apply omega_induction E model hw (ordinal 0) Fin.elim0 _ _ n hn
  · intro z _ hz
    rw [env]
    exact empty_is_ordinal E model hz
  · intro i j _ _ succ ih
    rw [env] at ih ⊢
    exact ordinal_successor E model ih succ

def preimageOfIndex : Formula 4 := .ex ((edge 0 2 4).conj (edge 1 3 4))

theorem realize_preimageOfIndex (enumeration f i x : M) :
    Realize E (Fin.snoc (Fin.snoc ![enumeration, f] i) x) preimageOfIndex ↔
      ∃ y, EdgeSpec E enumeration i y ∧ EdgeSpec E f x y := by
  simp [preimageOfIndex, Realize, realize_edge]

/-- A finite subset of the codomain of an internal surjection has a finite
sample of preimages. -/
theorem exists_finitePreimageSample (model : Models E ZF)
    {f a b r : M} (hf : Realize E ![f, a, b] (surjection 0 1 2))
    (hSub : ∀ y, E y r → E y b) (finite : Realize E ![r] finiteFormula) :
    ∃ sample, (∀ x, E x sample → E x a) ∧ Realize E ![sample] finiteFormula ∧
      ∀ y, E y r → ∃ x, E x sample ∧ EdgeSpec E f x y := by
  obtain ⟨w, hw, n, hn, enumeration, enumInj, enumSurj⟩ := (realize_finiteFormula E r).mp finite
  have ontoF := (realize_surjection E ![f, a, b] 0 1 2).mp hf
  have mapF := (realize_mapsTo E ![f, a, b] 0 1 2).mp ontoF.1
  have applyF := ((realize_functionOn E ![f, a] 0 1).mp mapF.1).2
  have injEnum := (realize_injection E ![enumeration, n, r] 0 1 2).mp enumInj
  have ontoEnum := (realize_surjection E ![enumeration, n, r] 0 1 2).mp enumSurj
  have mapEnum := (realize_mapsTo E ![enumeration, n, r] 0 1 2).mp ontoEnum.1
  have applyEnum := ((realize_functionOn E ![enumeration, n] 0 1).mp mapEnum.1).2
  obtain ⟨g, graph, selected⟩ := exists_bounded_finiteChoiceGraph E model hw hn
    preimageOfIndex ![enumeration, f] (by
      intro i hi
      obtain ⟨y, value, _⟩ := applyEnum i hi
      obtain ⟨x, hx, original⟩ := ontoF.2 y (hSub y (mapEnum.2 i y hi value))
      exact ⟨x, hx, (realize_preimageOfIndex E enumeration f i x).mpr ⟨y, value, original⟩⟩)
  have applyG := ((realize_functionOn E ![g, n] 0 1).mp graph).2
  have selection (i x : M) (hi : E i n) (edge : EdgeSpec E g i x) :
      E x a ∧ ∃ y, EdgeSpec E enumeration i y ∧ EdgeSpec E f x y := by
    have picked := selected i x hi edge
    exact ⟨picked.1, (realize_preimageOfIndex E enumeration f i x).mp picked.2⟩
  obtain ⟨sample, range⟩ := exists_image E model graph (fun _ h => h)
  have into : Realize E ![g, n, sample] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![g, n, sample] 0 1 2).mpr ⟨graph, fun i x hi hx => (range x).mpr ⟨i, hi, hx⟩⟩
  refine ⟨sample, ?_, (realize_finiteFormula E sample).mpr ⟨w, hw, n, hn, g, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi, edge⟩ := (range x).mp hx
    exact (selection i x hi edge).1
  · refine (realize_injection E ![g, n, sample] 0 1 2).mpr ⟨into, fun i j x hi hj ei ej => ?_⟩
    obtain ⟨hx, y, iY, xY⟩ := selection i x hi ei
    obtain ⟨_, z, jZ, xZ⟩ := selection j x hj ej
    obtain ⟨o, _, unique⟩ := applyF x hx
    have same := (unique z xZ).trans (unique y xY).symm
    exact injEnum.2 i j y hi hj iY (same ▸ jZ)
  · exact (realize_surjection E ![g, n, sample] 0 1 2).mpr ⟨into, fun x => (range x).mp⟩
  · intro y hy
    obtain ⟨i, hi, iY⟩ := ontoEnum.2 y hy
    obtain ⟨x, edge, _⟩ := applyG i hi
    obtain ⟨_, z, iZ, xZ⟩ := selection i x hi edge
    obtain ⟨o, _, unique⟩ := applyEnum i hi
    have same := (unique z iZ).trans (unique y iY).symm
    exact ⟨x, (range x).mpr ⟨i, hi, edge⟩, same ▸ xZ⟩

end OAI.PartitionConsistency.InternalFinitePreimages

end

/- InternalOmegaBounds · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Bounds for finite internal families of natural numbers

The model's omega is an ordinal, and an internal map into omega from any of
its members has bounded image. The bound follows by induction on the model's
natural-number domain, even when that domain is externally nonstandard.
-/

namespace OAI.PartitionConsistency.InternalOmegaBounds

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalFiniteSets InternalOmegaInduction InternalFinitePreimages
open InternalOrdinalOrder InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)

theorem omega_is_ordinal (model : Models E ZF) {w : M} (hW : Realize E ![w] (omega 0)) :
    Realize E ![w] (ordinal 0) := by
  have subsetOfOmega (x : M) (hx : E x w) : ∀ y, E y x → E y w := by
    let φ : Formula 2 := subset 1 0
    have meaning (t : M) : Realize E (Fin.snoc ![w] t) φ ↔ ∀ y, E y t → E y w :=
      realize_subset E (Fin.snoc ![w] t) 1 0
    refine (meaning x).mp (omega_induction E model hW φ ![w] ?_ ?_ x hx)
    · exact fun z _ hz => (meaning z).mpr fun y hy => (hz y hy).elim
    · intro i j hi _ succ ih
      exact (meaning j).mpr fun y hy => ((succ y).mp hy).elim ((meaning i).mp ih y) (fun eq => eq.symm ▸ hi)
  refine ordinal_of_transitive_linear E model ((realize_transitiveSet E ![w] 0).mpr
    fun x y hx hy => subsetOfOmega x hx y hy) ?_
  exact (realize_membershipLinear E ![w] 0).mpr
    ⟨fun x _ => mem_irrefl E model x,
      fun x y z _ _ hz hxy hyz => ordinal_transitive E (ordinal_of_omega_mem E model hW hz) hyz hxy,
      fun x y hx hy => ordinal_trichotomy E model (ordinal_of_omega_mem E model hW hx)
        (ordinal_of_omega_mem E model hW hy)⟩

def boundedMaps : Formula 2 := .all ((mapsTo 2 1 0).imp
  (.ex ((Formula.mem 3 0).conj (.all ((Formula.mem 4 1).imp
    (.all ((edge 2 4 5).imp (Formula.mem 5 3))))))))

theorem realize_boundedMaps (w n : M) : Realize E (Fin.snoc ![w] n) boundedMaps ↔
    ∀ f, Realize E ![f, n, w] (mapsTo 0 1 2) →
      ∃ j, E j w ∧ ∀ i x, E i n → EdgeSpec E f i x → E x j := by
  simp only [boundedMaps, Realize, realize_edge]
  apply forall_congr'
  intro f
  refine imp_congr ((realize_mapsTo E _ 2 1 0).trans (realize_mapsTo E ![f, n, w] 0 1 2).symm) ?_
  constructor <;> intro h <;> obtain ⟨j, hj, bounds⟩ := h <;> exact ⟨j, hj, fun i x hi edge => bounds i hi x edge⟩

theorem exists_bound_for_omegaMap (model : Models E ZF) {w n f : M}
    (hW : Realize E ![w] (omega 0)) (hn : E n w) (hf : Realize E ![f, n, w] (mapsTo 0 1 2)) :
    ∃ j, E j w ∧ ∀ i x, E i n → EdgeSpec E f i x → E x j := by
  have hInd := ((realize_omega E ![w] 0).mp hW).1
  have hOrdinal := omega_is_ordinal E model hW
  have claim := omega_induction E model hW boundedMaps ![w] (by
    intro z hz empty
    exact (realize_boundedMaps E w z).mpr fun _ _ => ⟨z, hz, fun i _ hi => (empty i hi).elim⟩) (by
    intro i j hi _ succ ih
    apply (realize_boundedMaps E w j).mpr
    intro g maps
    have hg := (realize_mapsTo E ![g, j, w] 0 1 2).mp maps
    obtain ⟨smaller, graph, edges⟩ := exists_graphRestriction E model hg.1
      (fun x hx => (succ x).mpr (.inl hx))
    have hmaps : Realize E ![smaller, i, w] (mapsTo 0 1 2) :=
      (realize_mapsTo E ![smaller, i, w] 0 1 2).mpr ⟨graph, fun x y hx h =>
        hg.2 x y ((succ x).mpr (.inl hx)) ((edges x y).mp h).2⟩
    obtain ⟨k, hk, bounds⟩ := (realize_boundedMaps E w i).mp ih smaller hmaps
    have hiJ := (succ i).mpr (.inr rfl)
    obtain ⟨y, val, single⟩ := ((realize_functionOn E ![g, j] 0 1).mp hg.1).2 i hiJ
    have hy := hg.2 i y hiJ val
    have common : ∃ a, E a w ∧ E y a ∧ E k a := by
      rcases ordinal_comparable E ![w] 0 hOrdinal hy hk with eq | lt | gt
      · obtain ⟨a, ha, h⟩ := hInd.2 k hk
        exact ⟨a, ha, (h y).mpr (.inr eq), (h k).mpr (.inr rfl)⟩
      · obtain ⟨a, ha, h⟩ := hInd.2 k hk
        exact ⟨a, ha, (h y).mpr (.inl lt), (h k).mpr (.inr rfl)⟩
      · obtain ⟨a, ha, h⟩ := hInd.2 y hy
        exact ⟨a, ha, (h y).mpr (.inr rfl), (h k).mpr (.inl gt)⟩
    obtain ⟨a, ha, hya, hka⟩ := common
    refine ⟨a, ha, fun x z hx edge => ?_⟩
    rcases (succ x).mp hx with old | latest
    · exact ordinal_transitive E (ordinal_of_omega_mem E model hW ha) hka
        (bounds x z old ((edges x z).mpr ⟨old, edge⟩))
    · subst x
      exact (single z edge).symm ▸ hya)
  exact (realize_boundedMaps E w n).mp (claim n hn) f hf

end OAI.PartitionConsistency.InternalOmegaBounds

end

/- InternalWordCodes · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Word codes inside an arbitrary model of ZF

An internal word is a Kuratowski pair of its length and a set function from
that length into the alphabet. The internal set of finite words uses the
model's own omega. This construction does not enumerate its lengths by
external Lean naturals and works for externally ill-founded models as well.
-/

namespace OAI.PartitionConsistency.InternalWordCodes

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- `z` codes a word over `alphabet` whose length belongs to `lengths`. -/
def wordCode {n : ℕ} (lengths alphabet z : Fin n) : Formula n :=
  rename ![lengths, alphabet, z] (.ex (.ex ((Formula.mem 3 0).conj
    ((mapsTo 4 3 1).conj (orderedPair 2 3 4)))) : Formula 3)

theorem realize_wordCode {n : ℕ} (v : Fin n → M) (lengths alphabet code : Fin n) :
    Realize E v (wordCode lengths alphabet code) ↔
      ∃ k, E k (v lengths) ∧ ∃ f, Realize E ![f, k, v alphabet] (mapsTo 0 1 2) ∧
        OrderedPairSpec E (v code) k f := by
  simp [wordCode, Realize, realize_mapsTo, realize_orderedPair, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- Every internal alphabet admits a set of all word codes of any prescribed internal lengths. -/
theorem exists_wordCodes (model : Models E ZF) (lengths alphabet : M) :
    ∃ words, ∀ z, E z words ↔ Realize E ![lengths, alphabet, z] (wordCode 0 1 2) := by
  obtain ⟨indices, hIndices⟩ := exists_union E model lengths
  obtain ⟨pairs, hPairs⟩ := exists_cartesian E model indices alphabet
  obtain ⟨graphs, hGraphs⟩ := exists_powerSet E model pairs
  obtain ⟨bound, hBound⟩ := exists_cartesian E model lengths graphs
  let φ : Formula 3 := wordCode 0 1 2
  let v : Fin 2 → M := ![lengths, alphabet]
  obtain ⟨words, hWords⟩ := (realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) v bound
  refine ⟨words, fun z => ?_⟩
  have env : Fin.snoc v z = ![lengths, alphabet, z] := by
    funext i
    fin_cases i <;> rfl
  have spec : E z words ↔ E z bound ∧ Realize E ![lengths, alphabet, z] (wordCode 0 1 2) := by
    simpa only [env, φ] using hWords z
  refine spec.trans ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  obtain ⟨n, hn, f, hf, hCode⟩ := (realize_wordCode E ![lengths, alphabet, z] 0 1 2).mp hz
  have form := (realize_mapsTo E ![f, n, alphabet] 0 1 2).mp hf
  have graph := ((realize_functionOn E ![f, n] 0 1).mp form.1).1
  have fBound : E f graphs := (hGraphs f).mpr fun pair hPair => by
    obtain ⟨i, hi, a, hOrdered⟩ := graph pair hPair
    have inIndices := (hIndices i).mpr ⟨n, hn, hi⟩
    have inAlphabet := form.2 i a hi ⟨pair, hPair, hOrdered⟩
    exact ((realize_cartesian E ![pairs, indices, alphabet] 0 1 2).mp hPairs pair).mpr
      ⟨i, a, inIndices, inAlphabet, hOrdered⟩
  exact ((realize_cartesian E ![bound, lengths, graphs] 0 1 2).mp hBound z).mpr
    ⟨n, f, hn, fBound, hCode⟩

/-- In every model of ZF, all words with internally finite length form an internal set. -/
theorem exists_finiteWordCodes (model : Models E ZF) (alphabet : M) :
    ∃ n words, Realize E ![n] (omega 0) ∧
      ∀ z, E z words ↔ Realize E ![n, alphabet, z] (wordCode 0 1 2) := by
  obtain ⟨n, hInd, hLeast⟩ := exists_omega E model
  obtain ⟨words, hWords⟩ := exists_wordCodes E model n alphabet
  exact ⟨n, words, (realize_omega E ![n] 0).mpr ⟨hInd, hLeast⟩, hWords⟩

/-- The internal set `words` contains exactly the indicated word codes. -/
def wordCodesSet {n : ℕ} (words lengths alphabet : Fin n) : Formula n :=
  rename ![words, lengths, alphabet] (.all ((Formula.mem 3 0).iff (wordCode 1 2 3)) : Formula 3)

/-- Every alphabet has a set of all words with internal natural-number lengths. -/
def finiteWordsExist : Sentence :=
  .all (.ex ((omega 1).conj (.ex (wordCodesSet 2 1 0))))

theorem realize_wordCodesSet {n : ℕ} (v : Fin n → M) (words lengths alphabet : Fin n) :
    Realize E v (wordCodesSet words lengths alphabet) ↔
      ∀ z, E z (v words) ↔ Realize E ![v lengths, v alphabet, z] (wordCode 0 1 2) := by
  rw [wordCodesSet, realize_rename]
  have env : v ∘ ![words, lengths, alphabet] = ![v words, v lengths, v alphabet] := by
    funext i
    fin_cases i <;> rfl
  rw [env]
  change (∀ z, (E z (v words) → Realize E (Fin.snoc ![v words, v lengths, v alphabet] z) (wordCode 1 2 3)) ∧
    (Realize E (Fin.snoc ![v words, v lengths, v alphabet] z) (wordCode 1 2 3) → E z (v words))) ↔ _
  have atZ (z : M) : Realize E (Fin.snoc ![v words, v lengths, v alphabet] z) (wordCode 1 2 3) ↔
      Realize E ![v lengths, v alphabet, z] (wordCode 0 1 2) := by
    rw [realize_wordCode, realize_wordCode]
    rfl
  simp only [atZ, iff_def]

/-- The existence of the entire finite-word set is true in every ZF model. -/
theorem realize_finiteWordsExist (model : Models E ZF) : Realize E Fin.elim0 finiteWordsExist := by
  intro alphabet
  obtain ⟨n, words, hOmega, hWords⟩ := exists_finiteWordCodes E model alphabet
  refine ⟨n, ?_, words, ?_⟩
  · exact (realize_omega E _ 1).mpr ((realize_omega E ![n] 0).mp hOmega)
  · exact (realize_wordCodesSet E _ 2 1 0).mpr hWords

/-- Countable-model completeness turns the arbitrary-model result into a finite ZF deduction. -/
theorem derives_finiteWordsExist : ∃ n, Derives (ZF.at n) (rename Fin.elim0 finiteWordsExist) := by
  classical
  let T : Theory := insert finiteWordsExist.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model finiteWordsExist.neg (Set.mem_insert _ _) (realize_finiteWordsExist member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalWordCodes

end

/- InternalWordOperations · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Appending a letter in an arbitrary ZF model

An internal finite word is represented by a set graph on a member of the
model's omega. Appending a letter gives a graph on the internal successor.
The old positions are unchanged and the new last position holds the letter.
-/

namespace OAI.PartitionConsistency.InternalWordOperations

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalFiniteSets InternalWordCodes

variable {M : Type*} (E : M → M → Prop)

/-- Internal successors are determined uniquely by their membership prescription. -/
theorem successor_unique (model : Models E ZF) {n k l : M}
    (hk : SuccessorSpec E k n) (hl : SuccessorSpec E l n) : k = l :=
  model_extensionality E model fun z => (hk z).trans (hl z).symm

/-- An edge of the appended graph at an old position, or its new final position. -/
def appendEdge {n : ℕ} (old length letter i a : Fin n) : Formula n :=
  ((Formula.mem i length).conj (edge old i a)).disj
    ((Formula.equal i length).conj (Formula.equal a letter))

theorem realize_appendEdge {n : ℕ} (v : Fin n → M) (old length letter i a : Fin n) :
    Realize E v (appendEdge old length letter i a) ↔
      (E (v i) (v length) ∧ EdgeSpec E (v old) (v i) (v a)) ∨ (v i = v length ∧ v a = v letter) := by
  simp only [appendEdge, Realize, realize_edge]

/-- Exact matching of edges determines an internal function graph. -/
theorem functionGraph_ext (model : Models E ZF) {f g length : M}
    (hf : Realize E ![f, length] (functionOn 0 1))
    (hg : Realize E ![g, length] (functionOn 0 1))
    (same : ∀ i a, EdgeSpec E f i a ↔ EdgeSpec E g i a) : f = g := by
  have inclusion {x y : M} (xGraph : Realize E ![x, length] (functionOn 0 1))
      (edgeSub : ∀ i a, EdgeSpec E x i a → EdgeSpec E y i a) : ∀ p, E p x → E p y := by
    intro p hp
    obtain ⟨i, _, a, hPair⟩ := ((realize_functionOn E ![x, length] 0 1).mp xGraph).1 p hp
    obtain ⟨q, hq, qPair⟩ := edgeSub i a ⟨p, hp, hPair⟩
    exact (orderedPair_unique E model qPair hPair) ▸ hq
  exact model_extensionality E model fun p =>
    ⟨inclusion hf (fun i a => (same i a).mp) p, inclusion hg (fun i a => (same i a).mpr) p⟩

/-- The internal extension of a word graph by a letter exists and is unique. -/
theorem existsUnique_appendGraph (model : Models E ZF) {f n k alphabet letter : M}
    (hNext : SuccessorSpec E k n) (hOld : Realize E ![f, n, alphabet] (mapsTo 0 1 2))
    (hLetter : E letter alphabet) :
    ∃! g, Realize E ![g, k, alphabet] (mapsTo 0 1 2) ∧
      ∀ i a, EdgeSpec E g i a ↔ (E i n ∧ EdgeSpec E f i a) ∨ (i = n ∧ a = letter) := by
  have maps := (realize_mapsTo E ![f, n, alphabet] 0 1 2).mp hOld
  obtain ⟨g, hGraph, hEdges⟩ := exists_extendedGraph E model (b := letter) maps.1 (mem_irrefl E model n) hNext
  have hSpec (i a : M) : EdgeSpec E g i a ↔
      (E i n ∧ EdgeSpec E f i a) ∨ (i = n ∧ a = letter) :=
    (hEdges i a).trans or_comm
  have hMaps : Realize E ![g, k, alphabet] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![g, k, alphabet] 0 1 2).mpr ⟨hGraph, fun i a _ h => ?_⟩
    rcases (hSpec i a).mp h with ⟨hi, he⟩ | ⟨_, rfl⟩
    · exact maps.2 i a hi he
    · exact hLetter
  refine ⟨g, ⟨hMaps, hSpec⟩, ?_⟩
  rintro other ⟨hOther, hOtherSpec⟩
  exact functionGraph_ext E model ((realize_mapsTo E ![other, k, alphabet] 0 1 2).mp hOther).1
    hGraph (fun i a => (hOtherSpec i a).trans (hSpec i a).symm)

/-- Appending a letter to any word code gives a code at the next internal length. -/
theorem append_wordCode (model : Models E ZF) {w alphabet code letter : M}
    (hOmega : Realize E ![w] (omega 0)) (hCode : Realize E ![w, alphabet, code] (wordCode 0 1 2))
    (hLetter : E letter alphabet) :
    ∃ n f k g appended, OrderedPairSpec E code n f ∧ E n w ∧
      Realize E ![f, n, alphabet] (mapsTo 0 1 2) ∧ SuccessorSpec E k n ∧ E k w ∧
      OrderedPairSpec E appended k g ∧ Realize E ![g, k, alphabet] (mapsTo 0 1 2) ∧
      Realize E ![w, alphabet, appended] (wordCode 0 1 2) ∧
      ∀ i a, EdgeSpec E g i a ↔ (E i n ∧ EdgeSpec E f i a) ∨ (i = n ∧ a = letter) := by
  obtain ⟨n, hn, f, hMaps, hPair⟩ := (realize_wordCode E ![w, alphabet, code] 0 1 2).mp hCode
  have hInd := ((realize_omega E ![w] 0).mp hOmega).1
  obtain ⟨k, hk, hNext⟩ := hInd.2 n hn
  obtain ⟨g, ⟨hNew, hEdges⟩, _⟩ := existsUnique_appendGraph E model hNext hMaps hLetter
  obtain ⟨appended, hAppended⟩ := orderedPair_exists E model k g
  exact ⟨n, f, k, g, appended, hPair, hn, hMaps, hNext, hk, hAppended, hNew,
    (realize_wordCode E ![w, alphabet, appended] 0 1 2).mpr ⟨k, hk, g, hNew, hAppended⟩, hEdges⟩

/-- `appended` is obtained from `old` by appending `letter`. Its graph has exactly the specified edges. -/
def wordAppend {n : ℕ} (old letter appended : Fin n) : Formula n :=
  let edges : Formula 7 := .all (.all ((edge 6 7 8).iff (appendEdge 4 3 1 7 8)))
  let body : Formula 7 := (orderedPair 0 3 4).conj ((successor 5 3).conj
    ((orderedPair 2 5 6).conj ((functionOn 6 5).conj edges)))
  rename ![old, letter, appended] (.ex (.ex (.ex (.ex body))) : Formula 3)

theorem realize_wordAppend {n : ℕ} (v : Fin n → M) (old letter appended : Fin n) :
    Realize E v (wordAppend old letter appended) ↔
      ∃ len f next g, OrderedPairSpec E (v old) len f ∧ SuccessorSpec E next len ∧
        OrderedPairSpec E (v appended) next g ∧ Realize E ![g, next] (functionOn 0 1) ∧
        ∀ i a, EdgeSpec E g i a ↔ (E i len ∧ EdgeSpec E f i a) ∨ (i = len ∧ a = v letter) := by
  simp [wordAppend, Realize, realize_orderedPair, realize_successor, realize_functionOn,
    realize_edge, realize_appendEdge, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, ← iff_def]

/-- Word append is a total single-valued first-order operation on internal word codes and letters. -/
theorem existsUnique_wordAppend (model : Models E ZF) {w alphabet code letter : M}
    (hOmega : Realize E ![w] (omega 0)) (hCode : Realize E ![w, alphabet, code] (wordCode 0 1 2))
    (hLetter : E letter alphabet) :
    ∃! appended, Realize E ![code, letter, appended] (wordAppend 0 1 2) := by
  obtain ⟨n, f, k, g, appended, hPair, _, _, hNext, _, hAppended, hNew, _, hEdges⟩ :=
    append_wordCode E model hOmega hCode hLetter
  have hGraph := ((realize_mapsTo E ![g, k, alphabet] 0 1 2).mp hNew).1
  refine ⟨appended, (realize_wordAppend E ![code, letter, appended] 0 1 2).mpr
    ⟨n, f, k, g, hPair, hNext, hAppended, hGraph, hEdges⟩, ?_⟩
  intro other hOther
  obtain ⟨n', f', k', g', hPair', hNext', hAppended', hGraph', hEdges'⟩ :=
    (realize_wordAppend E ![code, letter, other] 0 1 2).mp hOther
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hPair'
  obtain rfl := successor_unique E model hNext hNext'
  obtain rfl := functionGraph_ext E model hGraph hGraph' (fun i a => (hEdges i a).trans (hEdges' i a).symm)
  exact orderedPair_unique E model hAppended' hAppended

end OAI.PartitionConsistency.InternalWordOperations

end

/- InternalWordInduction · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Induction on internal finite words

Graph restriction removes the last position from a successor-length word.
The removed value and the restricted graph recover the original code under
the first-order append relation. Applying internal omega induction to the
formula that every word of a given length satisfies a property then gives
word induction in any membership structure satisfying ZF.
-/

namespace OAI.PartitionConsistency.InternalWordInduction

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalWordCodes InternalWordOperations InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

/-- Every edge of a function graph starts in its internal domain. -/
theorem edge_mem_domain {f domain i a : M} (graph : Realize E ![f, domain] (functionOn 0 1))
    (h : EdgeSpec E f i a) : E i domain := by
  obtain ⟨pair, inGraph, asPair⟩ := h
  obtain ⟨input, hInput, output, asGraphPair⟩ :=
    ((realize_functionOn E ![f, domain] 0 1).mp graph).1 pair inGraph
  exact (orderedPair_injective E asPair asGraphPair).1.symm ▸ hInput

/-- A successor-length word is the append of its restriction and its last letter. -/
theorem decompose_successor_word (model : Models E ZF) {alphabet code len next graph : M}
    (nextLength : SuccessorSpec E next len) (hCode : OrderedPairSpec E code next graph)
    (hMaps : Realize E ![graph, next, alphabet] (mapsTo 0 1 2)) :
    ∃ before initialGraph letter, OrderedPairSpec E before len initialGraph ∧
      Realize E ![initialGraph, len, alphabet] (mapsTo 0 1 2) ∧ E letter alphabet ∧
      Realize E ![before, letter, code] (wordAppend 0 1 2) := by
  have function := (realize_mapsTo E ![graph, next, alphabet] 0 1 2).mp hMaps
  have total := ((realize_functionOn E ![graph, next] 0 1).mp function.1).2
  have lastPosition : E len next := (nextLength len).mpr (.inr rfl)
  obtain ⟨letter, lastEdge, lastUnique⟩ := total len lastPosition
  have letterInAlphabet := function.2 len letter lastPosition lastEdge
  have includes (i : M) (hi : E i len) : E i next := (nextLength i).mpr (.inl hi)
  obtain ⟨initialGraph, hPrefix, hPrefixEdges⟩ := exists_graphRestriction E model function.1 includes
  have prefixMaps : Realize E ![initialGraph, len, alphabet] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![initialGraph, len, alphabet] 0 1 2).mpr ⟨hPrefix, fun i a hi h => ?_⟩
    exact function.2 i a (includes i hi) ((hPrefixEdges i a).mp h).2
  obtain ⟨before, hBefore⟩ := orderedPair_exists E model len initialGraph
  refine ⟨before, initialGraph, letter, hBefore, prefixMaps, letterInAlphabet,
    (realize_wordAppend E ![before, letter, code] 0 1 2).mpr
      ⟨len, initialGraph, next, graph, hBefore, nextLength, hCode, function.1, ?_⟩⟩
  intro i a
  constructor
  · intro edge
    rcases (nextLength i).mp (edge_mem_domain E function.1 edge) with before | last
    · exact .inl ⟨before, (hPrefixEdges i a).mpr ⟨before, edge⟩⟩
    · exact .inr ⟨last, lastUnique a (last ▸ edge)⟩
  · rintro (⟨_, oldEdge⟩ | ⟨rfl, rfl⟩)
    · exact ((hPrefixEdges i a).mp oldEdge).2
    · exact lastEdge

/-- Over a specified alphabet, every code of the indicated length satisfies `p`. -/
def allWordsOfLength {n : ℕ} (p : Formula (n + 1)) : Formula (n + 2) :=
  let alphabet : Fin (n + 4) := (Fin.last n).castSucc.castSucc.castSucc
  let len : Fin (n + 4) := (Fin.last (n + 1)).castSucc.castSucc
  let code : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let graph : Fin (n + 4) := Fin.last (n + 3)
  let isCode : Formula (n + 3) := .ex ((orderedPair code len graph).conj (mapsTo graph len alphabet))
  let property : Formula (n + 3) := rename
    (Fin.lastCases (Fin.last (n + 2)) (fun i => i.castSucc.castSucc.castSucc)) p
  .all (isCode.imp property)

theorem realize_allWordsOfLength {n : ℕ} (p : Formula (n + 1)) (params : Fin n → M) (alphabet len : M) :
    Realize E (Fin.snoc (Fin.snoc params alphabet) len) (allWordsOfLength p) ↔
      ∀ w, (∃ f, OrderedPairSpec E w len f ∧ Realize E ![f, len, alphabet] (mapsTo 0 1 2)) →
        Realize E (Fin.snoc params w) p := by
  have env (w : M) : Fin.snoc (Fin.snoc (Fin.snoc params alphabet) len) w ∘
      Fin.lastCases (Fin.last (n + 2)) (fun i : Fin n => i.castSucc.castSucc.castSucc) =
      Fin.snoc params w := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  simp only [allWordsOfLength, Formula.Realize, realize_orderedPair, realize_mapsTo,
    Fin.snoc_last, Fin.snoc_castSucc, realize_rename, env]
  rfl

/-- A first-order property holds of every internal finite word if it holds of empty words
and is preserved by appending any alphabet letter. -/
theorem word_induction {n : ℕ} (model : Models E ZF) {w alphabet : M}
    (hOmega : Realize E ![w] (omega 0)) (p : Formula (n + 1)) (params : Fin n → M)
    (base : ∀ len code f, E len w → EmptySpec E len → OrderedPairSpec E code len f →
      Realize E ![f, len, alphabet] (mapsTo 0 1 2) → Realize E (Fin.snoc params code) p)
    (step : ∀ before letter code, E letter alphabet →
      Realize E ![before, letter, code] (wordAppend 0 1 2) →
      Realize E (Fin.snoc params before) p → Realize E (Fin.snoc params code) p) :
    ∀ code, Realize E ![w, alphabet, code] (wordCode 0 1 2) → Realize E (Fin.snoc params code) p := by
  have allLengths := omega_induction E model hOmega (allWordsOfLength p) (Fin.snoc params alphabet) (by
    intro len lenIn lenEmpty
    apply (realize_allWordsOfLength E p params alphabet len).mpr
    rintro code ⟨f, pair, maps⟩
    exact base len code f lenIn lenEmpty pair maps) (by
    intro len next _ _ hNext hOld
    apply (realize_allWordsOfLength E p params alphabet next).mpr
    rintro code ⟨f, pair, maps⟩
    obtain ⟨before, initialGraph, letter, hBefore, hPrefix, hLetter, hAppend⟩ :=
      decompose_successor_word E model hNext pair maps
    exact step before letter code hLetter hAppend
      ((realize_allWordsOfLength E p params alphabet len).mp hOld before ⟨initialGraph, hBefore, hPrefix⟩))
  intro code hCode
  obtain ⟨len, hLen, f, hMaps, hPair⟩ := (realize_wordCode E ![w, alphabet, code] 0 1 2).mp hCode
  exact (realize_allWordsOfLength E p params alphabet len).mp (allLengths len hLen) code ⟨f, hPair, hMaps⟩

end OAI.PartitionConsistency.InternalWordInduction

end

/- InternalFiniteChainInvariant · Frederico Cançado, CC BY 4.0. -/
section

/-! First-order invariants propagate along internal finite function graphs.
The induction takes place inside the model, including nonstandard finite lengths. -/

namespace OAI.PartitionConsistency.InternalFiniteChainInvariant

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

def invariantAt {n : ℕ} (p : Formula (n + 1)) : Formula (n + 2) :=
  let trace : Fin (n + 3) := (Fin.last n).castSucc.castSucc
  let index : Fin (n + 3) := (Fin.last (n + 1)).castSucc
  let value : Fin (n + 3) := Fin.last (n + 2)
  .all ((edge trace index value).imp (rename
    (Fin.lastCases value (fun i => i.castSucc.castSucc.castSucc)) p))

theorem realize_invariantAt {n : ℕ} (p : Formula (n + 1)) (params : Fin n → M) (trace index : M) :
    Realize E (Fin.snoc (Fin.snoc params trace) index) (invariantAt p) ↔
      ∀ value, EdgeSpec E trace index value → Realize E (Fin.snoc params value) p := by
  have env (value : M) : Fin.snoc (Fin.snoc (Fin.snoc params trace) index) value ∘
      Fin.lastCases (Fin.last (n + 2)) (fun i : Fin n => i.castSucc.castSucc.castSucc) =
      Fin.snoc params value := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  simp only [invariantAt, Realize, realize_edge, Fin.snoc_last, Fin.snoc_castSucc, realize_rename, env]

/-- If the graph starts in a definable property and each adjacent pair of
values preserves it, the property holds at every index of its finite domain. -/
theorem finiteChain_invariant {n : ℕ} (model : Models E ZF) {w zero d trace initial : M}
    (omegaSpec : Realize E ![w] (omega 0)) (zeroSpec : EmptySpec E zero) (domainIn : E d w)
    (graph : Realize E ![trace, d] (functionOn 0 1))
    (initialEdge : E zero d → EdgeSpec E trace zero initial)
    (p : Formula (n + 1)) (params : Fin n → M) (initialProperty : Realize E (Fin.snoc params initial) p)
    (step : ∀ i j x y, E i d → E j d → SuccessorSpec E j i →
      EdgeSpec E trace i x → EdgeSpec E trace j y →
      Realize E (Fin.snoc params x) p → Realize E (Fin.snoc params y) p) :
    ∀ i, E i d → ∀ value, EdgeSpec E trace i value → Realize E (Fin.snoc params value) p := by
  have total := ((realize_functionOn E ![trace, d] 0 1).mp graph).2
  have all := omega_induction E model omegaSpec (invariantAt p) (Fin.snoc params trace) (by
    intro z _ emptyZ
    apply (realize_invariantAt E p params trace z).mpr
    intro value edge
    have eq : z = zero := model_extensionality E model fun x =>
      ⟨fun hx => (emptyZ x hx).elim, fun hx => (zeroSpec x hx).elim⟩
    subst z
    have inDomain := edge_mem_domain E graph edge
    obtain ⟨_, _, unique⟩ := total zero inDomain
    have same := (unique value edge).trans (unique initial (initialEdge inDomain)).symm
    exact same.symm ▸ initialProperty) (by
    intro i j _ _ successor ih
    apply (realize_invariantAt E p params trace j).mpr
    intro value edge
    have jIn := edge_mem_domain E graph edge
    have iIn := ordinal_transitive E (ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) domainIn) jIn
      ((successor i).mpr (.inr rfl))
    obtain ⟨previous, priorEdge, _⟩ := total i iIn
    exact step i j previous value iIn jIn successor priorEdge edge
      ((realize_invariantAt E p params trace i).mp ih previous priorEdge))
  intro i hi value edge
  have iOmega := ordinal_transitive E (omega_is_ordinal E model omegaSpec) domainIn hi
  exact (realize_invariantAt E p params trace i).mp (all i iOmega) value edge

end OAI.PartitionConsistency.InternalFiniteChainInvariant

end

/- InternalIndexedChainInvariant · Frederico Cançado, CC BY 4.0. -/
section

/-! First-order invariants depending on both the index and the state. -/

namespace OAI.PartitionConsistency.InternalIndexedChainInvariant

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

def indexedInvariantAt {n : ℕ} (p : Formula (n + 2)) : Formula (n + 2) :=
  let trace : Fin (n + 3) := (Fin.last n).castSucc.castSucc
  let index : Fin (n + 3) := (Fin.last (n + 1)).castSucc
  let value : Fin (n + 3) := Fin.last (n + 2)
  .all ((edge trace index value).imp (rename
    (Fin.snoc (Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc) index) value) p))

theorem realize_indexedInvariantAt {n : ℕ} (p : Formula (n + 2)) (params : Fin n → M) (trace index : M) :
    Realize E (Fin.snoc (Fin.snoc params trace) index) (indexedInvariantAt p) ↔
      ∀ value, EdgeSpec E trace index value → Realize E (Fin.snoc (Fin.snoc params index) value) p := by
  have env (value : M) : Fin.snoc (Fin.snoc (Fin.snoc params trace) index) value ∘
      Fin.snoc (Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc)
        ((Fin.last (n + 1)).castSucc)) (Fin.last (n + 2)) = Fin.snoc (Fin.snoc params index) value := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  simp only [indexedInvariantAt, Realize, realize_edge, Fin.snoc_last, Fin.snoc_castSucc, realize_rename, env]

/-- Propagate an internal invariant which can depend on the ordinal index
as well as on the state stored there. -/
theorem finiteChain_indexedInvariant {n : ℕ} (model : Models E ZF) {w zero domain trace initial : M}
    (omegaSpec : Realize E ![w] (omega 0)) (zeroSpec : EmptySpec E zero) (domainIn : E domain w)
    (graph : Realize E ![trace, domain] (functionOn 0 1))
    (initialEdge : E zero domain → EdgeSpec E trace zero initial)
    (p : Formula (n + 2)) (params : Fin n → M)
    (initialProperty : Realize E (Fin.snoc (Fin.snoc params zero) initial) p)
    (step : ∀ i j x y, E i domain → E j domain → SuccessorSpec E j i →
      EdgeSpec E trace i x → EdgeSpec E trace j y →
      Realize E (Fin.snoc (Fin.snoc params i) x) p → Realize E (Fin.snoc (Fin.snoc params j) y) p) :
    ∀ i, E i domain → ∀ value, EdgeSpec E trace i value → Realize E (Fin.snoc (Fin.snoc params i) value) p := by
  have total := ((realize_functionOn E ![trace, domain] 0 1).mp graph).2
  have all := omega_induction E model omegaSpec (indexedInvariantAt p) (Fin.snoc params trace) (by
    intro z _ emptyZ
    apply (realize_indexedInvariantAt E p params trace z).mpr
    intro value edge
    have eq : z = zero := model_extensionality E model fun x =>
      ⟨fun hx => (emptyZ x hx).elim, fun hx => (zeroSpec x hx).elim⟩
    subst z
    have inDomain := edge_mem_domain E graph edge
    obtain ⟨_, _, unique⟩ := total zero inDomain
    have same := (unique value edge).trans (unique initial (initialEdge inDomain)).symm
    exact same.symm ▸ initialProperty) (by
    intro i j _ _ successor ih
    apply (realize_indexedInvariantAt E p params trace j).mpr
    intro value edge
    have jIn := edge_mem_domain E graph edge
    have iIn := ordinal_transitive E (ordinal_of_mem E model (omega_is_ordinal E model omegaSpec) domainIn) jIn
      ((successor i).mpr (.inr rfl))
    obtain ⟨previous, priorEdge, _⟩ := total i iIn
    exact step i j previous value iIn jIn successor priorEdge edge
      ((realize_indexedInvariantAt E p params trace i).mp ih previous priorEdge))
  intro i hi value edge
  have iOmega := ordinal_transitive E (omega_is_ordinal E model omegaSpec) domainIn hi
  exact (realize_indexedInvariantAt E p params trace i).mp (all i iOmega) value edge



end OAI.PartitionConsistency.InternalIndexedChainInvariant

end

/- InternalWordFold · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal finite-word folds in ZF

An internal operation graph takes a state and a letter to the next state. A
fold run is a function on the internal successor of a word's length, starting
at a specified state and advancing along the word one letter at a time.
Word induction and extension of internal function graphs construct the run.
-/

namespace OAI.PartitionConsistency.InternalWordFold

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds
open InternalWordCodes InternalWordOperations InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

/-- The result of applying an internal function graph to the pair `(state, letter)`. -/
def StepValue (op state letter result : M) : Prop :=
  ∃ pair, OrderedPairSpec E pair state letter ∧ EdgeSpec E op pair result

def stepValue {n : ℕ} (op state letter result : Fin n) : Formula n :=
  rename ![op, state, letter, result]
    (.ex ((orderedPair 4 1 2).conj (edge 0 4 3)) : Formula 4)

theorem realize_stepValue {n : ℕ} (v : Fin n → M) (op state letter result : Fin n) :
    Realize E v (stepValue op state letter result) ↔ StepValue E (v op) (v state) (v letter) (v result) := by
  simp [stepValue, StepValue, Realize, realize_orderedPair, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

theorem existsUnique_stepValue (model : Models E ZF) {product states alphabet op x a : M}
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2)) (hx : E x states) (ha : E a alphabet) :
    ∃! result, E result states ∧ StepValue E op x a result := by
  obtain ⟨pair, specPair⟩ := orderedPair_exists E model x a
  have hPair : E pair product := ((realize_cartesian E ![product, states, alphabet] 0 1 2).mp cart pair).mpr
    ⟨x, a, hx, ha, specPair⟩
  have opMap := (realize_mapsTo E ![op, product, states] 0 1 2).mp maps
  obtain ⟨result, hResult, resultUnique⟩ := ((realize_functionOn E ![op, product] 0 1).mp opMap.1).2 pair hPair
  refine ⟨result, ⟨opMap.2 pair result hPair hResult, pair, specPair, hResult⟩, ?_⟩
  intro other hOther
  obtain ⟨pair', specPair', edge⟩ := hOther.2
  have eq := orderedPair_unique E model specPair' specPair
  rw [eq] at edge
  exact resultUnique other edge

/-- The graph of a finite fold run, with its successor-length index domain supplied. -/
def RunOn (op states initial n word domain trace : M) : Prop :=
  SuccessorSpec E domain n ∧ Realize E ![trace, domain, states] (mapsTo 0 1 2) ∧
    (∀ zero, EmptySpec E zero → EdgeSpec E trace zero initial) ∧
    ∀ i j x a y, E i n → SuccessorSpec E j i → EdgeSpec E trace i x →
      EdgeSpec E word i a → EdgeSpec E trace j y → StepValue E op x a y

def runOn {n : ℕ} (op states initial length word domain trace : Fin n) : Formula n :=
  let base : Formula 7 := .all ((empty 7).imp (edge 6 7 2))
  let advance : Formula 12 := (Formula.mem 7 3).imp ((successor 8 7).imp ((edge 6 7 9).imp
    ((edge 4 7 10).imp ((edge 6 8 11).imp (stepValue 0 9 10 11)))))
  let step : Formula 7 := .all (.all (.all (.all (.all advance))))
  rename ![op, states, initial, length, word, domain, trace]
    ((successor 5 3).conj ((mapsTo 6 5 1).conj (base.conj step)) : Formula 7)

theorem realize_runOn {n : ℕ} (v : Fin n → M) (op states initial length word domain trace : Fin n) :
    Realize E v (runOn op states initial length word domain trace) ↔
      RunOn E (v op) (v states) (v initial) (v length) (v word) (v domain) (v trace) := by
  simp [runOn, RunOn, Realize, realize_successor, realize_mapsTo, realize_empty, realize_edge,
    realize_stepValue, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Run for a word given by a word code rather than separate length and letter graph. -/
def WordRun (w alphabet op states initial code trace : M) : Prop :=
  ∃ n f k, E n w ∧ OrderedPairSpec E code n f ∧ Realize E ![f, n, alphabet] (mapsTo 0 1 2) ∧
    RunOn E op states initial n f k trace

def wordRun {n : ℕ} (w alphabet op states initial code trace : Fin n) : Formula n :=
  let body : Formula 10 := (Formula.mem 7 0).conj ((orderedPair 5 7 8).conj
    ((mapsTo 8 7 1).conj (runOn 2 3 4 7 8 9 6)))
  rename ![w, alphabet, op, states, initial, code, trace] (.ex (.ex (.ex body)) : Formula 7)

theorem realize_wordRun {n : ℕ} (v : Fin n → M) (w alphabet op states initial code trace : Fin n) :
    Realize E v (wordRun w alphabet op states initial code trace) ↔
      WordRun E (v w) (v alphabet) (v op) (v states) (v initial) (v code) (v trace) := by
  simp [wordRun, WordRun, Realize, realize_orderedPair, realize_mapsTo, realize_runOn,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

private theorem empty_eq (model : Models E ZF) {a b : M} (ha : EmptySpec E a) (hb : EmptySpec E b) : a = b :=
  model_extensionality E model fun x => ⟨fun h => (ha x h).elim, fun h => (hb x h).elim⟩

private theorem succ_inside_succ {w i n j k : M} (model : Models E ZF)
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w) (hi : E i n)
    (hj : SuccessorSpec E j i) (hk : SuccessorSpec E k n) : E j k := by
  have ordW := omega_is_ordinal E model hOmega
  have ordN := ordinal_of_mem E model ordW hn
  have hiW := ordinal_transitive E ordW hn hi
  obtain ⟨j', hj'W, hj'⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 i hiW
  have hjEq := successor_unique E model hj hj'
  have ordJ : Realize E ![j] (ordinal 0) := hjEq.symm ▸ ordinal_of_mem E model ordW hj'W
  have sub (x : M) (hx : E x j) : E x n := ((hj x).mp hx).elim
    (ordinal_transitive E ordN hi) (fun eq => eq.symm ▸ hi)
  exact (hk j).mpr ((ordinal_eq_or_mem_of_subset E model ordJ ordN sub).elim Or.inr Or.inl)

private theorem exists_empty_run (model : Models E ZF) {op states initial n word : M}
    (hn : EmptySpec E n) (hInitial : E initial states) : ∃ k trace, RunOn E op states initial n word k trace := by
  obtain ⟨k, hk⟩ := exists_adjoin E model n n
  obtain ⟨zeroGraph, hZeroGraph⟩ := model emptySet IsZFAxiom.emptySet
  have zeroGraphEmpty := (realize_empty E _ 0).mp hZeroGraph
  have fOn : Realize E ![zeroGraph, n] (functionOn 0 1) :=
    (realize_functionOn E ![zeroGraph, n] 0 1).mpr
      ⟨fun p hp => (zeroGraphEmpty p hp).elim, fun x hx => (hn x hx).elim⟩
  obtain ⟨trace, traceOn, traceEdges⟩ := exists_extendedGraph E model (b := initial) fOn (hn n) hk
  have traceMap : Realize E ![trace, k, states] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![trace, k, states] 0 1 2).mpr ⟨traceOn, fun i x _ edge => by
      rcases (traceEdges i x).mp edge with ⟨_, rfl⟩ | ⟨bad, _⟩
      · exact hInitial
      · exact (hn i bad).elim⟩
  exact ⟨k, trace, hk, traceMap, fun z hz => (traceEdges z initial).mpr
    (.inl ⟨empty_eq E model hz hn, rfl⟩), fun i _ _ _ _ hi => (hn i hi).elim⟩

private theorem exists_extended_run (model : Models E ZF)
    {w alphabet product op states initial n word k trace letter nextWord : M}
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w)
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2))
    (old : RunOn E op states initial n word k trace) (hLetter : E letter alphabet)
    (wordEdges : ∀ i a, EdgeSpec E nextWord i a ↔ (E i n ∧ EdgeSpec E word i a) ∨ (i = n ∧ a = letter)) :
    ∃ l nextTrace, RunOn E op states initial k nextWord l nextTrace := by
  obtain ⟨hk, hMap, hBase, hAdvance⟩ := old
  have traceMap := (realize_mapsTo E ![trace, k, states] 0 1 2).mp hMap
  have traceTotal := ((realize_functionOn E ![trace, k] 0 1).mp traceMap.1).2
  have hnK := (hk n).mpr (.inr rfl)
  obtain ⟨previous, hPrevious, previousUnique⟩ := traceTotal n hnK
  obtain ⟨next, ⟨hNext, hStep⟩, _⟩ :=
    existsUnique_stepValue E model cart maps (traceMap.2 n previous hnK hPrevious) hLetter
  obtain ⟨l, hl⟩ := exists_adjoin E model k k
  obtain ⟨nextTrace, nextFn, nextEdges⟩ :=
    exists_extendedGraph E model (b := next) traceMap.1 (mem_irrefl E model k) hl
  have nextMap : Realize E ![nextTrace, l, states] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![nextTrace, l, states] 0 1 2).mpr ⟨nextFn, fun i x _ he => by
      rcases (nextEdges i x).mp he with ⟨_, rfl⟩ | ⟨hi, he⟩
      · exact hNext
      · exact traceMap.2 i x hi he⟩
  have fromOld (i x : M) (hi : E i k) (he : EdgeSpec E nextTrace i x) : EdgeSpec E trace i x := by
    rcases (nextEdges i x).mp he with ⟨eq, _⟩ | ⟨_, he⟩
    · exact (mem_irrefl E model k (eq ▸ hi)).elim
    · exact he
  refine ⟨l, nextTrace, hl, nextMap, ?_, ?_⟩
  · intro zero hz
    have he := hBase zero hz
    exact (nextEdges zero initial).mpr (.inr ⟨edge_mem_domain E traceMap.1 he, he⟩)
  · intro i j x a y hi hj hx ha hy
    rcases (hk i).mp hi with hiN | iEq
    · apply hAdvance i j x a y hiN hj (fromOld i x hi hx) _ (fromOld j y
        (succ_inside_succ E model hOmega hn hiN hj hk) hy)
      rcases (wordEdges i a).mp ha with ⟨_, he⟩ | ⟨eq, _⟩
      · exact he
      · exact (mem_irrefl E model n (eq ▸ hiN)).elim
    · subst i
      have jEq := successor_unique E model hj hk
      subst j
      have hxEq := previousUnique x (fromOld n x hnK hx)
      have haEq : a = letter := by
        rcases (wordEdges n a).mp ha with ⟨back, _⟩ | ⟨_, eq⟩
        · exact (mem_irrefl E model n back).elim
        · exact eq
      have hyEq : y = next := by
        rcases (nextEdges k y).mp hy with ⟨_, eq⟩ | ⟨back, _⟩
        · exact eq
        · exact (mem_irrefl E model k back).elim
      subst x
      subst a
      subst y
      exact hStep

/-- Each internal finite word has a run under a supplied internal state transition. -/
theorem exists_wordRun (model : Models E ZF) {w alphabet product op states initial code : M}
    (hOmega : Realize E ![w] (omega 0))
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2)) (hInitial : E initial states)
    (hCode : Realize E ![w, alphabet, code] (wordCode 0 1 2)) :
    ∃ trace, WordRun E w alphabet op states initial code trace := by
  let p : Formula 6 := .ex (wordRun 0 1 2 3 4 5 6)
  have calibrated (c : M) : Realize E (Fin.snoc (![w, alphabet, op, states, initial] : Fin 5 → M) c) p ↔
      ∃ trace, WordRun E w alphabet op states initial c trace := by
    change (∃ trace, Realize E (Fin.snoc (Fin.snoc _ c) trace) (wordRun 0 1 2 3 4 5 6)) ↔ _
    refine exists_congr fun trace => ?_
    simpa [Fin.snoc, Fin.castPred, Fin.castLT] using
      realize_wordRun E (Fin.snoc (Fin.snoc (![w, alphabet, op, states, initial] : Fin 5 → M) c) trace)
        0 1 2 3 4 5 6
  apply (calibrated code).mp
  apply word_induction E model hOmega p ![w, alphabet, op, states, initial] _ _ code hCode
  · intro len c f hLen hEmpty hPair hWordMap
    obtain ⟨k, trace, hRun⟩ := exists_empty_run E model (op := op) (word := f) hEmpty hInitial
    exact (calibrated c).mpr ⟨trace, len, f, k, hLen, hPair, hWordMap, hRun⟩
  · intro before letter c hLetter hAppend ih
    obtain ⟨trace, len, f, k, hLen, hPair, hWordMap, hRun⟩ := (calibrated before).mp ih
    obtain ⟨len', f', k', g, hPair', hNext, hCodePair, hFn, hEdges⟩ :=
      (realize_wordAppend E ![before, letter, c] 0 1 2).mp hAppend
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hPair'
    obtain rfl := successor_unique E model hRun.1 hNext
    obtain ⟨j, hj, hSucc⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 len hLen
    have hK : E k w := (successor_unique E model hRun.1 hSucc).symm ▸ hj
    have hMaps : Realize E ![g, k, alphabet] (mapsTo 0 1 2) := by
      have oldMaps := (realize_mapsTo E ![f, len, alphabet] 0 1 2).mp hWordMap
      refine (realize_mapsTo E ![g, k, alphabet] 0 1 2).mpr ⟨hFn, fun i a _ he => ?_⟩
      rcases (hEdges i a).mp he with ⟨hi, he⟩ | ⟨_, rfl⟩
      · exact oldMaps.2 i a hi he
      · exact hLetter
    obtain ⟨l, nextTrace, hNewRun⟩ :=
      exists_extended_run E model hOmega hLen cart maps hRun hLetter hEdges
    exact (calibrated c).mpr ⟨nextTrace, k, g, l, hK, hCodePair, hMaps, hNewRun⟩

private theorem wordRuns_agree (model : Models E ZF)
    {w alphabet product op states initial n word k f g : M}
    (hOmega : Realize E ![w] (omega 0)) (hn : E n w)
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2))
    (hWord : Realize E ![word, n, alphabet] (mapsTo 0 1 2))
    (hF : RunOn E op states initial n word k f) (hG : RunOn E op states initial n word k g) :
    ∀ i, E i k → ∀ x y, EdgeSpec E f i x → EdgeSpec E g i y → x = y := by
  obtain ⟨j, hj, hSucc⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 n hn
  have hk : E k w := (successor_unique E model hF.1 hSucc).symm ▸ hj
  have ordW := omega_is_ordinal E model hOmega
  have ordK := ordinal_of_mem E model ordW hk
  have wordMap := (realize_mapsTo E ![word, n, alphabet] 0 1 2).mp hWord
  have wordTotal := ((realize_functionOn E ![word, n] 0 1).mp wordMap.1).2
  have fMap := (realize_mapsTo E ![f, k, states] 0 1 2).mp hF.2.1
  have gMap := (realize_mapsTo E ![g, k, states] 0 1 2).mp hG.2.1
  have fTotal := ((realize_functionOn E ![f, k] 0 1).mp fMap.1).2
  have gTotal := ((realize_functionOn E ![g, k] 0 1).mp gMap.1).2
  let agree : Formula 4 :=
    .all (.all ((Formula.mem 3 0).imp ((edge 1 3 4).imp ((edge 2 3 5).imp (Formula.equal 4 5)))))
  have calibrated (i : M) : Realize E (Fin.snoc (![k, f, g] : Fin 3 → M) i) agree ↔
      ∀ x y, E i k → EdgeSpec E f i x → EdgeSpec E g i y → x = y := by
    simp [agree, Realize, realize_edge, Fin.snoc, Fin.castPred, Fin.castLT]
  have all := omega_induction E model hOmega agree ![k, f, g] (by
    intro i _ hi
    apply (calibrated i).mpr
    intro x y hiK hx hy
    obtain ⟨u, _, hu⟩ := fTotal i hiK
    obtain ⟨v, _, hv⟩ := gTotal i hiK
    exact (hu x hx).trans ((hu initial (hF.2.2.1 i hi)).symm.trans
      ((hv initial (hG.2.2.1 i hi)).trans (hv y hy).symm))) (by
    intro i j _ _ hNext ih
    apply (calibrated j).mpr
    intro x y hjK hx hy
    have hiK := ordinal_transitive E ordK hjK ((hNext i).mpr (.inr rfl))
    have hiN : E i n := ((hF.1 i).mp hiK).elim id (fun eq => by
      subst n
      have eq := successor_unique E model hNext hF.1
      exact (mem_irrefl E model k (eq ▸ hjK)).elim)
    obtain ⟨u, hu, _⟩ := fTotal i hiK
    obtain ⟨v, hv, _⟩ := gTotal i hiK
    obtain ⟨letter, hl, _⟩ := wordTotal i hiN
    have huv := (calibrated i).mp ih u v hiK hu hv
    subst v
    have hX := hF.2.2.2 i j u letter x hiN hNext hu hl hx
    have hY := hG.2.2.2 i j u letter y hiN hNext hv hl hy
    obtain ⟨result, _, unique⟩ :=
      existsUnique_stepValue E model cart maps (fMap.2 i u hiK hu) (wordMap.2 i letter hiN hl)
    exact (unique x ⟨fMap.2 j x hjK hx, hX⟩).trans (unique y ⟨gMap.2 j y hjK hy, hY⟩).symm)
  intro i hi x y hx hy
  exact (calibrated i).mp (all i (ordinal_transitive E ordW hk hi)) x y hi hx hy

/-- The internal run graph is determined by the word and initial state. -/
theorem existsUnique_wordRun (model : Models E ZF) {w alphabet product op states initial code : M}
    (hOmega : Realize E ![w] (omega 0))
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2)) (hInitial : E initial states)
    (hCode : Realize E ![w, alphabet, code] (wordCode 0 1 2)) :
    ∃! trace, WordRun E w alphabet op states initial code trace := by
  obtain ⟨f, hf⟩ := exists_wordRun E model hOmega cart maps hInitial hCode
  refine ⟨f, hf, ?_⟩
  intro g hg
  obtain ⟨n, word, k, hn, hPair, hWord, hF⟩ := hf
  obtain ⟨n', word', k', _, hPair', _, hG⟩ := hg
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hPair'
  obtain rfl := successor_unique E model hF.1 hG.1
  have fOn := ((realize_mapsTo E ![f, k, states] 0 1 2).mp hF.2.1).1
  have gOn := ((realize_mapsTo E ![g, k, states] 0 1 2).mp hG.2.1).1
  have fTotal := ((realize_functionOn E ![f, k] 0 1).mp fOn).2
  have gTotal := ((realize_functionOn E ![g, k] 0 1).mp gOn).2
  have agree := wordRuns_agree E model hOmega hn cart maps hWord hF hG
  apply functionGraph_ext E model gOn fOn
  intro i x
  constructor
  · intro hx
    have hi := edge_mem_domain E gOn hx
    obtain ⟨y, hy, _⟩ := fTotal i hi
    exact agree i hi y x hy hx ▸ hy
  · intro hx
    have hi := edge_mem_domain E fOn hx
    obtain ⟨y, hy, _⟩ := gTotal i hi
    exact (agree i hi x y hx hy).symm ▸ hy

/-- The fold value is the last state of an internal run. -/
def WordFold (w alphabet op states initial code result : M) : Prop :=
  ∃ n f trace, WordRun E w alphabet op states initial code trace ∧
    OrderedPairSpec E code n f ∧ EdgeSpec E trace n result

def wordFold {n : ℕ} (w alphabet op states initial code result : Fin n) : Formula n :=
  let body : Formula 10 := (wordRun 0 1 2 3 4 5 9).conj ((orderedPair 5 7 8).conj (edge 9 7 6))
  rename ![w, alphabet, op, states, initial, code, result] (.ex (.ex (.ex body)) : Formula 7)

theorem realize_wordFold {n : ℕ} (v : Fin n → M) (w alphabet op states initial code result : Fin n) :
    Realize E v (wordFold w alphabet op states initial code result) ↔
      WordFold E (v w) (v alphabet) (v op) (v states) (v initial) (v code) (v result) := by
  simp [wordFold, WordFold, Realize, realize_wordRun, realize_orderedPair, realize_edge,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Folding an internal word is a total single-valued first-order operation. -/
theorem existsUnique_wordFold (model : Models E ZF) {w alphabet product op states initial code : M}
    (hOmega : Realize E ![w] (omega 0))
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2)) (hInitial : E initial states)
    (hCode : Realize E ![w, alphabet, code] (wordCode 0 1 2)) :
    ∃! result, E result states ∧ Realize E ![w, alphabet, op, states, initial, code, result]
      (wordFold 0 1 2 3 4 5 6) := by
  obtain ⟨trace, hTrace, traceUnique⟩ := existsUnique_wordRun E model hOmega cart maps hInitial hCode
  obtain ⟨n, f, k, hnW, hPair, hWord, hRun⟩ := hTrace
  have traceMap := (realize_mapsTo E ![trace, k, states] 0 1 2).mp hRun.2.1
  have hn := (hRun.1 n).mpr (.inr rfl)
  obtain ⟨result, hResult, resultUnique⟩ := ((realize_functionOn E ![trace, k] 0 1).mp traceMap.1).2 n hn
  refine ⟨result, ⟨traceMap.2 n result hn hResult,
    (realize_wordFold E ![w, alphabet, op, states, initial, code, result] 0 1 2 3 4 5 6).mpr
      ⟨n, f, trace, ⟨n, f, k, hnW, hPair, hWord, hRun⟩, hPair, hResult⟩⟩, ?_⟩
  rintro other ⟨_, hOther⟩
  obtain ⟨n', f', trace', hRun', hPair', hOther⟩ :=
    (realize_wordFold E ![w, alphabet, op, states, initial, code, other] 0 1 2 3 4 5 6).mp hOther
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E hPair hPair'
  have eq := traceUnique trace' hRun'
  exact resultUnique other (eq ▸ hOther)

/-- Replacement collects the fold values into a function on the internal word set. -/
theorem exists_wordFoldGraph (model : Models E ZF) {w alphabet product op states initial words : M}
    (hOmega : Realize E ![w] (omega 0))
    (cart : Realize E ![product, states, alphabet] (cartesian 0 1 2))
    (maps : Realize E ![op, product, states] (mapsTo 0 1 2)) (hInitial : E initial states)
    (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2)) :
    ∃ graph, Realize E ![graph, words, states] (mapsTo 0 1 2) ∧
      ∀ code result, EdgeSpec E graph code result ↔
        E code words ∧ E result states ∧ WordFold E w alphabet op states initial code result := by
  let p : Formula 7 := (Formula.mem 6 3).conj (wordFold 0 1 2 3 4 5 6)
  let params : Fin 5 → M := ![w, alphabet, op, states, initial]
  have calibrated (code result : M) : Realize E (Fin.snoc (Fin.snoc params code) result) p ↔
      E result states ∧ WordFold E w alphabet op states initial code result := by
    simp [p, params, Realize, realize_wordFold, Fin.snoc, Fin.castPred, Fin.castLT]
  have total (code : M) (hc : E code words) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc params code) result) p := by
    have hCode := ((realize_wordCodesSet E ![words, w, alphabet] 0 1 2).mp hWords code).mp hc
    obtain ⟨result, ⟨hMember, hFold⟩, unique⟩ :=
      existsUnique_wordFold E model hOmega cart maps hInitial hCode
    refine ⟨result, (calibrated code result).mpr
      ⟨hMember, (realize_wordFold E ![w, alphabet, op, states, initial, code, result] 0 1 2 3 4 5 6).mp hFold⟩, ?_⟩
    intro other hOther
    obtain ⟨hMember, hFold⟩ := (calibrated code other).mp hOther
    exact unique other ⟨hMember,
      (realize_wordFold E ![w, alphabet, op, states, initial, code, other] 0 1 2 3 4 5 6).mpr hFold⟩
  obtain ⟨graph, graphOn, hGraph⟩ := exists_functionGraph E model p params words total
  have graphEdges (code result : M) : EdgeSpec E graph code result ↔
      E code words ∧ E result states ∧ WordFold E w alphabet op states initial code result :=
    ((realize_edge E ![graph, code, result] 0 1 2).symm.trans (hGraph code result)).trans
      (and_congr_right fun _ => calibrated code result)
  exact ⟨graph, (realize_mapsTo E ![graph, words, states] 0 1 2).mpr
    ⟨graphOn, fun code result _ he => ((graphEdges code result).mp he).2.1⟩, graphEdges⟩




end OAI.PartitionConsistency.InternalWordFold

end
