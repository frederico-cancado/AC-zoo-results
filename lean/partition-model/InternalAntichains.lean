import InternalGraphs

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
