import InternalMonotoneFixedPoint

/-!
# The allocation rejection operator

For an internal set of proposals, `earlier y z` means that `z` is an earlier
proposal of the same character; `block x c` means that element `c` is in the
block proposed by `x`; `better x c y` means that proposal `y` contains `c`
and its character has priority over the character of `x`. All three relations
are first-order definable with common parameters. This file constructs the
least fixed point used by the allocation argument. It does not yet establish
the existence of the proposal blocks or the final allocation.
-/

namespace OAI.PartitionConsistency.InternalRejectionFixedPoint

open Formula SetLanguage InternalGraphs InternalAntichains InternalSetOperations
open InternalMonotoneFixedPoint

variable {M : Type*} (E : M → M → Prop)

def relation3 {n m : ℕ} (p : Formula (n + 3)) (params : Fin n → Fin m)
    (x y z : Fin m) : Formula m :=
  rename (Fin.lastCases z (Fin.lastCases y (Fin.lastCases x params))) p

theorem realize_relation3 {n m : ℕ} (p : Formula (n + 3)) (r : Fin n → Fin m)
    (x y z : Fin m) (v : Fin m → M) : Realize E v (relation3 p r x y z) ↔
      Realize E (Fin.snoc (Fin.snoc (Fin.snoc (v ∘ r) (v x)) (v y)) (v z)) p := by
  rw [relation3, realize_rename]
  have hv : v ∘ Fin.lastCases z (Fin.lastCases y (Fin.lastCases x r)) =
      Fin.snoc (Fin.snoc (Fin.snoc (v ∘ r) (v x)) (v y)) (v z) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · refine Fin.lastCases ?_ (fun k => ?_) j
      · simp
      · refine Fin.lastCases ?_ (fun l => ?_) k <;> simp [Function.comp_def]
  rw [hv]

def offer {n : ℕ} (earlier : Formula (n + 2)) : Formula (n + 3) :=
  let r : Fin (n + 4) := (Fin.last (n + 1)).castSucc.castSucc
  let y : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let z : Fin (n + 4) := Fin.last (n + 3)
  (Formula.mem (Fin.last (n + 2)) (Fin.last n).castSucc.castSucc).conj
    (.all ((relation earlier (fun j => j.castSucc.castSucc.castSucc.castSucc) y z).imp
      (Formula.mem z r)))

theorem realize_offer {n : ℕ} (earlier : Formula (n + 2)) (v : Fin n → M)
    (s r y : M) : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) r) y) (offer earlier) ↔
      E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r := by
  have env (z : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) y) z ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j
    simp
  simp [offer, Realize, realize_relation, env]

def rejected {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3)) :
    Formula (n + 3) :=
  let x : Fin (n + 5) := (Fin.last (n + 2)).castSucc.castSucc
  let c : Fin (n + 5) := (Fin.last (n + 3)).castSucc
  let y : Fin (n + 5) := Fin.last (n + 4)
  .all ((relation block (fun j => j.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (n + 2)).castSucc (Fin.last (n + 3))).imp
    (.ex ((rename (Fin.lastCases y (fun j : Fin (n + 2) => j.castSucc.castSucc.castSucc))
      (offer earlier)).conj
      (relation3 better (fun j => j.castSucc.castSucc.castSucc.castSucc.castSucc) x c y))))

theorem realize_rejected {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r x : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) (rejected earlier block better) ↔
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
        ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
          Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better := by
  have env4 (c : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j; simp
  have env5 (c y : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c) y ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j; simp
  have offerEnv (c y : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) x) c) y ∘
        Fin.lastCases (Fin.last (n + 4)) (fun j : Fin (n + 2) => j.castSucc.castSucc.castSucc) =
      Fin.snoc (Fin.snoc (Fin.snoc v s) r) y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  simp only [rejected, Realize, realize_relation, realize_relation3, realize_rename,
    Fin.snoc_castSucc, Fin.snoc_last, env4, env5, offerEnv, realize_offer]

def rejectionOp {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3)) :
    Formula (n + 3) :=
  .all ((Formula.mem (Fin.last (n + 3)) (Fin.last (n + 2)).castSucc).iff
    ((Formula.mem (Fin.last (n + 3)) (Fin.last n).castSucc.castSucc.castSucc).conj
      (rename (Fin.lastCases (Fin.last (n + 3))
        (fun j : Fin (n + 2) => j.castSucc.castSucc)) (rejected earlier block better))))

theorem realize_rejectionOp {n : ℕ} (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s r out : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) r) out) (rejectionOp earlier block better) ↔
      ∀ x, E x out ↔ E x s ∧
        ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
          ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
            Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better := by
  have env (x : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) out) x ∘
      Fin.lastCases (Fin.last (n + 3)) (fun j : Fin (n + 2) => j.castSucc.castSucc) =
      Fin.snoc (Fin.snoc (Fin.snoc v s) r) x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  simp only [rejectionOp, Realize, realize_rename, Fin.snoc_castSucc, Fin.snoc_last, env,
    realize_rejected]
  exact forall_congr' fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-- The paper's rejection rule has a least fixed point, for any definable
proposal, block and priority relations. No choice principle for the model is
assumed; the final allocation needs additional hypotheses and arguments. -/
theorem exists_leastRejectionFixedPoint {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (better : Formula (n + 3))
    (v : Fin n → M) (s : M) :
    ∃ r, (∀ t, E t r → E t s) ∧
      (∀ x, E x r ↔ E x s ∧
        ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
          ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z r) ∧
            Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better) ∧
      ∀ q, (∀ t, E t q → E t s) →
        (∀ x, E x s →
          (∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block →
            ∃ y, (E y s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v y) z) earlier → E z q) ∧
              Realize E (Fin.snoc (Fin.snoc (Fin.snoc v x) c) y) better) → E x q) →
        ∀ t, E t r → E t q := by
  let op := rejectionOp earlier block better
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) x) y) op ↔
      ∀ t, E t y ↔ E t s ∧
        ∀ c, Realize E (Fin.snoc (Fin.snoc v t) c) block →
          ∃ u, (E u s ∧ ∀ z, Realize E (Fin.snoc (Fin.snoc v u) z) earlier → E z x) ∧
            Realize E (Fin.snoc (Fin.snoc (Fin.snoc v t) c) u) better :=
    realize_rejectionOp E earlier block better v s x y
  have total (x : M) (_ : ∀ t, E t x → E t s) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) x) y) op := by
    obtain ⟨y, hy⟩ := (realize_separation E (rejected earlier block better)).mp
      (model _ (IsZFAxiom.separation (rejected earlier block better))) (Fin.snoc (Fin.snoc v s) x) s
    have ys : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) x) y) op := by
      apply (meaning x y).mpr
      intro t
      exact (hy t).trans (and_congr_right fun _ => realize_rejected E earlier block better v s x t)
    refine ⟨y, ys, fun z hz => model_extensionality E model fun t => ?_⟩
    exact ((meaning x z).mp hz t).trans (((meaning x y).mp ys t).symm)
  have bounded (x y : M) (_ : ∀ t, E t x → E t s)
      (h : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) x) y) op) :
      ∀ t, E t y → E t s := fun t ht => ((meaning x y).mp h t).1 ht |>.1
  have mono (x y fx fy : M) (_ : ∀ t, E t x → E t s) (_ : ∀ t, E t y → E t s)
      (sub : ∀ t, E t x → E t y)
      (hx : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) x) fx) op)
      (hy : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) y) fy) op) :
      ∀ t, E t fx → E t fy := by
    intro t ht
    obtain ⟨ts, rejected⟩ := ((meaning x fx).mp hx t).mp ht
    apply ((meaning y fy).mp hy t).mpr
    refine ⟨ts, ?_⟩
    intro c hc
    obtain ⟨u, ⟨us, offered⟩, priority⟩ := rejected c hc
    exact ⟨u, ⟨us, fun z hz => sub z (offered z hz)⟩, priority⟩
  obtain ⟨r, rSub, fixed, least⟩ := exists_leastFixedPoint E model op (Fin.snoc v s) s total bounded mono
  refine ⟨r, rSub, (meaning r r).mp fixed, ?_⟩
  intro q qSub prefixed
  obtain ⟨fq, hfq, _⟩ := total q qSub
  apply least q fq qSub hfq
  intro t ht
  obtain ⟨ts, rejected⟩ := ((meaning q fq).mp hfq t).mp ht
  exact prefixed t ts rejected

end OAI.PartitionConsistency.InternalRejectionFixedPoint
