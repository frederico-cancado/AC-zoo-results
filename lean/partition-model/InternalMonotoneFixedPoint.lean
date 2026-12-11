import InternalPowerSets

/-! Least fixed points of definable monotone operations on internal powersets. -/

namespace OAI.PartitionConsistency.InternalMonotoneFixedPoint

open Formula SetLanguage InternalGraphs InternalAntichains InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def prefixed {n : ℕ} (p : Formula (n + 2)) : Formula (n + 1) :=
  .ex ((relation p (fun j => j.castSucc.castSucc) (Fin.last n).castSucc (Fin.last (n + 1))).conj
    (subset (Fin.last (n + 1)) (Fin.last n).castSucc))

theorem realize_prefixed {n : ℕ} (p : Formula (n + 2)) (v : Fin n → M) (x : M) :
    Realize E (Fin.snoc v x) (prefixed p) ↔
      ∃ y, Realize E (Fin.snoc (Fin.snoc v x) y) p ∧ ∀ t, E t y → E t x := by
  have env (y : M) : Fin.snoc (Fin.snoc v x) y ∘
      (fun j : Fin n => j.castSucc.castSucc) = v := by
    funext j
    simp
  simp [prefixed, Realize, realize_relation, realize_subset, env]

private def intersectionMember : Formula 2 :=
  .all ((Formula.mem 2 0).imp (Formula.mem 1 2))

theorem exists_leastFixedPoint {n : ℕ} (model : Models E ZF)
    (p : Formula (n + 2)) (v : Fin n → M) (s : M)
    (total : ∀ x, (∀ t, E t x → E t s) →
      ∃! y, Realize E (Fin.snoc (Fin.snoc v x) y) p)
    (bounded : ∀ x y, (∀ t, E t x → E t s) →
      Realize E (Fin.snoc (Fin.snoc v x) y) p → ∀ t, E t y → E t s)
    (monotone : ∀ x y fx fy, (∀ t, E t x → E t s) →
      (∀ t, E t y → E t s) → (∀ t, E t x → E t y) →
      Realize E (Fin.snoc (Fin.snoc v x) fx) p →
      Realize E (Fin.snoc (Fin.snoc v y) fy) p → ∀ t, E t fx → E t fy) :
    ∃ x, (∀ t, E t x → E t s) ∧ Realize E (Fin.snoc (Fin.snoc v x) x) p ∧
      ∀ y fy, (∀ t, E t y → E t s) → Realize E (Fin.snoc (Fin.snoc v y) fy) p →
        (∀ t, E t fy → E t y) → ∀ t, E t x → E t y := by
  obtain ⟨power, hp⟩ := exists_powerSet E model s
  obtain ⟨family, hf⟩ := (realize_separation E (prefixed p)).mp
    (model _ (IsZFAxiom.separation (prefixed p))) v power
  have familySpec (x : M) : E x family ↔ (∀ t, E t x → E t s) ∧
      ∃ y, Realize E (Fin.snoc (Fin.snoc v x) y) p ∧ ∀ t, E t y → E t x :=
    (hf x).trans (and_congr (hp x) (realize_prefixed E p v x))
  obtain ⟨least, hl⟩ := (realize_separation E intersectionMember).mp
    (model _ (IsZFAxiom.separation intersectionMember)) ![family] s
  have leastSpec (x : M) : E x least ↔ E x s ∧ ∀ y, E y family → E x y := by
    simpa [intersectionMember, Realize] using hl x
  have leastSub : ∀ t, E t least → E t s := fun t ht => ((leastSpec t).mp ht).1
  have leastBelow : ∀ y, E y family → ∀ t, E t least → E t y :=
    fun y hy t ht => ((leastSpec t).mp ht).2 y hy
  obtain ⟨f, hF, unique⟩ := total least leastSub
  have fSub : ∀ t, E t f → E t s := bounded least f leastSub hF
  have fBelow : ∀ t, E t f → E t least := by
    intro t ht
    apply (leastSpec t).mpr
    refine ⟨fSub t ht, ?_⟩
    intro y hy
    obtain ⟨ySub, fy, hFY, fyBelow⟩ := (familySpec y).mp hy
    exact fyBelow t (monotone least y f fy leastSub ySub (leastBelow y hy) hF hFY t ht)
  obtain ⟨ff, hFF, _⟩ := total f fSub
  have ffBelow : ∀ t, E t ff → E t f :=
    monotone f least ff f fSub leastSub fBelow hFF hF
  have fFamily : E f family := (familySpec f).mpr ⟨fSub, ff, hFF, ffBelow⟩
  have leastBelowF := leastBelow f fFamily
  have eq : f = least := model_extensionality E model fun t => ⟨fBelow t, leastBelowF t⟩
  refine ⟨least, leastSub, eq ▸ hF, ?_⟩
  intro y fy ySub hFY fyBelow
  exact leastBelow y ((familySpec y).mpr ⟨ySub, fy, hFY, fyBelow⟩)

end OAI.PartitionConsistency.InternalMonotoneFixedPoint
