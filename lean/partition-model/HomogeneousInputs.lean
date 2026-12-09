import OAI.SetTheory.PartitionConsistency.Main

/-!
# The homogeneous-image hypotheses in the partition-principle model

The October 7 AC ZOO report uses a nonempty generator with ordinal-product
presentations and homogeneous non-well-orderable images. This module states
those hypotheses in the same first-order membership language as the original
OpenAI model and packages the existing presentation and image theorems into a
single forced sentence. The finite-basis deduction inside ZF is separate.
-/

namespace OAI.PartitionConsistency

namespace SetLanguage

open Formula

/-- `z` is an ordered pair whose entries belong to `a` and `b`. -/
def productMember {n : ℕ} (a b z : Fin n) : Formula n :=
  rename ![a, b, z] (.ex (.ex (((Formula.mem 3 0).conj (.mem 4 1)).conj
    (orderedPair 2 3 4))) : Formula 3)

/-- Every member of `c`, and only a member of `c`, is a pair from `a` and `b`. -/
def cartesian {n : ℕ} (c a b : Fin n) : Formula n :=
  rename ![c, a, b] (.all ((Formula.mem 3 0).iff (productMember 1 2 3)) : Formula 3)

/-- Every nonempty set is an image of the product of the generator and an ordinal. -/
def ordinalProductImages : Formula 1 :=
  .all ((nonempty 1).imp (.ex ((ordinal 2).conj
    (.ex ((cartesian 3 0 2).conj (.ex (surjection 4 3 1)))))))

/-- A non-well-orderable image of the generator is bijective with it. -/
def homogeneousImages : Formula 1 :=
  .all (.all (((surjection 2 0 1).conj (wellorderable 1).neg).imp
    (.ex ((surjection 3 0 1).conj (injection 3 0 1)))))

/-- The two generator properties used alongside the original theory's `ACwo`. -/
def homogeneousGenerator : Sentence :=
  .ex ((nonempty 0).conj (ordinalProductImages.conj homogeneousImages))

end SetLanguage

namespace SetForcingNames.SymmetricSystem

open Formula ForcingQuotient

universe u v w

variable {P : Type w} [PartialOrder P] [OrderTop P] {Γ : Type v} [Group Γ]
variable (S : SymmetricSystem.{u} P Γ)

theorem forces_productMember {n : ℕ} (names : Fin n → S.Name) (p : P) (a b z : Fin n) :
    S.Forces names p (SetLanguage.productMember a b z) ↔
      ∀ q, q ≤ p → ∃ r, r ≤ q ∧ ∃ x y : S.Name,
        S.atomic.MemF r x (names a) ∧ S.atomic.MemF r y (names b) ∧
          S.atomic.EqF r (names z) (x.opair y) := by
  let base : Fin 3 → S.Name := ![names a, names b, names z]
  have hnames : names ∘ ![a, b, z] = base := by
    funext i
    fin_cases i <;> rfl
  simp only [Forces, SetLanguage.productMember, S.atomic.forceFormula_rename S.atomic_regular, hnames,
    AtomicData.forceFormula_ex]
  have body (r : P) (x y : S.Name) :
      S.atomic.ForceFormula (Fin.snoc (Fin.snoc base x) y) r
        (((Formula.mem 3 0).conj (.mem 4 1)).conj (SetLanguage.orderedPair 2 3 4)) ↔
        S.atomic.MemF r x (names a) ∧ S.atomic.MemF r y (names b) ∧
          S.atomic.EqF r (names z) (x.opair y) := by
    have extend : Fin.snoc (Fin.snoc base x) y = ![names a, names b, names z, x, y] := by
      funext i
      fin_cases i <;> rfl
    rw [extend, AtomicData.forceFormula_conj, AtomicData.forceFormula_conj]
    change (S.atomic.MemF r x (names a) ∧ S.atomic.MemF r y (names b)) ∧
      S.Forces ![names a, names b, names z, x, y] r (SetLanguage.orderedPair 2 3 4) ↔ _
    rw [S.forces_orderedPair]
    exact and_assoc
  simp only [body]
  constructor
  · intro h q hqp
    obtain ⟨r, hrq, x, h⟩ := h q hqp
    obtain ⟨s, hsr, y, hy⟩ := h r le_rfl
    exact ⟨s, hsr.trans hrq, x, y, hy⟩
  · intro h q hqp
    obtain ⟨r, hrq, x, y, hy⟩ := h q hqp
    refine ⟨r, hrq, x, fun s hsr => ⟨s, le_rfl, y, ?_⟩⟩
    exact ⟨S.atomic.mem_mono hsr hy.1, S.atomic.mem_mono hsr hy.2.1,
      S.atomic.eq_mono hsr hy.2.2⟩

/-- The name constructed in the original model forces the internal product specification. -/
theorem forces_cartesianName (p : P) (a b : S.Name) :
    S.Forces ![S.cartesianName a b, a, b] p (SetLanguage.cartesian 0 1 2) := by
  let c := S.cartesianName a b
  have hnames : (![c, a, b] : Fin 3 → S.Name) ∘ ![0, 1, 2] = ![c, a, b] := by
    funext i
    fin_cases i <;> rfl
  change S.Forces ![c, a, b] p (SetLanguage.cartesian 0 1 2)
  simp only [Forces, SetLanguage.cartesian, S.atomic.forceFormula_rename S.atomic_regular, hnames,
    S.atomic.forceFormula_all S.atomic_regular]
  intro z
  have extend : Fin.snoc ![c, a, b] z = ![c, a, b, z] := by
    funext i
    fin_cases i <;> rfl
  rw [extend]
  simp only [Formula.iff, AtomicData.forceFormula_conj, S.atomic.forceFormula_imp S.atomic_regular,
    AtomicData.forceFormula_mem]
  refine ⟨fun q _ h => ?_, fun q _ h => ?_⟩
  · exact (S.forces_productMember ![c, a, b, z] q 1 2 3).mpr
      ((S.mem_cartesianName a b z q).mp h)
  · exact (S.mem_cartesianName a b z q).mpr ((S.forces_productMember ![c, a, b, z] q 1 2 3).mp h)

end SetForcingNames.SymmetricSystem

namespace ConcreteSystem

open MonoidConstruction CardinalParameters DiagramForcing SetForcingNames
open ProductForcing SetForcingNames.SymmetricSystem ForcingQuotient

noncomputable section

set_option maxHeartbeats 600000 in
/-- Package the existing all-rank presentation theorem using only internal witnesses. -/
theorem forces_ordinalProductImages (p : P) : S.Forces ![A] p SetLanguage.ordinalProductImages := by
  change S.atomic.ForceFormula ![A] p SetLanguage.ordinalProductImages
  simp only [SetLanguage.ordinalProductImages, S.atomic.forceFormula_all S.atomic_regular,
    S.atomic.forceFormula_imp S.atomic_regular]
  intro X q _ hX r hrq
  have hvec : Fin.snoc (![A] : Fin 1 → S.Name) X = ![A, X] := by
    funext i
    fin_cases i <;> rfl
  rw [hvec] at hX ⊢
  obtain ⟨s, hsr, x, hx⟩ := (S.forces_nonempty ![A, X] q 1).mp hX r hrq
  obtain ⟨η, f, hf⟩ := ordinal_presentation aleph0_le_μ cardinal_T size_lt T.e complement_cardinal
    (posetCode κ) (posetCode_injective κ) X x s hx
  let ordinal := (Name.check η.toZFSet : S.Name)
  let product := S.cartesianName A ordinal
  refine ⟨s, hsr, ordinal, ?_, ?_⟩
  · have once : Fin.snoc ![A, X] ordinal = ![A, X, ordinal] := by
      funext i
      fin_cases i <;> rfl
    rw [once]
    have env : (![A, X, ordinal] : Fin 3 → S.Name) ∘ ![2] = ![ordinal] ∘ ![0] := by
      funext i
      fin_cases i
      rfl
    change S.Forces ![A, X, ordinal] s (SetLanguage.ordinal 2)
    simpa only [Forces, SetLanguage.ordinal, SetLanguage.transitiveSet, SetLanguage.membershipLinear,
      SetLanguage.membershipWellFounded, S.atomic.forceFormula_rename S.atomic_regular,
      AtomicData.forceFormula_conj, env] using S.forces_checkOrdinal η s
  · intro t hts
    refine ⟨t, le_rfl, product, ?_, ?_⟩
    · have env : Fin.snoc (Fin.snoc (![A, X] : Fin 2 → S.Name) ordinal) product ∘ ![3, 0, 2] =
        ![product, A, ordinal] ∘ ![0, 1, 2] := by
        funext i
        fin_cases i <;> rfl
      change S.Forces (Fin.snoc (Fin.snoc ![A, X] ordinal) product) t (SetLanguage.cartesian 3 0 2)
      simpa only [Forces, SetLanguage.cartesian, S.atomic.forceFormula_rename S.atomic_regular,
        env] using S.forces_cartesianName t A ordinal
    · intro u hut
      refine ⟨u, le_rfl, f, ?_⟩
      have hu : S.Forces ![f, product, X] u (SetLanguage.surjection 0 1 2) :=
        S.atomic.forceFormula_mono (hut.trans hts) hf
      exact (S.forces_surjection (Fin.snoc (Fin.snoc (Fin.snoc ![A, X] ordinal) product) f)
        u 4 3 1).mpr ((S.forces_surjection ![f, product, X] u 0 1 2).mp hu)

set_option maxHeartbeats 600000 in
/-- Package the existing quotient-image theorem for every internal surjection. -/
theorem forces_homogeneousImages (p : P) : S.Forces ![A] p SetLanguage.homogeneousImages := by
  change S.atomic.ForceFormula ![A] p SetLanguage.homogeneousImages
  simp only [SetLanguage.homogeneousImages, S.atomic.forceFormula_all S.atomic_regular,
    S.atomic.forceFormula_imp S.atomic_regular, AtomicData.forceFormula_conj]
  intro B h q _ hh r hrq
  have once : Fin.snoc (Fin.snoc (![A] : Fin 1 → S.Name) B) h = ![A, B, h] := by
    funext i
    fin_cases i <;> rfl
  rw [once] at hh ⊢
  have surj : S.Forces ![h, A, B] r (SetLanguage.surjection 0 1 2) :=
    (S.forces_surjection ![h, A, B] r 0 1 2).mpr
      ((S.forces_surjection ![A, B, h] r 2 0 1).mp (S.atomic.forceFormula_mono hrq hh.1))
  have noWO : S.Forces ![B] r (SetLanguage.wellorderable 0).neg := by
    have atR : S.Forces ![A, B, h] r (SetLanguage.wellorderable 1).neg := by
      change S.atomic.ForceFormula ![A, B, h] r (SetLanguage.wellorderable 1).neg
      rw [S.atomic.forceFormula_imp S.atomic_regular]
      exact fun t htr => hh.2 t (htr.trans hrq)
    have same : (![A, B, h] : Fin 3 → S.Name) ∘ ![1] = ![B] ∘ ![0] := by
      funext i
      fin_cases i
      rfl
    simpa only [Forces, SetLanguage.wellorderable, S.atomic.forceFormula_imp S.atomic_regular,
      S.atomic.forceFormula_rename S.atomic_regular, AtomicData.forceFormula_bot, same] using atR
  obtain ⟨s, hsr, f, hf⟩ := nonwellorderable_image_bijection h B r surj noWO
  refine ⟨s, hsr, f, ?_⟩
  exact ⟨(S.forces_surjection (Fin.snoc ![A, B, h] f) s 3 0 1).mpr
      ((S.forces_surjection ![f, A, B] s 0 1 2).mp hf.1),
    (S.forces_injection (Fin.snoc ![A, B, h] f) s 3 0 1).mpr
      ((S.forces_injection ![f, A, B] s 0 1 2).mp hf.2)⟩

theorem forces_homogeneousGenerator (p : P) :
    S.Forces Fin.elim0 p SetLanguage.homogeneousGenerator := by
  change S.atomic.ForceFormula Fin.elim0 p SetLanguage.homogeneousGenerator
  intro q _
  refine ⟨q, le_rfl, A, ?_⟩
  have vec : Fin.snoc (Fin.elim0 : Fin 0 → S.Name) A = ![A] := by
    funext i
    fin_cases i
    rfl
  rw [vec]
  change S.Forces ![A] q
    ((SetLanguage.nonempty 0).conj (SetLanguage.ordinalProductImages.conj SetLanguage.homogeneousImages))
  refine ⟨(S.forces_nonempty ![A] q 0).mpr ?_, forces_ordinalProductImages q,
    forces_homogeneousImages q⟩
  intro r _
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  exact ⟨r, le_rfl, label aleph0_le_μ (posetCode κ) i,
    label_mem_labelSet aleph0_le_μ (posetCode κ) i r⟩

/-- The original target theory together with existence of the required generator. -/
def homogeneousTarget : Theory := insert SetLanguage.homogeneousGenerator SetLanguage.targetTheory

theorem consistent_homogeneousTarget : Consistent homogeneousTarget := by
  apply S.consistent_of_forces (⊤ : P)
  intro φ hφ
  rcases Set.mem_insert_iff.mp hφ with h | h
  · subst φ
    exact forces_homogeneousGenerator ⊤
  · exact forces_target ⊤ φ h

end
end ConcreteSystem

end OAI.PartitionConsistency
