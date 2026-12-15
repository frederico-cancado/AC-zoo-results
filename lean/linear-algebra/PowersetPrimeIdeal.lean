module

public import FiniteHallUltrafilter

public section

/-!
# Powerset prime ideals and ultrafilter extension

This checks the powerset instance of the Boolean prime ideal argument in the
typed classical metatheory. It does not formalize the principle in internal
ZF or ZFA.
-/

namespace ACZoo.PowersetPrimeIdeal

open Set Filter
open ACZoo.FiniteHallUltrafilter

variable {α : Type*}

/-- Proper ideals in an arbitrary Boolean algebra, written as sets. -/
def ProperBooleanIdeal {B : Type*} [BooleanAlgebra B] (I : Set B) : Prop :=
  ⊥ ∈ I ∧ (∀ a b, a ≤ b → b ∈ I → a ∈ I) ∧
    (∀ a b, a ∈ I → b ∈ I → a ⊔ b ∈ I) ∧ ⊤ ∉ I

/-- The prime ideal extension assertion for one Boolean algebra. -/
def BooleanPrimeIdealExtension (B : Type*) [BooleanAlgebra B] : Prop :=
  ∀ I : Set B, ProperBooleanIdeal I →
    ∃ J, ProperBooleanIdeal J ∧ (∀ a b, a ⊓ b ∈ J → a ∈ J ∨ b ∈ J) ∧ I ⊆ J

/-- Boolean prime ideal extension for all Boolean algebras in one universe. -/
def BooleanPrimeIdealPrinciple.{u} : Prop :=
  ∀ (B : Type u) (boolAlg : BooleanAlgebra B), @BooleanPrimeIdealExtension B boolAlg

/-- A proper ideal of the Boolean algebra of subsets of a type. -/
def ProperSetIdeal (I : Set (Set α)) : Prop :=
  ∅ ∈ I ∧ (∀ A B, A ⊆ B → B ∈ I → A ∈ I) ∧
    (∀ A B, A ∈ I → B ∈ I → A ∪ B ∈ I) ∧ univ ∉ I

/-- A prime proper powerset ideal. -/
def PrimeSetIdeal (I : Set (Set α)) : Prop :=
  ProperSetIdeal I ∧ ∀ A B, A ∩ B ∈ I → A ∈ I ∨ B ∈ I

/-- The Boolean prime ideal principle restricted to the powerset algebra. -/
def PowersetBPI (α : Type*) : Prop :=
  ∀ I : Set (Set α), ProperSetIdeal I →
    ∃ J, PrimeSetIdeal J ∧ I ⊆ J

/-- The general Boolean-algebra formulation specializes to the powerset
prime-ideal principle. -/
theorem powersetBPI_of_booleanPrimeIdealExtension
    (bpi : BooleanPrimeIdealExtension (Set α)) : PowersetBPI α := by
  intro I ideal
  have ideal' : ProperBooleanIdeal I := by
    simpa [ProperBooleanIdeal, ProperSetIdeal] using ideal
  obtain ⟨J, proper, prime, includes⟩ := bpi I ideal'
  refine ⟨J, ?_, includes⟩
  constructor
  · simpa [ProperBooleanIdeal, ProperSetIdeal] using proper
  · simpa using prime

/-- A prime ideal contains exactly one of each complementary pair. -/
theorem prime_compl_iff {I : Set (Set α)} (prime : PrimeSetIdeal I) (A : Set α) :
    Aᶜ ∈ I ↔ A ∉ I := by
  constructor
  · intro hc ha
    apply prime.1.2.2.2
    have both := prime.1.2.2.1 A Aᶜ ha hc
    simpa using both
  · intro ha
    have emptyIntersection : A ∩ Aᶜ ∈ I := by simpa using prime.1.1
    exact (prime.2 A Aᶜ emptyIntersection).resolve_left ha

/-- The powerset Boolean prime ideal principle implies extension of every
proper filter on that type to an ultrafilter. -/
theorem ultrafilterExtension_of_powersetBPI (bpi : PowersetBPI α) :
    UltrafilterExtension α := by
  intro F proper
  let I : Set (Set α) := {A | Aᶜ ∈ F}
  have ideal : ProperSetIdeal I := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (∅ : Set α)ᶜ ∈ F
      simp
    · intro A B sub hB
      exact mem_of_superset hB (compl_subset_compl.mpr sub)
    · intro A B hA hB
      change (A ∪ B)ᶜ ∈ F
      simpa using inter_mem hA hB
    · intro h
      have complementMem : (univ : Set α)ᶜ ∈ F := h
      have impossible : (∅ : Set α) ∈ F := by simpa only [compl_univ] using complementMem
      exact @Filter.empty_notMem α F proper impossible
  obtain ⟨J, prime, includes⟩ := bpi I ideal
  let G : Filter α :=
    { sets := {A | A ∉ J}
      univ_sets := prime.1.2.2.2
      sets_of_superset := by
        intro A B hA sub hB
        exact hA (prime.1.2.1 A B sub hB)
      inter_sets := by
        intro A B hA hB hInter
        exact (prime.2 A B hInter).elim hA hB }
  have complementLaw (A : Set α) : Aᶜ ∉ G ↔ A ∈ G := by
    change ¬ (Aᶜ ∉ J) ↔ A ∉ J
    classical
    simpa only [not_not] using prime_compl_iff prime A
  let U : Ultrafilter α := Ultrafilter.ofComplNotMemIff G complementLaw
  refine ⟨U, ?_⟩
  intro A hA
  change A ∉ J
  have hc : Aᶜ ∈ J := includes (by
    change (Aᶜ)ᶜ ∈ F
    simpa using hA)
  exact (prime_compl_iff prime A).mp hc

/-- Conversely, ultrafilter extension gives a prime extension of every
proper powerset ideal. -/
theorem powersetBPI_of_ultrafilterExtension (extend : UltrafilterExtension α) :
    PowersetBPI α := by
  intro I ideal
  let F : Filter α :=
    { sets := {A | Aᶜ ∈ I}
      univ_sets := by simpa using ideal.1
      sets_of_superset := by
        intro A B hA sub
        exact ideal.2.1 Bᶜ Aᶜ (compl_subset_compl.mpr sub) hA
      inter_sets := by
        intro A B hA hB
        change (A ∩ B)ᶜ ∈ I
        simpa using ideal.2.2.1 Aᶜ Bᶜ hA hB }
  have proper : F.NeBot := by
    refine ⟨fun eq => ?_⟩
    have emptyMem : (∅ : Set α) ∈ F := Filter.empty_mem_iff_bot.mpr eq
    have bad : (univ : Set α) ∈ I := by
      change (∅ : Set α)ᶜ ∈ I at emptyMem
      simpa using emptyMem
    exact ideal.2.2.2 bad
  obtain ⟨U, hU⟩ := extend F proper
  let J : Set (Set α) := {A | Aᶜ ∈ U}
  have Jideal : ProperSetIdeal J := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (∅ : Set α)ᶜ ∈ U
      rw [compl_empty]
      exact Ultrafilter.mem_coe.mp (show (univ : Set α) ∈ (U : Filter α) from univ_mem)
    · intro A B sub hB
      exact mem_of_superset hB (compl_subset_compl.mpr sub)
    · intro A B hA hB
      change (A ∪ B)ᶜ ∈ U
      change Aᶜ ∈ U at hA
      change Bᶜ ∈ U at hB
      rw [compl_union]
      exact Ultrafilter.mem_coe.mp
        (Filter.inter_mem (Ultrafilter.mem_coe.mpr hA) (Ultrafilter.mem_coe.mpr hB))
    · intro h
      have bad : (∅ : Set α) ∈ U := by
        change (univ : Set α)ᶜ ∈ U at h
        simpa only [compl_univ] using h
      exact U.empty_notMem bad
  have Jprime : PrimeSetIdeal J := by
    refine ⟨Jideal, ?_⟩
    intro A B h
    change (A ∩ B)ᶜ ∈ U at h
    have disjunction : Aᶜ ∈ U ∨ Bᶜ ∈ U := by
      apply (Ultrafilter.union_mem_iff).mp
      simpa using h
    exact disjunction
  refine ⟨J, Jprime, ?_⟩
  intro A hA
  change Aᶜ ∈ U
  apply hU
  change (Aᶜ)ᶜ ∈ I
  simpa using hA

/-- For a powerset algebra, prime-ideal extension and ultrafilter extension
are equivalent as typed principles. -/
theorem powersetBPI_iff_ultrafilterExtension :
    PowersetBPI α ↔ UltrafilterExtension α :=
  ⟨ultrafilterExtension_of_powersetBPI, powersetBPI_of_ultrafilterExtension⟩

/-- Powerset prime-ideal extensions on the relevant matching spaces imply
equipotence of two supplied independent, mutually spanning families. -/
theorem algebraicFamilies_equipotent_of_powersetBPI
    (K L : Type*) [Field K] [Field L] [Algebra K L] [DecidableEq L]
    {B C : Set L} (independentB : AlgebraicIndepOn K id B)
    (independentC : AlgebraicIndepOn K id C)
    (spanBC : ∀ b ∈ B, IsAlgebraic (IntermediateField.adjoin K C) b)
    (spanCB : ∀ c ∈ C, IsAlgebraic (IntermediateField.adjoin K B) c)
    (bpiBC : ∀ family : B → Finset L, PowersetBPI (PartialMatching family))
    (bpiCB : ∀ family : C → Finset L, PowersetBPI (PartialMatching family)) :
    Nonempty (B ≃ C) := by
  classical
  exact algebraicFamilies_equipotent_of_ultrafilterExtensions K L independentB independentC
    spanBC spanCB (fun family => ultrafilterExtension_of_powersetBPI (bpiBC family))
    (fun family => ultrafilterExtension_of_powersetBPI (bpiCB family))

/-- The Boolean prime ideal extension assertion on the two families of
matching powersets suffices for the algebraic equipotence argument. -/
theorem algebraicFamilies_equipotent_of_booleanPrimeIdeal
    (K L : Type*) [Field K] [Field L] [Algebra K L] [DecidableEq L]
    {B C : Set L} (independentB : AlgebraicIndepOn K id B)
    (independentC : AlgebraicIndepOn K id C)
    (spanBC : ∀ b ∈ B, IsAlgebraic (IntermediateField.adjoin K C) b)
    (spanCB : ∀ c ∈ C, IsAlgebraic (IntermediateField.adjoin K B) c)
    (bpiBC : ∀ family : B → Finset L,
      BooleanPrimeIdealExtension (Set (PartialMatching family)))
    (bpiCB : ∀ family : C → Finset L,
      BooleanPrimeIdealExtension (Set (PartialMatching family))) :
    Nonempty (B ≃ C) := by
  classical
  exact algebraicFamilies_equipotent_of_powersetBPI K L independentB independentC spanBC spanCB
    (fun family => powersetBPI_of_booleanPrimeIdealExtension (bpiBC family))
    (fun family => powersetBPI_of_booleanPrimeIdealExtension (bpiCB family))

/-- Two supplied transcendence bases are equipotent assuming prime-ideal
extension on the Boolean algebras of their finite-matching spaces. -/
theorem transcendenceBases_equipotent_of_booleanPrimeIdeal
    (K L : Type*) [Field K] [Field L] [Algebra K L] [DecidableEq L]
    {B C : Set L}
    (basisB : IsTranscendenceBasis K ((↑) : B → L))
    (basisC : IsTranscendenceBasis K ((↑) : C → L))
    (bpiBC : ∀ family : B → Finset L,
      BooleanPrimeIdealExtension (Set (PartialMatching family)))
    (bpiCB : ∀ family : C → Finset L,
      BooleanPrimeIdealExtension (Set (PartialMatching family))) :
    Nonempty (B ≃ C) := by
  classical
  have indB : AlgebraicIndepOn K id B := basisB.1
  have indC : AlgebraicIndepOn K id C := basisC.1
  have rangeB : Set.range ((↑) : B → L) = B := by
    ext x
    exact ⟨fun ⟨b, eq⟩ => eq ▸ b.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have rangeC : Set.range ((↑) : C → L) = C := by
    ext x
    exact ⟨fun ⟨c, eq⟩ => eq ▸ c.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have algB : Algebra.IsAlgebraic (IntermediateField.adjoin K B) L := by
    rw [← rangeB]
    exact basisB.isAlgebraic_field
  have algC : Algebra.IsAlgebraic (IntermediateField.adjoin K C) L := by
    rw [← rangeC]
    exact basisC.isAlgebraic_field
  exact algebraicFamilies_equipotent_of_booleanPrimeIdeal K L indB indC
    (fun b _ => algC.isAlgebraic b) (fun c _ => algB.isAlgebraic c) bpiBC bpiCB

/-- In the typed setting, the Boolean prime ideal principle in the ambient
universe implies that any two supplied transcendence bases are equipotent. -/
theorem transcendenceBases_equipotent_of_BPI.{u, v}
    (K : Type v) (L : Type u) [Field K] [Field L] [Algebra K L] [DecidableEq L]
    {B C : Set L}
    (basisB : IsTranscendenceBasis K ((↑) : B → L))
    (basisC : IsTranscendenceBasis K ((↑) : C → L))
    (bpi : BooleanPrimeIdealPrinciple.{u}) :
    Nonempty (B ≃ C) := by
  classical
  apply transcendenceBases_equipotent_of_booleanPrimeIdeal K L basisB basisC
  · intro family
    exact bpi (Set (PartialMatching family)) inferInstance
  · intro family
    exact bpi (Set (PartialMatching family)) inferInstance

/-- info: 'ACZoo.PowersetPrimeIdeal.powersetBPI_iff_ultrafilterExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms powersetBPI_iff_ultrafilterExtension

/-- info: 'ACZoo.PowersetPrimeIdeal.algebraicFamilies_equipotent_of_powersetBPI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms algebraicFamilies_equipotent_of_powersetBPI

/-- info: 'ACZoo.PowersetPrimeIdeal.algebraicFamilies_equipotent_of_booleanPrimeIdeal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms algebraicFamilies_equipotent_of_booleanPrimeIdeal

/-- info: 'ACZoo.PowersetPrimeIdeal.transcendenceBases_equipotent_of_booleanPrimeIdeal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transcendenceBases_equipotent_of_booleanPrimeIdeal

/-- info: 'ACZoo.PowersetPrimeIdeal.transcendenceBases_equipotent_of_BPI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms transcendenceBases_equipotent_of_BPI

end ACZoo.PowersetPrimeIdeal
