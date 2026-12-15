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

/-- info: 'ACZoo.PowersetPrimeIdeal.powersetBPI_iff_ultrafilterExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms powersetBPI_iff_ultrafilterExtension

/-- info: 'ACZoo.PowersetPrimeIdeal.algebraicFamilies_equipotent_of_powersetBPI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms algebraicFamilies_equipotent_of_powersetBPI

end ACZoo.PowersetPrimeIdeal
