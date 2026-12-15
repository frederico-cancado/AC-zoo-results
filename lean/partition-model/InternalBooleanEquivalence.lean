import InternalBooleanFormulas
import InternalBooleanCones

/-! First-order ZF equivalence of Boolean prime-ideal extension and the
ultrafilter-extension principle for the displayed operation-table encoding. -/

namespace OAI.PartitionConsistency.InternalBooleanEquivalence

open Formula SetLanguage InternalBooleanFormulas InternalBooleanCones
  InternalPowersetPrinciples

variable {M : Type*} (E : M → M → Prop)

def booleanBPIIffUltrafilterExtension : Sentence :=
  booleanPrimeIdealFormula.iff ultrafilterExtensionFormula

/-- The encoded equivalence holds in every model of ZF. -/
theorem realize_booleanBPIIffUltrafilterExtension (model : Models E ZF) :
    Realize E Fin.elim0 booleanBPIIffUltrafilterExtension := by
  change (Realize E Fin.elim0 booleanPrimeIdealFormula →
      Realize E Fin.elim0 ultrafilterExtensionFormula) ∧
    (Realize E Fin.elim0 ultrafilterExtensionFormula →
      Realize E Fin.elim0 booleanPrimeIdealFormula)
  have iff := booleanPrimeIdealExtension_iff_ultrafilterExtension E model
  exact ⟨fun h => (realize_ultrafilterExtensionFormula E).mpr
      (iff.mp ((realize_booleanPrimeIdealFormula E).mp h)),
    fun h => (realize_booleanPrimeIdealFormula E).mpr
      (iff.mpr ((realize_ultrafilterExtensionFormula E).mp h))⟩

/-- A finite first-order derivation of the encoded equivalence from ZF. -/
theorem derives_booleanBPIIffUltrafilterExtension :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 booleanBPIIffUltrafilterExtension) := by
  classical
  let sentence := booleanBPIIffUltrafilterExtension
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _)
      (realize_booleanBPIIffUltrafilterExtension member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalBooleanEquivalence
