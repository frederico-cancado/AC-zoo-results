import InternalPowersetOperations

/-!
# Ideals on internal operation tables

The ordinary order-theoretic definition of a proper ideal and its prime
extension, applied to internal operation tables. The bridge below verifies
that these definitions specialize to the existing powerset ideal predicates.
This does not itself encode or prove the global Boolean prime ideal theorem.
-/

namespace OAI.PartitionConsistency.InternalBooleanIdeals

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
  InternalSetOperations InternalPowersetDuality InternalPowersetOperations
  InternalDiscreteCoverEquivalence InternalWordFold

variable {M : Type*} (E : M → M → Prop)

def TableIdeal (carrier meet join zero one ideal : M) : Prop :=
  (∀ A, E A ideal → E A carrier) ∧ E zero ideal ∧ ¬ E one ideal ∧
  (∀ A B, E A carrier → E B ideal → StepValue E meet A B A → E A ideal) ∧
  ∀ A B C, E A ideal → E B ideal → StepValue E join A B C → E C ideal

def TablePrimeIdeal (carrier meet join zero one ideal : M) : Prop :=
  TableIdeal E carrier meet join zero one ideal ∧
  ∀ A B C, E A carrier → E B carrier → StepValue E meet A B C →
    E C ideal → E A ideal ∨ E B ideal

/-- The operation-table definition agrees with the powerset definition in any
ZF model when the operation tables compute intersection and union. -/
theorem tableIdeal_iff_powersetIdeal (model : Models E ZF)
    {space power meet join zero ideal : M}
    (powerSpec : ∀ A, E A power ↔ ∀ x, E x A → E x space)
    (zeroSpec : ∀ x, ¬ E x zero)
    (meetSpec : ∀ A B C, E A power → E B power →
      (StepValue E meet A B C ↔ SetOperation E false A B C))
    (joinSpec : ∀ A B C, E A power → E B power →
      (StepValue E join A B C ↔ SetOperation E true A B C)) :
    TableIdeal E power meet join zero space ideal ↔ ProperIdeal E space ideal := by
  constructor
  · rintro ⟨sub, hz, proper, down, union⟩
    refine ⟨fun A h => (powerSpec A).mp (sub A h), ?_, proper, ?_, ?_⟩
    · intro empty he
      have eq : empty = zero := model_extensionality E model fun x =>
        ⟨fun h => (he x h).elim, fun h => (zeroSpec x h).elim⟩
      exact eq ▸ hz
    · intro A B hB hAB
      have hAp : E A power := (powerSpec A).mpr fun x h => (powerSpec B).mp (sub B hB) x (hAB x h)
      have hBp : E B power := sub B hB
      apply down A B hAp hB
      apply (meetSpec A B A hAp hBp).mpr
      intro x
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun h => ⟨h, hAB x h⟩, And.left⟩
    · intro A B hA hB
      obtain ⟨C, spec⟩ := exists_binaryUnion E model A B
      refine ⟨C, spec, union A B C hA hB ?_⟩
      exact (joinSpec A B C (sub A hA) (sub B hB)).mpr spec
  · intro h
    refine ⟨fun A hA => (powerSpec A).mpr (h.1 A hA), h.2.1 zero zeroSpec,
      h.2.2.1, ?_, ?_⟩
    · intro A B hA hB step
      have inter := (meetSpec A B A hA ((powerSpec B).mpr (h.1 B hB))).mp step
      exact h.2.2.2.1 A B hB fun x hx => ((inter x).mp hx).2
    · intro A B C hA hB step
      obtain ⟨D, specD, hD⟩ := h.2.2.2.2 A B hA hB
      have specC := (joinSpec A B C ((powerSpec A).mpr (h.1 A hA))
        ((powerSpec B).mpr (h.1 B hB))).mp step
      have eq : D = C := model_extensionality E model fun x => (specD x).trans (specC x).symm
      exact eq ▸ hD

/-- Prime ideals also agree under the same powerset operation tables. -/
theorem tablePrimeIdeal_iff_powersetPrimeIdeal (model : Models E ZF)
    {space power meet join zero ideal : M}
    (powerSpec : ∀ A, E A power ↔ ∀ x, E x A → E x space)
    (zeroSpec : ∀ x, ¬ E x zero)
    (meetSpec : ∀ A B C, E A power → E B power →
      (StepValue E meet A B C ↔ SetOperation E false A B C))
    (joinSpec : ∀ A B C, E A power → E B power →
      (StepValue E join A B C ↔ SetOperation E true A B C)) :
    TablePrimeIdeal E power meet join zero space ideal ↔ PrimeIdeal E space ideal := by
  rw [TablePrimeIdeal, PrimeIdeal, tableIdeal_iff_powersetIdeal E model powerSpec zeroSpec meetSpec joinSpec]
  constructor
  · rintro ⟨hi, prime⟩
    refine ⟨hi, ?_⟩
    intro A B C hA hB inter hC
    exact prime A B C ((powerSpec A).mpr hA) ((powerSpec B).mpr hB)
      ((meetSpec A B C ((powerSpec A).mpr hA) ((powerSpec B).mpr hB)).mpr inter) hC
  · rintro ⟨hi, prime⟩
    refine ⟨hi, ?_⟩
    intro A B C hA hB step hC
    exact prime A B C ((powerSpec A).mp hA) ((powerSpec B).mp hB)
      ((meetSpec A B C hA hB).mp step) hC

end OAI.PartitionConsistency.InternalBooleanIdeals
