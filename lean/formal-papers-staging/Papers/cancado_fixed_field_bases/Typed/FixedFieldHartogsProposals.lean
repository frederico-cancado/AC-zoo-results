/-
Adapted from Frederico Cançado’s AC ZOO archive: lean/linear-algebra/FixedFieldHartogsProposals.lean
Repository: https://github.com/frederico-cancado/AC-zoo-results
Source revision: 9c014f843f3ed467e6e704ec64581d160e37fcd2
Source material is licensed CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
The source formalization was developed with Codex assistance. This adaptation changes
module paths and namespaces, and removes in-source axiom reports for package tooling.
-/

module

public import Papers.cancado_fixed_field_bases.Typed.FixedFieldLongProposals
public import Papers.cancado_fixed_field_bases.Typed.FixedFieldOrdinalLabels


/-!
# Proposals indexed by the Hartogs bound

The proper initial segments of the Hartogs ordinal used in Section 2 have
too few finite labels and ranks to code the full ordinal. This supplies the
nonembedding at each stage of the recursive list of proposals. These proofs
use Mathlib's ambient metatheory.
-/

@[expose] public section

namespace Papers.cancado_fixed_field_bases

namespace ACZoo.FixedFieldLinear

open Cardinal Ordinal

universe u

/-- The indices of the full proposal list cannot embed into finite labels and
ranks formed using the proper initial segment below `i`. -/
theorem finiteLabelHartogs_noEmbedding_earlier (A : Type u) (i : (finiteLabelHartogs A).ToType) :
    ¬ Nonempty ((finiteLabelHartogs A).ToType ↪ Finset (Set.Iio i) × ℕ) := by
  let θ := finiteLabelHartogs A
  let ξ := typein ((· < ·) : θ.ToType → θ.ToType → Prop) i
  have earlier : ξ < θ := by
    have h := typein_lt_type ((· < ·) : θ.ToType → θ.ToType → Prop) i
    rwa [type_toType] at h
  have cardEarlier : #(Set.Iio i) = ξ.card :=
    (card_typein (r := ((· < ·) : θ.ToType → θ.ToType → Prop)) i).symm
  obtain ⟨initial, uncountable⟩ := finiteLabelHartogs_initial A
  have below : #(Finset (Set.Iio i) × ℕ) < #θ.ToType := by
    rw [finiteLabelCardinal, cardEarlier, mk_toType, max_lt_iff, ← card_omega0]
    exact ⟨initial.card_lt_card.mpr earlier, initial.card_lt_card.mpr uncountable⟩
  exact fun embedding => below.not_ge ((le_def _ _).mpr embedding)

variable (A : Type u) {F C J : Type*} [Field F]
variable {vectors : (finiteLabelHartogs A).ToType → C →₀ F}
variable {operators : J → (C →₀ F) →ₗ[F] C →₀ F} {character : J → F}

/-- The canonical list of proposals for an independent family indexed by the
Hartogs bound of the finite character labels and natural ranks. -/
noncomputable def hartogsEligibleProposals
    (independent : LinearIndependent F vectors)
    (eigen : ∀ i j, operators j (vectors i) = character j • vectors i) :
    (finiteLabelHartogs A).ToType → Finset C :=
  longEligibleProposals independent eigen (finiteLabelHartogs_noEmbedding_earlier A)

/-- At the manuscript's Hartogs bound the proposals are pairwise disjoint,
nonempty, finite, and eligible for their character. -/
theorem hartogsEligibleProposals_spec [DecidableEq C]
    (independent : LinearIndependent F vectors)
    (eigen : ∀ i j, operators j (vectors i) = character j • vectors i) :
    let proposals := hartogsEligibleProposals A independent eigen
    (∀ i, (proposals i).Nonempty) ∧ Pairwise (fun i j => Disjoint (proposals i) (proposals j)) ∧
      ∀ i c, c ∈ proposals i → character ∈ EligibleAt operators c :=
  longEligibleProposals_spec independent eigen (finiteLabelHartogs_noEmbedding_earlier A)



end ACZoo.FixedFieldLinear

end Papers.cancado_fixed_field_bases
