import InternalOrdinalPairBases
import InternalCardinalNormalForm
import InternalFinitePreimages

/-!
# Transferring a finite ordinal-pair basis to a family of sets

An internal surjective profile graph assigns ordinal-pair normal forms to
the members of the family. A finite coinitial subset of the profile range
has a finite sample of preimages. Inclusion in the two ordinal coordinates
gives the required internal injections.
-/

namespace OAI.PartitionConsistency.InternalFiniteBasisTransfer

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalOrdinalPairBases InternalCardinalNormalForm InternalFinitePreimages

variable {M : Type*} (E : M → M → Prop)

theorem exists_finiteBasis_of_profileGraph (model : Models E ZF) {A l r family profiles f : M}
    (surj : Realize E ![f, family, profiles] (surjection 0 1 2))
    (normal : ∀ X p, E X family → EdgeSpec E f X p → ∃ α β, OrderedPairSpec E p α β ∧
      Realize E ![α] (ordinal 0) ∧ Realize E ![β] (ordinal 0) ∧ CardinalForm E A l r X α β) :
    ∃ sample, (∀ X, E X sample → E X family) ∧ Realize E ![sample] finiteFormula ∧
      ∀ X, E X family → ∃ Y, E Y sample ∧ ∃ h, Realize E ![h, Y, X] (injection 0 1 2) := by
  have surjF := (realize_surjection E ![f, family, profiles] 0 1 2).mp surj
  have mapF := (realize_mapsTo E ![f, family, profiles] 0 1 2).mp surjF.1
  have applyF := ((realize_functionOn E ![f, family] 0 1).mp mapF.1).2
  have ordPairs (p : M) (hp : E p profiles) : ∃ α β, OrderedPairSpec E p α β ∧
      Realize E ![α] (ordinal 0) ∧ Realize E ![β] (ordinal 0) := by
    obtain ⟨X, hX, edge⟩ := surjF.2 p hp
    obtain ⟨α, β, pair, hα, hβ, _⟩ := normal X p hX edge
    exact ⟨α, β, pair, hα, hβ⟩
  obtain ⟨R, subset, finiteR, coinitial⟩ := exists_finiteCoinitial_of_ordinalPairs E model ordPairs
  obtain ⟨sample, subSample, finiteSample, preimages⟩ :=
    exists_finitePreimageSample E model surj subset finiteR
  refine ⟨sample, subSample, finiteSample, fun X hX => ?_⟩
  obtain ⟨p, ep, _⟩ := applyF X hX
  obtain ⟨q, hq, le⟩ := coinitial p (mapF.2 X p hX ep)
  obtain ⟨Y, hY, eq⟩ := preimages q hq
  obtain ⟨α, β, pairP, hα, hβ, profileX⟩ := normal X p hX ep
  obtain ⟨α', β', pairQ, _, _, profileY⟩ := normal Y q (subSample Y hY) eq
  obtain ⟨u, v, x, y, lo, hi, leA, leB⟩ := le
  obtain ⟨eu, ev⟩ := orderedPair_injective E lo pairQ
  obtain ⟨ex, ey⟩ := orderedPair_injective E hi pairP
  subst u
  subst v
  subst x
  subst y
  exact ⟨Y, hY, embeds_of_profile_le E model profileY profileX hα hβ leA leB⟩

end OAI.PartitionConsistency.InternalFiniteBasisTransfer
