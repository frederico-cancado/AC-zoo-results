import InternalOwnerGraph

/-!
# The internal set of offered points

Separation collects points receiving at least one offer. If every proposal in
an ordinal-indexed character list is rejected, all earlier proposals are
rejected and every block in that list is covered by this set.
-/

namespace OAI.PartitionConsistency.InternalOfferedPoints

open Formula SetLanguage InternalGraphs InternalAntichains InternalOwnerGraph

variable {M : Type*} (E : M → M → Prop)

def hasOfferAt {n : ℕ} (earlier block : Formula (n + 2)) : Formula (n + 3) :=
  .ex (offersPoint earlier block)

theorem realize_hasOfferAt {n : ℕ} (earlier block : Formula (n + 2))
    (v : Fin n → M) (s r c : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc v s) r) c) (hasOfferAt earlier block) ↔
      ∃ x, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) c) x)
        (offersPoint earlier block) := by
  rfl

/-- The offered points in any supplied carrier form a set of the model. -/
theorem exists_offeredPoints {n : ℕ} (model : Models E ZF)
    (earlier block : Formula (n + 2)) (v : Fin n → M) (s r carrier : M) :
    ∃ points, ∀ c, E c points ↔ E c carrier ∧
      ∃ x, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) c) x)
        (offersPoint earlier block) := by
  let params : Fin (n + 2) → M := Fin.snoc (Fin.snoc v s) r
  obtain ⟨points, hp⟩ := (realize_separation E (hasOfferAt earlier block)).mp
    (model _ (IsZFAxiom.separation (hasOfferAt earlier block))) params carrier
  exact ⟨points, fun c => (hp c).trans (and_congr_right fun _ => realize_hasOfferAt E earlier block v s r c)⟩

/-- If all proposals in one character's ordinal list are rejected, their
blocks are contained in the offered-point set. -/
theorem blocks_offered_of_all_rejected {n : ℕ}
    (earlier block : Formula (n + 2)) (v : Fin n → M)
    (s r theta proposals blocks carrier points : M)
    (proposalMember : ∀ i x, E i theta → EdgeSpec E proposals i x → E x s)
    (earlierSpec : ∀ i x y, E i theta → EdgeSpec E proposals i x →
      (Realize E (Fin.snoc (Fin.snoc v x) y) earlier ↔ ∃ j, E j i ∧ EdgeSpec E proposals j y))
    (earlierInTheta : ∀ i j, E i theta → E j i → E j theta)
    (blockSpec : ∀ i x set, E i theta → EdgeSpec E proposals i x → EdgeSpec E blocks i set →
      ∀ c, Realize E (Fin.snoc (Fin.snoc v x) c) block ↔ E c set)
    (blockSub : ∀ i set, E i theta → EdgeSpec E blocks i set → ∀ c, E c set → E c carrier)
    (proposalTotal : ∀ i, E i theta → ∃ x, EdgeSpec E proposals i x)
    (pointSpec : ∀ c, E c points ↔ E c carrier ∧
      ∃ x, Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v s) r) c) x)
        (offersPoint earlier block))
    (allRejected : ∀ i x, E i theta → EdgeSpec E proposals i x → E x r) :
    ∀ i set, E i theta → EdgeSpec E blocks i set → ∀ c, E c set → E c points := by
  intro i set hi setEdge c hc
  obtain ⟨x, edge⟩ := proposalTotal i hi
  apply (pointSpec c).mpr
  refine ⟨blockSub i set hi setEdge c hc, x, (realize_offersPoint E earlier block v s r c x).mpr ?_⟩
  refine ⟨⟨proposalMember i x hi edge, ?_⟩, (blockSpec i x set hi edge setEdge c).mpr hc⟩
  intro y before
  obtain ⟨j, ji, jy⟩ := (earlierSpec i x y hi edge).mp before
  exact allRejected j y (earlierInTheta i j hi ji) jy

end OAI.PartitionConsistency.InternalOfferedPoints
