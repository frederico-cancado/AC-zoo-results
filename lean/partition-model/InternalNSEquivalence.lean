import InternalNSChoice
import InternalNSTreeForward

/-!
# Nielsen–Schreier is equivalent to the axiom of choice over first-order ZF

The two statements formalized here are the subgroup and normal-subgroup
equivalences in Frederico Cançado's *Nielsen–Schreier and the axiom of choice
over ZF*. Both use
internal group tables and the universal mapping property. The reverse proof
uses finite detection in place of the manuscript's cyclic weight comparison.

We first verify the equivalences in every model of ZF. Countable-model
completeness for the membership language then gives the existence of
finite first-order derivations. Choice is used in the surrounding Lean
metatheory. It is absent from the object theory `ZF`.
-/

namespace OAI.PartitionConsistency.InternalNSEquivalence

open Formula SetLanguage InternalNSPrinciples InternalNSChoice InternalNSTree

variable {M : Type*} (E : M → M → Prop)

/-- Subgroup freeness is equivalent to ordinary Choice. -/
def nielsenSchreierIffAC : Sentence := nielsenSchreier.iff AC

/-- Freeness of all normal subgroups of free groups is equivalent to Choice. -/
def normalNielsenSchreierIffAC : Sentence := normalNielsenSchreier.iff AC

theorem ns_iff_ac (model : Models E ZF) :
    NielsenSchreier E ↔ Realize E Fin.elim0 AC :=
  ⟨ac_of_ns E model, ac_implies_ns E model⟩

theorem normal_ns_iff_ac (model : Models E ZF) :
    NormalNielsenSchreier E ↔ Realize E Fin.elim0 AC :=
  ⟨ac_of_normal_ns E model, fun choice => normal_of_ns E (ac_implies_ns E model choice)⟩

theorem realize_nielsenSchreierIffAC (model : Models E ZF) :
    Realize E Fin.elim0 nielsenSchreierIffAC := by
  have h := (realize_nielsenSchreier E).trans (ns_iff_ac E model)
  exact ⟨h.mp, h.mpr⟩

theorem realize_normalNielsenSchreierIffAC (model : Models E ZF) :
    Realize E Fin.elim0 normalNielsenSchreierIffAC := by
  have h := (realize_normalNielsenSchreier E).trans (normal_ns_iff_ac E model)
  exact ⟨h.mp, h.mpr⟩

private theorem derive (p : Sentence)
    (valid : ∀ {N : Type} (R : N → N → Prop), Models R ZF → Realize R Fin.elim0 p) :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 p) := by
  classical
  let T : Theory := insert p.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun q hq => model q (Set.mem_insert_of_mem _ hq)
    exact model p.neg (Set.mem_insert _ _) (valid member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

/-- ZF proves that every subgroup of a free group is free if and only if AC holds. -/
theorem derives_nielsenSchreierIffAC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 nielsenSchreierIffAC) :=
  derive nielsenSchreierIffAC realize_nielsenSchreierIffAC

/-- The same first-order derivability result with only normal subgroups. -/
theorem derives_normalNielsenSchreierIffAC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 normalNielsenSchreierIffAC) :=
  derive normalNielsenSchreierIffAC realize_normalNielsenSchreierIffAC

end OAI.PartitionConsistency.InternalNSEquivalence
