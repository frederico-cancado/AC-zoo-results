import InternalHomogeneousNormalForm
import InternalCardinalProfiles
import InternalFiniteBasisTransfer
import InternalDescendingSequences

/-!
# Finite bases from the homogeneous-generator hypotheses

The internal normal form, least ordinal profiles, finite ordinal-pair basis,
and finite preimage sample give the central implication of the October 7
report. The original symmetric model then supplies the hypotheses together
with the partition principle and failure of Choice.
-/

namespace OAI.PartitionConsistency.InternalHomogeneousFiniteBasis

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices
open InternalCardinalNormalForm InternalCardinalProfiles InternalHomogeneousNormalForm
open InternalFiniteBasisTransfer InternalDescendingSequences

variable {M : Type*} (E : M → M → Prop)

theorem finiteBasis_of_homogeneousGenerator (model : Models E ZF)
    (choice : Realize E Fin.elim0 ACwo) (generator : Realize E Fin.elim0 homogeneousGenerator) :
    Realize E Fin.elim0 finiteBasis := by
  obtain ⟨A, _, presentations, homogeneous⟩ := generator
  have envA : Fin.snoc (Fin.elim0 : Fin 0 → M) A = ![A] := by
    funext i
    fin_cases i
    rfl
  rw [envA] at presentations homogeneous
  obtain ⟨l, r, distinct⟩ := exists_distinctTags E model
  intro family _
  obtain ⟨graph, profiles, surj, exactEdges, _⟩ := collect_profiles E model
    (A := A) (l := l) (r := r) (family := family)
    (fun X _ => exists_cardinalForm E model choice presentations homogeneous distinct X)
  obtain ⟨sample, sub, finite, coinitial⟩ := exists_finiteBasis_of_profileGraph E model
    (A := A) (l := l) (r := r) surj (by
    intro X p _ edge
    obtain ⟨a, b, pair, hA, hB, form, _, _⟩ := ((exactEdges X p).mp edge).2
    exact ⟨a, b, pair, hA, hB, form⟩)
  let env : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 family) sample
  exact ⟨sample, (realize_subset E env 1 0).mpr sub,
    (realize_finiteSet E env 1).mpr finite, (realize_coinitial E env 1 0).mpr coinitial⟩

def finiteBasisImplication : Sentence := (ACwo.conj homogeneousGenerator).imp finiteBasis

theorem derives_finiteBasisImplication : ∃ n, Derives (ZF.at n) (rename Fin.elim0 finiteBasisImplication) := by
  classical
  let T : Theory := insert finiteBasisImplication.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    apply model finiteBasisImplication.neg (Set.mem_insert _ _)
    intro both
    exact finiteBasis_of_homogeneousGenerator member zf both.1 both.2
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

def finiteBasisTarget : Theory := insert finiteBasis
  (insert noDescendingSequences (insert antichainsFinite targetTheory))

/-- The original partition-principle model also gives finite bases, no
descending sequences, and finiteness of cardinal antichains. -/
theorem consistent_finiteBasisTarget : Consistent finiteBasisTarget := by
  classical
  obtain ⟨T, hNonempty, _, member, model⟩ :=
    Completeness.exists_countable_model ConcreteSystem.consistent_homogeneousTarget
  have target : Models member targetTheory := fun p hp => model p (Set.mem_insert_of_mem _ hp)
  have zf : Models member ZF := fun p hp => target p (Set.mem_union_left _ hp)
  have hChoice := target ACwo (Set.mem_union_right _ (by simp))
  have hGenerator := model homogeneousGenerator (Set.mem_insert _ _)
  have finite := finiteBasis_of_homogeneousGenerator member zf hChoice hGenerator
  apply @consistent_of_model T hNonempty member finiteBasisTarget
  intro p hp
  simp only [finiteBasisTarget, Set.mem_insert_iff] at hp
  rcases hp with eq | eq | eq | hp
  · exact eq.symm ▸ finite
  · exact eq.symm ▸ noDescendingSequences_of_finiteBasis member zf finite
  · exact eq.symm ▸ antichainsFinite_of_finiteBasis member zf finite
  · exact target p hp

end OAI.PartitionConsistency.InternalHomogeneousFiniteBasis
