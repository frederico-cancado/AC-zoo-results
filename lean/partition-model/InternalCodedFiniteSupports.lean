import InternalSubsetLexOrder
import InternalFiniteSupportSections

/-!
# Choice from finite supports over ordinal-powerset-coded domains

Section 3 of Frederico Cançado's fixed-field bases preprint constructs finite
support sets meeting the fibers of a surjection. This module composes that
support principle with the internal lexicographic order and the section-to-AC
derivation.
-/

namespace OAI.PartitionConsistency.InternalCodedFiniteSupports

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalPowerSets InternalCodedSections InternalSubsetLexOrder InternalFiniteSupportSections

variable {M : Type*} (E : M → M → Prop)

def FiniteSupportWitness (domain codomain projection supports : M) : Prop :=
  Realize E ![supports, codomain] (functionOn 0 1) ∧
  (∀ i s, E i codomain → EdgeSpec E supports i s →
    Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x domain) ∧
  ∀ i s, E i codomain → EdgeSpec E supports i s →
    ∃ x, E x s ∧ EdgeSpec E projection x i

def CodedFiniteSupportPrinciple : Prop :=
  ∀ domain codomain projection, Realize E ![projection, domain, codomain] (surjection 0 1 2) →
    CodedByOrdinalPowerset E domain →
      ∃ supports, FiniteSupportWitness E domain codomain projection supports

/-- A coded finite-support witness gives an internal right inverse. -/
theorem section_of_coded_finiteSupports (model : Models E ZF) {domain codomain projection supports : M}
    (coding : CodedByOrdinalPowerset E domain)
    (witness : FiniteSupportWitness E domain codomain projection supports) :
    ∃ sectionGraph, Section E projection domain codomain sectionGraph := by
  obtain ⟨kappa, power, graph, ord, powerSpec, inj⟩ := coding
  obtain ⟨relation, linear⟩ := exists_order_of_subsetEmbedding E model ord powerSpec inj
  exact section_of_finiteSupports E model linear witness.1 witness.2.1 witness.2.2

/-- The finite-support consequence of the fixed-field argument entails AC
in every model of ZF. -/
theorem AC_of_codedFiniteSupports (model : Models E ZF) (principle : CodedFiniteSupportPrinciple E) :
    Realize E Fin.elim0 AC := by
  apply AC_of_codedSections E model
  intro domain codomain projection onto coding
  obtain ⟨supports, witness⟩ := principle domain codomain projection onto coding
  exact section_of_coded_finiteSupports E model coding witness

/-- Internal graph of finite subsets meeting the corresponding fibers. -/
def finiteSupportWitness {n : ℕ} (domain codomain projection supports : Fin n) : Formula n :=
  let body : Formula 4 := (functionOn 3 1).conj
    (.all (.all (((Formula.mem 4 1).conj (edge 3 4 5)).imp
      (((finiteSet 5).conj (subset 5 0)).conj
        (.ex ((Formula.mem 6 5).conj (edge 2 6 4)))))))
  rename ![domain, codomain, projection, supports] body

theorem realize_finiteSupportWitness {n : ℕ} (env : Fin n → M) (domain codomain projection supports : Fin n) :
    Realize E env (finiteSupportWitness domain codomain projection supports) ↔
      FiniteSupportWitness E (env domain) (env codomain) (env projection) (env supports) := by
  simp [finiteSupportWitness, FiniteSupportWitness, Realize, realize_functionOn, realize_finiteSet,
    realize_subset, realize_edge, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, and_imp]
  intro _ _
  constructor
  · intro h
    exact ⟨fun i s hi hs => (h i s hi hs).1, fun i s hi hs => (h i s hi hs).2⟩
  · rintro ⟨finite, hits⟩ i s hi hs
    exact ⟨finite i s hi hs, hits i s hi hs⟩

def codedFiniteSupports : Sentence :=
  .all (.all (.all (((surjection 2 0 1).conj (codedByOrdinalPowerset 0)).imp
    (.ex (finiteSupportWitness 0 1 2 3)))))

theorem realize_codedFiniteSupports :
    Realize E Fin.elim0 codedFiniteSupports ↔ CodedFiniteSupportPrinciple E := by
  simp [codedFiniteSupports, CodedFiniteSupportPrinciple, Realize, realize_surjection,
    realize_codedByOrdinalPowerset, realize_finiteSupportWitness, Fin.snoc, Fin.castPred, Fin.castLT, and_imp]

theorem realize_codedFiniteSupports_implies_AC (model : Models E ZF) :
    Realize E Fin.elim0 (codedFiniteSupports.imp AC) := fun h =>
  AC_of_codedFiniteSupports E model ((realize_codedFiniteSupports E).mp h)

/-- A finite first-order ZF derivation from the coded finite-support principle to AC. -/
theorem derives_codedFiniteSupports_implies_AC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 (codedFiniteSupports.imp AC)) := by
  classical
  let sentence := codedFiniteSupports.imp AC
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_codedFiniteSupports_implies_AC member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalCodedFiniteSupports
