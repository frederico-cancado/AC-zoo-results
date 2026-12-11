import InternalEnumerationCoding
import InternalPowersetWellOrdering
import InternalCardinalNormalForm

/-!
# Choice from sections of ordinal-powerset-coded surjections

Section 3 of Frederico Cançado's fixed-field bases preprint obtains sections
of surjections with domains embedded in the powerset of an ordinal. This
module derives Choice from that section principle inside arbitrary models
of ZF, using the coded partial enumerations from Section 4.
-/

namespace OAI.PartitionConsistency.InternalCodedSections

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets InternalSetOperations InternalPowerSets
open InternalHartogs InternalLeastCodes InternalEnumerationSelector InternalPartialEnumeration
open InternalEnumerationCoding InternalPowersetWellOrdering

variable {M : Type*} (E : M → M → Prop)

def CodedByOrdinalPowerset (a : M) : Prop :=
  ∃ o power graph, Realize E ![o] (ordinal 0) ∧ PowerSetSpec E o power ∧
    Realize E ![graph, a, power] (injection 0 1 2)

def Section (projection domain codomain sectionGraph : M) : Prop :=
  Realize E ![sectionGraph, codomain, domain] (mapsTo 0 1 2) ∧
    ∀ y x, E y codomain → EdgeSpec E sectionGraph y x → EdgeSpec E projection x y

def CodedSectionPrinciple : Prop :=
  ∀ domain codomain projection, Realize E ![projection, domain, codomain] (surjection 0 1 2) →
    CodedByOrdinalPowerset E domain → ∃ sectionGraph, Section E projection domain codomain sectionGraph

/-- The section principle supplies a well-order for every ordinal powerset. -/
theorem ordinalPowersetsWellorderable_of_sections (model : Models E ZF)
    (sections : CodedSectionPrinciple E) : OrdinalPowersetsWellOrderable E := by
  intro kappa target ordKappa powerTarget
  apply wellorderable_of_forgetSection E model target
  intro bound histories pairs projection ordBound _ pairsSpec surj _
  obtain ⟨o, p, f, ord, power, inj⟩ :=
    exists_ordinalPowersetCoding E model ordBound ordKappa powerTarget pairsSpec
  exact sections pairs histories projection surj ⟨o, p, f, ord, power, inj⟩

/-- In any model of ZF, the coded section principle entails Choice. -/
theorem AC_of_codedSections (model : Models E ZF) (sections : CodedSectionPrinciple E) :
    Realize E Fin.elim0 AC :=
  realize_AC_of_all_sets_wellorderable E model
    (all_sets_wellorderable_of_ordinal_powersets E model (ordinalPowersetsWellorderable_of_sections E model sections))

/-- First-order formula asserting that a set embeds in an ordinal powerset. -/
def codedByOrdinalPowerset {n : ℕ} (a : Fin n) : Formula n :=
  rename ![a] (.ex ((ordinal 1).conj (.ex ((powerSetOf 1 2).conj (embeds 0 2)))) : Formula 1)

theorem realize_codedByOrdinalPowerset {n : ℕ} (env : Fin n → M) (a : Fin n) :
    Realize E env (codedByOrdinalPowerset a) ↔ CodedByOrdinalPowerset E (env a) := by
  simp [codedByOrdinalPowerset, CodedByOrdinalPowerset, Realize, realize_powerSetOf,
    realize_embeds, InternalCardinalNormalForm.ordinal_normalize, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- First-order formulation of a right inverse of a graph. -/
def sectionFor {n : ℕ} (sectionGraph projection domain codomain : Fin n) : Formula n :=
  let body : Formula 4 := (mapsTo 0 3 2).conj (.all (.all
    (((Formula.mem 4 3).conj (edge 0 4 5)).imp (edge 1 5 4))))
  rename ![sectionGraph, projection, domain, codomain] body

theorem realize_sectionFor {n : ℕ} (env : Fin n → M)
    (sectionGraph projection domain codomain : Fin n) :
    Realize E env (sectionFor sectionGraph projection domain codomain) ↔
      Section E (env projection) (env domain) (env codomain) (env sectionGraph) := by
  simp [sectionFor, Section, Realize, realize_mapsTo, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT, and_imp]

/-- Every surjection with an ordinal-powerset-coded domain has a section. -/
def codedSections : Sentence :=
  .all (.all (.all (((surjection 2 0 1).conj (codedByOrdinalPowerset 0)).imp
    (.ex (sectionFor 3 2 0 1)))))

theorem realize_codedSections :
    Realize E Fin.elim0 codedSections ↔ CodedSectionPrinciple E := by
  simp [codedSections, CodedSectionPrinciple, Realize, realize_codedByOrdinalPowerset,
    realize_surjection, realize_sectionFor, Fin.snoc, Fin.castPred, Fin.castLT, and_imp]

theorem realize_codedSections_implies_AC (model : Models E ZF) :
    Realize E Fin.elim0 (codedSections.imp AC) := fun h =>
  AC_of_codedSections E model ((realize_codedSections E).mp h)

/-- A finite first-order ZF derivation from the coded section principle to AC. -/
theorem derives_codedSections_implies_AC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 (codedSections.imp AC)) := by
  classical
  let sentence := codedSections.imp AC
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_codedSections_implies_AC member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalCodedSections
