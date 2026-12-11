import InternalCodedFiniteSupports

/-!
# Assembling fiberwise finite supports

A kernel retraction in Section 3 of Frederico Cançado's fixed-field bases
preprint associates a finite support with each domain point, and the support
is constant along each fiber. This module verifies the Replacement step that
turns such data into the finite-support witness used to obtain sections.
-/

namespace OAI.PartitionConsistency.InternalFiberSupports

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalCodedFiniteSupports

variable {M : Type*} (E : M → M → Prop)

private def supportForFiber : Formula 5 :=
  .ex ((Formula.mem 5 2).conj ((edge 0 5 3).conj (edge 1 5 4)))

private theorem realize_supportForFiber (projection localSupports domain index support : M) :
    Realize E (Fin.snoc (Fin.snoc ![projection, localSupports, domain] index) support) supportForFiber ↔
      ∃ x, E x domain ∧ EdgeSpec E projection x index ∧ EdgeSpec E localSupports x support := by
  simp only [supportForFiber, Realize, realize_edge]
  rfl

/-- Fiberwise constant finite-support data assemble into a single internal
graph indexed by the codomain. -/
theorem exists_fiberSupportGraph (model : Models E ZF) {domain codomain projection localSupports : M}
    (onto : Realize E ![projection, domain, codomain] (surjection 0 1 2))
    (localGraph : Realize E ![localSupports, domain] (functionOn 0 1))
    (constant : ∀ x y i s t, E x domain → E y domain →
      EdgeSpec E projection x i → EdgeSpec E projection y i →
      EdgeSpec E localSupports x s → EdgeSpec E localSupports y t → s = t)
    (finite : ∀ x s, E x domain → EdgeSpec E localSupports x s →
      Realize E ![s] finiteFormula ∧ ∀ y, E y s → E y domain)
    (hits : ∀ x i s, E x domain → EdgeSpec E projection x i → EdgeSpec E localSupports x s →
      ∃ y, E y s ∧ EdgeSpec E projection y i) :
    ∃ supports, FiniteSupportWitness E domain codomain projection supports := by
  have surj := (realize_surjection E ![projection, domain, codomain] 0 1 2).mp onto
  have localValues := ((realize_functionOn E ![localSupports, domain] 0 1).mp localGraph).2
  have total (i : M) (hi : E i codomain) :
      ∃! s, Realize E (Fin.snoc (Fin.snoc ![projection, localSupports, domain] i) s) supportForFiber := by
    obtain ⟨x, hx, projectionEdge⟩ := surj.2 i hi
    obtain ⟨s, supportEdge, _⟩ := localValues x hx
    refine ⟨s, (realize_supportForFiber E projection localSupports domain i s).mpr
      ⟨x, hx, projectionEdge, supportEdge⟩, ?_⟩
    intro t ht
    obtain ⟨y, hy, projectionY, supportY⟩ :=
      (realize_supportForFiber E projection localSupports domain i t).mp ht
    exact (constant x y i s t hx hy projectionEdge projectionY supportEdge supportY).symm
  obtain ⟨supports, graph, edges⟩ :=
    exists_functionGraph E model supportForFiber ![projection, localSupports, domain] codomain total
  have spec (i s : M) (edge : EdgeSpec E supports i s) :
      E i codomain ∧ ∃ x, E x domain ∧ EdgeSpec E projection x i ∧ EdgeSpec E localSupports x s :=
    ((edges i s).mp ((realize_edge E ![supports, i, s] 0 1 2).mpr edge)).imp_right
      ((realize_supportForFiber E projection localSupports domain i s).mp)
  refine ⟨supports, graph, ?_, ?_⟩
  · intro i s _ edge
    obtain ⟨_, x, hx, _, localEdge⟩ := spec i s edge
    exact finite x s hx localEdge
  · intro i s _ edge
    obtain ⟨_, x, hx, projectionEdge, localEdge⟩ := spec i s edge
    exact hits x i s hx projectionEdge localEdge

end OAI.PartitionConsistency.InternalFiberSupports
