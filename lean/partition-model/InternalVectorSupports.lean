import InternalFiberSupports
import InternalFiniteRanges

/-!
# Supports of internal vectors

A vector is represented by its coefficient graph. Separation constructs its
nonzero support, and Replacement collects supports of an internal family of
vectors. The finiteness of the vector supports remains an explicit hypothesis.
-/

namespace OAI.PartitionConsistency.InternalVectorSupports

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteRanges

variable {M : Type*} (E : M → M → Prop)

private def nonzeroCoordinate : Formula 3 :=
  .ex ((edge 0 2 3).conj ((Formula.equal 3 1).neg))

private theorem realize_nonzeroCoordinate (vector zero coordinate : M) :
    Realize E (Fin.snoc ![vector, zero] coordinate) nonzeroCoordinate ↔
      ∃ c, EdgeSpec E vector coordinate c ∧ c ≠ zero := by
  simp [nonzeroCoordinate, Realize, realize_edge, Fin.snoc, Fin.castLT]

/-- The nonzero support of an internal coefficient graph is a set. -/
theorem exists_vectorSupport (model : Models E ZF) (vector zero domain : M) :
    ∃ support, ∀ x, E x support ↔ E x domain ∧
      ∃ c, EdgeSpec E vector x c ∧ c ≠ zero := by
  obtain ⟨support, spec⟩ := (realize_separation E nonzeroCoordinate).mp
    (model _ (IsZFAxiom.separation nonzeroCoordinate)) ![vector, zero] domain
  exact ⟨support, fun x => (spec x).trans (and_congr_right fun _ =>
    realize_nonzeroCoordinate E vector zero x)⟩

private def supportOfVector : Formula 5 :=
  .ex ((edge 0 3 5).conj (.all ((Formula.mem 6 4).iff
    ((Formula.mem 6 1).conj (.ex ((edge 5 6 7).conj ((Formula.equal 7 2).neg)))))))

private theorem realize_supportOfVector (vectors domain zero index support : M) :
    Realize E (Fin.snoc (Fin.snoc ![vectors, domain, zero] index) support) supportOfVector ↔
      ∃ vector, EdgeSpec E vectors index vector ∧ ∀ x, E x support ↔
        E x domain ∧ ∃ c, EdgeSpec E vector x c ∧ c ≠ zero := by
  simp [supportOfVector, Realize, realize_edge, Fin.snoc, Fin.castLT, Fin.castPred]
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨v, hv, fun x => ⟨(h x).1, fun hx => by
      obtain ⟨hd, c, hc, hn⟩ := hx
      exact (h x).2 hd c hc hn⟩⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨v, hv, fun x => ⟨(h x).mp, fun hd c hc hn => (h x).mpr ⟨hd, c, hc, hn⟩⟩⟩

/-- Collect the supports of a set-indexed internal family of coefficient graphs. -/
theorem exists_vectorSupportGraph (model : Models E ZF) {vectors indices domain zero : M}
    (graph : Realize E ![vectors, indices] (functionOn 0 1)) :
    ∃ supports, Realize E ![supports, indices] (functionOn 0 1) ∧
      ∀ i s, EdgeSpec E supports i s ↔ E i indices ∧ ∃ vector,
        EdgeSpec E vectors i vector ∧ ∀ x, E x s ↔
          E x domain ∧ ∃ c, EdgeSpec E vector x c ∧ c ≠ zero := by
  have values := ((realize_functionOn E ![vectors, indices] 0 1).mp graph).2
  have total (i : M) (hi : E i indices) :
      ∃! s, Realize E (Fin.snoc (Fin.snoc ![vectors, domain, zero] i) s) supportOfVector := by
    obtain ⟨vector, edge, unique⟩ := values i hi
    obtain ⟨s, support⟩ := exists_vectorSupport E model vector zero domain
    refine ⟨s, (realize_supportOfVector E vectors domain zero i s).mpr ⟨vector, edge, support⟩, ?_⟩
    intro t ht
    obtain ⟨vector', edge', support'⟩ := (realize_supportOfVector E vectors domain zero i t).mp ht
    have eq : vector' = vector := unique vector' edge'
    subst vector'
    exact model_extensionality E model fun x => (support' x).trans (support x).symm
  obtain ⟨supports, supportsGraph, edges⟩ :=
    exists_functionGraph E model supportOfVector ![vectors, domain, zero] indices total
  refine ⟨supports, supportsGraph, fun i s => ?_⟩
  exact (realize_edge E ![supports, i, s] 0 1 2).symm.trans
    ((edges i s).trans (and_congr_right fun _ => realize_supportOfVector E vectors domain zero i s))

/-- Fiber-constant vectors with finite supports meeting their fibers yield
internal finite-support data for the section construction. -/
theorem exists_fiberSupports_of_vectors (model : Models E ZF)
    {vectors domain codomain projection zero : M}
    (onto : Realize E ![projection, domain, codomain] (surjection 0 1 2))
    (graph : Realize E ![vectors, domain] (functionOn 0 1))
    (constant : ∀ x y i v w, E x domain → E y domain →
      EdgeSpec E projection x i → EdgeSpec E projection y i →
      EdgeSpec E vectors x v → EdgeSpec E vectors y w → v = w)
    (finite : ∀ x v, E x domain → EdgeSpec E vectors x v →
      ∃ s, Realize E ![s] finiteFormula ∧ ∀ z, E z s ↔
        E z domain ∧ ∃ c, EdgeSpec E v z c ∧ c ≠ zero)
    (hits : ∀ x i v, E x domain → EdgeSpec E projection x i → EdgeSpec E vectors x v →
      ∃ z c, E z domain ∧ EdgeSpec E v z c ∧ c ≠ zero ∧ EdgeSpec E projection z i) :
    ∃ supports, InternalCodedFiniteSupports.FiniteSupportWitness E domain codomain projection supports := by
  obtain ⟨localSupports, localGraph, edges⟩ := exists_vectorSupportGraph E model graph
  apply InternalFiberSupports.exists_fiberSupportGraph E model onto localGraph
  · intro x y i s t hx hy px py sx sy
    obtain ⟨_, v, vx, vs⟩ := (edges x s).mp sx
    obtain ⟨_, w, wy, wt⟩ := (edges y t).mp sy
    have same := constant x y i v w hx hy px py vx wy
    subst w
    exact model_extensionality E model fun z => (vs z).trans (wt z).symm
  · intro x s hx sx
    obtain ⟨_, v, vx, vs⟩ := (edges x s).mp sx
    obtain ⟨t, tf, ts⟩ := finite x v hx vx
    have eq : s = t := model_extensionality E model fun z => (vs z).trans (ts z).symm
    exact ⟨eq.symm ▸ tf, fun z hz => ((vs z).mp hz).1⟩
  · intro x i s hx px sx
    obtain ⟨_, v, vx, vs⟩ := (edges x s).mp sx
    obtain ⟨z, c, hz, hzc, hc, hp⟩ := hits x i v hx px vx
    exact ⟨z, (vs z).mpr ⟨hz, c, hzc, hc⟩, hp⟩

end OAI.PartitionConsistency.InternalVectorSupports
