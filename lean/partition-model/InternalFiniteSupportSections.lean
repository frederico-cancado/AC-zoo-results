import InternalFiniteLinearOrder
import InternalCodedSections

/-!
# Sections from finite-support witnesses

The last step of Section 3 of Frederico Cançado's fixed-field bases
preprint selects the least member of each finite support intersection with
a fiber. This formalizes that selection in an arbitrary ZF model, given an
internal support graph and an internal linear order on the domain.
-/

namespace OAI.PartitionConsistency.InternalFiniteSupportSections

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteRanges InternalFiniteLinearOrder InternalCodedSections

variable {M : Type*} (E : M → M → Prop)

private def selectedValue : Formula 5 :=
  .ex ((edge 0 3 5).conj ((Formula.mem 4 5).conj ((edge 1 4 3).conj
    (.all (((Formula.mem 6 5).conj (edge 1 6 3)).imp
      ((Formula.equal 6 4).disj (edge 2 4 6)))))))

private theorem realize_selectedValue (supports projection relation index value : M) :
    Realize E (Fin.snoc (Fin.snoc ![supports, projection, relation] index) value) selectedValue ↔
      ∃ s, EdgeSpec E supports index s ∧ E value s ∧ EdgeSpec E projection value index ∧
        ∀ z, E z s → EdgeSpec E projection z index →
          z = value ∨ EdgeSpec E relation value z := by
  simp only [selectedValue, Realize, realize_edge, and_imp]
  rfl

/-- A graph of finite supports meeting each fiber supplies an internal section. -/
theorem section_of_finiteSupports (model : Models E ZF) {domain codomain projection supports relation : M}
    (order : LinearOn E relation domain)
    (supportGraph : Realize E ![supports, codomain] (functionOn 0 1))
    (finiteSupports : ∀ i s, E i codomain → EdgeSpec E supports i s →
      Realize E ![s] finiteFormula ∧ ∀ x, E x s → E x domain)
    (fiberHits : ∀ i s, E i codomain → EdgeSpec E supports i s →
      ∃ x, E x s ∧ EdgeSpec E projection x i) :
    ∃ sectionGraph, Section E projection domain codomain sectionGraph := by
  have supportValues := ((realize_functionOn E ![supports, codomain] 0 1).mp supportGraph).2
  have total (i : M) (hi : E i codomain) :
      ∃! x, Realize E (Fin.snoc (Fin.snoc ![supports, projection, relation] i) x) selectedValue := by
    obtain ⟨s, edgeS, uniqueS⟩ := supportValues i hi
    obtain ⟨finiteS, subS⟩ := finiteSupports i s hi edgeS
    let φ : Formula 3 := edge 0 2 1
    obtain ⟨fiber, hFiber⟩ := (realize_separation E φ).mp
      (model _ (IsZFAxiom.separation φ)) ![projection, i] s
    have member (x : M) : E x fiber ↔ E x s ∧ EdgeSpec E projection x i :=
      (hFiber x).trans (and_congr_right fun _ => realize_edge E _ 0 2 1)
    have finiteFiber := finite_of_subset E model finiteS (fun x hx => ((member x).mp hx).1)
    have subFiber (x : M) (hx : E x fiber) : E x domain := subS x ((member x).mp hx).1
    obtain ⟨x, hx, edgeX⟩ := fiberHits i s hi edgeS
    obtain ⟨least, hLeast, uniqueLeast⟩ :=
      finite_set_has_unique_least E model finiteFiber subFiber order ⟨x, (member x).mpr ⟨hx, edgeX⟩⟩
    have selected : Realize E (Fin.snoc (Fin.snoc ![supports, projection, relation] i) least) selectedValue := by
      apply (realize_selectedValue E supports projection relation i least).mpr
      refine ⟨s, edgeS, ((member least).mp hLeast.1).1, ((member least).mp hLeast.1).2, ?_⟩
      exact fun z hz hzi => hLeast.2 z ((member z).mpr ⟨hz, hzi⟩)
    refine ⟨least, selected, fun other h => ?_⟩
    obtain ⟨otherS, otherEdge, otherMember, otherFiber, otherLeast⟩ :=
      (realize_selectedValue E supports projection relation i other).mp h
    have same := uniqueS otherS otherEdge
    subst otherS
    apply uniqueLeast other
    exact ⟨(member other).mpr ⟨otherMember, otherFiber⟩,
      fun z hz => otherLeast z ((member z).mp hz).1 ((member z).mp hz).2⟩
  obtain ⟨sectionGraph, on, edges⟩ :=
    exists_functionGraph E model selectedValue ![supports, projection, relation] codomain total
  have spec (i x : M) (edge : EdgeSpec E sectionGraph i x) :
      E i codomain ∧ ∃ s, EdgeSpec E supports i s ∧ E x s ∧ EdgeSpec E projection x i ∧
        ∀ z, E z s → EdgeSpec E projection z i → z = x ∨ EdgeSpec E relation x z :=
    ((edges i x).mp ((realize_edge E ![sectionGraph, i, x] 0 1 2).mpr edge)).imp_right
      ((realize_selectedValue E supports projection relation i x).mp)
  refine ⟨sectionGraph, (realize_mapsTo E ![sectionGraph, codomain, domain] 0 1 2).mpr
    ⟨on, fun i x hi edge => ?_⟩, fun i x _ edge => ?_⟩
  · obtain ⟨_, s, edgeS, inS, _, _⟩ := spec i x edge
    exact (finiteSupports i s hi edgeS).2 x inS
  · obtain ⟨_, _, _, _, projectionEdge, _⟩ := spec i x edge
    exact projectionEdge

end OAI.PartitionConsistency.InternalFiniteSupportSections
