import InternalIndexedBijection
import InternalSliceCandidates

/-!
# The normal form on the non-well-orderable slices

The selected slice maps assemble internally to a bijection between the
product of the generator with the copied indices and their union.
-/

namespace OAI.PartitionConsistency.InternalCopiedPart

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalSetOperations InternalSliceCandidates InternalGraphOperations
open InternalIndexedBijection

variable {M : Type*} (E : M → M → Prop)

def copyIndex : Formula 2 := .ex ((edge 0 1 2).conj (needsCopy 2))

theorem realize_copyIndex (G i : M) : Realize E (Fin.snoc ![G] i) copyIndex ↔
    ∃ T, EdgeSpec E G i T ∧ Copy E T := by
  have normalized (T : M) := wellorderable_normalize E (Fin.snoc (Fin.snoc ![G] i) T) 2
  simp only [copyIndex, Copy, needsCopy, Realize, realize_edge, realize_nonempty, normalized]
  rfl

def copiedElement : Formula 4 := .ex ((Formula.mem 4 2).conj (firstHit 0 1 4 3))

theorem realize_copiedElement (f A J x : M) :
    Realize E (Fin.snoc ![f, A, J] x) copiedElement ↔ ∃ i, E i J ∧ FirstHit E f A i x := by
  simp [copiedElement, Realize, realize_firstHit]

/-- Form the index set, its union of slices, the product, and an internal
bijection between the last two sets. -/
theorem exists_copiedPart (model : Models E ZF) {G f A X eta C : M}
    (hChoice : Realize E Fin.elim0 ACwo) (hOrd : Realize E ![eta] (ordinal 0))
    (hImages : Realize E ![A] homogeneousImages)
    (hCart : Realize E ![C, A, eta] (cartesian 0 1 2))
    (hSurj : Realize E ![f, C, X] (surjection 0 1 2))
    (hSliceFn : Realize E ![G, eta] (functionOn 0 1))
    (hSlice : ∀ i T, EdgeSpec E G i T → ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x) :
    ∃ J Y P b,
      (∀ i, E i J ↔ E i eta ∧ ∃ T, EdgeSpec E G i T ∧ Copy E T) ∧
      (∀ x, E x Y ↔ E x X ∧ ∃ i, E i J ∧ FirstHit E f A i x) ∧
      Realize E ![P, A, J] (cartesian 0 1 2) ∧
      Realize E ![b, P, Y] (surjection 0 1 2) ∧ Realize E ![b, P, Y] (injection 0 1 2) := by
  obtain ⟨H, graph, choices⟩ := exists_sliceBijectionGraph E model hChoice hOrd
    hImages hCart hSurj hSliceFn hSlice
  obtain ⟨J, hJ⟩ := (SetLanguage.realize_separation E copyIndex).mp
    (model _ (IsZFAxiom.separation copyIndex)) ![G] eta
  have index (i : M) : E i J ↔ E i eta ∧ ∃ T, EdgeSpec E G i T ∧ Copy E T :=
    (hJ i).trans (and_congr_right fun _ => realize_copyIndex E G i)
  obtain ⟨Y, hY⟩ := (SetLanguage.realize_separation E copiedElement).mp
    (model _ (IsZFAxiom.separation copiedElement)) ![f, A, J] X
  have element (x : M) : E x Y ↔ E x X ∧ ∃ i, E i J ∧ FirstHit E f A i x :=
    (hY x).trans (and_congr_right fun _ => realize_copiedElement E f A J x)
  have hH : Realize E ![H, eta] (functionOn 0 1) :=
    (InternalOrdinalChoice.realize_graphOn E ![H, eta] 0 1).mpr graph
  obtain ⟨F, hF, restriction⟩ := exists_graphRestriction E model hH (fun i hi => ((index i).mp hi).1)
  obtain ⟨P, hProduct⟩ := exists_cartesian E model A J
  have fibers (i : M) (hi : E i J) (g : M) (hg : EdgeSpec E F i g) :
      ∃ T, EdgeSpec E G i T ∧ Realize E ![g, A, T] (surjection 0 1 2) ∧
        Realize E ![g, A, T] (injection 0 1 2) := by
    obtain ⟨hiEta, T, hT, copy⟩ := (index i).mp hi
    obtain ⟨b, ⟨hb, surj, inj⟩, _⟩ := choices i T hiEta hT copy
    obtain ⟨w, _, unique⟩ := graph.2 i hiEta
    have same := (unique b hb).trans (unique g ((restriction i g).mp hg).2).symm
    exact ⟨T, hT, same ▸ surj, same ▸ inj⟩
  suffices result : ∃ b, Realize E ![b, P, Y] (surjection 0 1 2) ∧
      Realize E ![b, P, Y] (injection 0 1 2) by
    obtain ⟨b, surj, inj⟩ := result
    exact ⟨J, Y, P, b, index, element, hProduct, surj, inj⟩
  apply exists_indexedBijection E model hProduct hF
  · intro i hi g hg
    obtain ⟨T, edge, _, injective⟩ := fibers i hi g hg
    exact injection_of_codomain_subset E injective fun x hx =>
      (element x).mpr ⟨((hSlice i T edge x).mp hx).1, i, hi, ((hSlice i T edge x).mp hx).2⟩
  · intro x hx
    obtain ⟨inX, i, hi, first⟩ := (element x).mp hx
    obtain ⟨g, hg, _⟩ := ((realize_functionOn E ![F, J] 0 1).mp hF).2 i hi
    obtain ⟨T, edge, surjective, _⟩ := fibers i hi g hg
    have hxT := (hSlice i T edge x).mpr ⟨inX, first⟩
    obtain ⟨a, ha, value⟩ := ((realize_surjection E ![g, A, T] 0 1 2).mp surjective).2 x hxT
    exact ⟨i, hi, g, hg, a, ha, value⟩
  · intro i j g h hi hj hg hh a b y ha hb gy hy
    obtain ⟨U, edgeU, _, injectiveU⟩ := fibers i hi g hg
    obtain ⟨V, edgeV, _, injectiveV⟩ := fibers j hj h hh
    have mapsU := ((realize_injection E ![g, A, U] 0 1 2).mp injectiveU).1
    have mapsV := ((realize_injection E ![h, A, V] 0 1 2).mp injectiveV).1
    have hyU := (hSlice i U edgeU y).mp (((realize_mapsTo E ![g, A, U] 0 1 2).mp mapsU).2 a y ha gy)
    have hyV := (hSlice j V edgeV y).mp (((realize_mapsTo E ![h, A, V] 0 1 2).mp mapsV).2 b y hb hy)
    obtain ⟨m, _, unique⟩ := existsUnique_firstHit E model hOrd hCart hSurj hyU.1
    exact (unique i ⟨((index i).mp hi).1, hyU.2⟩).trans (unique j ⟨((index j).mp hj).1, hyV.2⟩).symm

end OAI.PartitionConsistency.InternalCopiedPart
