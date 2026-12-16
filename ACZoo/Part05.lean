module

public import ACZoo.Part01
public import ACZoo.Part02
public import ACZoo.Part03
public import ACZoo.Part04

@[expose] public section

/- InternalSliceCandidates · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Ordinal choice for the copied first-appearance slices

Every candidate bijection is a subset of one internal Cartesian product.
Ordinal choice on the bounded candidate family yields one internal graph of
bijections for the nonempty, non-well-orderable slices.
-/

namespace OAI.PartitionConsistency.InternalSliceCandidates

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def bijection {n : ℕ} (f a b : Fin n) : Formula n := (surjection f a b).conj (injection f a b)

/-- A nonempty slice that needs a bijection with the generator. -/
def needsCopy {n : ℕ} (s : Fin n) : Formula n := (nonempty s).conj (wellorderable s).neg

/-- Pick an eligible bijection, or the placeholder on indices without a nonempty
non-well-orderable slice. The domain is the original presentation ordinal. -/
def copyCandidate : Formula 5 := .ex ((edge 0 3 5).conj
  (((needsCopy 5).conj (bijection 4 1 5)).disj ((needsCopy 5).neg.conj (Formula.equal 4 2))))

def Copy (T : M) : Prop := (∃ t, E t T) ∧ ¬ Realize E ![T] (wellorderable 0)

theorem realize_copyCandidate (G A placeholder i b : M) :
    Realize E (Fin.snoc (Fin.snoc ![G, A, placeholder] i) b) copyCandidate ↔
      ∃ T, EdgeSpec E G i T ∧ ((Copy E T ∧
        Realize E ![b, A, T] (surjection 0 1 2) ∧
        Realize E ![b, A, T] (injection 0 1 2)) ∨ (¬ Copy E T ∧ b = placeholder)) := by
  let env (T : M) : Fin 6 → M := Fin.snoc (Fin.snoc (Fin.snoc ![G, A, placeholder] i) b) T
  have hs (T : M) := surjection_normalize E (env T) 4 1 5
  have hj (T : M) := injection_normalize E (env T) 4 1 5
  have hwo (T : M) := wellorderable_normalize E (env T) 5
  dsimp only [env] at hs hj hwo
  simp only [copyCandidate, needsCopy, bijection, Realize, realize_edge, realize_nonempty,
    hs, hj, hwo, Copy, and_assoc]
  rfl

theorem bounded_copyCandidates (model : Models E ZF) {G f A X eta C : M}
    (hImages : Realize E ![A] homogeneousImages)
    (hCart : Realize E ![C, A, eta] (cartesian 0 1 2))
    (hSurj : Realize E ![f, C, X] (surjection 0 1 2))
    (hSliceFn : Realize E ![G, eta] (functionOn 0 1))
    (hSlice : ∀ i T, EdgeSpec E G i T → ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x) :
    ∃ P placeholder, ∀ i, E i eta → ∃ b, E b P ∧
      Realize E (Fin.snoc (Fin.snoc ![G, A, placeholder] i) b) copyCandidate := by
  classical
  obtain ⟨D, hD⟩ := exists_cartesian E model A X
  obtain ⟨P, hP⟩ := exists_powerSet E model D
  have emptyAxiom := model emptySet IsZFAxiom.emptySet
  obtain ⟨d, hd⟩ := emptyAxiom
  have emptyD := (realize_empty E _ 0).mp hd
  have hdP : E d P := (hP d).mpr fun x hx => False.elim (emptyD x hx)
  have slices := ((realize_functionOn E ![G, eta] 0 1).mp hSliceFn).2
  refine ⟨P, d, fun i hi => ?_⟩
  obtain ⟨T, edge, _⟩ := slices i hi
  have hT := hSlice i T edge
  by_cases copy : Copy E T
  · obtain ⟨t, ht⟩ := copy.1
    obtain ⟨b, hs, hj⟩ := exists_bijectionToSlice E model hImages hCart hSurj hi hT ht copy.2
    have maps := ((realize_surjection E ![b, A, T] 0 1 2).mp hs).1
    have hbP := graph_mem_cartesianPowerSet E maps (fun x hx => ((hT x).mp hx).1) hD hP
    exact ⟨b, hbP, (realize_copyCandidate E G A d i b).mpr ⟨T, edge, .inl ⟨copy, hs, hj⟩⟩⟩
  · exact ⟨d, hdP, (realize_copyCandidate E G A d i d).mpr ⟨T, edge, .inr ⟨copy, rfl⟩⟩⟩

/-- Ordinal choice assembles one internal graph of bijections onto the nonempty
non-well-orderable slices. The remaining indices carry the empty graph. -/
theorem exists_sliceBijectionGraph (model : Models E ZF) {G f A X eta C : M}
    (hChoice : Realize E Fin.elim0 ACwo) (hOrd : Realize E ![eta] (ordinal 0))
    (hImages : Realize E ![A] homogeneousImages)
    (hCart : Realize E ![C, A, eta] (cartesian 0 1 2))
    (hSurj : Realize E ![f, C, X] (surjection 0 1 2))
    (hSliceFn : Realize E ![G, eta] (functionOn 0 1))
    (hSlice : ∀ i T, EdgeSpec E G i T → ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x) :
    ∃ H, InternalOrdinalChoice.IsGraphOn E H eta ∧
      ∀ i T, E i eta → EdgeSpec E G i T → Copy E T →
        ∃! b, EdgeSpec E H i b ∧ Realize E ![b, A, T] (surjection 0 1 2) ∧
        Realize E ![b, A, T] (injection 0 1 2) := by
  obtain ⟨P, d, candidates⟩ := bounded_copyCandidates E model hImages hCart hSurj hSliceFn hSlice
  obtain ⟨H, hGraph, selects⟩ := InternalOrdinalChoice.exists_bounded_choiceGraph E model hChoice
    eta P hOrd copyCandidate ![G, A, d] candidates
  have slices := ((realize_functionOn E ![G, eta] 0 1).mp hSliceFn).2
  refine ⟨H, hGraph, fun i T hi hEdge hCopy => ?_⟩
  obtain ⟨b, ⟨hb, _, hCandidate⟩, _⟩ := selects i hi
  obtain ⟨T', hT', eligible⟩ := (realize_copyCandidate E G A d i b).mp hCandidate
  obtain ⟨reference, _, hUnique⟩ := slices i hi
  have same := (hUnique T' hT').trans (hUnique T hEdge).symm
  subst T'
  obtain ⟨_, surj, inj⟩ := eligible.resolve_right fun h => h.1 hCopy
  obtain ⟨w, _, unique⟩ := hGraph.2 i hi
  exact ⟨b, ⟨hb, surj, inj⟩, fun z hz => (unique z hz.1).trans (unique b hb).symm⟩

end OAI.PartitionConsistency.InternalSliceCandidates

end

/- InternalCopiedPart · Frederico Cançado, CC BY 4.0. -/
section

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

end

/- InternalSliceInjections · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Selecting the injections of well-orderable slices

Each injection of a well-orderable slice into its least ordinal is a member of
the same internal powerset. Ordinal choice over the original presentation
ordinal collects one injection graph for each well-orderable slice. Indices
outside that subfamily use the empty graph as a placeholder.
-/

namespace OAI.PartitionConsistency.InternalSliceInjections

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices
open InternalEmbeddingOrdinals InternalGraphOperations InternalOrdinalChoice InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- For the parameters `family`, `ordinals`, `good`, `placeholder`, `i`, and `j`,
select an injection `j` where the least ordinal is recorded, or the empty graph. -/
def injectionCandidate : Formula 6 :=
  ((Formula.mem 4 2).conj (.ex (.ex ((edge 0 4 6).conj ((edge 1 4 7).conj (injection 5 6 7)))))).disj
    ((Formula.mem 4 2).neg.conj (Formula.equal 5 3))

theorem realize_injectionCandidate (family ordinals good placeholder i j : M) :
    Realize E (Fin.snoc (Fin.snoc ![family, ordinals, good, placeholder] i) j) injectionCandidate ↔
      (E i good ∧ ∃ T o, EdgeSpec E family i T ∧ EdgeSpec E ordinals i o ∧
        Realize E ![j, T, o] (injection 0 1 2)) ∨
      (¬ E i good ∧ j = placeholder) := by
  let env (T o : M) : Fin 8 → M :=
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![family, ordinals, good, placeholder] i) j) T) o
  have hInj (T o : M) := injection_normalize E (env T o) 5 6 7
  dsimp only [env] at hInj
  simp only [injectionCandidate, Realize, realize_edge, hInj]
  rfl

/-- With both a source and target inclusion, the injection graph lies in the
same powerset bound as all the other slice injections. -/
private theorem graph_mem_outerPowerSet (model : Models E ZF) {j T o X bound P C : M}
    (hMap : Realize E ![j, T, o] (mapsTo 0 1 2))
    (hSource : ∀ x, E x T → E x X) (hTarget : ∀ y, E y o → E y bound)
    (hCart : Realize E ![C, X, bound] (cartesian 0 1 2))
    (hPower : ∀ z, E z P ↔ ∀ v, E v z → E v C) : E j P := by
  obtain ⟨C', hCart'⟩ := exists_cartesian E model T bound
  obtain ⟨P', hPower'⟩ := exists_powerSet E model C'
  have hMember := graph_mem_cartesianPowerSet E hMap hTarget hCart' hPower'
  have outer := (realize_cartesian E ![C, X, bound] 0 1 2).mp hCart
  have inner := (realize_cartesian E ![C', T, bound] 0 1 2).mp hCart'
  refine (hPower j).mpr fun p hp => ?_
  obtain ⟨x, y, hx, hy, pair⟩ := (inner p).mp ((hPower' j).mp hMember p hp)
  exact (outer p).mpr ⟨x, y, hSource x hx, hy, pair⟩

/-- Assemble the well-orderable slice injections into one internal function
on the original ordinal `eta`, given the least-ordinal graph on `good` and
one set containing all elements of its ordinal values. -/
theorem exists_sliceInjectionGraph (model : Models E ZF) {family ordinals good X eta bound : M}
    (hChoice : Realize E Fin.elim0 ACwo) (hOrdinal : Realize E ![eta] (ordinal 0))
    (hFamily : Realize E ![family, eta] (functionOn 0 1))
    (hOrdinals : Realize E ![ordinals, good] (functionOn 0 1))
    (hSliceSubset : ∀ i T, EdgeSpec E family i T → ∀ x, E x T → E x X)
    (hLeast : ∀ i o, EdgeSpec E ordinals i o → ∃ T, EdgeSpec E family i T ∧
      Realize E ![T, o] (leastEmbeddingOrdinal 0 1))
    (hBound : ∀ i o, EdgeSpec E ordinals i o → ∀ x, E x o → E x bound) :
    ∃ H, IsGraphOn E H eta ∧
      ∀ i T o, E i eta → E i good → EdgeSpec E family i T → EdgeSpec E ordinals i o →
        ∃! j, EdgeSpec E H i j ∧ Realize E ![j, T, o] (injection 0 1 2) := by
  classical
  obtain ⟨C, hCart⟩ := exists_cartesian E model X bound
  obtain ⟨P, hPower⟩ := exists_powerSet E model C
  obtain ⟨placeholder, hPlaceholder⟩ := model emptySet IsZFAxiom.emptySet
  have empty := (realize_empty E _ 0).mp hPlaceholder
  have hPlaceholderBound : E placeholder P :=
    (hPower placeholder).mpr fun p hp => False.elim (empty p hp)
  have families := (realize_functionOn E ![family, eta] 0 1).mp hFamily
  have ords := (realize_functionOn E ![ordinals, good] 0 1).mp hOrdinals
  have candidates (i : M) (_ : E i eta) : ∃ j, E j P ∧
      Realize E (Fin.snoc (Fin.snoc ![family, ordinals, good, placeholder] i) j) injectionCandidate := by
    by_cases hg : E i good
    · obtain ⟨o, hO, _⟩ := ords.2 i hg
      obtain ⟨T, hT, least⟩ := hLeast i o hO
      obtain ⟨j, hJ⟩ := ((realize_leastEmbeddingOrdinal E ![T, o] 0 1).mp least).2.1
      have maps := ((realize_injection E ![j, T, o] 0 1 2).mp hJ).1
      have hJP := graph_mem_outerPowerSet E model maps (hSliceSubset i T hT)
        (hBound i o hO) hCart hPower
      exact ⟨j, hJP, (realize_injectionCandidate E family ordinals good placeholder i j).mpr
        (.inl ⟨hg, T, o, hT, hO, hJ⟩)⟩
    · exact ⟨placeholder, hPlaceholderBound,
        (realize_injectionCandidate E family ordinals good placeholder i placeholder).mpr (.inr ⟨hg, rfl⟩)⟩
  obtain ⟨H, hGraph, selects⟩ := exists_bounded_choiceGraph E model hChoice eta P hOrdinal
    injectionCandidate ![family, ordinals, good, placeholder] candidates
  refine ⟨H, hGraph, ?_⟩
  intro i T o hi hg hT hO
  obtain ⟨j, ⟨hJ, _, hCandidate⟩, _⟩ := selects i hi
  obtain ⟨_, T', o', hT', hO', injection'⟩ :=
    ((realize_injectionCandidate E family ordinals good placeholder i j).mp hCandidate).resolve_right
      (fun h => h.1 hg)
  obtain ⟨centerT, _, uniqueT⟩ := families.2 i hi
  obtain ⟨centerO, _, uniqueO⟩ := ords.2 i hg
  have eqT := (uniqueT T' hT').trans (uniqueT T hT).symm
  have eqO := (uniqueO o' hO').trans (uniqueO o hO).symm
  obtain ⟨centerJ, _, uniqueJ⟩ := hGraph.2 i hi
  exact ⟨j, ⟨hJ, eqT ▸ eqO ▸ injection'⟩, fun other h => (uniqueJ other h.1).trans (uniqueJ j hJ).symm⟩

/-- The range of the least-ordinal graph is a set by Replacement. Its union
bounds the targets of all the selected injections. -/
theorem exists_boundedSliceInjectionGraph (model : Models E ZF) {family X eta : M}
    (hChoice : Realize E Fin.elim0 ACwo) (hOrdinal : Realize E ![eta] (ordinal 0))
    (hFamily : Realize E ![family, eta] (functionOn 0 1))
    (hSliceSubset : ∀ i T, EdgeSpec E family i T → ∀ x, E x T → E x X) :
    ∃ good ordinals bound H,
      (∀ i, E i good ↔ E i eta ∧ ∃ T, EdgeSpec E family i T ∧ Realize E ![T] (wellorderable 0)) ∧
      Realize E ![ordinals, good] (functionOn 0 1) ∧ Realize E ![bound] (ordinal 0) ∧ IsGraphOn E H eta ∧
      (∀ i o, EdgeSpec E ordinals i o → ∀ x, E x o → E x bound) ∧
      (∀ i T o, E i eta → E i good → EdgeSpec E family i T → EdgeSpec E ordinals i o →
        ∃! j, EdgeSpec E H i j ∧ Realize E ![j, T, o] (injection 0 1 2)) := by
  obtain ⟨good, ordinals, hGood, hOrdinals, hEdges⟩ := exists_sliceOrdinalGraph E model family eta hFamily
  obtain ⟨range, hRange⟩ := exists_image E model hOrdinals (fun _ h => h)
  have each (o : M) (ho : E o range) : Realize E ![o] (ordinal 0) := by
    obtain ⟨i, _, hO⟩ := (hRange o).mp ho
    obtain ⟨_, T, _, least⟩ := (hEdges i o).mp hO
    exact ((realize_leastEmbeddingOrdinal E ![T, o] 0 1).mp least).1
  obtain ⟨bound, hBoundOrdinal, hBound⟩ := InternalOrdinalBounds.exists_ordinalBound E model each
  have contains (i o : M) (hEdge : EdgeSpec E ordinals i o) (x : M) (hx : E x o) : E x bound :=
    (hBound x).mpr ⟨o, (hRange o).mpr ⟨i, ((hEdges i o).mp hEdge).1, hEdge⟩, hx⟩
  obtain ⟨H, graph, selects⟩ := exists_sliceInjectionGraph E model hChoice hOrdinal hFamily
    hOrdinals hSliceSubset (fun i o ho => ((hEdges i o).mp ho).2) contains
  exact ⟨good, ordinals, bound, H, hGood, hOrdinals, hBoundOrdinal, graph, contains, selects⟩

end OAI.PartitionConsistency.InternalSliceInjections

end

/- InternalWellorderedPart · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Injecting the union of well-orderable slices into a product of ordinals

The input includes the good indices, the slice and least-ordinal families, and
an internal choice of injections into those ordinals. Separation collects the
good slices inside the original set. Replacement encodes an element by its
first-hit index and its value under the selected injection for that index.
-/

namespace OAI.PartitionConsistency.InternalWellorderedPart

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalOrdinalChoice InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

/-- The element `x` belongs to a slice at a good index. -/
def inGoodSlice : Formula 3 :=
  .ex (.ex ((Formula.mem 3 1).conj ((edge 0 3 4).conj (Formula.mem 2 4))))

private theorem realize_inGoodSlice (family good x : M) :
    Realize E (Fin.snoc ![family, good] x) inGoodSlice ↔
      ∃ i T, E i good ∧ EdgeSpec E family i T ∧ E x T := by
  simp [inGoodSlice, Realize, realize_edge]

/-- A pair recording a good slice's index and the selected injection value. -/
def CoordinateValue (family good selected x pair : M) : Prop :=
  ∃ i T j y, E i good ∧ EdgeSpec E family i T ∧ E x T ∧ EdgeSpec E selected i j ∧
    EdgeSpec E j x y ∧ OrderedPairSpec E pair i y

def coordinateValue : Formula 5 :=
  let body : Formula 9 := (Formula.mem 5 1).conj ((edge 0 5 6).conj ((Formula.mem 3 6).conj
    ((edge 2 5 7).conj ((edge 7 3 8).conj (orderedPair 4 5 8)))))
  .ex (.ex (.ex (.ex body)))

theorem realize_coordinateValue (family good selected x pair : M) :
    Realize E (Fin.snoc (Fin.snoc ![family, good, selected] x) pair) coordinateValue ↔
      CoordinateValue E family good selected x pair := by
  simp [coordinateValue, CoordinateValue, Realize, realize_edge, realize_orderedPair]

/-- The union of the good slices injects internally into `eta × bound` by
the graph which maps `x` to its first-hit index and selected injection value. -/
theorem exists_wellorderedPartInjection (model : Models E ZF)
    {f A X eta family ordinals good selected bound : M}
    (hOrdinal : Realize E ![eta] (ordinal 0))
    (hFamily : Realize E ![family, eta] (functionOn 0 1))
    (hSlices : ∀ i T, EdgeSpec E family i T → ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x)
    (hGood : ∀ i, E i good → E i eta)
    (hOrdinals : Realize E ![ordinals, good] (functionOn 0 1))
    (hBound : ∀ i o, EdgeSpec E ordinals i o → ∀ x, E x o → E x bound)
    (hSelected : IsGraphOn E selected eta)
    (hInjection : ∀ i T o, E i eta → E i good → EdgeSpec E family i T → EdgeSpec E ordinals i o →
      ∃! j, EdgeSpec E selected i j ∧ Realize E ![j, T, o] (injection 0 1 2)) :
    ∃ W P g,
      (∀ x, E x W ↔ E x X ∧ ∃ i, E i good ∧ FirstHit E f A i x) ∧
      Realize E ![P, eta, bound] (cartesian 0 1 2) ∧
      Realize E ![g, W, P] (injection 0 1 2) ∧
      ∀ x p, EdgeSpec E g x p ↔ E x W ∧ CoordinateValue E family good selected x p := by
  have families := (realize_functionOn E ![family, eta] 0 1).mp hFamily
  have ordinalFamily := (realize_functionOn E ![ordinals, good] 0 1).mp hOrdinals
  have chooseMap (i T j : M) (hi : E i good) (hT : EdgeSpec E family i T)
      (hJ : EdgeSpec E selected i j) :
      ∃ o, EdgeSpec E ordinals i o ∧ Realize E ![j, T, o] (injection 0 1 2) := by
    obtain ⟨o, hO, _⟩ := ordinalFamily.2 i hi
    obtain ⟨j', ⟨hJ', injection'⟩, _⟩ := hInjection i T o (hGood i hi) hi hT hO
    obtain ⟨_, _, same⟩ := hSelected.2 i (hGood i hi)
    have eq := (same j' hJ').trans (same j hJ).symm
    exact ⟨o, hO, eq ▸ injection'⟩
  have indexUnique (x i k : M) (hi : E i good) (hk : E k good)
      (firstI : FirstHit E f A i x) (firstK : FirstHit E f A k x) : i = k := by
    rcases ordinal_comparable E ![eta] 0 hOrdinal (hGood i hi) (hGood k hk) with eq | lt | gt
    · exact eq
    · exact (firstK.2 i lt firstI.1).elim
    · exact (firstI.2 k gt firstK.1).elim
  obtain ⟨W, hW⟩ := (realize_separation E inGoodSlice).mp
    (model _ (IsZFAxiom.separation inGoodSlice)) ![family, good] X
  have inW (x : M) : E x W ↔ E x X ∧ ∃ i T, E i good ∧ EdgeSpec E family i T ∧ E x T :=
    (hW x).trans (and_congr_right fun _ => realize_inGoodSlice E family good x)
  have members (x : M) : E x W ↔ E x X ∧ ∃ i, E i good ∧ FirstHit E f A i x := by
    constructor
    · intro hx
      obtain ⟨hX, i, T, hi, hT, hxT⟩ := (inW x).mp hx
      exact ⟨hX, i, hi, ((hSlices i T hT x).mp hxT).2⟩
    · rintro ⟨hX, i, hi, first⟩
      obtain ⟨T, hT, _⟩ := families.2 i (hGood i hi)
      exact (inW x).mpr ⟨hX, i, T, hi, hT, (hSlices i T hT x).mpr ⟨hX, first⟩⟩
  obtain ⟨P, hProduct⟩ := exists_cartesian E model eta bound
  have total (x : M) (hx : E x W) :
      ∃! p, Realize E (Fin.snoc (Fin.snoc ![family, good, selected] x) p) coordinateValue := by
    obtain ⟨_, i, T, hi, hT, hxT⟩ := (inW x).mp hx
    obtain ⟨j, hJ, uniqueJ⟩ := hSelected.2 i (hGood i hi)
    obtain ⟨o, _, inj⟩ := chooseMap i T j hi hT hJ
    have maps := ((realize_injection E ![j, T, o] 0 1 2).mp inj).1
    have values := (realize_functionOn E ![j, T] 0 1).mp ((realize_mapsTo E ![j, T, o] 0 1 2).mp maps).1
    obtain ⟨y, hY, uniqueY⟩ := values.2 x hxT
    obtain ⟨p, hp⟩ := orderedPair_exists E model i y
    refine ⟨p, (realize_coordinateValue E family good selected x p).mpr ⟨i, T, j, y, hi, hT, hxT, hJ, hY, hp⟩, ?_⟩
    intro other hOther
    obtain ⟨k, S, l, z, hk, hS, hxS, hL, hZ, hPair⟩ :=
      (realize_coordinateValue E family good selected x other).mp hOther
    have sameIndex := indexUnique x k i hk hi ((hSlices k S hS x).mp hxS).2
      ((hSlices i T hT x).mp hxT).2
    subst k
    obtain rfl := uniqueJ l hL
    have sameValue := uniqueY z hZ
    exact orderedPair_unique E model (sameValue ▸ hPair) hp
  obtain ⟨g, hGraph, hEdges⟩ := exists_functionGraph E model coordinateValue ![family, good, selected] W total
  have edges (x p : M) : EdgeSpec E g x p ↔ E x W ∧ CoordinateValue E family good selected x p :=
    (realize_edge E ![g, x, p] 0 1 2).symm.trans
      ((hEdges x p).trans (and_congr_right fun _ => realize_coordinateValue E family good selected x p))
  have gMap : Realize E ![g, W, P] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![g, W, P] 0 1 2).mpr ⟨hGraph, ?_⟩
    intro x p _ hp
    obtain ⟨_, i, T, j, y, hi, hT, hxT, hJ, hY, hPair⟩ := (edges x p).mp hp
    obtain ⟨o, hO, inj⟩ := chooseMap i T j hi hT hJ
    have maps := ((realize_injection E ![j, T, o] 0 1 2).mp inj).1
    have hy := ((realize_mapsTo E ![j, T, o] 0 1 2).mp maps).2 x y hxT hY
    exact ((realize_cartesian E ![P, eta, bound] 0 1 2).mp hProduct p).mpr
      ⟨i, y, hGood i hi, hBound i o hO y hy, hPair⟩
  refine ⟨W, P, g, members, hProduct, (realize_injection E ![g, W, P] 0 1 2).mpr ⟨gMap, ?_⟩, edges⟩
  intro x x' p _ _ hx hx'
  obtain ⟨_, i, T, j, y, hi, hT, hxT, hJ, hY, pair⟩ := (edges x p).mp hx
  obtain ⟨_, k, S, l, z, _, hS, hxS, hL, hZ, pair'⟩ := (edges x' p).mp hx'
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair pair'
  obtain ⟨familyValue, _, uniqueT⟩ := families.2 i (hGood i hi)
  have sameT := (uniqueT S hS).trans (uniqueT T hT).symm
  subst S
  obtain ⟨chosen, _, uniqueJ⟩ := hSelected.2 i (hGood i hi)
  have sameJ := (uniqueJ l hL).trans (uniqueJ j hJ).symm
  subst l
  obtain ⟨o, _, inj⟩ := chooseMap i T j hi hT hJ
  exact ((realize_injection E ![j, T, o] 0 1 2).mp inj).2 x x' y hxT hxS hY hZ


end OAI.PartitionConsistency.InternalWellorderedPart

end

/- InternalNormalFormParts · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Partition of an internal ordinal-product image

An internal ordinal-product presentation and the generator hypotheses yield
two disjoint parts. The copied part is the generator times a subset of the
presentation ordinal. The other part injects into a product of two ordinals.
-/

namespace OAI.PartitionConsistency.InternalNormalFormParts

open Formula SetLanguage InternalGraphs InternalSlices InternalSliceCandidates
open InternalCopiedPart InternalSliceInjections InternalWellorderedPart

variable {M : Type*} (E : M → M → Prop)

theorem exists_normalFormParts (model : Models E ZF) {f A X eta C : M}
    (hChoice : Realize E Fin.elim0 ACwo) (hOrd : Realize E ![eta] (ordinal 0))
    (hImages : Realize E ![A] homogeneousImages)
    (hCart : Realize E ![C, A, eta] (cartesian 0 1 2))
    (hSurj : Realize E ![f, C, X] (surjection 0 1 2)) :
    ∃ J Y W P Q bound b g,
      (∀ i, E i J → E i eta) ∧ (∀ x, E x X ↔ E x Y ∨ E x W) ∧
      (∀ x, E x Y → ¬ E x W) ∧ Realize E ![P, A, J] (cartesian 0 1 2) ∧
      Realize E ![b, P, Y] (surjection 0 1 2) ∧ Realize E ![b, P, Y] (injection 0 1 2) ∧
      Realize E ![bound] (ordinal 0) ∧ Realize E ![Q, eta, bound] (cartesian 0 1 2) ∧
      Realize E ![g, W, Q] (injection 0 1 2) := by
  classical
  obtain ⟨family, hFamily, hFamilyEdge⟩ := exists_sliceFamily E model f A X eta
  have spec (i T : M) (hT : EdgeSpec E family i T) :
      ∀ x, E x T ↔ E x X ∧ FirstHit E f A i x := ((hFamilyEdge i T).mp hT).2
  obtain ⟨J, Y, P, b, indices, copied, product, surj, inj⟩ := exists_copiedPart E model
    hChoice hOrd hImages hCart hSurj hFamily spec
  obtain ⟨good, ordinals, bound, selection, goodSpec, hOrdinals, hBound, graph, contains, selects⟩ :=
    exists_boundedSliceInjectionGraph E model hChoice hOrd hFamily
      (fun i T hT x hx => ((spec i T hT x).mp hx).1)
  have subsetGood (i : M) (hi : E i good) : E i eta := ((goodSpec i).mp hi).1
  obtain ⟨W, Q, g, other, hQ, injOther, _⟩ := exists_wellorderedPartInjection E model
    hOrd hFamily spec subsetGood hOrdinals contains graph selects
  have lookup := ((realize_functionOn E ![family, eta] 0 1).mp hFamily).2
  refine ⟨J, Y, W, P, Q, bound, b, g, fun i hi => ((indices i).mp hi).1,
    fun x => ⟨?_, ?_⟩, ?_, product, surj, inj, hBound, hQ, injOther⟩
  · intro hx
    obtain ⟨i, ⟨hi, first⟩, _⟩ := existsUnique_firstHit E model hOrd hCart hSurj hx
    obtain ⟨T, edgeT, _⟩ := lookup i hi
    by_cases ho : Realize E ![T] (wellorderable 0)
    · exact .inr ((other x).mpr ⟨hx, i, (goodSpec i).mpr ⟨hi, T, edgeT, ho⟩, first⟩)
    · have isCopy : Copy E T := ⟨⟨x, (spec i T edgeT x).mpr ⟨hx, first⟩⟩, ho⟩
      exact .inl ((copied x).mpr ⟨hx, i, (indices i).mpr ⟨hi, T, edgeT, isCopy⟩, first⟩)
  · exact fun h => h.elim (fun hy => ((copied x).mp hy).1) (fun hw => ((other x).mp hw).1)
  · intro x hxY hxW
    obtain ⟨hx, i, hi, firstI⟩ := (copied x).mp hxY
    obtain ⟨_, j, hj, firstJ⟩ := (other x).mp hxW
    obtain ⟨hiEta, T, hT, notWO⟩ := (indices i).mp hi
    obtain ⟨hjEta, U, hU, isWO⟩ := (goodSpec j).mp hj
    obtain ⟨k, _, unique⟩ := existsUnique_firstHit E model hOrd hCart hSurj hx
    have same := (unique j ⟨hjEta, firstJ⟩).trans (unique i ⟨hiEta, firstI⟩).symm
    subst j
    obtain ⟨v, _, sameValue⟩ := lookup i hiEta
    have sameSlice := (sameValue U hU).trans (sameValue T hT).symm
    exact notWO.2 (sameSlice ▸ isWO)

end OAI.PartitionConsistency.InternalNormalFormParts

end

/- InternalCardinalNormalForm · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Comparing internal ordinal profiles

A profile records a bijection with a tagged sum of a generator product and
an ordinal. Coordinate inclusions induce an injection between any sets with
the supplied profiles. All maps in the proof are internal graphs.
-/

namespace OAI.PartitionConsistency.InternalCardinalNormalForm

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalDisjointUnion InternalAntichains InternalFiniteSets InternalCardinalOperations
open InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

def cardinalForm {n : ℕ} (A l r X α β : Fin n) : Formula n :=
  let witness : Formula 9 := (cartesian 6 0 4).conj ((disjointUnion 7 6 5 1 2).conj
    ((injection 8 7 3).conj (surjection 8 7 3)))
  rename ![A, l, r, X, α, β] (.ex (.ex (.ex witness)))

def CardinalForm (A l r X α β : M) : Prop :=
  ∃ P D f, Realize E ![P, A, α] (cartesian 0 1 2) ∧
    Realize E ![D, P, β, l, r] (disjointUnion 0 1 2 3 4) ∧
    Realize E ![f, D, X] (injection 0 1 2) ∧ Realize E ![f, D, X] (surjection 0 1 2)

theorem realize_cardinalForm {n : ℕ} (v : Fin n → M) (A l r X α β : Fin n) :
    Realize E v (cardinalForm A l r X α β) ↔ CardinalForm E (v A) (v l) (v r) (v X) (v α) (v β) := by
  simp only [cardinalForm, CardinalForm, realize_rename, Realize]
  apply exists_congr
  intro P
  apply exists_congr
  intro D
  apply exists_congr
  intro f
  refine and_congr ((realize_cartesian E _ 6 0 4).trans (realize_cartesian E ![P, v A, v α] 0 1 2).symm) ?_
  refine and_congr ((realize_disjointUnion E _ 7 6 5 1 2).trans
    (realize_disjointUnion E ![D, P, v β, v l, v r] 0 1 2 3 4).symm) ?_
  exact and_congr (injection_normalize E _ 8 7 3) (surjection_normalize E _ 8 7 3)

theorem exists_distinctTags (model : Models E ZF) : ∃ l r : M, l ≠ r := by
  obtain ⟨l, hL⟩ := model emptySet IsZFAxiom.emptySet
  have emptyL := (realize_empty E _ 0).mp hL
  obtain ⟨r, hR⟩ := unorderedPair_exists E model l l
  exact ⟨l, r, fun eq => emptyL l (eq.symm ▸ (hR l).mpr (.inl rfl))⟩

theorem ordinal_normalize {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (ordinal a) ↔ Realize E ![v a] (ordinal 0) := by
  have env : v ∘ ![a] = ![v a] ∘ ![0] := by
    funext i
    fin_cases i
    rfl
  simp only [ordinal, transitiveSet, membershipLinear, membershipWellFounded, Realize,
    realize_rename, env]

theorem realize_ordinalProductImages (A : M) : Realize E ![A] ordinalProductImages ↔
    ∀ X, (∃ x, E x X) → ∃ eta, Realize E ![eta] (ordinal 0) ∧
      ∃ C, Realize E ![C, A, eta] (cartesian 0 1 2) ∧ ∃ f, Realize E ![f, C, X] (surjection 0 1 2) := by
  simp only [ordinalProductImages, Realize]
  apply forall_congr'
  intro X
  let ax : Fin 2 → M := Fin.snoc ![A] X
  refine imp_congr (realize_nonempty E ax 1) ?_
  apply exists_congr
  intro eta
  let axEta : Fin 3 → M := Fin.snoc ax eta
  refine and_congr (ordinal_normalize E axEta 2) ?_
  apply exists_congr
  intro C
  let axEtaC : Fin 4 → M := Fin.snoc axEta C
  refine and_congr ((realize_cartesian E axEtaC 3 0 2).trans (realize_cartesian E ![C, A, eta] 0 1 2).symm) ?_
  apply exists_congr
  intro f
  exact surjection_normalize E (Fin.snoc axEtaC f) 4 3 1

/-- The formal representatives used by the normal-form proof are monotone in
both ordinal coordinates. -/
theorem embeds_of_profile_le (model : Models E ZF) {A l r X Y α β α' β' : M}
    (hX : CardinalForm E A l r X α β) (hY : CardinalForm E A l r Y α' β')
    (hα' : Realize E ![α'] (ordinal 0)) (hβ' : Realize E ![β'] (ordinal 0))
    (leA : E α α' ∨ α = α') (leB : E β β' ∨ β = β') :
    ∃ h, Realize E ![h, X, Y] (injection 0 1 2) := by
  obtain ⟨P, D, f, prod, sum, inj, onto⟩ := hX
  obtain ⟨P', D', f', prod', sum', inj', _⟩ := hY
  have incα (x : M) (hx : E x α) : E x α' :=
    leA.elim (fun lt => ordinal_transitive E hα' lt hx) (fun eq => eq ▸ hx)
  have incβ (x : M) (hx : E x β) : E x β' :=
    leB.elim (fun lt => ordinal_transitive E hβ' lt hx) (fun eq => eq ▸ hx)
  have incP (x : M) (hx : E x P) : E x P' := by
    obtain ⟨a, v, ha, hv, pair⟩ := ((realize_cartesian E ![P, A, α] 0 1 2).mp prod x).mp hx
    exact ((realize_cartesian E ![P', A, α'] 0 1 2).mp prod' x).mpr ⟨a, v, ha, incα v hv, pair⟩
  have incD (x : M) (hx : E x D) : E x D' := by
    obtain ⟨a, left | right⟩ := ((realize_disjointUnion E ![D, P, β, l, r] 0 1 2 3 4).mp sum x).mp hx
    · exact ((realize_disjointUnion E ![D', P', β', l, r] 0 1 2 3 4).mp sum' x).mpr
        ⟨a, .inl ⟨incP a left.1, left.2⟩⟩
    · exact ((realize_disjointUnion E ![D', P', β', l, r] 0 1 2 3 4).mp sum' x).mpr
        ⟨a, .inr ⟨incβ a right.1, right.2⟩⟩
  obtain ⟨reverse, reverseInj, _, _⟩ := exists_inverse_bijection E model inj onto
  obtain ⟨incl, inclInj⟩ := exists_inclusion_injection E model incD
  obtain ⟨mid, midInj⟩ := exists_composition_injection E model reverseInj inclInj
  exact exists_composition_injection E model midInj inj'

theorem cardinalForm_empty (model : Models E ZF) {A l r X : M} (hX : EmptySpec E X) :
    CardinalForm E A l r X X X := by
  obtain ⟨P, hP⟩ := InternalSetOperations.exists_cartesian E model A X
  obtain ⟨D, hD⟩ := exists_disjointUnion E model P X l r
  have emptyP : EmptySpec E P := by
    intro p hp
    obtain ⟨_, x, _, hx, _⟩ := ((realize_cartesian E ![P, A, X] 0 1 2).mp hP p).mp hp
    exact hX x hx
  have emptyD : EmptySpec E D := by
    intro d hd
    obtain ⟨x, ⟨hx, _⟩ | ⟨hx, _⟩⟩ :=
      ((realize_disjointUnion E ![D, P, X, l, r] 0 1 2 3 4).mp hD d).mp hd
    · exact emptyP x hx
    · exact hX x hx
  obtain ⟨f, hi, hs⟩ := exists_empty_bijection E model emptyD hX
  exact ⟨P, D, f, hP, hD, hi, hs⟩

theorem cardinalForm_of_parts (model : Models E ZF) {A l r X J Y W P α β f g h : M}
    (tags : l ≠ r) (cover : ∀ x, E x X ↔ E x Y ∨ E x W) (disjoint : ∀ x, E x Y → ¬ E x W)
    (product : Realize E ![P, A, J] (cartesian 0 1 2))
    (iF : Realize E ![f, P, Y] (injection 0 1 2)) (sF : Realize E ![f, P, Y] (surjection 0 1 2))
    (iG : Realize E ![g, α, J] (injection 0 1 2)) (sG : Realize E ![g, α, J] (surjection 0 1 2))
    (iH : Realize E ![h, β, W] (injection 0 1 2)) (sH : Realize E ![h, β, W] (surjection 0 1 2)) :
    CardinalForm E A l r X α β := by
  obtain ⟨Q, hQ⟩ := InternalSetOperations.exists_cartesian E model A α
  obtain ⟨mid, iMid, sMid⟩ := exists_productBijection_right E model iG sG hQ product
  obtain ⟨left, iLeft, sLeft⟩ := exists_composition_bijection E model iMid sMid iF sF
  obtain ⟨D, hD⟩ := exists_disjointUnion E model Q β l r
  obtain ⟨out, iOut, sOut⟩ := exists_bijection_of_disjointParts E model tags hD iLeft sLeft iH sH cover disjoint
  exact ⟨Q, D, out, hQ, hD, iOut, sOut⟩

end OAI.PartitionConsistency.InternalCardinalNormalForm

end

/- InternalCodedSections · Frederico Cançado, CC BY 4.0. -/
section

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

end

/- InternalFiniteSupportSections · Frederico Cançado, CC BY 4.0. -/
section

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

def selectedValue : Formula 5 :=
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

end

/- InternalCodedFiniteSupports · Frederico Cançado, CC BY 4.0. -/
section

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

end

/- InternalFiberSupports · Frederico Cançado, CC BY 4.0. -/
section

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

def supportForFiber : Formula 5 :=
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

end

/- InternalVectorSupports · Frederico Cançado, CC BY 4.0. -/
section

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

def nonzeroCoordinate : Formula 3 :=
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

def supportOfVector : Formula 5 :=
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

end

/- InternalFunctionSpaces · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal products and finitely supported coefficient functions

For sets `domain`, `scalars`, and a distinguished scalar `zero`, this module
constructs the model's own set of all coefficient functions and its subset of
finitely supported functions. No basis or field axioms are assumed here.
-/

namespace OAI.PartitionConsistency.InternalFunctionSpaces

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

/-- The exact nonzero support of a coefficient graph. -/
def SupportSpec (domain zero vector support : M) : Prop := ∀ x, E x support ↔
  E x domain ∧ ∃ c, EdgeSpec E vector x c ∧ c ≠ zero

def supportSpec {n : ℕ} (domain zero vector support : Fin n) : Formula n :=
  rename ![domain, zero, vector, support] (.all ((Formula.mem 4 3).iff
    ((Formula.mem 4 0).conj (.ex ((edge 2 4 5).conj ((Formula.equal 5 1).neg))))) : Formula 4)

theorem realize_supportSpec {n : ℕ} (v : Fin n → M) (domain zero vector support : Fin n) :
    Realize E v (supportSpec domain zero vector support) ↔
      SupportSpec E (v domain) (v zero) (v vector) (v support) := by
  simp [supportSpec, SupportSpec, Realize, realize_edge, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]
  constructor
  · intro h x
    exact ⟨(h x).1, fun ⟨hd, c, hc, hn⟩ => (h x).2 hd c hc hn⟩
  · intro h x
    exact ⟨(h x).mp, fun hd c hc hn => (h x).mpr ⟨hd, c, hc, hn⟩⟩

def finitelySupported {n : ℕ} (domain zero vector : Fin n) : Formula n :=
  rename ![domain, zero, vector] (.ex ((finiteSet 3).conj (supportSpec 0 1 2 3)) : Formula 3)

theorem realize_finitelySupported {n : ℕ} (v : Fin n → M) (domain zero vector : Fin n) :
    Realize E v (finitelySupported domain zero vector) ↔
      ∃ support, Realize E ![support] finiteFormula ∧
        SupportSpec E (v domain) (v zero) (v vector) support := by
  simp [finitelySupported, Realize, realize_finiteSet, realize_supportSpec, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred]

/-- Every internal product `scalars ^ domain` is a set of function graphs. -/
theorem exists_functionSpace (model : Models E ZF) (domain scalars : M) :
    ∃ product, ∀ f, E f product ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) := by
  obtain ⟨pairs, pairSpec⟩ := exists_cartesian E model domain scalars
  obtain ⟨bound, boundSpec⟩ := exists_powerSet E model pairs
  let φ : Formula 3 := mapsTo 2 0 1
  obtain ⟨product, spec⟩ := (realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![domain, scalars] bound
  refine ⟨product, fun f => ?_⟩
  have hs : E f product ↔ E f bound ∧ Realize E ![f, domain, scalars] (mapsTo 0 1 2) := by
    simpa [φ, realize_mapsTo] using spec f
  refine hs.trans ⟨And.right, fun hf => ⟨?_, hf⟩⟩
  apply (boundSpec f).mpr
  intro p hp
  have maps := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp hf
  obtain ⟨x, hx, y, ordered⟩ := ((realize_functionOn E ![f, domain] 0 1).mp maps.1).1 p hp
  exact ((realize_cartesian E ![pairs, domain, scalars] 0 1 2).mp pairSpec p).mpr
    ⟨x, y, hx, maps.2 x y hx ⟨p, hp, ordered⟩, ordered⟩

/-- The finitely supported functions form an internal subset of the product. -/
theorem exists_finitelySupportedSpace (model : Models E ZF) (domain scalars zero : M) :
    ∃ vectors, ∀ f, E f vectors ↔
      Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support := by
  obtain ⟨product, hProduct⟩ := exists_functionSpace E model domain scalars
  let φ : Formula 3 := finitelySupported 0 1 2
  obtain ⟨vectors, spec⟩ := (realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![domain, zero] product
  refine ⟨vectors, fun f => ?_⟩
  have supportMeaning : Realize E (Fin.snoc ![domain, zero] f) φ ↔
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support := by
    change Realize E (Fin.snoc ![domain, zero] f) (finitelySupported 0 1 2) ↔ _
    simpa [Fin.snoc, Fin.castLT, Fin.castPred] using
      (realize_finitelySupported E (Fin.snoc ![domain, zero] f) 0 1 2)
  exact (spec f).trans (and_congr (hProduct f) supportMeaning)

end OAI.PartitionConsistency.InternalFunctionSpaces

end

/- InternalPointwiseOperations · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Pointwise operations on internal function spaces

A binary operation on the scalar set induces a definable operation on its
internal function product. This is the carrier-level construction for vector
addition; no properties of the operation are assumed beyond totality.
-/

namespace OAI.PartitionConsistency.InternalPointwiseOperations

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold

variable {M : Type*} (E : M → M → Prop)

def pointwiseValue : Formula 5 :=
  .ex (.ex ((edge 0 3 5).conj ((edge 1 3 6).conj (stepValue 2 5 6 4))))

private theorem realize_pointwiseValue (f g op x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, g, op] x) y) pointwiseValue ↔
      ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y := by
  simp only [pointwiseValue, Realize, realize_edge, realize_stepValue]
  rfl

/-- Apply an internal total scalar operation pointwise to two internal functions. -/
theorem exists_pointwiseFunction (model : Models E ZF)
    {domain scalars product op f g : M}
    (cart : Realize E ![product, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![op, product, scalars] (mapsTo 0 1 2))
    (hf : Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (hg : Realize E ![g, domain, scalars] (mapsTo 0 1 2)) :
    ∃ result, Realize E ![result, domain, scalars] (mapsTo 0 1 2) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y := by
  have fm := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp hf
  have gm := (realize_mapsTo E ![g, domain, scalars] 0 1 2).mp hg
  have fv := ((realize_functionOn E ![f, domain] 0 1).mp fm.1).2
  have gv := ((realize_functionOn E ![g, domain] 0 1).mp gm.1).2
  have opm := (realize_mapsTo E ![op, product, scalars] 0 1 2).mp operation
  have output_mem (a b y : M) (ha : E a scalars) (hb : E b scalars)
      (h : StepValue E op a b y) : E y scalars := by
    obtain ⟨pair, ordered, edge⟩ := h
    have hp := ((realize_cartesian E ![product, scalars, scalars] 0 1 2).mp cart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact opm.2 pair y hp edge
  have total (x : M) (hx : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, g, op] x) y) pointwiseValue := by
    obtain ⟨a, av, au⟩ := fv x hx
    obtain ⟨b, bv, bu⟩ := gv x hx
    have ha := fm.2 x a hx av
    have hb := gm.2 x b hx bv
    obtain ⟨y, ⟨_, yv⟩, yu⟩ := existsUnique_stepValue E model cart operation ha hb
    refine ⟨y, (realize_pointwiseValue E f g op x y).mpr ⟨a, b, av, bv, yv⟩, ?_⟩
    intro y' hy'
    obtain ⟨a', b', av', bv', yv'⟩ := (realize_pointwiseValue E f g op x y').mp hy'
    have ea := au a' av'
    have eb := bu b' bv'
    subst a'
    subst b'
    exact yu y' ⟨output_mem a b y' ha hb yv', yv'⟩
  obtain ⟨result, graph, edges⟩ := exists_functionGraph E model pointwiseValue ![f, g, op] domain total
  have value (x y : M) : EdgeSpec E result x y ↔ E x domain ∧
      ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y :=
    (realize_edge E ![result, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_pointwiseValue E f g op x y))
  refine ⟨result, (realize_mapsTo E ![result, domain, scalars] 0 1 2).mpr ⟨graph, ?_⟩, value⟩
  intro x y hx hy
  obtain ⟨_, a, b, av, bv, h⟩ := (value x y).mp hy
  exact output_mem a b y (fm.2 x a hx av) (gm.2 x b hx bv) h

/-- Internal function graphs are equal when they have the same edges. -/
theorem graph_eq_of_edges (model : Models E ZF) {f g domain : M}
    (hf : Realize E ![f, domain] (functionOn 0 1))
    (hg : Realize E ![g, domain] (functionOn 0 1))
    (same : ∀ x y, EdgeSpec E f x y ↔ EdgeSpec E g x y) : f = g := by
  have ff := ((realize_functionOn E ![f, domain] 0 1).mp hf).1
  have gg := ((realize_functionOn E ![g, domain] 0 1).mp hg).1
  apply model_extensionality E model
  intro p
  constructor
  · intro hp
    obtain ⟨x, _, y, ordered⟩ := ff p hp
    obtain ⟨q, hq, orderedQ⟩ := (same x y).mp ⟨p, hp, ordered⟩
    exact (orderedPair_unique E model orderedQ ordered) ▸ hq
  · intro hp
    obtain ⟨x, _, y, ordered⟩ := gg p hp
    obtain ⟨q, hq, orderedQ⟩ := (same x y).mpr ⟨p, hp, ordered⟩
    exact (orderedPair_unique E model orderedQ ordered) ▸ hq

def pointwisePair : Formula 4 :=
  .ex (.ex ((orderedPair 2 4 5).conj ((functionOn 3 0).conj
    (.all (.all ((edge 3 6 7).iff
      ((Formula.mem 6 0).conj (rename ![4, 5, 1, 6, 7] pointwiseValue))))))))

private theorem realize_pointwisePair (domain op pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, op] pair) result) pointwisePair ↔
      ∃ f g, OrderedPairSpec E pair f g ∧ Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y := by
  simp [pointwisePair, pointwiseValue, Realize, realize_orderedPair, realize_functionOn, realize_edge,
    realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]
  constructor
  · rintro ⟨f, g, hp, hf, h⟩
    exact ⟨f, g, hp, hf, fun x y => ⟨(h x y).1, fun ⟨hx, a, b, ha, hb, hc⟩ =>
      (h x y).2 hx a b ha hb hc⟩⟩
  · rintro ⟨f, g, hp, hf, h⟩
    exact ⟨f, g, hp, hf, fun x y => ⟨(h x y).mp, fun hx a b ha hb hc =>
      (h x y).mpr ⟨hx, a, b, ha, hb, hc⟩⟩⟩

/-- The pointwise scalar operation forms one internal operation table on the
full function product. -/
theorem exists_pointwiseOperation (model : Models E ZF)
    {domain scalars scalarSquare op functionSpace : M}
    (cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![op, scalarSquare, scalars] (mapsTo 0 1 2))
    (space : ∀ f, E f functionSpace ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ functionSquare functionOp,
      Realize E ![functionSquare, functionSpace, functionSpace] (cartesian 0 1 2) ∧
      Realize E ![functionOp, functionSquare, functionSpace] (mapsTo 0 1 2) ∧
      ∀ f g result, E f functionSpace → E g functionSpace →
        (StepValue E functionOp f g result ↔
          Realize E ![result, domain] (functionOn 0 1) ∧
          ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
            ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y) := by
  obtain ⟨square, squareSpec⟩ := InternalSetOperations.exists_cartesian E model functionSpace functionSpace
  have total (pair : M) (hp : E pair square) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc ![domain, op] pair) result) pointwisePair := by
    obtain ⟨f, g, hf, hg, ordered⟩ :=
      ((realize_cartesian E ![square, functionSpace, functionSpace] 0 1 2).mp squareSpec pair).mp hp
    obtain ⟨result, maps, edges⟩ := exists_pointwiseFunction E model cart operation ((space f).mp hf) ((space g).mp hg)
    have graph := ((realize_mapsTo E ![result, domain, scalars] 0 1 2).mp maps).1
    refine ⟨result, (realize_pointwisePair E domain op pair result).mpr ⟨f, g, ordered, graph, edges⟩, ?_⟩
    intro other otherSpec
    obtain ⟨f', g', ordered', otherGraph, otherEdges⟩ :=
      (realize_pointwisePair E domain op pair other).mp otherSpec
    obtain ⟨eqF, eqG⟩ := orderedPair_injective E ordered' ordered
    subst f'
    subst g'
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherEdges x y).trans (edges x y).symm
  obtain ⟨functionOp, opGraph, opEdges⟩ :=
    exists_functionGraph E model pointwisePair ![domain, op] square total
  have spec (pair result : M) : EdgeSpec E functionOp pair result ↔ E pair square ∧
      ∃ f g, OrderedPairSpec E pair f g ∧ Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y :=
    (realize_edge E ![functionOp, pair, result] 0 1 2).symm.trans
      ((opEdges pair result).trans (and_congr_right fun _ => realize_pointwisePair E domain op pair result))
  have maps : Realize E ![functionOp, square, functionSpace] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![functionOp, square, functionSpace] 0 1 2).mpr ⟨opGraph, ?_⟩
    intro pair result hp edge
    obtain ⟨f, g, hf, hg, ordered⟩ :=
      ((realize_cartesian E ![square, functionSpace, functionSpace] 0 1 2).mp squareSpec pair).mp hp
    obtain ⟨_, f', g', ordered', graph, values⟩ := (spec pair result).mp edge
    obtain ⟨eqF, eqG⟩ := orderedPair_injective E ordered' ordered
    subst f'
    subst g'
    obtain ⟨canonical, canonMap, canonValues⟩ :=
      exists_pointwiseFunction E model cart operation ((space f).mp hf) ((space g).mp hg)
    have eq := graph_eq_of_edges E model graph
      ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp canonMap).1
      (fun x y => (values x y).trans (canonValues x y).symm)
    exact (space result).mpr (eq.symm ▸ canonMap)
  refine ⟨square, functionOp, squareSpec, maps, ?_⟩
  intro f g result hf hg
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨_, f', g', ordered', graph, values⟩ := (spec pair result).mp edge
    obtain ⟨eqF, eqG⟩ := orderedPair_injective E ordered' ordered
    subst f'
    subst g'
    exact ⟨graph, values⟩
  · rintro ⟨graph, values⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model f g
    have hp := ((realize_cartesian E ![square, functionSpace, functionSpace] 0 1 2).mp squareSpec pair).mpr
      ⟨f, g, hf, hg, ordered⟩
    exact ⟨pair, ordered, (spec pair result).mpr ⟨hp, f, g, ordered, graph, values⟩⟩

end OAI.PartitionConsistency.InternalPointwiseOperations

end

/- InternalFiniteSupportOperations · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Closure of finitely supported functions under pointwise operations

A binary scalar operation that sends `(0, 0)` to `0` maps two finitely
supported coefficient functions to another. The argument uses internal
finite unions and does not assume that the scalar set is well-orderable.
-/

namespace OAI.PartitionConsistency.InternalFiniteSupportOperations

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalFiniteRanges InternalFiniteUnions InternalFunctionSpaces
open InternalWordFold InternalPointwiseOperations

variable {M : Type*} (E : M → M → Prop)

/-- Pointwise operations preserving zero preserve finite support. -/
theorem pointwise_finiteSupport (model : Models E ZF)
    {domain scalars zero scalarSquare op f g result sf sg : M}
    (zeroIn : E zero scalars)
    (cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![op, scalarSquare, scalars] (mapsTo 0 1 2))
    (zeroZero : StepValue E op zero zero zero)
    (hr : Realize E ![result, domain, scalars] (mapsTo 0 1 2))
    (edges : ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
      ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y)
    (finiteF : Realize E ![sf] finiteFormula) (supportF : SupportSpec E domain zero f sf)
    (finiteG : Realize E ![sg] finiteFormula) (supportG : SupportSpec E domain zero g sg) :
    ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero result support := by
  classical
  obtain ⟨u, union⟩ := exists_binaryUnion E model sf sg
  have finiteU := finite_union E model finiteF finiteG union
  obtain ⟨support, hs⟩ := InternalVectorSupports.exists_vectorSupport E model result zero domain
  have supportSpec : SupportSpec E domain zero result support := hs
  refine ⟨support, finite_of_subset E model finiteU ?_, supportSpec⟩
  intro x hx
  obtain ⟨xd, y, value, nonzero⟩ := (supportSpec x).mp hx
  obtain ⟨_, a, b, av, bv, step⟩ := (edges x y).mp value
  by_contra notIn
  have noF : ¬ E x sf := fun h => notIn ((union x).mpr (.inl h))
  have noG : ¬ E x sg := fun h => notIn ((union x).mpr (.inr h))
  have az : a = zero := by
    by_contra ne
    exact noF ((supportF x).mpr ⟨xd, a, av, ne⟩)
  have bz : b = zero := by
    by_contra ne
    exact noG ((supportG x).mpr ⟨xd, b, bv, ne⟩)
  subst a
  subst b
  have yIn := ((realize_mapsTo E ![result, domain, scalars] 0 1 2).mp hr).2 x y xd value
  obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model cart operation zeroIn zeroIn
  have yz : y = zero := (unique y ⟨yIn, step⟩).trans (unique zero ⟨zeroIn, zeroZero⟩).symm
  exact nonzero yz

/-- Restrict a pointwise operation on the full product to the internally
constructed space of finitely supported functions. -/
theorem exists_finiteSupportOperation (model : Models E ZF)
    {domain scalars zero scalarSquare op fullSpace finiteSpace : M}
    (zeroIn : E zero scalars)
    (cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![op, scalarSquare, scalars] (mapsTo 0 1 2))
    (zeroZero : StepValue E op zero zero zero)
    (full : ∀ f, E f fullSpace ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (finite : ∀ f, E f finiteSpace ↔
      Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) :
    ∃ finiteSquare finiteOp,
      Realize E ![finiteSquare, finiteSpace, finiteSpace] (cartesian 0 1 2) ∧
      Realize E ![finiteOp, finiteSquare, finiteSpace] (mapsTo 0 1 2) ∧
      ∀ f g result, E f finiteSpace → E g finiteSpace →
        (StepValue E finiteOp f g result ↔
          Realize E ![result, domain] (functionOn 0 1) ∧
          ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
            ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E op a b y) := by
  obtain ⟨fullSquare, fullOp, fullCart, fullMap, fullValues⟩ :=
    exists_pointwiseOperation E model cart operation full
  obtain ⟨finiteSquare, finiteCart⟩ := exists_cartesian E model finiteSpace finiteSpace
  have sub (pair : M) (hp : E pair finiteSquare) : E pair fullSquare := by
    obtain ⟨f, g, hf, hg, ordered⟩ :=
      ((realize_cartesian E ![finiteSquare, finiteSpace, finiteSpace] 0 1 2).mp finiteCart pair).mp hp
    exact ((realize_cartesian E ![fullSquare, fullSpace, fullSpace] 0 1 2).mp fullCart pair).mpr
      ⟨f, g, (full f).mpr ((finite f).mp hf).1, (full g).mpr ((finite g).mp hg).1, ordered⟩
  have fullGraph := ((realize_mapsTo E ![fullOp, fullSquare, fullSpace] 0 1 2).mp fullMap).1
  obtain ⟨finiteOp, finiteGraph, restriction⟩ := exists_graphRestriction E model fullGraph sub
  have values (f g result : M) (hf : E f finiteSpace) (hg : E g finiteSpace) :
      StepValue E finiteOp f g result ↔ StepValue E fullOp f g result := by
    constructor
    · rintro ⟨pair, ordered, edge⟩
      exact ⟨pair, ordered, ((restriction pair result).mp edge).2⟩
    · rintro ⟨pair, ordered, edge⟩
      have hp := ((realize_cartesian E ![finiteSquare, finiteSpace, finiteSpace] 0 1 2).mp finiteCart pair).mpr
        ⟨f, g, hf, hg, ordered⟩
      exact ⟨pair, ordered, (restriction pair result).mpr ⟨hp, edge⟩⟩
  have finiteMap : Realize E ![finiteOp, finiteSquare, finiteSpace] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![finiteOp, finiteSquare, finiteSpace] 0 1 2).mpr ⟨finiteGraph, ?_⟩
    intro pair result hp edge
    obtain ⟨f, g, hf, hg, ordered⟩ :=
      ((realize_cartesian E ![finiteSquare, finiteSpace, finiteSpace] 0 1 2).mp finiteCart pair).mp hp
    have resultFull : E result fullSpace :=
      ((realize_mapsTo E ![fullOp, fullSquare, fullSpace] 0 1 2).mp fullMap).2
        pair result (sub pair hp) ((restriction pair result).mp edge).2
    have fullStep : StepValue E fullOp f g result := ⟨pair, ordered, ((restriction pair result).mp edge).2⟩
    have fv := (finite f).mp hf
    have gv := (finite g).mp hg
    have edgeResult := (fullValues f g result ((full f).mpr fv.1) ((full g).mpr gv.1)).mp fullStep
    obtain ⟨sf, finiteF, supportF⟩ := fv.2
    obtain ⟨sg, finiteG, supportG⟩ := gv.2
    exact (finite result).mpr ⟨(full result).mp resultFull,
      pointwise_finiteSupport E model zeroIn cart operation zeroZero ((full result).mp resultFull)
        edgeResult.2 finiteF supportF finiteG supportG⟩
  refine ⟨finiteSquare, finiteOp, finiteCart, finiteMap, ?_⟩
  intro f g result hf hg
  exact (values f g result hf hg).trans
    (fullValues f g result ((full f).mpr ((finite f).mp hf).1) ((full g).mpr ((finite g).mp hg).1))

end OAI.PartitionConsistency.InternalFiniteSupportOperations

end

/- InternalPointwiseLaws · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Algebraic laws of pointwise operations

These results lift scalar operation laws to an internal set of function
graphs closed under the pointwise operation. They apply to both the full
product and the finitely supported space.
-/

namespace OAI.PartitionConsistency.InternalPointwiseLaws

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalPointwiseOperations InternalGroupTable

variable {M : Type*} (E : M → M → Prop)

def PointwiseSpec (domain scalars carrier scalarOp op : M) : Prop :=
  (∀ f, E f carrier → Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
  ∀ f g result, E f carrier → E g carrier →
    (StepValue E op f g result ↔ Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E g x b ∧ StepValue E scalarOp a b y)

/-- The value of a pointwise operation at a coordinate is the scalar operation
on the two coordinate values. -/
theorem pointwise_value {domain scalars carrier scalarOp op f g r x a b c : M}
    (spec : PointwiseSpec E domain scalars carrier scalarOp op)
    (hf : E f carrier) (hg : E g carrier) (step : StepValue E op f g r)
    (hx : E x domain) (ha : EdgeSpec E f x a) (hb : EdgeSpec E g x b)
    (hc : EdgeSpec E r x c) : StepValue E scalarOp a b c := by
  obtain ⟨_, values⟩ := (spec.2 f g r hf hg).mp step
  obtain ⟨_, a', b', ha', hb', hab⟩ := (values x c).mp hc
  have fgraph := ((realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (spec.1 f hf)).1
  have ggraph := ((realize_mapsTo E ![g, domain, scalars] 0 1 2).mp (spec.1 g hg)).1
  obtain ⟨_, _, uniqueF⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fgraph).2 x hx
  obtain ⟨_, _, uniqueG⟩ := ((realize_functionOn E ![g, domain] 0 1).mp ggraph).2 x hx
  have ea : a' = a := (uniqueF a' ha').trans (uniqueF a ha).symm
  have eb : b' = b := (uniqueG b' hb').trans (uniqueG b hb).symm
  exact ea ▸ eb ▸ hab

private theorem step_output_mem {carrier square op a b c : M}
    (cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2))
    (maps : Realize E ![op, square, carrier] (mapsTo 0 1 2))
    (ha : E a carrier) (hb : E b carrier) (step : StepValue E op a b c) : E c carrier := by
  obtain ⟨pair, ordered, edge⟩ := step
  have hp := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart pair).mpr
    ⟨a, b, ha, hb, ordered⟩
  exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp maps).2 pair c hp edge

/-- Associativity of the scalar operation lifts to the pointwise table. -/
theorem pointwise_assoc (model : Models E ZF)
    {domain scalars carrier scalarOp op square f g h fg gh left right : M}
    (cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2))
    (maps : Realize E ![op, square, carrier] (mapsTo 0 1 2))
    (spec : PointwiseSpec E domain scalars carrier scalarOp op)
    (assoc : ∀ a b c ab bc l r, E a scalars → E b scalars → E c scalars →
      StepValue E scalarOp a b ab → StepValue E scalarOp b c bc →
      StepValue E scalarOp ab c l → StepValue E scalarOp a bc r → l = r)
    (hf : E f carrier) (hg : E g carrier) (hh : E h carrier)
    (hfg : StepValue E op f g fg) (hgh : StepValue E op g h gh)
    (hl : StepValue E op fg h left) (hr : StepValue E op f gh right) : left = right := by
  have hfgM := step_output_mem E cart maps hf hg hfg
  have hghM := step_output_mem E cart maps hg hh hgh
  have hlM := step_output_mem E cart maps hfgM hh hl
  have hrM := step_output_mem E cart maps hf hghM hr
  have lm := (realize_mapsTo E ![left, domain, scalars] 0 1 2).mp (spec.1 left hlM)
  have rm := (realize_mapsTo E ![right, domain, scalars] 0 1 2).mp (spec.1 right hrM)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((spec.2 fg h left hfgM hh).mp hl).2 x y |>.mp edge |>.1
      | exact ((spec.2 f gh right hf hghM).mp hr).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v carrier) : ∃ a, EdgeSpec E v x a ∧ E a scalars := by
      have vm := (realize_mapsTo E ![v, domain, scalars] 0 1 2).mp (spec.1 v hv)
      obtain ⟨a, av, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨a, av, vm.2 x a hx av⟩
    obtain ⟨a, fa, ha⟩ := get f hf
    obtain ⟨b, gb, hb⟩ := get g hg
    obtain ⟨c, hc, hcs⟩ := get h hh
    obtain ⟨ab, fgab, _⟩ := get fg hfgM
    obtain ⟨bc, ghbc, _⟩ := get gh hghM
    obtain ⟨l, lv, _⟩ := get left hlM
    obtain ⟨r, rv, _⟩ := get right hrM
    have eq := assoc a b c ab bc l r ha hb hcs
      (pointwise_value E spec hf hg hfg hx fa gb fgab)
      (pointwise_value E spec hg hh hgh hx gb hc ghbc)
      (pointwise_value E spec hfgM hh hl hx fgab hc lv)
      (pointwise_value E spec hf hghM hr hx fa ghbc rv)
    first
    | have ul := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      obtain ⟨_, _, unique⟩ := ul
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq.symm ▸ rv
    | have ur := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      obtain ⟨_, _, unique⟩ := ur
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq ▸ lv

/-- Commutativity of a scalar operation lifts to its pointwise table. -/
theorem pointwise_comm (model : Models E ZF)
    {domain scalars carrier scalarOp op square f g left right : M}
    (cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2))
    (maps : Realize E ![op, square, carrier] (mapsTo 0 1 2))
    (spec : PointwiseSpec E domain scalars carrier scalarOp op)
    (comm : ∀ a b l r, E a scalars → E b scalars →
      StepValue E scalarOp a b l → StepValue E scalarOp b a r → l = r)
    (hf : E f carrier) (hg : E g carrier)
    (hl : StepValue E op f g left) (hr : StepValue E op g f right) : left = right := by
  have hlM := step_output_mem E cart maps hf hg hl
  have hrM := step_output_mem E cart maps hg hf hr
  have lm := (realize_mapsTo E ![left, domain, scalars] 0 1 2).mp (spec.1 left hlM)
  have rm := (realize_mapsTo E ![right, domain, scalars] 0 1 2).mp (spec.1 right hrM)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((spec.2 f g left hf hg).mp hl).2 x y |>.mp edge |>.1
      | exact ((spec.2 g f right hg hf).mp hr).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v carrier) : ∃ a, EdgeSpec E v x a ∧ E a scalars := by
      have vm := (realize_mapsTo E ![v, domain, scalars] 0 1 2).mp (spec.1 v hv)
      obtain ⟨a, av, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨a, av, vm.2 x a hx av⟩
    obtain ⟨a, fa, ha⟩ := get f hf
    obtain ⟨b, gb, hb⟩ := get g hg
    obtain ⟨l, lv, _⟩ := get left hlM
    obtain ⟨r, rv, _⟩ := get right hrM
    have eq := comm a b l r ha hb
      (pointwise_value E spec hf hg hl hx fa gb lv)
      (pointwise_value E spec hg hf hr hx gb fa rv)
    first
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq.symm ▸ rv
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq ▸ lv

def constantValue : Formula 3 := Formula.equal 2 0

/-- The constant zero function belongs to the internally finite-support space. -/
theorem exists_zeroVector (model : Models E ZF) {domain scalars zero finiteSpace : M}
    (zeroIn : E zero scalars)
    (finite : ∀ f, E f finiteSpace ↔
      Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧
        InternalFunctionSpaces.SupportSpec E domain zero f support) :
    ∃ z, E z finiteSpace ∧ ∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = zero := by
  have total (x : M) (_ : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![zero] x) y) constantValue := by
    exact ⟨zero, rfl, fun _ h => h⟩
  obtain ⟨z, graph, edges⟩ := exists_functionGraph E model constantValue ![zero] domain total
  have values (x y : M) : EdgeSpec E z x y ↔ E x domain ∧ y = zero :=
    (realize_edge E ![z, x, y] 0 1 2).symm.trans (edges x y)
  have maps : Realize E ![z, domain, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![z, domain, scalars] 0 1 2).mpr
      ⟨graph, fun x y _ hy => ((values x y).mp hy).2.symm ▸ zeroIn⟩
  obtain ⟨empty, he⟩ := model emptySet IsZFAxiom.emptySet
  have emptySpec := (realize_empty E _ 0).mp he
  have supp : InternalFunctionSpaces.SupportSpec E domain zero z empty := by
    intro x
    constructor
    · intro hx
      exact (emptySpec x hx).elim
    · rintro ⟨_, y, edge, ne⟩
      exact (ne ((values x y).mp edge).2).elim
  exact ⟨z, (finite z).mpr ⟨maps, empty, empty_is_finite E model emptySpec, supp⟩, values⟩

/-- The constant identity function is a two-sided identity for pointwise
multiplication whenever the scalar table is a group. -/
theorem pointwise_unit (model : Models E ZF)
    {domain scalars carrier scalarSquare scalarOp zero op z : M}
    (scalarGroup : GroupTable E scalars scalarSquare scalarOp zero)
    (spec : PointwiseSpec E domain scalars carrier scalarOp op)
    (hz : E z carrier)
    (zValues : ∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = zero) :
    ∀ f, E f carrier → StepValue E op z f f ∧ StepValue E op f z f := by
  intro f hf
  have fm := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (spec.1 f hf)
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have vals (x y : M) (hx : E x domain) (fy : EdgeSpec E f x y) : E y scalars :=
    fm.2 x y hx fy
  constructor
  · apply (spec.2 z f f hz hf).mpr
    refine ⟨fm.1, fun x y => ⟨?_, ?_⟩⟩
    · intro edge
      obtain ⟨p, hp, ordered⟩ := edge
      have fedge : EdgeSpec E f x y := ⟨p, hp, ordered⟩
      obtain ⟨a, ha, b, ordered'⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fm.1).1 p hp
      have same := orderedPair_injective E ordered ordered'
      have inDomain : E x domain := same.1.symm ▸ ha
      exact ⟨inDomain, zero, y, (zValues x zero).mpr ⟨inDomain, rfl⟩, fedge,
        (scalarGroup.2.2.2.2.1 y (vals x y inDomain fedge)).1⟩
    · rintro ⟨hx, a, b, za, fb, step⟩
      have az : a = zero := ((zValues x a).mp za).2
      subst a
      have bin := vals x b hx fb
      have yin := step_output_mem E scalarCart scalarGroup.2.2.1 scalarGroup.1 bin step
      obtain ⟨c, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 scalarGroup.1 bin
      have eq : y = b := (unique y ⟨yin, step⟩).trans
        (unique b ⟨bin, (scalarGroup.2.2.2.2.1 b bin).1⟩).symm
      exact eq.symm ▸ fb
  · apply (spec.2 f z f hf hz).mpr
    refine ⟨fm.1, fun x y => ⟨?_, ?_⟩⟩
    · intro edge
      obtain ⟨p, hp, ordered⟩ := edge
      have fedge : EdgeSpec E f x y := ⟨p, hp, ordered⟩
      obtain ⟨a, ha, b, ordered'⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fm.1).1 p hp
      have same := orderedPair_injective E ordered ordered'
      have hx : E x domain := same.1.symm ▸ ha
      exact ⟨hx, y, zero, fedge, (zValues x zero).mpr ⟨hx, rfl⟩,
        (scalarGroup.2.2.2.2.1 y (vals x y hx fedge)).2⟩
    · rintro ⟨hx, a, b, fa, zb, step⟩
      have bz : b = zero := ((zValues x b).mp zb).2
      subst b
      have ain := vals x a hx fa
      have yin := step_output_mem E scalarCart scalarGroup.2.2.1 ain scalarGroup.1 step
      obtain ⟨c, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarGroup.2.2.1 ain scalarGroup.1
      have eq : y = a := (unique y ⟨yin, step⟩).trans
        (unique a ⟨ain, (scalarGroup.2.2.2.2.1 a ain).2⟩).symm
      exact eq.symm ▸ fa

end OAI.PartitionConsistency.InternalPointwiseLaws

end

/- InternalPointwiseInverses · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Pointwise inverses in internal function spaces

The inverse of each scalar is uniquely determined, so Replacement constructs
all coordinate inverses at once without an internal choice principle.
-/

namespace OAI.PartitionConsistency.InternalPointwiseInverses

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalGroupTable InternalFunctionSpaces InternalFiniteRanges
open InternalPointwiseLaws InternalPointwiseOperations InternalFiniteSupportOperations

variable {M : Type*} (E : M → M → Prop)

theorem scalar_inverse_unique {scalars square op zero a b c : M}
    (group : GroupTable E scalars square op zero)
    (ha : E a scalars) (hb : E b scalars) (hc : E c scalars)
    (ab : StepValue E op a b zero) (ca : StepValue E op c a zero) : b = c := by
  have ub := (group.2.2.2.2.1 b hb).1
  have uc := (group.2.2.2.2.1 c hc).2
  exact group.2.2.2.1 c a b zero zero b c hc ha hb ca ab ub uc

def inverseValue : Formula 6 :=
  (Formula.mem 5 3).conj (.ex ((edge 0 4 6).conj
    ((stepValue 1 6 5 2).conj (stepValue 1 5 6 2))))

private theorem realize_inverseValue (f op zero scalars x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, op, zero, scalars] x) y) inverseValue ↔
      E y scalars ∧ ∃ a, EdgeSpec E f x a ∧ StepValue E op a y zero ∧ StepValue E op y a zero := by
  simp only [inverseValue, Realize, realize_edge, realize_stepValue]
  rfl

/-- Every internal function into a group has an internal pointwise inverse. -/
theorem exists_productInverse (model : Models E ZF)
    {domain scalars square scalarOp zero f : M}
    (group : GroupTable E scalars square scalarOp zero)
    (fm : Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ inverse, Realize E ![inverse, domain, scalars] (mapsTo 0 1 2) ∧
      ∀ x y, EdgeSpec E inverse x y ↔ E x domain ∧ E y scalars ∧
        ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp a y zero ∧ StepValue E scalarOp y a zero := by
  classical
  have fMap := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp fm
  have fValues := ((realize_functionOn E ![f, domain] 0 1).mp fMap.1).2
  have total (x : M) (hx : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, scalarOp, zero, scalars] x) y) inverseValue := by
    obtain ⟨a, fa, uniqueA⟩ := fValues x hx
    have ha := fMap.2 x a hx fa
    obtain ⟨y, hy, ay, ya⟩ := group.2.2.2.2.2 a ha
    refine ⟨y, (realize_inverseValue E f scalarOp zero scalars x y).mpr ⟨hy, a, fa, ay, ya⟩, ?_⟩
    intro y' hy'
    obtain ⟨hy', a', fa', ay', _⟩ := (realize_inverseValue E f scalarOp zero scalars x y').mp hy'
    have eq := uniqueA a' fa'
    subst a'
    exact scalar_inverse_unique E group ha hy' hy ay' ya
  obtain ⟨inverse, graph, edges⟩ :=
    exists_functionGraph E model inverseValue ![f, scalarOp, zero, scalars] domain total
  have value (x y : M) : EdgeSpec E inverse x y ↔ E x domain ∧ E y scalars ∧
      ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp a y zero ∧ StepValue E scalarOp y a zero :=
    (realize_edge E ![inverse, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_inverseValue E f scalarOp zero scalars x y))
  have maps : Realize E ![inverse, domain, scalars] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![inverse, domain, scalars] 0 1 2).mpr
      ⟨graph, fun x y _ edge => ((value x y).mp edge).2.1⟩
  exact ⟨inverse, maps, value⟩

/-- Each finitely supported function has a pointwise inverse function, also
finitely supported, with scalar inverse equations at every coordinate. -/
theorem exists_pointwiseInverse (model : Models E ZF)
    {domain scalars square scalarOp zero f support : M}
    (group : GroupTable E scalars square scalarOp zero)
    (fm : Realize E ![f, domain, scalars] (mapsTo 0 1 2))
    (finiteSupport : Realize E ![support] finiteFormula)
    (supportSpec : SupportSpec E domain zero f support) :
    ∃ inverse, Realize E ![inverse, domain, scalars] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E inverse x y ↔ E x domain ∧ E y scalars ∧
        ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp a y zero ∧ StepValue E scalarOp y a zero) ∧
      ∃ inverseSupport, Realize E ![inverseSupport] finiteFormula ∧
        SupportSpec E domain zero inverse inverseSupport := by
  classical
  obtain ⟨inverse, maps, value⟩ := exists_productInverse E model group fm
  obtain ⟨invSupport, invSpec⟩ := InternalVectorSupports.exists_vectorSupport E model inverse zero domain
  have invFinite : Realize E ![invSupport] finiteFormula := by
    apply finite_of_subset E model finiteSupport
    intro x hx
    obtain ⟨hd, y, iy, yn⟩ := (invSpec x).mp hx
    obtain ⟨_, hy, a, fa, ay, _⟩ := (value x y).mp iy
    have an : a ≠ zero := by
      intro eq
      subst a
      have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
        (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
          ((realize_cartesian E ![square, scalars] 0 1 1).mp group.2.1)
      obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model cart group.2.2.1 group.1 hy
      have yz : y = zero := (unique y ⟨hy, (group.2.2.2.2.1 y hy).1⟩).trans
        (unique zero ⟨group.1, ay⟩).symm
      exact yn yz
    exact (supportSpec x).mpr ⟨hd, a, fa, an⟩
  exact ⟨inverse, maps, value, invSupport, invFinite, invSpec⟩

/-- A pointwise inverse function is a two-sided inverse of its input. -/
theorem pointwise_inverse_equations (model : Models E ZF)
    {domain scalars square scalarOp zero carrier op z f inv : M}
    (group : GroupTable E scalars square scalarOp zero)
    (spec : PointwiseSpec E domain scalars carrier scalarOp op)
    (hz : E z carrier) (hf : E f carrier) (hi : E inv carrier)
    (zValues : ∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = zero)
    (invValues : ∀ x y, EdgeSpec E inv x y ↔ E x domain ∧ E y scalars ∧
      ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp a y zero ∧ StepValue E scalarOp y a zero) :
    StepValue E op f inv z ∧ StepValue E op inv f z := by
  have fm := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (spec.1 f hf)
  have im := (realize_mapsTo E ![inv, domain, scalars] 0 1 2).mp (spec.1 inv hi)
  have zm := (realize_mapsTo E ![z, domain, scalars] 0 1 2).mp (spec.1 z hz)
  have cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![square, scalars] 0 1 1).mp group.2.1)
  have scalarOutput (a b y : M) (ha : E a scalars) (hb : E b scalars)
      (step : StepValue E scalarOp a b y) : E y scalars := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![square, scalars, scalars] 0 1 2).mp cart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![scalarOp, square, scalars] 0 1 2).mp group.2.2.1).2 pair y hp edge
  have coordinate (x : M) (hx : E x domain) :
      ∃ a b, EdgeSpec E f x a ∧ EdgeSpec E inv x b ∧
        StepValue E scalarOp a b zero ∧ StepValue E scalarOp b a zero := by
    obtain ⟨b, ib, _⟩ := ((realize_functionOn E ![inv, domain] 0 1).mp im.1).2 x hx
    obtain ⟨_, _, a, fa, ab, ba⟩ := (invValues x b).mp ib
    exact ⟨a, b, fa, ib, ab, ba⟩
  have matchF (x a a' : M) (hx : E x domain) (fa : EdgeSpec E f x a) (fa' : EdgeSpec E f x a') : a = a' := by
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fm.1).2 x hx
    exact (unique a fa).trans (unique a' fa').symm
  constructor
  · apply (spec.2 f inv z hf hi).mpr
    refine ⟨zm.1, fun x y => ⟨?_, ?_⟩⟩
    · intro zy
      obtain ⟨hx, eq⟩ := (zValues x y).mp zy
      obtain ⟨a, b, fa, ib, ab, _⟩ := coordinate x hx
      exact ⟨hx, a, b, fa, ib, eq.symm ▸ ab⟩
    · rintro ⟨hx, a, b, fa, ib, step⟩
      obtain ⟨_, hb, a', fa', ab, _⟩ := (invValues x b).mp ib
      have eq := matchF x a' a hx fa' fa
      subst a'
      have ha := fm.2 x a hx fa
      have hy := scalarOutput a b y ha hb step
      obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model cart group.2.2.1 ha hb
      exact (zValues x y).mpr ⟨hx, (unique y ⟨hy, step⟩).trans (unique zero ⟨group.1, ab⟩).symm⟩
  · apply (spec.2 inv f z hi hf).mpr
    refine ⟨zm.1, fun x y => ⟨?_, ?_⟩⟩
    · intro zy
      obtain ⟨hx, eq⟩ := (zValues x y).mp zy
      obtain ⟨a, b, fa, ib, _, ba⟩ := coordinate x hx
      exact ⟨hx, b, a, ib, fa, eq.symm ▸ ba⟩
    · rintro ⟨hx, b, a, ib, fa, step⟩
      obtain ⟨_, hb, a', fa', _, ba⟩ := (invValues x b).mp ib
      have eq := matchF x a' a hx fa' fa
      subst a'
      have ha := fm.2 x a hx fa
      have hy := scalarOutput b a y hb ha step
      obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model cart group.2.2.1 hb ha
      exact (zValues x y).mpr ⟨hx, (unique y ⟨hy, step⟩).trans (unique zero ⟨group.1, ba⟩).symm⟩

/-- Every internal scalar group induces a group on the internally finitely
supported functions, without using choice inside the model. -/
theorem exists_finiteSupportGroup (model : Models E ZF)
    {domain scalars scalarSquare scalarOp zero : M}
    (scalarGroup : GroupTable E scalars scalarSquare scalarOp zero) :
    ∃ vectors square op z,
      GroupTable E vectors square op z ∧
      (∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
        ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) ∧
      (∀ x y, EdgeSpec E z x y ↔ E x domain ∧ y = zero) ∧
      PointwiseSpec E domain scalars vectors scalarOp op := by
  obtain ⟨fullSpace, full⟩ := exists_functionSpace E model domain scalars
  obtain ⟨vectors, finite⟩ := exists_finitelySupportedSpace E model domain scalars zero
  have scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2) :=
    (realize_cartesian E ![scalarSquare, scalars, scalars] 0 1 2).mpr
      ((realize_cartesian E ![scalarSquare, scalars] 0 1 1).mp scalarGroup.2.1)
  have zeroZero := (scalarGroup.2.2.2.2.1 zero scalarGroup.1).1
  obtain ⟨square, op, cart, maps, values⟩ :=
    exists_finiteSupportOperation E model scalarGroup.1 scalarCart scalarGroup.2.2.1 zeroZero full finite
  have spec : PointwiseSpec E domain scalars vectors scalarOp op :=
    ⟨fun f hf => ((finite f).mp hf).1, values⟩
  obtain ⟨z, hz, zValues⟩ := exists_zeroVector E model scalarGroup.1 finite
  have cart' : Realize E ![square, vectors] (cartesian 0 1 1) :=
    (realize_cartesian E ![square, vectors] 0 1 1).mpr
      ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp cart)
  have group : GroupTable E vectors square op z := by
    refine ⟨hz, cart', maps, ?_, pointwise_unit E model scalarGroup spec hz zValues, ?_⟩
    · intro f g h fg gh l r hf hg hh hfg hgh hl hr
      exact pointwise_assoc E model cart maps spec scalarGroup.2.2.2.1 hf hg hh hfg hgh hl hr
    · intro f hf
      obtain ⟨fm, s, fs, ss⟩ := (finite f).mp hf
      obtain ⟨inv, im, iv, si, fi, siSpec⟩ := exists_pointwiseInverse E model scalarGroup fm fs ss
      have hi : E inv vectors := (finite inv).mpr ⟨im, si, fi, siSpec⟩
      have inverse := pointwise_inverse_equations E model scalarGroup spec hz hf hi zValues iv
      exact ⟨inv, hi, inverse⟩
  exact ⟨vectors, square, op, z, group, finite, zValues, spec⟩

end OAI.PartitionConsistency.InternalPointwiseInverses

end

/- InternalScalarActions · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal scalar actions on finitely supported functions

A scalar operation acts coordinatewise. Replacement constructs the resulting
coefficient graph, and an absorbing zero keeps its support finite.
-/

namespace OAI.PartitionConsistency.InternalScalarActions

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalPointwiseOperations InternalFiniteRanges
open InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def scaleValue : Formula 5 :=
  .ex ((edge 0 3 5).conj (stepValue 2 1 5 4))

private theorem realize_scaleValue (f scalar op x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, scalar, op] x) y) scaleValue ↔
      ∃ a, EdgeSpec E f x a ∧ StepValue E op scalar a y := by
  simp only [scaleValue, Realize, realize_edge, realize_stepValue]
  rfl

/-- Construct a coordinatewise scalar multiple as an internal function. -/
theorem exists_scaledFunction (model : Models E ZF)
    {domain scalars square op scalar f : M}
    (cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![op, square, scalars] (mapsTo 0 1 2))
    (scalarIn : E scalar scalars)
    (fm : Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ result, Realize E ![result, domain, scalars] (mapsTo 0 1 2) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ∃ a, EdgeSpec E f x a ∧ StepValue E op scalar a y := by
  have fMap := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp fm
  have fValues := ((realize_functionOn E ![f, domain] 0 1).mp fMap.1).2
  have opMap := (realize_mapsTo E ![op, square, scalars] 0 1 2).mp operation
  have output (a y : M) (ha : E a scalars) (h : StepValue E op scalar a y) : E y scalars := by
    obtain ⟨pair, ordered, edge⟩ := h
    have hp := ((realize_cartesian E ![square, scalars, scalars] 0 1 2).mp cart pair).mpr
      ⟨scalar, a, scalarIn, ha, ordered⟩
    exact opMap.2 pair y hp edge
  have total (x : M) (hx : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, scalar, op] x) y) scaleValue := by
    obtain ⟨a, fa, uniqueA⟩ := fValues x hx
    have ha := fMap.2 x a hx fa
    obtain ⟨y, ⟨_, step⟩, uniqueY⟩ := existsUnique_stepValue E model cart operation scalarIn ha
    refine ⟨y, (realize_scaleValue E f scalar op x y).mpr ⟨a, fa, step⟩, ?_⟩
    intro y' hy'
    obtain ⟨a', fa', step'⟩ := (realize_scaleValue E f scalar op x y').mp hy'
    have eq := uniqueA a' fa'
    subst a'
    exact uniqueY y' ⟨output a y' ha step', step'⟩
  obtain ⟨result, graph, edges⟩ := exists_functionGraph E model scaleValue ![f, scalar, op] domain total
  have values (x y : M) : EdgeSpec E result x y ↔ E x domain ∧
      ∃ a, EdgeSpec E f x a ∧ StepValue E op scalar a y :=
    (realize_edge E ![result, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_scaleValue E f scalar op x y))
  refine ⟨result, (realize_mapsTo E ![result, domain, scalars] 0 1 2).mpr ⟨graph, ?_⟩, values⟩
  intro x y hx hy
  obtain ⟨_, a, fa, h⟩ := (values x y).mp hy
  exact output a y (fMap.2 x a hx fa) h

/-- If multiplication by zero gives zero, scalar multiplication preserves
finite support. -/
theorem scaled_finiteSupport (model : Models E ZF)
    {domain scalars square op scalar zero f result support : M}
    (cart : Realize E ![square, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![op, square, scalars] (mapsTo 0 1 2))
    (scalarIn : E scalar scalars) (zeroIn : E zero scalars)
    (absorbs : StepValue E op scalar zero zero)
    (rm : Realize E ![result, domain, scalars] (mapsTo 0 1 2))
    (values : ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
      ∃ a, EdgeSpec E f x a ∧ StepValue E op scalar a y)
    (finite : Realize E ![support] finiteFormula) (supportSpec : SupportSpec E domain zero f support) :
    ∃ resultSupport, Realize E ![resultSupport] finiteFormula ∧
      SupportSpec E domain zero result resultSupport := by
  classical
  obtain ⟨r, hr⟩ := InternalVectorSupports.exists_vectorSupport E model result zero domain
  refine ⟨r, finite_of_subset E model finite ?_, hr⟩
  intro x hx
  obtain ⟨xd, y, ry, nonzero⟩ := (hr x).mp hx
  obtain ⟨_, a, fa, step⟩ := (values x y).mp ry
  have an : a ≠ zero := by
    intro eq
    subst a
    have yin := ((realize_mapsTo E ![result, domain, scalars] 0 1 2).mp rm).2 x y xd ry
    obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model cart operation scalarIn zeroIn
    exact nonzero ((unique y ⟨yin, step⟩).trans (unique zero ⟨zeroIn, absorbs⟩).symm)
  exact (supportSpec x).mpr ⟨xd, a, fa, an⟩

def scalePair : Formula 4 :=
  .ex (.ex ((orderedPair 2 4 5).conj ((functionOn 3 0).conj
    (.all (.all ((edge 3 6 7).iff
      ((Formula.mem 6 0).conj (rename ![5, 4, 1, 6, 7] scaleValue))))))))

private theorem realize_scalePair (domain op pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, op] pair) result) scalePair ↔
      ∃ scalar f, OrderedPairSpec E pair scalar f ∧ Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ∃ a, EdgeSpec E f x a ∧ StepValue E op scalar a y := by
  simp [scalePair, scaleValue, Realize, realize_orderedPair, realize_functionOn, realize_edge,
    realize_stepValue, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]
  constructor
  · rintro ⟨scalar, f, hp, hf, h⟩
    exact ⟨scalar, f, hp, hf, fun x y => ⟨(h x y).1, fun ⟨hx, a, ha, hb⟩ =>
      (h x y).2 hx a ha hb⟩⟩
  · rintro ⟨scalar, f, hp, hf, h⟩
    exact ⟨scalar, f, hp, hf, fun x y => ⟨(h x y).mp, fun hx a ha hb =>
      (h x y).mpr ⟨hx, a, ha, hb⟩⟩⟩

/-- The pointwise action table on a full internal function product. -/
theorem exists_functionAction (model : Models E ZF)
    {domain scalars scalarSquare scalarOp vectors : M}
    (cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![scalarOp, scalarSquare, scalars] (mapsTo 0 1 2))
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ product action,
      Realize E ![product, scalars, vectors] (cartesian 0 1 2) ∧
      Realize E ![action, product, vectors] (mapsTo 0 1 2) ∧
      ∀ scalar f result, E scalar scalars → E f vectors →
        (StepValue E action scalar f result ↔
          Realize E ![result, domain] (functionOn 0 1) ∧
          ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
            ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp scalar a y) := by
  obtain ⟨product, productSpec⟩ := exists_cartesian E model scalars vectors
  have total (pair : M) (hp : E pair product) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc ![domain, scalarOp] pair) result) scalePair := by
    obtain ⟨scalar, f, hs, hf, ordered⟩ :=
      ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp productSpec pair).mp hp
    obtain ⟨result, maps, edges⟩ := exists_scaledFunction E model cart operation hs ((full f).mp hf)
    have graph := ((realize_mapsTo E ![result, domain, scalars] 0 1 2).mp maps).1
    refine ⟨result, (realize_scalePair E domain scalarOp pair result).mpr ⟨scalar, f, ordered, graph, edges⟩, ?_⟩
    intro other otherSpec
    obtain ⟨scalar', f', ordered', otherGraph, otherEdges⟩ :=
      (realize_scalePair E domain scalarOp pair other).mp otherSpec
    obtain ⟨eqS, eqF⟩ := orderedPair_injective E ordered' ordered
    subst scalar'
    subst f'
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherEdges x y).trans (edges x y).symm
  obtain ⟨action, actionGraph, actionEdges⟩ :=
    exists_functionGraph E model scalePair ![domain, scalarOp] product total
  have spec (pair result : M) : EdgeSpec E action pair result ↔ E pair product ∧
      ∃ scalar f, OrderedPairSpec E pair scalar f ∧ Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp scalar a y :=
    (realize_edge E ![action, pair, result] 0 1 2).symm.trans
      ((actionEdges pair result).trans (and_congr_right fun _ => realize_scalePair E domain scalarOp pair result))
  have actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![action, product, vectors] 0 1 2).mpr ⟨actionGraph, ?_⟩
    intro pair result hp edge
    obtain ⟨scalar, f, hs, hf, ordered⟩ :=
      ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp productSpec pair).mp hp
    obtain ⟨_, scalar', f', ordered', graph, values⟩ := (spec pair result).mp edge
    obtain ⟨eqS, eqF⟩ := orderedPair_injective E ordered' ordered
    subst scalar'
    subst f'
    obtain ⟨canonical, canonicalMap, canonicalValues⟩ :=
      exists_scaledFunction E model cart operation hs ((full f).mp hf)
    have eq := graph_eq_of_edges E model graph
      ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp canonicalMap).1
      (fun x y => (values x y).trans (canonicalValues x y).symm)
    have resultMap : Realize E ![result, domain, scalars] (mapsTo 0 1 2) := eq.symm ▸ canonicalMap
    exact (full result).mpr resultMap
  refine ⟨product, action, productSpec, actionMap, ?_⟩
  intro scalar f result hs hf
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨_, scalar', f', ordered', graph, values⟩ := (spec pair result).mp edge
    obtain ⟨eqS, eqF⟩ := orderedPair_injective E ordered' ordered
    subst scalar'
    subst f'
    exact ⟨graph, values⟩
  · rintro ⟨graph, values⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar f
    have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp productSpec pair).mpr
      ⟨scalar, f, hs, hf, ordered⟩
    exact ⟨pair, ordered, (spec pair result).mpr ⟨hp, scalar, f, ordered, graph, values⟩⟩


/-- Construct one internal scalar-action graph on finitely supported vectors. -/
theorem exists_finiteSupportAction (model : Models E ZF)
    {domain scalars zero scalarSquare scalarOp vectors : M}
    (zeroIn : E zero scalars)
    (cart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (operation : Realize E ![scalarOp, scalarSquare, scalars] (mapsTo 0 1 2))
    (absorbs : ∀ scalar, E scalar scalars → StepValue E scalarOp scalar zero zero)
    (finite : ∀ f, E f vectors ↔
      Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support) :
    ∃ product action,
      Realize E ![product, scalars, vectors] (cartesian 0 1 2) ∧
      Realize E ![action, product, vectors] (mapsTo 0 1 2) ∧
      ∀ scalar f result, E scalar scalars → E f vectors →
        (StepValue E action scalar f result ↔
          Realize E ![result, domain] (functionOn 0 1) ∧
          ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
            ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp scalar a y) := by
  obtain ⟨product, productSpec⟩ := exists_cartesian E model scalars vectors
  have total (pair : M) (hp : E pair product) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc ![domain, scalarOp] pair) result) scalePair := by
    obtain ⟨scalar, f, hs, hf, ordered⟩ :=
      ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp productSpec pair).mp hp
    obtain ⟨result, maps, edges⟩ := exists_scaledFunction E model cart operation hs ((finite f).mp hf).1
    have graph := ((realize_mapsTo E ![result, domain, scalars] 0 1 2).mp maps).1
    refine ⟨result, (realize_scalePair E domain scalarOp pair result).mpr ⟨scalar, f, ordered, graph, edges⟩, ?_⟩
    intro other otherSpec
    obtain ⟨scalar', f', ordered', otherGraph, otherEdges⟩ :=
      (realize_scalePair E domain scalarOp pair other).mp otherSpec
    obtain ⟨eqS, eqF⟩ := orderedPair_injective E ordered' ordered
    subst scalar'
    subst f'
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherEdges x y).trans (edges x y).symm
  obtain ⟨action, actionGraph, actionEdges⟩ :=
    exists_functionGraph E model scalePair ![domain, scalarOp] product total
  have spec (pair result : M) : EdgeSpec E action pair result ↔ E pair product ∧
      ∃ scalar f, OrderedPairSpec E pair scalar f ∧ Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp scalar a y :=
    (realize_edge E ![action, pair, result] 0 1 2).symm.trans
      ((actionEdges pair result).trans (and_congr_right fun _ => realize_scalePair E domain scalarOp pair result))
  have actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![action, product, vectors] 0 1 2).mpr ⟨actionGraph, ?_⟩
    intro pair result hp edge
    obtain ⟨scalar, f, hs, hf, ordered⟩ :=
      ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp productSpec pair).mp hp
    obtain ⟨_, scalar', f', ordered', graph, values⟩ := (spec pair result).mp edge
    obtain ⟨eqS, eqF⟩ := orderedPair_injective E ordered' ordered
    subst scalar'
    subst f'
    obtain ⟨canonical, canonicalMap, canonicalValues⟩ :=
      exists_scaledFunction E model cart operation hs ((finite f).mp hf).1
    have eq := graph_eq_of_edges E model graph
      ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp canonicalMap).1
      (fun x y => (values x y).trans (canonicalValues x y).symm)
    have resultMap : Realize E ![result, domain, scalars] (mapsTo 0 1 2) := eq.symm ▸ canonicalMap
    obtain ⟨_, s, fs, ss⟩ := (finite f).mp hf
    exact (finite result).mpr ⟨resultMap,
      scaled_finiteSupport E model cart operation hs zeroIn (absorbs scalar hs) resultMap values fs ss⟩
  refine ⟨product, action, productSpec, actionMap, ?_⟩
  intro scalar f result hs hf
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨_, scalar', f', ordered', graph, values⟩ := (spec pair result).mp edge
    obtain ⟨eqS, eqF⟩ := orderedPair_injective E ordered' ordered
    subst scalar'
    subst f'
    exact ⟨graph, values⟩
  · rintro ⟨graph, values⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model scalar f
    have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp productSpec pair).mpr
      ⟨scalar, f, hs, hf, ordered⟩
    exact ⟨pair, ordered, (spec pair result).mpr ⟨hp, scalar, f, ordered, graph, values⟩⟩

end OAI.PartitionConsistency.InternalScalarActions

end

/- InternalScalarActionLaws · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Laws of internal pointwise scalar actions

Scalar identities lift coordinatewise to the internally constructed action.
-/

namespace OAI.PartitionConsistency.InternalScalarActionLaws

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalWordFold InternalPointwiseOperations InternalPointwiseLaws

variable {M : Type*} (E : M → M → Prop)

def ActionSpec (domain scalars vectors scalarOp action : M) : Prop :=
  (∀ f, E f vectors → Realize E ![f, domain, scalars] (mapsTo 0 1 2)) ∧
  ∀ scalar f result, E scalar scalars → E f vectors →
    (StepValue E action scalar f result ↔ Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ∃ a, EdgeSpec E f x a ∧ StepValue E scalarOp scalar a y)

/-- Evaluating an internal scalar action agrees with the scalar operation at
that coordinate. -/
theorem action_value {domain scalars vectors scalarOp action scalar f result x a b : M}
    (spec : ActionSpec E domain scalars vectors scalarOp action)
    (hs : E scalar scalars) (hf : E f vectors) (step : StepValue E action scalar f result)
    (hx : E x domain) (fa : EdgeSpec E f x a) (rb : EdgeSpec E result x b) :
    StepValue E scalarOp scalar a b := by
  obtain ⟨_, values⟩ := (spec.2 scalar f result hs hf).mp step
  obtain ⟨_, a', fa', step'⟩ := (values x b).mp rb
  have fm := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (spec.1 f hf)
  obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fm.1).2 x hx
  have eq := (unique a' fa').trans (unique a fa).symm
  exact eq ▸ step'

private theorem action_output_mem {scalars vectors product action scalar f r : M}
    (cart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (maps : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (hs : E scalar scalars) (hf : E f vectors) (step : StepValue E action scalar f r) : E r vectors := by
  obtain ⟨pair, ordered, edge⟩ := step
  have hp := ((realize_cartesian E ![product, scalars, vectors] 0 1 2).mp cart pair).mpr
    ⟨scalar, f, hs, hf, ordered⟩
  exact ((realize_mapsTo E ![action, product, vectors] 0 1 2).mp maps).2 pair r hp edge

/-- Associativity of scalar multiplication lifts to scalar action on vectors. -/
theorem action_assoc (model : Models E ZF)
    {domain scalars vectors scalarOp action product a b ab f bf left right : M}
    (cart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (maps : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (spec : ActionSpec E domain scalars vectors scalarOp action)
    (assoc : ∀ a b c ab bc l r, E a scalars → E b scalars → E c scalars →
      StepValue E scalarOp a b ab → StepValue E scalarOp b c bc →
      StepValue E scalarOp ab c l → StepValue E scalarOp a bc r → l = r)
    (ha : E a scalars) (hb : E b scalars) (hab : E ab scalars) (hf : E f vectors)
    (scalarStep : StepValue E scalarOp a b ab)
    (bfStep : StepValue E action b f bf) (leftStep : StepValue E action a bf left)
    (rightStep : StepValue E action ab f right) : left = right := by
  have hbf := action_output_mem E cart maps hb hf bfStep
  have hl := action_output_mem E cart maps ha hbf leftStep
  have hr := action_output_mem E cart maps hab hf rightStep
  have lm := (realize_mapsTo E ![left, domain, scalars] 0 1 2).mp (spec.1 left hl)
  have rm := (realize_mapsTo E ![right, domain, scalars] 0 1 2).mp (spec.1 right hr)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((spec.2 a bf left ha hbf).mp leftStep).2 x y |>.mp edge |>.1
      | exact ((spec.2 ab f right hab hf).mp rightStep).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v vectors) : ∃ c, EdgeSpec E v x c ∧ E c scalars := by
      have vm := (realize_mapsTo E ![v, domain, scalars] 0 1 2).mp (spec.1 v hv)
      obtain ⟨c, cv, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨c, cv, vm.2 x c hx cv⟩
    obtain ⟨c, fc, hc⟩ := get f hf
    obtain ⟨bc, bcval, _⟩ := get bf hbf
    obtain ⟨l, lv, _⟩ := get left hl
    obtain ⟨r, rv, _⟩ := get right hr
    have eq := assoc a b c ab bc r l ha hb hc scalarStep
      (action_value E spec hb hf bfStep hx fc bcval)
      (action_value E spec hab hf rightStep hx fc rv)
      (action_value E spec ha hbf leftStep hx bcval lv)
    first
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq ▸ rv
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq.symm ▸ lv

/-- A scalar left identity acts as the identity on all vectors. -/
theorem action_identity (model : Models E ZF)
    {domain scalars vectors scalarSquare scalarOp action product one f result : M}
    (scalarCart : Realize E ![scalarSquare, scalars, scalars] (cartesian 0 1 2))
    (scalarMap : Realize E ![scalarOp, scalarSquare, scalars] (mapsTo 0 1 2))
    (cart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (maps : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (spec : ActionSpec E domain scalars vectors scalarOp action)
    (oneIn : E one scalars)
    (unit : ∀ a, E a scalars → StepValue E scalarOp one a a)
    (hf : E f vectors) (step : StepValue E action one f result) : result = f := by
  have hr := action_output_mem E cart maps oneIn hf step
  have fm := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp (spec.1 f hf)
  have rm := (realize_mapsTo E ![result, domain, scalars] 0 1 2).mp (spec.1 result hr)
  apply graph_eq_of_edges E model rm.1 fm.1
  intro x y
  constructor
  · intro ry
    obtain ⟨hx, a, fa, scalarStep⟩ := ((spec.2 one f result oneIn hf).mp step).2 x y |>.mp ry
    have ha := fm.2 x a hx fa
    have hy := rm.2 x y hx ry
    obtain ⟨v, _, unique⟩ := existsUnique_stepValue E model scalarCart scalarMap oneIn ha
    have eq : y = a := (unique y ⟨hy, scalarStep⟩).trans (unique a ⟨ha, unit a ha⟩).symm
    exact eq.symm ▸ fa
  · intro fy
    obtain ⟨pair, hp, ordered⟩ := fy
    have edge : EdgeSpec E f x y := ⟨pair, hp, ordered⟩
    obtain ⟨x', hx', y', ordered'⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fm.1).1 pair hp
    have eq := orderedPair_injective E ordered ordered'
    have hx : E x domain := eq.1.symm ▸ hx'
    exact (((spec.2 one f result oneIn hf).mp step).2 x y).mpr
      ⟨hx, y, edge, unit y (fm.2 x y hx edge)⟩

private theorem binary_output_mem {vectors square op f g r : M}
    (cart : Realize E ![square, vectors, vectors] (cartesian 0 1 2))
    (maps : Realize E ![op, square, vectors] (mapsTo 0 1 2))
    (hf : E f vectors) (hg : E g vectors) (step : StepValue E op f g r) : E r vectors := by
  obtain ⟨pair, ordered, edge⟩ := step
  have hp := ((realize_cartesian E ![square, vectors, vectors] 0 1 2).mp cart pair).mpr
    ⟨f, g, hf, hg, ordered⟩
  exact ((realize_mapsTo E ![op, square, vectors] 0 1 2).mp maps).2 pair r hp edge

/-- Scalar multiplication distributes over vector addition when the scalar
operations satisfy the corresponding distributive law. -/
theorem action_distributes_vector_add (model : Models E ZF)
    {domain scalars vectors mul add action addOp product addSquare
      a f g fg af ag left right : M}
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (addCart : Realize E ![addSquare, vectors, vectors] (cartesian 0 1 2))
    (addMap : Realize E ![addOp, addSquare, vectors] (mapsTo 0 1 2))
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (addSpec : PointwiseSpec E domain scalars vectors add addOp)
    (distrib : ∀ a b c bc ab ac l r, E a scalars → E b scalars → E c scalars →
      StepValue E add b c bc → StepValue E mul a b ab → StepValue E mul a c ac →
      StepValue E mul a bc l → StepValue E add ab ac r → l = r)
    (ha : E a scalars) (hf : E f vectors) (hg : E g vectors)
    (hfg : StepValue E addOp f g fg) (haf : StepValue E action a f af)
    (hag : StepValue E action a g ag) (hl : StepValue E action a fg left)
    (hr : StepValue E addOp af ag right) : left = right := by
  have hfgM := binary_output_mem E addCart addMap hf hg hfg
  have hafM := action_output_mem E actionCart actionMap ha hf haf
  have hagM := action_output_mem E actionCart actionMap ha hg hag
  have hlM := action_output_mem E actionCart actionMap ha hfgM hl
  have hrM := binary_output_mem E addCart addMap hafM hagM hr
  have lm := (realize_mapsTo E ![left, domain, scalars] 0 1 2).mp (actionSpec.1 left hlM)
  have rm := (realize_mapsTo E ![right, domain, scalars] 0 1 2).mp (actionSpec.1 right hrM)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((actionSpec.2 a fg left ha hfgM).mp hl).2 x y |>.mp edge |>.1
      | exact ((addSpec.2 af ag right hafM hagM).mp hr).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v vectors) : ∃ c, EdgeSpec E v x c ∧ E c scalars := by
      have vm := (realize_mapsTo E ![v, domain, scalars] 0 1 2).mp (actionSpec.1 v hv)
      obtain ⟨c, cv, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨c, cv, vm.2 x c hx cv⟩
    obtain ⟨b, fb, hb⟩ := get f hf
    obtain ⟨c, gc, hc⟩ := get g hg
    obtain ⟨bc, fgbc, _⟩ := get fg hfgM
    obtain ⟨ab, afab, _⟩ := get af hafM
    obtain ⟨ac, agac, _⟩ := get ag hagM
    obtain ⟨l, lv, _⟩ := get left hlM
    obtain ⟨r, rv, _⟩ := get right hrM
    have eq := distrib a b c bc ab ac l r ha hb hc
      (pointwise_value E addSpec hf hg hfg hx fb gc fgbc)
      (action_value E actionSpec ha hf haf hx fb afab)
      (action_value E actionSpec ha hg hag hx gc agac)
      (action_value E actionSpec ha hfgM hl hx fgbc lv)
      (pointwise_value E addSpec hafM hagM hr hx afab agac rv)
    first
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq.symm ▸ rv
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq ▸ lv

/-- Scalar addition distributes through the action on a fixed vector. -/
theorem action_distributes_scalar_add (model : Models E ZF)
    {domain scalars vectors mul add action addOp product addSquare
      a b ab f af bf left right : M}
    (actionCart : Realize E ![product, scalars, vectors] (cartesian 0 1 2))
    (actionMap : Realize E ![action, product, vectors] (mapsTo 0 1 2))
    (addCart : Realize E ![addSquare, vectors, vectors] (cartesian 0 1 2))
    (addMap : Realize E ![addOp, addSquare, vectors] (mapsTo 0 1 2))
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (addSpec : PointwiseSpec E domain scalars vectors add addOp)
    (distrib : ∀ a b c ab ac bc l r, E a scalars → E b scalars → E c scalars →
      StepValue E add a b ab → StepValue E mul a c ac → StepValue E mul b c bc →
      StepValue E mul ab c l → StepValue E add ac bc r → l = r)
    (ha : E a scalars) (hb : E b scalars) (hab : E ab scalars) (hf : E f vectors)
    (habStep : StepValue E add a b ab) (haf : StepValue E action a f af)
    (hbf : StepValue E action b f bf) (hl : StepValue E action ab f left)
    (hr : StepValue E addOp af bf right) : left = right := by
  have hafM := action_output_mem E actionCart actionMap ha hf haf
  have hbfM := action_output_mem E actionCart actionMap hb hf hbf
  have hlM := action_output_mem E actionCart actionMap hab hf hl
  have hrM := binary_output_mem E addCart addMap hafM hbfM hr
  have lm := (realize_mapsTo E ![left, domain, scalars] 0 1 2).mp (actionSpec.1 left hlM)
  have rm := (realize_mapsTo E ![right, domain, scalars] 0 1 2).mp (actionSpec.1 right hrM)
  apply graph_eq_of_edges E model lm.1 rm.1
  intro x y
  constructor <;> intro edge
  all_goals
    have hx : E x domain := by
      first
      | exact ((actionSpec.2 ab f left hab hf).mp hl).2 x y |>.mp edge |>.1
      | exact ((addSpec.2 af bf right hafM hbfM).mp hr).2 x y |>.mp edge |>.1
    have get (v : M) (hv : E v vectors) : ∃ c, EdgeSpec E v x c ∧ E c scalars := by
      have vm := (realize_mapsTo E ![v, domain, scalars] 0 1 2).mp (actionSpec.1 v hv)
      obtain ⟨c, cv, _⟩ := ((realize_functionOn E ![v, domain] 0 1).mp vm.1).2 x hx
      exact ⟨c, cv, vm.2 x c hx cv⟩
    obtain ⟨c, fc, hc⟩ := get f hf
    obtain ⟨ac, afac, _⟩ := get af hafM
    obtain ⟨bc, bfbc, _⟩ := get bf hbfM
    obtain ⟨l, lv, _⟩ := get left hlM
    obtain ⟨r, rv, _⟩ := get right hrM
    have eq := distrib a b c ab ac bc l r ha hb hc habStep
      (action_value E actionSpec ha hf haf hx fc afac)
      (action_value E actionSpec hb hf hbf hx fc bfbc)
      (action_value E actionSpec hab hf hl hx fc lv)
      (pointwise_value E addSpec hafM hbfM hr hx afac bfbc rv)
    first
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![left, domain] 0 1).mp lm.1).2 x hx
      have yl := (unique y edge).trans (unique l lv).symm
      exact yl.symm ▸ eq.symm ▸ rv
    | obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![right, domain] 0 1).mp rm.1).2 x hx
      have yr := (unique y edge).trans (unique r rv).symm
      exact yr.symm ▸ eq ▸ lv

end OAI.PartitionConsistency.InternalScalarActionLaws

end
