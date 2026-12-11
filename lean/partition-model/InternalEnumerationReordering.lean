import InternalWordCodes
import InternalWordInduction
import InternalGraphOperations

/-! Bijections between internal enumerations with the same range. The
construction uses Replacement in the model and does not choose from an
infinite family of fibers. -/

namespace OAI.PartitionConsistency.InternalEnumerationReordering

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordCodes

variable {M : Type*} (E : M → M → Prop)

def matchingValue : Formula 4 := .ex ((edge 0 2 4).conj (edge 1 3 4))

theorem realize_matchingValue (f g x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, g] x) y) matchingValue ↔
      ∃ a, EdgeSpec E f x a ∧ EdgeSpec E g y a := by
  simp [matchingValue, Realize, realize_edge]

/-- Two injective internal enumerations with the same range determine an
internal bijection of their index sets, matching corresponding values. -/
theorem exists_matchingBijection (model : Models E ZF) {alphabet leftIndex rightIndex leftGraph rightGraph : M}
    (leftInj : Realize E ![leftGraph, leftIndex, alphabet] (injection 0 1 2))
    (rightInj : Realize E ![rightGraph, rightIndex, alphabet] (injection 0 1 2))
    (sameRange : ∀ a, (∃ i, E i leftIndex ∧ EdgeSpec E leftGraph i a) ↔
      (∃ j, E j rightIndex ∧ EdgeSpec E rightGraph j a)) :
    ∃ reindex, Realize E ![reindex, leftIndex, rightIndex] (injection 0 1 2) ∧
      Realize E ![reindex, leftIndex, rightIndex] (surjection 0 1 2) ∧
      ∀ i j, EdgeSpec E reindex i j ↔ E i leftIndex ∧
        ∃ a, EdgeSpec E leftGraph i a ∧ EdgeSpec E rightGraph j a := by
  have li := (realize_injection E ![leftGraph, leftIndex, alphabet] 0 1 2).mp leftInj
  have ri := (realize_injection E ![rightGraph, rightIndex, alphabet] 0 1 2).mp rightInj
  have lm := (realize_mapsTo E ![leftGraph, leftIndex, alphabet] 0 1 2).mp li.1
  have rm := (realize_mapsTo E ![rightGraph, rightIndex, alphabet] 0 1 2).mp ri.1
  have lt := ((realize_functionOn E ![leftGraph, leftIndex] 0 1).mp lm.1).2
  have rt := ((realize_functionOn E ![rightGraph, rightIndex] 0 1).mp rm.1).2
  have domR {j a : M} (h : EdgeSpec E rightGraph j a) : E j rightIndex :=
    InternalWordInduction.edge_mem_domain E rm.1 h
  have domL {i a : M} (h : EdgeSpec E leftGraph i a) : E i leftIndex :=
    InternalWordInduction.edge_mem_domain E lm.1 h
  have total (i : M) (hi : E i leftIndex) :
      ∃! j, Realize E (Fin.snoc (Fin.snoc ![leftGraph, rightGraph] i) j) matchingValue := by
    obtain ⟨a, ea, ua⟩ := lt i hi
    obtain ⟨j, hj, ej⟩ := (sameRange a).mp ⟨i, hi, ea⟩
    refine ⟨j, (realize_matchingValue E leftGraph rightGraph i j).mpr ⟨a, ea, ej⟩, ?_⟩
    intro k hk
    obtain ⟨b, eb, ek⟩ := (realize_matchingValue E leftGraph rightGraph i k).mp hk
    have same := (ua b eb).trans (ua a ea).symm
    exact ri.2 k j a (domR ek) hj (same ▸ ek) ej
  obtain ⟨reindex, graph, hEdge⟩ := exists_functionGraph E model matchingValue ![leftGraph, rightGraph] leftIndex total
  have edge (i j : M) : EdgeSpec E reindex i j ↔ E i leftIndex ∧
      ∃ a, EdgeSpec E leftGraph i a ∧ EdgeSpec E rightGraph j a :=
    (realize_edge E ![reindex, i, j] 0 1 2).symm.trans
      ((hEdge i j).trans (and_congr_right fun _ => realize_matchingValue E leftGraph rightGraph i j))
  have maps : Realize E ![reindex, leftIndex, rightIndex] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![reindex, leftIndex, rightIndex] 0 1 2).mpr
      ⟨graph, fun i j _ h => by obtain ⟨_, a, _, ej⟩ := (edge i j).mp h; exact domR ej⟩
  refine ⟨reindex, (realize_injection E ![reindex, leftIndex, rightIndex] 0 1 2).mpr ⟨maps, ?_⟩,
    (realize_surjection E ![reindex, leftIndex, rightIndex] 0 1 2).mpr ⟨maps, ?_⟩, edge⟩
  · intro i k j hi hk eij ekj
    obtain ⟨_, a, eia, eja⟩ := (edge i j).mp eij
    obtain ⟨_, b, ekb, ejb⟩ := (edge k j).mp ekj
    obtain ⟨v, _, unique⟩ := rt j (domR eja)
    have same := (unique a eja).trans (unique b ejb).symm
    exact li.2 i k a hi hk eia (same.symm ▸ ekb)
  · intro j hj
    obtain ⟨a, ej, _⟩ := rt j hj
    obtain ⟨i, hi, ei⟩ := (sameRange a).mpr ⟨j, hj, ej⟩
    exact ⟨i, hi, (edge i j).mpr ⟨hi, a, ei, ej⟩⟩

/-- A reordering carries each position of the first word to a unique position
of the second word with the same letter. -/
def WordReordering (w alphabet left right : M) : Prop :=
  ∃ n m f g reindex, E n w ∧ E m w ∧ OrderedPairSpec E left n f ∧
    OrderedPairSpec E right m g ∧ Realize E ![f, n, alphabet] (mapsTo 0 1 2) ∧
    Realize E ![g, m, alphabet] (mapsTo 0 1 2) ∧
    Realize E ![reindex, n, m] (injection 0 1 2) ∧
    Realize E ![reindex, n, m] (surjection 0 1 2) ∧
    ∀ i j a, EdgeSpec E reindex i j → EdgeSpec E f i a → EdgeSpec E g j a

def wordReordering {n : ℕ} (w alphabet left right : Fin n) : Formula n :=
  let correspond : Formula 12 := (edge 8 9 10).imp ((edge 6 9 11).imp (edge 7 10 11))
  let body : Formula 9 := (mem 4 0).conj ((mem 5 0).conj
    ((orderedPair 2 4 6).conj ((orderedPair 3 5 7).conj
    ((mapsTo 6 4 1).conj ((mapsTo 7 5 1).conj
    ((injection 8 4 5).conj ((surjection 8 4 5).conj
      (.all (.all (.all correspond))))))))))
  rename ![w, alphabet, left, right] (.ex (.ex (.ex (.ex (.ex body)))))

theorem realize_wordReordering {n : ℕ} (v : Fin n → M) (w alphabet left right : Fin n) :
    Realize E v (wordReordering w alphabet left right) ↔
      WordReordering E (v w) (v alphabet) (v left) (v right) := by
  simp [wordReordering, WordReordering, Realize, realize_edge, realize_orderedPair, realize_mapsTo,
    realize_injection, realize_surjection, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Injective words with the same range have a first-order reordering witness. -/
theorem wordReordering_of_sameRange (model : Models E ZF)
    {w alphabet left right n m f g : M}
    (hn : E n w) (hm : E m w) (leftPair : OrderedPairSpec E left n f)
    (rightPair : OrderedPairSpec E right m g)
    (leftInj : Realize E ![f, n, alphabet] (injection 0 1 2))
    (rightInj : Realize E ![g, m, alphabet] (injection 0 1 2))
    (sameRange : ∀ a, (∃ i, E i n ∧ EdgeSpec E f i a) ↔
      (∃ j, E j m ∧ EdgeSpec E g j a)) :
    WordReordering E w alphabet left right := by
  obtain ⟨p, hpInj, hpSurj, hp⟩ := exists_matchingBijection E model leftInj rightInj sameRange
  refine ⟨n, m, f, g, p, hn, hm, leftPair, rightPair,
    ((realize_injection E ![f, n, alphabet] 0 1 2).mp leftInj).1,
    ((realize_injection E ![g, m, alphabet] 0 1 2).mp rightInj).1, hpInj, hpSurj, ?_⟩
  intro i j a edgeP edgeF
  obtain ⟨hi, b, edgeFB, edgeGB⟩ := (hp i j).mp edgeP
  have maps := (realize_mapsTo E ![f, n, alphabet] 0 1 2).mp
    ((realize_injection E ![f, n, alphabet] 0 1 2).mp leftInj).1
  obtain ⟨value, _, unique⟩ := ((realize_functionOn E ![f, n] 0 1).mp maps.1).2 i hi
  have same := (unique a edgeF).trans (unique b edgeFB).symm
  exact same.symm ▸ edgeGB

/-- Every internal finite word is a reordering of itself. -/
theorem wordReordering_refl (model : Models E ZF) {w alphabet word : M}
    (code : Realize E ![w, alphabet, word] (wordCode 0 1 2)) :
    WordReordering E w alphabet word word := by
  obtain ⟨n, hn, f, fMap, pair⟩ := (realize_wordCode E ![w, alphabet, word] 0 1 2).mp code
  let identity : Formula 2 := Formula.equal 0 1
  obtain ⟨p, graph, edges⟩ := exists_functionGraph E model identity Fin.elim0 n (by
    intro x _
    exact ⟨x, rfl, fun y h => h.symm⟩)
  have edge (x y : M) : EdgeSpec E p x y ↔ E x n ∧ x = y := by
    have meaning : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) identity ↔ x = y := by rfl
    exact (realize_edge E ![p, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => meaning))
  have maps : Realize E ![p, n, n] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![p, n, n] 0 1 2).mpr ⟨graph, fun x y _ ex => ((edge x y).mp ex).2 ▸ ((edge x y).mp ex).1⟩
  have inj : Realize E ![p, n, n] (injection 0 1 2) :=
    (realize_injection E ![p, n, n] 0 1 2).mpr ⟨maps, fun x y z _ _ ex ey =>
      ((edge x z).mp ex).2.trans ((edge y z).mp ey).2.symm⟩
  have surj : Realize E ![p, n, n] (surjection 0 1 2) :=
    (realize_surjection E ![p, n, n] 0 1 2).mpr ⟨maps, fun x hx => ⟨x, hx, (edge x x).mpr ⟨hx, rfl⟩⟩⟩
  refine ⟨n, n, f, f, p, hn, hn, pair, pair, fMap, fMap, inj, surj, ?_⟩
  intro i j a ep ef
  exact ((edge i j).mp ep).2 ▸ ef

/-- Reordering is symmetric, including words with repeated letters. -/
theorem WordReordering.symm (model : Models E ZF) {w alphabet left right : M}
    (h : WordReordering E w alphabet left right) : WordReordering E w alphabet right left := by
  obtain ⟨n, m, f, g, p, hn, hm, leftPair, rightPair, fMap, gMap, pInj, pSurj, correspondence⟩ := h
  obtain ⟨inv, invInj, invSurj, invEdge⟩ := exists_inverse_bijection E model pInj pSurj
  refine ⟨m, n, g, f, inv, hm, hn, rightPair, leftPair, gMap, fMap, invInj, invSurj, ?_⟩
  intro j i a invJI gJA
  obtain ⟨_, hi, pIJ⟩ := (invEdge j i).mp invJI
  have function := ((realize_functionOn E ![f, n] 0 1).mp
    ((realize_mapsTo E ![f, n, alphabet] 0 1 2).mp fMap).1).2
  obtain ⟨b, fIB, _⟩ := function i hi
  have gJB := correspondence i j b pIJ fIB
  have gFunction := ((realize_functionOn E ![g, m] 0 1).mp
    ((realize_mapsTo E ![g, m, alphabet] 0 1 2).mp gMap).1).2
  obtain ⟨c, _, unique⟩ := gFunction j ((invEdge j i).mp invJI).1
  have same := (unique a gJA).trans (unique b gJB).symm
  exact same.symm ▸ fIB

/-- Reorderings compose by composing their internal index bijections. -/
theorem WordReordering.trans (model : Models E ZF) {w alphabet left middle right : M}
    (h : WordReordering E w alphabet left middle) (k : WordReordering E w alphabet middle right) :
    WordReordering E w alphabet left right := by
  obtain ⟨n, m, f, g, p, hn, hm, leftPair, midPair, fMap, gMap, pInj, pSurj, pmatch⟩ := h
  obtain ⟨m', r, g', h', q, _, hr, midPair', rightPair, g'Map, hMap, qInj, qSurj, qmatch⟩ := k
  obtain ⟨lengthEq, graphEq⟩ := orderedPair_injective E midPair' midPair
  subst m'
  subst g'
  have pMap := ((realize_injection E ![p, n, m] 0 1 2).mp pInj).1
  have qMap := ((realize_injection E ![q, m, r] 0 1 2).mp qInj).1
  obtain ⟨comp, compMap, compEdge⟩ := exists_composition E model pMap qMap
  have pinj := (realize_injection E ![p, n, m] 0 1 2).mp pInj
  have qinj := (realize_injection E ![q, m, r] 0 1 2).mp qInj
  have pmap := (realize_mapsTo E ![p, n, m] 0 1 2).mp pMap
  have compInj : Realize E ![comp, n, r] (injection 0 1 2) :=
    (realize_injection E ![comp, n, r] 0 1 2).mpr ⟨compMap, by
      intro x y z hx hy ex ey
      obtain ⟨_, u, px, qu⟩ := (compEdge x z).mp ex
      obtain ⟨_, v, py, qv⟩ := (compEdge y z).mp ey
      have same := qinj.2 u v z (pmap.2 x u hx px) (pmap.2 y v hy py) qu qv
      exact pinj.2 x y u hx hy px (same.symm ▸ py)⟩
  have psurj := (realize_surjection E ![p, n, m] 0 1 2).mp pSurj
  have qsurj := (realize_surjection E ![q, m, r] 0 1 2).mp qSurj
  have compSurj : Realize E ![comp, n, r] (surjection 0 1 2) :=
    (realize_surjection E ![comp, n, r] 0 1 2).mpr ⟨compMap, by
      intro z hz
      obtain ⟨y, hy, ey⟩ := qsurj.2 z hz
      obtain ⟨x, hx, ex⟩ := psurj.2 y hy
      exact ⟨x, hx, (compEdge x z).mpr ⟨hx, y, ex, ey⟩⟩⟩
  refine ⟨n, r, f, h', comp, hn, hr, leftPair, rightPair, fMap, hMap, compInj, compSurj, ?_⟩
  intro i j a ec ef
  obtain ⟨_, k, ep, eq⟩ := (compEdge i j).mp ec
  exact qmatch k j a eq (pmatch i k a ep ef)

#print axioms wordReordering_refl
#print axioms WordReordering.symm
#print axioms WordReordering.trans

#print axioms wordReordering_of_sameRange

#print axioms exists_matchingBijection

end OAI.PartitionConsistency.InternalEnumerationReordering
