import InternalGraphOperations
import InternalOrdinalChoice
import InternalSetOperations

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
private def inGoodSlice : Formula 3 :=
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

/--
info: 'OAI.PartitionConsistency.InternalWellorderedPart.exists_wellorderedPartInjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_wellorderedPartInjection

end OAI.PartitionConsistency.InternalWellorderedPart
