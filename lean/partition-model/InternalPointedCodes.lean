import InternalLeastCodes
import InternalTransitiveClosures

/-!
# Pointed membership codes

A code consists of the domain of an ordinal enumeration, the transported
membership relation, and one diagonal entry marking the root. Foundation
keeps every genuine membership edge off the diagonal. Two presentations
of the same code have the same root by the internal collapse comparison.
-/

namespace OAI.PartitionConsistency.InternalPointedCodes

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalOrdinalOrder InternalOrdinalBounds InternalPointedCollapse
open InternalTransitiveClosures InternalLeastCodes InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

structure PointedPresentation (x domain rel t graph root : M) : Prop where
  closure : PointClosure E x t
  injection : Realize E ![graph, domain, t] (SetLanguage.injection 0 1 2)
  surjection : Realize E ![graph, domain, t] (SetLanguage.surjection 0 1 2)
  rootMem : E root domain
  atRoot : EdgeSpec E graph root x
  relation : ∀ i j a b, E i domain → E j domain → EdgeSpec E graph i a → EdgeSpec E graph j b →
    (EdgeSpec E rel i j ↔ E a b ∨ (i = j ∧ i = root))

private def presentsPoint : Formula 7 :=
  let order : Formula 7 := .all (.all (.all (.all
    ((Formula.mem 7 2).imp ((Formula.mem 8 2).imp ((edge 5 7 9).imp ((edge 5 8 10).imp
      ((edge 3 7 8).iff ((Formula.mem 9 10).disj ((Formula.equal 7 8).conj (Formula.equal 7 6)))))))))))
  (orderedPair 1 2 3).conj ((pointClosure 0 4).conj
    ((injection 5 2 4).conj ((surjection 5 2 4).conj ((Formula.mem 6 2).conj ((edge 5 6 0).conj order)))))

def pointedCode : Formula 2 :=
  .ex (.ex (.ex (.ex (.ex presentsPoint))))

theorem realize_pointedCode (x code : M) :
    Realize E ![x, code] pointedCode ↔
      ∃ domain rel t f root, OrderedPairSpec E code domain rel ∧
        PointedPresentation E x domain rel t f root := by
  simp only [pointedCode, Realize]
  refine exists_congr fun domain => exists_congr fun rel => exists_congr fun t =>
    exists_congr fun f => exists_congr fun root => ?_
  let env : Fin 7 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ![x, code] domain)
      rel) t) f) root
  change Realize E env presentsPoint ↔ _
  have inj : Realize E env (injection 5 2 4) ↔ Realize E ![f, domain, t] (injection 0 1 2) :=
    (realize_injection E env 5 2 4).trans (realize_injection E ![f, domain, t] 0 1 2).symm
  have surj : Realize E env (surjection 5 2 4) ↔ Realize E ![f, domain, t] (surjection 0 1 2) :=
    (realize_surjection E env 5 2 4).trans (realize_surjection E ![f, domain, t] 0 1 2).symm
  simp only [presentsPoint, Realize, realize_orderedPair, realize_pointClosure, realize_edge, inj, surj, ← iff_def]
  constructor
  · rintro ⟨pair, closure, injective, onto, rootMem, atRoot, order⟩
    exact ⟨pair, closure, injective, onto, rootMem, atRoot, order⟩
  · rintro ⟨pair, h⟩
    exact ⟨pair, h.closure, h.injection, h.surjection, h.rootMem, h.atRoot, h.relation⟩

theorem pointed_presentations_separate (model : Models E ZF) {x y d r t u f g i j : M}
    (p : PointedPresentation E x d r t f i) (q : PointedPresentation E y d r u g j) : x = y := by
  have ontoF := (realize_surjection E ![f, d, t] 0 1 2).mp p.surjection
  have ontoG := (realize_surjection E ![g, d, u] 0 1 2).mp q.surjection
  have gMap := (realize_mapsTo E ![g, d, u] 0 1 2).mp ontoG.1
  obtain ⟨value, gAtI, _⟩ := ((realize_functionOn E ![g, d] 0 1).mp gMap.1).2 i p.rootMem
  have diag := (p.relation i i x x p.rootMem p.rootMem p.atRoot p.atRoot).mpr (.inr ⟨rfl, rfl⟩)
  have roots : i = j := ((q.relation i i value value p.rootMem p.rootMem gAtI gAtI).mp diag).elim
    (fun h => (mem_irrefl E model value h).elim) And.right
  let order (s t : M) := EdgeSpec E r s t ∧ s ≠ t
  have allPredecessors {point range funGraph root : M}
      (p : PointedPresentation E point d r range funGraph root) (a x : M)
      (ha : E a d) (atA : EdgeSpec E funGraph a x) (z : M) :
      E z x ↔ ∃ b, E b d ∧ order b a ∧ EdgeSpec E funGraph b z := by
    have onto := (realize_surjection E ![funGraph, d, range] 0 1 2).mp p.surjection
    have map := (realize_mapsTo E ![funGraph, d, range] 0 1 2).mp onto.1
    constructor
    · intro hzx
      obtain ⟨b, hb, fz⟩ := onto.2 z (p.closure.trans x z (map.2 a x ha atA) hzx)
      have ne : b ≠ a := by
        intro eq
        subst b
        obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![funGraph, d] 0 1).mp map.1).2 a ha
        have same := (unique z fz).trans (unique x atA).symm
        exact mem_irrefl E model x (same ▸ hzx)
      exact ⟨b, hb, ⟨(p.relation b a z x hb ha fz atA).mpr (.inl hzx), ne⟩, fz⟩
    · rintro ⟨b, hb, ⟨record, ne⟩, fz⟩
      exact ((p.relation b a z x hb ha fz atA).mp record).elim id (fun h => (ne h.1).elim)
  exact collapses_agree E model ontoF.1 ontoG.1 order (allPredecessors p) (allPredecessors q)
    i x y p.rootMem p.atRoot (roots.symm ▸ q.atRoot)

theorem pointedCode_separates (model : Models E ZF) {x y c : M}
    (hx : Realize E ![x, c] pointedCode) (hy : Realize E ![y, c] pointedCode) : x = y := by
  obtain ⟨d, r, t, f, i, pair, p⟩ := (realize_pointedCode E x c).mp hx
  obtain ⟨d', r', u, g, j, pair', q⟩ := (realize_pointedCode E y c).mp hy
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair pair'
  exact pointed_presentations_separate E model p q

private def markedPair : Formula 3 :=
  .ex (.ex (.ex (.ex ((orderedPair 2 3 4).conj ((edge 0 3 5).conj ((edge 0 4 6).conj
    ((Formula.mem 5 6).disj ((Formula.equal 3 4).conj (Formula.equal 3 1)))))))))

private theorem realize_markedPair (f root pair : M) :
    Realize E (Fin.snoc ![f, root] pair) markedPair ↔
      ∃ i j x y, OrderedPairSpec E pair i j ∧ EdgeSpec E f i x ∧ EdgeSpec E f j y ∧
        (E x y ∨ (i = j ∧ i = root)) := by
  simp [markedPair, Realize, realize_orderedPair, realize_edge]

/-- An internal ordinal enumeration of a pointed closure gives a code in
the product of the ordinal bound and the powerset of its square. -/
theorem exists_pointedCode (model : Models E ZF) {x t domain limit square p codes f : M}
    (closure : PointClosure E x t)
    (hi : Realize E ![f, domain, t] (injection 0 1 2))
    (hs : Realize E ![f, domain, t] (surjection 0 1 2))
    (limitOrd : Realize E ![limit] (ordinal 0)) (inLimit : E domain limit)
    (squareSpec : Realize E ![square, limit, limit] (cartesian 0 1 2))
    (power : InternalPowerSets.PowerSetSpec E square p)
    (codesSpec : Realize E ![codes, limit, p] (cartesian 0 1 2)) :
    ∃ c, E c codes ∧ Realize E ![x, c] pointedCode := by
  have onto := (realize_surjection E ![f, domain, t] 0 1 2).mp hs
  obtain ⟨root, rootMem, atRoot⟩ := onto.2 x closure.contains
  have values := (realize_functionOn E ![f, domain] 0 1).mp
    ((realize_mapsTo E ![f, domain, t] 0 1 2).mp onto.1).1
  obtain ⟨r, rSpec⟩ := (realize_separation E markedPair).mp
    (model _ (IsZFAxiom.separation markedPair)) ![f, root] square
  have rel (pair : M) : E pair r ↔ E pair square ∧
      ∃ i j x y, OrderedPairSpec E pair i j ∧ EdgeSpec E f i x ∧ EdgeSpec E f j y ∧
        (E x y ∨ (i = j ∧ i = root)) :=
    (rSpec pair).trans (and_congr_right fun _ => realize_markedPair E f root pair)
  have presentation : PointedPresentation E x domain r t f root := by
    refine ⟨closure, hi, hs, rootMem, atRoot, ?_⟩
    intro i j a b iMem jMem fi fj
    constructor
    · rintro ⟨pair, pairMem, known⟩
      obtain ⟨_, i', j', a', b', p', fI, fJ, h⟩ := (rel pair).mp pairMem
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E known p'
      obtain ⟨_, _, uniqueI⟩ := values.2 i iMem
      obtain ⟨_, _, uniqueJ⟩ := values.2 j jMem
      have aEq := (uniqueI a' fI).trans (uniqueI a fi).symm
      have bEq := (uniqueJ b' fJ).trans (uniqueJ b fj).symm
      exact aEq ▸ bEq ▸ h
    · intro h
      obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model i j
      have squareMem := ((realize_cartesian E ![square, limit, limit] 0 1 2).mp squareSpec pair).mpr
        ⟨i, j, ordinal_transitive E limitOrd inLimit iMem, ordinal_transitive E limitOrd inLimit jMem, pairSpec⟩
      exact ⟨pair, (rel pair).mpr ⟨squareMem, i, j, a, b, pairSpec, fi, fj, h⟩, pairSpec⟩
  obtain ⟨c, cSpec⟩ := orderedPair_exists E model domain r
  have rMem := (power r).mpr fun q hq => ((rel q).mp hq).1
  exact ⟨c, ((realize_cartesian E ![codes, limit, p] 0 1 2).mp codesSpec c).mpr
    ⟨domain, r, inLimit, rMem, cSpec⟩,
    (realize_pointedCode E x c).mpr ⟨domain, r, t, f, root, cSpec, presentation⟩⟩

end OAI.PartitionConsistency.InternalPointedCodes
