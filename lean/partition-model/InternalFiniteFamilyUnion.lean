import InternalFiniteUnions

/-! A union indexed by an internal finite family of internal finite sets is
finite. The induction takes place over the model's own omega. -/

namespace OAI.PartitionConsistency.InternalFiniteFamilyUnion

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFiniteRanges InternalFiniteUnions InternalOmegaInduction InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def familyUnion {n : ℕ} (family domain union : Fin n) : Formula n :=
  rename ![family, domain, union] (.all ((mem 3 2).iff
    (.ex (.ex ((mem 4 1).conj ((edge 0 4 5).conj (mem 3 5)))))) : Formula 3)

theorem realize_familyUnion {n : ℕ} (v : Fin n → M) (family domain union : Fin n) :
    Realize E v (familyUnion family domain union) ↔
      ∀ x, E x (v union) ↔ ∃ i block, E i (v domain) ∧ EdgeSpec E (v family) i block ∧ E x block := by
  simp [familyUnion, Realize, realize_edge, iff_def, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

def finiteFamilyUnion : Formula 1 :=
  let finiteMembers : Formula 2 := .all (.all ((mem 2 0).imp ((edge 1 2 3).imp (finiteSet 3))))
  .all ((functionOn 1 0).imp (finiteMembers.imp (.all ((familyUnion 1 0 2).imp (finiteSet 2)))))

theorem realize_finiteFamilyUnion (n : M) : Realize E (Fin.snoc Fin.elim0 n) finiteFamilyUnion ↔
    ∀ family, Realize E ![family, n] (functionOn 0 1) →
      (∀ i block, E i n → EdgeSpec E family i block → Realize E ![block] finiteFormula) →
      ∀ union, (∀ x, E x union ↔ ∃ i block, E i n ∧ EdgeSpec E family i block ∧ E x block) →
        Realize E ![union] finiteFormula := by
  simp [finiteFamilyUnion, Realize, realize_functionOn, realize_edge, realize_finiteSet, realize_familyUnion,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- Internal finite ordinal-indexed unions preserve finiteness. -/
theorem finite_union_of_omega_family (model : Models E ZF) {w n family union : M}
    (omegaSpec : Realize E ![w] (omega 0)) (hn : E n w)
    (graph : Realize E ![family, n] (functionOn 0 1))
    (membersFinite : ∀ i block, E i n → EdgeSpec E family i block → Realize E ![block] finiteFormula)
    (unionSpec : ∀ x, E x union ↔ ∃ i block, E i n ∧ EdgeSpec E family i block ∧ E x block) :
    Realize E ![union] finiteFormula := by
  have claim := omega_induction E model omegaSpec finiteFamilyUnion Fin.elim0 (by
    intro z _ empty
    apply (realize_finiteFamilyUnion E z).mpr
    intro f _ _ u spec
    obtain ⟨e, he⟩ := model emptySet IsZFAxiom.emptySet
    have emptyE := (realize_empty E _ 0).mp he
    have same : u = e := model_extensionality E model fun x =>
      ⟨fun hx => by obtain ⟨i, _, hi, _, _⟩ := (spec x).mp hx; exact (empty i hi).elim,
       fun hx => (emptyE x hx).elim⟩
    exact same.symm ▸ empty_is_finite E model emptyE) (by
    intro i j _ _ succ ih
    apply (realize_finiteFamilyUnion E j).mpr
    intro f fGraph finiteMembers u spec
    obtain ⟨g, last, graphG, rangeEq⟩ := exists_succRangeRestriction E model fGraph succ
    obtain ⟨range, rangeSpec⟩ := exists_image E model graphG (fun _ h => h)
    obtain ⟨oldUnion, oldSpec⟩ := exists_union E model range
    have oldMeaning (x : M) : E x oldUnion ↔ ∃ k block, E k i ∧ EdgeSpec E g k block ∧ E x block := by
      rw [oldSpec x]
      constructor
      · rintro ⟨block, blockIn, xIn⟩
        obtain ⟨k, hk, edge⟩ := (rangeSpec block).mp blockIn
        exact ⟨k, block, hk, edge, xIn⟩
      · rintro ⟨k, block, hk, edge, xIn⟩
        exact ⟨block, (rangeSpec block).mpr ⟨k, hk, edge⟩, xIn⟩
    have finiteOldMembers (k block : M) (hk : E k i) (edge : EdgeSpec E g k block) :
        Realize E ![block] finiteFormula := by
      have inOriginal := (rangeEq block).mpr (.inl ⟨k, hk, edge⟩)
      obtain ⟨index, indexIn, originalEdge⟩ := inOriginal
      exact finiteMembers index block indexIn originalEdge
    have oldFinite := (realize_finiteFamilyUnion E i).mp ih g graphG finiteOldMembers oldUnion oldMeaning
    have lastFinite : Realize E ![last] finiteFormula := by
      have inOriginal := (rangeEq last).mpr (.inr rfl)
      obtain ⟨index, indexIn, originalEdge⟩ := inOriginal
      exact finiteMembers index last indexIn originalEdge
    have finalSpec (x : M) : E x u ↔ E x oldUnion ∨ E x last := by
      rw [spec x, oldMeaning x]
      constructor
      · rintro ⟨k, block, hk, edge, member⟩
        rcases (rangeEq block).mp ⟨k, hk, edge⟩ with ⟨k', hk', edge'⟩ | eq
        · exact .inl ⟨k', block, hk', edge', member⟩
        · exact .inr (eq ▸ member)
      · rintro (⟨k, block, hk, edge, member⟩ | member)
        · obtain ⟨k', hk', edge'⟩ := (rangeEq block).mpr (.inl ⟨k, hk, edge⟩)
          exact ⟨k', block, hk', edge', member⟩
        · obtain ⟨k', hk', edge'⟩ := (rangeEq last).mpr (.inr rfl)
          exact ⟨k', last, hk', edge', member⟩
    exact finite_union E model oldFinite lastFinite finalSpec)
  exact (realize_finiteFamilyUnion E n).mp (claim n hn) family graph membersFinite union unionSpec

/-- A union of an internally finite family of internally finite sets is finite. -/
theorem finite_union_of_finite_family (model : Models E ZF) {domain family union : M}
    (finiteDomain : Realize E ![domain] finiteFormula)
    (graph : Realize E ![family, domain] (functionOn 0 1))
    (membersFinite : ∀ i block, E i domain → EdgeSpec E family i block → Realize E ![block] finiteFormula)
    (unionSpec : ∀ x, E x union ↔ ∃ i block, E i domain ∧ EdgeSpec E family i block ∧ E x block) :
    Realize E ![union] finiteFormula := by
  obtain ⟨w, hw, n, hn, enumeration, _, surj⟩ := (realize_finiteFormula E domain).mp finiteDomain
  have onto := (realize_surjection E ![enumeration, n, domain] 0 1 2).mp surj
  obtain ⟨range, rangeSpec⟩ := exists_image E model graph (fun _ h => h)
  have maps : Realize E ![family, domain, range] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![family, domain, range] 0 1 2).mpr
      ⟨graph, fun x y hx hy => (rangeSpec y).mpr ⟨x, hx, hy⟩⟩
  obtain ⟨composed, compMaps, compEdge⟩ := exists_composition E model onto.1 maps
  have compGraph := ((realize_mapsTo E ![composed, n, range] 0 1 2).mp compMaps).1
  have finiteMembers (i block : M) (hi : E i n) (edge : EdgeSpec E composed i block) :
      Realize E ![block] finiteFormula := by
    obtain ⟨_, index, enumEdge, familyEdge⟩ := (compEdge i block).mp edge
    have enumMaps := (realize_mapsTo E ![enumeration, n, domain] 0 1 2).mp onto.1
    exact membersFinite index block (enumMaps.2 i index hi enumEdge) familyEdge
  have unionMeaning (x : M) : E x union ↔
      ∃ i block, E i n ∧ EdgeSpec E composed i block ∧ E x block := by
    rw [unionSpec x]
    constructor
    · rintro ⟨index, block, indexIn, edge, member⟩
      obtain ⟨i, hi, enumEdge⟩ := onto.2 index indexIn
      exact ⟨i, block, hi, (compEdge i block).mpr ⟨hi, index, enumEdge, edge⟩, member⟩
    · rintro ⟨i, block, hi, edge, member⟩
      obtain ⟨_, index, enumEdge, familyEdge⟩ := (compEdge i block).mp edge
      have enumMaps := (realize_mapsTo E ![enumeration, n, domain] 0 1 2).mp onto.1
      exact ⟨index, block, enumMaps.2 i index hi enumEdge, familyEdge, member⟩
  exact finite_union_of_omega_family E model hw hn compGraph finiteMembers unionMeaning

#print axioms finite_union_of_finite_family

end OAI.PartitionConsistency.InternalFiniteFamilyUnion
