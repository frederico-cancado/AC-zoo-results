import InternalSetOperations

/-!
# Disjoint unions with internal tags

An internal Cartesian product bounds the disjoint union. Separation then keeps
the pairs with the designated tag for each summand.
-/

namespace OAI.PartitionConsistency.InternalDisjointUnion

open Formula SetLanguage InternalGraphs InternalSlices InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def taggedMember {n : ℕ} (a b l r z : Fin n) : Formula n :=
  rename ![a, b, l, r, z] (.ex (((Formula.mem 5 0).conj (orderedPair 4 2 5)).disj
    ((Formula.mem 5 1).conj (orderedPair 4 3 5))) : Formula 5)

theorem realize_taggedMember {n : ℕ} (v : Fin n → M) (a b l r z : Fin n) :
    Realize E v (taggedMember a b l r z) ↔
      ∃ x, (E x (v a) ∧ OrderedPairSpec E (v z) (v l) x) ∨
        (E x (v b) ∧ OrderedPairSpec E (v z) (v r) x) := by
  simp [taggedMember, Realize, realize_orderedPair, Function.comp_def, Fin.snoc,
    Fin.castPred, Fin.castLT]

def disjointUnion {n : ℕ} (d a b l r : Fin n) : Formula n :=
  rename ![d, a, b, l, r] (.all ((Formula.mem 5 0).iff (taggedMember 1 2 3 4 5)) : Formula 5)

theorem realize_disjointUnion {n : ℕ} (v : Fin n → M) (d a b l r : Fin n) :
    Realize E v (disjointUnion d a b l r) ↔
      ∀ p, E p (v d) ↔ ∃ x,
        (E x (v a) ∧ OrderedPairSpec E p (v l) x) ∨
        (E x (v b) ∧ OrderedPairSpec E p (v r) x) := by
  simp only [disjointUnion, Realize, realize_rename, realize_taggedMember, Function.comp_def]
  exact forall_congr' fun _ => iff_def.symm

theorem exists_disjointUnion (model : Models E ZF) (a b l r : M) :
    ∃ d, Realize E ![d, a, b, l, r] (disjointUnion 0 1 2 3 4) := by
  obtain ⟨u, hu⟩ := exists_binaryUnion E model a b
  obtain ⟨tag, hTag⟩ := unorderedPair_exists E model l r
  obtain ⟨cart, hCart⟩ := exists_cartesian E model tag u
  have contents := (realize_cartesian E ![cart, tag, u] 0 1 2).mp hCart
  let φ : Formula 5 := taggedMember 0 1 2 3 4
  obtain ⟨d, hd⟩ := (SetLanguage.realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![a, b, l, r] cart
  refine ⟨d, (realize_disjointUnion E ![d, a, b, l, r] 0 1 2 3 4).mpr fun p => ?_⟩
  have meaning := realize_taggedMember E (Fin.snoc ![a, b, l, r] p) 0 1 2 3 4
  refine ⟨fun hp => meaning.mp ((hd p).mp hp).2, ?_⟩
  intro summand
  refine (hd p).mpr ⟨?_, meaning.mpr summand⟩
  obtain ⟨x, left | right⟩ := summand
  · exact (contents p).mpr ⟨l, x, (hTag l).mpr (.inl rfl), (hu x).mpr (.inl left.1), left.2⟩
  · exact (contents p).mpr ⟨r, x, (hTag r).mpr (.inr rfl), (hu x).mpr (.inr right.1), right.2⟩

end OAI.PartitionConsistency.InternalDisjointUnion
