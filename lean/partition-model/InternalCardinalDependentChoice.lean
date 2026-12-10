import InternalCardinalWellFounded
import InternalDescendingSequences

/-!
# The finite-basis characterization under Dependent Choice

A family with no minimal cardinality has a serial internal relation of
strict injection decreases. Dependent Choice produces an internal descending
sequence. Thus under Dependent Choice, no descending sequences and finite
cardinal antichains recover the finite-basis principle.
-/

namespace OAI.PartitionConsistency.InternalCardinalDependentChoice

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalSetOperations
open InternalCardinalMinima InternalCardinalWellFounded InternalDescendingSequences
open InternalCantorBernstein InternalMinimalCardinalClasses

variable {M : Type*} (E : M → M → Prop)

def serial {n : ℕ} (r a : Fin n) : Formula n :=
  rename ![r, a] (.all ((Formula.mem 2 1).imp (.ex ((Formula.mem 3 1).conj (edge 0 2 3)))) : Formula 2)

theorem realize_serial {n : ℕ} (v : Fin n → M) (r a : Fin n) :
    Realize E v (serial r a) ↔ ∀ x, E x (v a) → ∃ y, E y (v a) ∧ EdgeSpec E (v r) x y := by
  simp only [serial, Realize, realize_rename, realize_edge]
  rfl

def follows {n : ℕ} (r f w : Fin n) : Formula n :=
  let values : Formula 7 := ((edge 1 3 5).conj (edge 1 4 6)).imp (edge 0 5 6)
  let indices : Formula 5 := ((Formula.mem 3 2).conj ((Formula.mem 4 2).conj (successor 4 3))).imp
    (.all (.all values))
  rename ![r, f, w] (.all (.all indices))

theorem realize_follows {n : ℕ} (v : Fin n → M) (r f w : Fin n) :
    Realize E v (follows r f w) ↔
      ∀ i j, E i (v w) → E j (v w) → SuccessorSpec E j i → ∀ x y,
        EdgeSpec E (v f) i x → EdgeSpec E (v f) j y → EdgeSpec E (v r) x y := by
  simp only [follows, Realize, realize_rename, realize_edge, realize_successor, and_imp]
  rfl

def dependentChoice : Sentence := .all (.all (((SetLanguage.nonempty 0).conj (serial 1 0)).imp
  (.ex ((omega 2).conj (.ex ((mapsTo 3 2 0).conj (follows 1 3 2)))))))

theorem realize_dependentChoice : Realize E Fin.elim0 dependentChoice ↔
    ∀ a r, (∃ x, E x a) → (∀ x, E x a → ∃ y, E y a ∧ EdgeSpec E r x y) →
      ∃ w, Realize E ![w] (omega 0) ∧ ∃ f, Realize E ![f, w, a] (mapsTo 0 1 2) ∧
        ∀ i j, E i w → E j w → SuccessorSpec E j i → ∀ x y,
          EdgeSpec E f i x → EdgeSpec E f j y → EdgeSpec E r x y := by
  simp only [dependentChoice, Realize, realize_nonempty, realize_serial,
    realize_omega, realize_mapsTo, realize_follows, and_imp]
  rfl

def dropPair : Formula 1 := .ex (.ex ((orderedPair 0 1 2).conj
  ((embeds 2 1).conj (embeds 1 2).neg)))

theorem realize_dropPair (pair : M) : Realize E (Fin.snoc Fin.elim0 pair) dropPair ↔
    ∃ x y, OrderedPairSpec E pair x y ∧ Injects E y x ∧ ¬ Injects E x y := by
  simp only [dropPair, Realize, realize_orderedPair, realize_embeds, Injects]
  rfl

theorem exists_dropRelation (model : Models E ZF) (family : M) :
    ∃ r, ∀ x y, EdgeSpec E r x y ↔
      E x family ∧ E y family ∧ Injects E y x ∧ ¬ Injects E x y := by
  obtain ⟨p, hp⟩ := exists_cartesian E model family family
  have cart := (realize_cartesian E ![p, family, family] 0 1 2).mp hp
  obtain ⟨r, spec⟩ := (realize_separation E dropPair).mp
    (model _ (IsZFAxiom.separation dropPair)) Fin.elim0 p
  have inRelation (pair : M) : E pair r ↔ E pair p ∧
      ∃ x y, OrderedPairSpec E pair x y ∧ Injects E y x ∧ ¬ Injects E x y :=
    (spec pair).trans (and_congr_right fun _ => realize_dropPair E pair)
  refine ⟨r, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨pair, hPair, ord⟩
    obtain ⟨hProd, u, v, ord', down, strict⟩ := (inRelation pair).mp hPair
    obtain ⟨k, l, hk, hl, ord''⟩ := (cart pair).mp hProd
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ord ord'
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ord ord''
    exact ⟨hk, hl, down, strict⟩
  · rintro ⟨hx, hy, down, strict⟩
    obtain ⟨pair, hPair⟩ := orderedPair_exists E model x y
    exact ⟨pair, (inRelation pair).mpr ⟨(cart pair).mpr ⟨x, y, hx, hy, hPair⟩,
      x, y, hPair, down, strict⟩, hPair⟩

theorem cardinalWellFounded_of_noDescendingSequences (model : Models E ZF)
    (dc : Realize E Fin.elim0 dependentChoice) (nds : Realize E Fin.elim0 noDescendingSequences) :
    Realize E Fin.elim0 cardinalWellFounded := by
  classical
  intro family has
  by_contra absent
  have noMinimum : ¬ ∃ m, Minimal E (fun x => E x family) m := by
    rintro ⟨m, min⟩
    let v : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 family) m
    exact absent ⟨m, (realize_minimalIn E v 0 1).mpr min⟩
  obtain ⟨r, edge'⟩ := exists_dropRelation E model family
  have serial' (x : M) (hx : E x family) : ∃ y, E y family ∧ EdgeSpec E r x y := by
    by_contra noStep
    apply noMinimum
    refine ⟨x, hx, fun y hy down => ?_⟩
    by_contra strict
    exact noStep ⟨y, hy, (edge' x y).mpr ⟨hx, hy, down, strict⟩⟩
  have nonempty := (realize_nonempty E (Fin.snoc Fin.elim0 family) 0).mp has
  obtain ⟨w, hw, f, hf, steps⟩ := (realize_dependentChoice E).mp dc family r nonempty serial'
  have descending : StrictlyDescending E f w := fun i j hi hj succ x y ex ey =>
    ((edge' x y).mp (steps i j hi hj succ x y ex ey)).2.2
  let v : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 w) f
  have hOmega : Realize E v (omega 0) := (realize_omega E v 0).mpr ((realize_omega E ![w] 0).mp hw)
  have hFunc : Realize E v (functionOn 1 0) := (realize_functionOn E v 1 0).mpr
    ((realize_functionOn E ![f, w] 0 1).mp ((realize_mapsTo E ![f, w, family] 0 1 2).mp hf).1)
  exact nds w f ⟨hOmega, hFunc⟩ ((realize_strictlyDescending E v 1 0).mpr descending)

theorem finiteBasis_iff_noDescendingSequences_and_classAntichainsFinite (model : Models E ZF)
    (dc : Realize E Fin.elim0 dependentChoice) : Realize E Fin.elim0 finiteBasis ↔
      Realize E Fin.elim0 noDescendingSequences ∧ Realize E Fin.elim0 classAntichainsFinite := by
  constructor
  · intro basis
    exact ⟨noDescendingSequences_of_finiteBasis E model basis,
      classAntichainsFinite_of_finiteBasis E model basis⟩
  · rintro ⟨descending, finite⟩
    exact finiteBasis_of_cardinalWellFounded_and_classAntichainsFinite E model
      (cardinalWellFounded_of_noDescendingSequences E model dc descending) finite

def finiteBasisDependentCharacterization : Sentence := dependentChoice.imp
  (finiteBasis.iff (noDescendingSequences.conj classAntichainsFinite))

theorem realize_finiteBasisDependentCharacterization (model : Models E ZF) :
    Realize E Fin.elim0 finiteBasisDependentCharacterization := by
  intro dc
  exact ⟨(finiteBasis_iff_noDescendingSequences_and_classAntichainsFinite E model dc).mp,
    (finiteBasis_iff_noDescendingSequences_and_classAntichainsFinite E model dc).mpr⟩

def cardinalConsequences : Sentence := cantorBernstein.conj
  ((finiteBasis.imp finiteMinimalCardinalClasses).conj
    (finiteBasisCharacterization.conj finiteBasisDependentCharacterization))

theorem derives_cardinalConsequences : ∃ n, Derives (ZF.at n) (rename Fin.elim0 cardinalConsequences) := by
  classical
  let T : Theory := insert cardinalConsequences.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, mem, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models mem ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model cardinalConsequences.neg (Set.mem_insert _ _)
      ⟨realize_cantorBernstein mem zf, finiteMinimalCardinalClasses_of_finiteBasis mem zf,
        realize_finiteBasisCharacterization mem zf, realize_finiteBasisDependentCharacterization mem zf⟩
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalCardinalDependentChoice
