import InternalWellOrderCodes
import InternalCardinalMinima
import InternalPowerSets

/-!
# Hartogs bounds inside arbitrary models of ZF

The Hartogs construction collects the unique ordinal types of well-orders
on internal subsets of a set. Both the relation codes and the collection
of their types are actual sets of the model.
-/

namespace OAI.PartitionConsistency.InternalHartogs

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalSetOperations InternalAntichains
open InternalOrdinalBounds InternalOrdinalOrder InternalWellOrderCodes InternalPowerSets InternalCardinalMinima InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

private def transportedOrder : Formula 2 :=
  .ex (.ex (.ex (.ex ((orderedPair 1 2 3).conj
    ((edge 0 2 4).conj ((edge 0 3 5).conj (Formula.mem 4 5)))))))

private theorem realize_transportedOrder (g pair : M) :
    Realize E (Fin.snoc ![g] pair) transportedOrder ↔
      ∃ x y a b, OrderedPairSpec E pair x y ∧ EdgeSpec E g x a ∧ EdgeSpec E g y b ∧ E a b := by
  simp [transportedOrder, Realize, realize_orderedPair, realize_edge]

/-- Transport an embedded ordinal's order to the image of its injection. -/
theorem exists_codedCopy_of_injection (model : Models E ZF) {x square o f : M}
    (squareSpec : Realize E ![square, x] (cartesian 0 1 1))
    (ordinalO : Realize E ![o] (ordinal 0))
    (injective : Realize E ![f, o, x] (injection 0 1 2)) :
    ∃ domain rel g, (∀ a, E a domain → E a x) ∧ (∀ p, E p rel → E p square) ∧
      WellOrderCode E domain rel ∧ OrdinalPresentation E domain rel o g := by
  obtain ⟨domain, sub, h, hi, hs⟩ := exists_equinumerous_subset E model injective
  obtain ⟨g, gi, gs, _⟩ := exists_inverse_bijection E model hi hs
  obtain ⟨rel, spec⟩ := (realize_separation E transportedOrder).mp
    (model _ (IsZFAxiom.separation transportedOrder)) ![g] square
  have members (p : M) : E p rel ↔ E p square ∧
      ∃ x y a b, OrderedPairSpec E p x y ∧ EdgeSpec E g x a ∧ EdgeSpec E g y b ∧ E a b :=
    (spec p).trans (and_congr_right fun _ => realize_transportedOrder E g p)
  have squarePairs := (realize_cartesian E ![square, x] 0 1 1).mp squareSpec
  have gm := (realize_mapsTo E ![g, domain, o] 0 1 2).mp
    ((realize_surjection E ![g, domain, o] 0 1 2).mp gs).1
  have values := (realize_functionOn E ![g, domain] 0 1).mp gm.1
  have presentation : OrdinalPresentation E domain rel o g := by
    refine ⟨ordinalO, gi, gs, ?_⟩
    intro a b u v ha hb hu hv
    constructor
    · rintro ⟨p, hp, pair⟩
      obtain ⟨_, a', b', u', v', pair', hu', hv', uv⟩ := (members p).mp hp
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair pair'
      obtain ⟨_, _, aUnique⟩ := values.2 a ha
      obtain ⟨_, _, bUnique⟩ := values.2 b hb
      have aEq := (aUnique u' hu').trans (aUnique u hu).symm
      have bEq := (bUnique v' hv').trans (bUnique v hv).symm
      exact aEq ▸ bEq ▸ uv
    · intro uv
      obtain ⟨p, pair⟩ := orderedPair_exists E model a b
      exact ⟨p, (members p).mpr ⟨(squarePairs p).mpr ⟨a, b, sub a ha, sub b hb, pair⟩,
        a, b, u, v, pair, hu, hv, uv⟩, pair⟩
  exact ⟨domain, rel, g, sub, fun p hp => ((members p).mp hp).1,
    wellOrder_of_ordinalPresentation E model presentation, presentation⟩

private def isWellOrderPair : Formula 1 :=
  .ex (.ex ((orderedPair 0 1 2).conj (wellOrderCode 1 2)))

private theorem realize_isWellOrderPair (p : M) :
    Realize E (Fin.snoc Fin.elim0 p) isWellOrderPair ↔
      ∃ domain rel, OrderedPairSpec E p domain rel ∧ WellOrderCode E domain rel := by
  simp only [isWellOrderPair, Realize, realize_orderedPair, realize_wellOrderCode]
  rfl

private def codeType : Formula 2 :=
  .ex (.ex (.ex ((orderedPair 0 2 3).conj (ordinalPresentation 2 3 1 4))))

private theorem realize_codeType (p o : M) :
    Realize E (Fin.snoc (Fin.snoc Fin.elim0 p) o) codeType ↔
      ∃ domain rel f, OrderedPairSpec E p domain rel ∧ OrdinalPresentation E domain rel o f := by
  simp only [codeType, Realize, realize_orderedPair, realize_ordinalPresentation]
  rfl

/-- The set of embeddable ordinals exists by Separation and Replacement. -/
theorem exists_set_of_embeddable_ordinals (model : Models E ZF) (x : M) :
    ∃ ordinals, ∀ o, E o ordinals ↔ Realize E ![o] (ordinal 0) ∧ Injects E o x := by
  obtain ⟨square, sq⟩ := exists_cartesian E model x x
  have squareSpec : Realize E ![square, x] (cartesian 0 1 1) :=
    (realize_cartesian E ![square, x] 0 1 1).mpr ((realize_cartesian E ![square, x, x] 0 1 2).mp sq)
  obtain ⟨doms, domSpec⟩ := exists_powerSet E model x
  obtain ⟨rels, relSpec⟩ := exists_powerSet E model square
  obtain ⟨candidates, candidatesCart⟩ := exists_cartesian E model doms rels
  have cart := (realize_cartesian E ![candidates, doms, rels] 0 1 2).mp candidatesCart
  obtain ⟨codes, spec⟩ := (realize_separation E isWellOrderPair).mp
    (model _ (IsZFAxiom.separation isWellOrderPair)) Fin.elim0 candidates
  have codeSpec (p : M) : E p codes ↔
      E p candidates ∧ ∃ domain rel, OrderedPairSpec E p domain rel ∧ WellOrderCode E domain rel :=
    (spec p).trans (and_congr_right fun _ => realize_isWellOrderPair E p)
  have unique (p : M) (hp : E p codes) : ∃! o, Realize E (Fin.snoc (Fin.snoc Fin.elim0 p) o) codeType := by
    obtain ⟨_, domain, rel, pair, wellorder⟩ := (codeSpec p).mp hp
    obtain ⟨o, f, type⟩ := exists_ordinalPresentation E model wellorder
    refine ⟨o, (realize_codeType E p o).mpr ⟨domain, rel, f, pair, type⟩, ?_⟩
    intro o' ho'
    obtain ⟨domain', rel', g, pair', type'⟩ := (realize_codeType E p o').mp ho'
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair pair'
    exact ordinalPresentation_unique E model type' type
  obtain ⟨types, graph, edges⟩ := exists_functionGraph E model codeType Fin.elim0 codes unique
  have edgeType (p o : M) : EdgeSpec E types p o ↔ E p codes ∧
      ∃ domain rel f, OrderedPairSpec E p domain rel ∧ OrdinalPresentation E domain rel o f :=
    ((realize_edge E ![types, p, o] 0 1 2).symm.trans (edges p o)).trans
      (and_congr_right fun _ => realize_codeType E p o)
  obtain ⟨ordinals, range⟩ := exists_image E model graph (fun _ h => h)
  refine ⟨ordinals, fun o => ?_⟩
  constructor
  · intro ho
    obtain ⟨p, hp, he⟩ := (range o).mp ho
    obtain ⟨_, domain, rel, f, pair, presentation⟩ := (edgeType p o).mp he
    obtain ⟨d, r, hd, _, p'⟩ := (cart p).mp ((codeSpec p).mp hp).1
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair p'
    obtain ⟨g, iG, _, _⟩ := exists_inverse_bijection E model presentation.injection presentation.surjection
    exact ⟨presentation.ordinal, g, injection_of_codomain_subset E iG (fun t ht => (domSpec domain).mp hd t ht)⟩
  · rintro ⟨ord, f, injectionF⟩
    obtain ⟨domain, rel, g, subDom, subRel, wo, presentation⟩ :=
      exists_codedCopy_of_injection E model squareSpec ord injectionF
    obtain ⟨p, pair⟩ := orderedPair_exists E model domain rel
    have hc : E p candidates := (cart p).mpr ⟨domain, rel, (domSpec domain).mpr subDom,
      (relSpec rel).mpr subRel, pair⟩
    have hp : E p codes := (codeSpec p).mpr ⟨hc, domain, rel, pair, wo⟩
    exact (range o).mpr ⟨p, hp, (edgeType p o).mpr ⟨hp, domain, rel, g, pair, presentation⟩⟩

/-- Hartogs' ordinal contains exactly the ordinals injecting into the set. -/
theorem existsUnique_hartogs (model : Models E ZF) (x : M) :
    ∃! h, Realize E ![h] (ordinal 0) ∧
      ∀ o, E o h ↔ Realize E ![o] (ordinal 0) ∧ Injects E o x := by
  obtain ⟨h, members⟩ := exists_set_of_embeddable_ordinals E model x
  have hOrd : Realize E ![h] (ordinal 0) := by
    apply ordinal_of_transitive_linear E model
    · apply (realize_transitiveSet E ![h] 0).mpr
      intro a b ha hb
      obtain ⟨ordA, intoX⟩ := (members a).mp ha
      obtain ⟨g, iG⟩ := exists_inclusion_injection E model (fun y hy => ordinal_transitive E ordA hb hy)
      exact (members b).mpr ⟨ordinal_of_mem E model ordA hb, injects_trans E model ⟨g, iG⟩ intoX⟩
    · apply (realize_membershipLinear E ![h] 0).mpr
      exact ⟨fun a _ => mem_irrefl E model a,
        fun _ _ c _ _ hc ab bc => ordinal_transitive E ((members c).mp hc).1 bc ab,
        fun a b ha hb => ordinal_trichotomy E model ((members a).mp ha).1 ((members b).mp hb).1⟩
  exact ⟨h, ⟨hOrd, members⟩, fun q hq =>
    model_extensionality E model fun o => (hq.2 o).trans (members o).symm⟩

/-- The Hartogs ordinal is the least ordinal with no injection into the set. -/
theorem exists_least_nonembedding_ordinal (model : Models E ZF) (x : M) :
    ∃ h, Realize E ![h] (ordinal 0) ∧ ¬ Injects E h x ∧ ∀ o, E o h → Injects E o x := by
  obtain ⟨h, ⟨ord, spec⟩, _⟩ := existsUnique_hartogs E model x
  exact ⟨h, ord, fun embed => mem_irrefl E model h ((spec h).mpr ⟨ord, embed⟩),
    fun o ho => ((spec o).mp ho).2⟩

/-- The first-order specification of the Hartogs ordinal. -/
def hartogsFor {n : ℕ} (x h : Fin n) : Formula n :=
  rename ![x, h] ((ordinal 1).conj
    (.all ((Formula.mem 2 1).iff ((ordinal 2).conj (embeds 2 0)))) : Formula 2)

private theorem realize_ordinal_at {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (ordinal a) ↔ Realize E ![v a] (ordinal 0) := by
  have env : v ∘ ![a] = ![v a] ∘ ![0] := by
    funext i
    fin_cases i
    rfl
  simp only [ordinal, transitiveSet, membershipLinear, membershipWellFounded, Realize, realize_rename, env]

theorem realize_hartogsFor {n : ℕ} (v : Fin n → M) (x h : Fin n) :
    Realize E v (hartogsFor x h) ↔ Realize E ![v h] (ordinal 0) ∧
      ∀ o, E o (v h) ↔ Realize E ![o] (ordinal 0) ∧ Injects E o (v x) := by
  let env := v ∘ ![x, h]
  have bound := realize_ordinal_at E env 1
  have body (o : M) : Realize E (Fin.snoc env o) ((ordinal 2).conj (embeds 2 0)) ↔
      Realize E ![o] (ordinal 0) ∧ Injects E o (v x) :=
    and_congr (realize_ordinal_at E (Fin.snoc env o) 2) (realize_embeds E (Fin.snoc env o) 2 0)
  rw [hartogsFor, realize_rename]
  refine and_congr bound (forall_congr' fun o => ?_)
  exact iff_def.symm.trans (iff_congr Iff.rfl (body o))

def hartogsExists : Sentence := .all (.ex (hartogsFor 0 1))

theorem realize_hartogsExists (model : Models E ZF) : Realize E Fin.elim0 hartogsExists := by
  intro x
  obtain ⟨h, hh, _⟩ := existsUnique_hartogs E model x
  exact ⟨h, (realize_hartogsFor E (Fin.snoc (Fin.snoc Fin.elim0 x) h) 0 1).mpr hh⟩

/-- Countable-model completeness yields a finite first-order ZF derivation. -/
theorem derives_hartogsExists : ∃ n, Derives (ZF.at n) (rename Fin.elim0 hartogsExists) := by
  classical
  let T : Theory := insert hartogsExists.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model hartogsExists.neg (Set.mem_insert _ _) (realize_hartogsExists member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalHartogs
