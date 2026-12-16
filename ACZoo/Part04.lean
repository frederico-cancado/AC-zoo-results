module

public import ACZoo.Part01
public import ACZoo.Part03

@[expose] public section

/- InternalHartogs · Frederico Cançado, CC BY 4.0. -/
section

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

def transportedOrder : Formula 2 :=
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

def isWellOrderPair : Formula 1 :=
  .ex (.ex ((orderedPair 0 1 2).conj (wellOrderCode 1 2)))

private theorem realize_isWellOrderPair (p : M) :
    Realize E (Fin.snoc Fin.elim0 p) isWellOrderPair ↔
      ∃ domain rel, OrderedPairSpec E p domain rel ∧ WellOrderCode E domain rel := by
  simp only [isWellOrderPair, Realize, realize_orderedPair, realize_wellOrderCode]
  rfl

def codeType : Formula 2 :=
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

end

/- InternalEmbeddingOrdinals · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Least internal embedding ordinals

The pinned construction defines well-orderability by an internal injection
into an ordinal. Here Separation below a witness and internal ordinal
comparison give the definable least such ordinal. Replacement collects those
least ordinals on the well-orderable indices of an internal family of slices.
-/

namespace OAI.PartitionConsistency.InternalEmbeddingOrdinals

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

private theorem ordinal_normalize {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (ordinal a) ↔ Realize E ![v a] (ordinal 0) := by
  have env : v ∘ ![a] = ![v a] ∘ ![0] := by
    funext i
    fin_cases i
    rfl
  simp only [ordinal, transitiveSet, membershipLinear, membershipWellFounded,
    Realize, realize_rename, env]

theorem realize_wellorderable {n : ℕ} (v : Fin n → M) (a : Fin n) :
    Realize E v (wellorderable a) ↔
      ∃ o, Realize E ![o] (ordinal 0) ∧ ∃ g, Realize E ![g, v a, o] (injection 0 1 2) := by
  simp [wellorderable, wellorderableFormula, Realize, ordinal_normalize, injection_normalize,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- `a` embeds in the ordinal `o`, and does not embed in any smaller ordinal. -/
def leastEmbeddingOrdinal {n : ℕ} (a o : Fin n) : Formula n :=
  rename ![a, o] ((ordinal 1).conj ((embeds 0 1).conj
    (.all (((ordinal 2).conj (embeds 0 2)).imp (Formula.mem 2 1).neg))) : Formula 2)

theorem realize_leastEmbeddingOrdinal {n : ℕ} (v : Fin n → M) (a o : Fin n) :
    Realize E v (leastEmbeddingOrdinal a o) ↔
      Realize E ![v o] (ordinal 0) ∧
      (∃ g, Realize E ![g, v a, v o] (injection 0 1 2)) ∧
      ∀ b, Realize E ![b] (ordinal 0) →
        (∃ g, Realize E ![g, v a, b] (injection 0 1 2)) → ¬ E b (v o) := by
  simp [leastEmbeddingOrdinal, Realize, ordinal_normalize, realize_embeds,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, and_imp]

/-- Every internally well-orderable set has a unique least internal embedding ordinal. -/
theorem existsUnique_leastEmbeddingOrdinal (model : Models E ZF) (a : M)
    (wellordered : Realize E ![a] (wellorderable 0)) :
    ∃! o, Realize E ![a, o] (leastEmbeddingOrdinal 0 1) := by
  have embedsAt (o : M) : Realize E (Fin.snoc ![a] o) (embeds 0 1) ↔
      ∃ g, Realize E ![g, a, o] (injection 0 1 2) :=
    realize_embeds E (Fin.snoc ![a] o) 0 1
  have common (o : M) : Realize E ![a, o] (leastEmbeddingOrdinal 0 1) ↔
      Realize E ![o] (ordinal 0) ∧ Realize E (Fin.snoc ![a] o) (embeds 0 1) ∧
      ∀ b, Realize E ![b] (ordinal 0) → Realize E (Fin.snoc ![a] b) (embeds 0 1) → ¬ E b o := by
    simp only [realize_leastEmbeddingOrdinal, embedsAt]
    rfl
  obtain ⟨witness, hOrd, hEmbedding⟩ := (realize_wellorderable E ![a] 0).mp wellordered
  obtain ⟨o, ho, unique⟩ := existsUnique_leastOrdinal E model (embeds 0 1) ![a]
    ⟨witness, hOrd, (embedsAt witness).mpr hEmbedding⟩
  exact ⟨o, (common o).mpr ho, fun other hOther => unique other ((common other).mp hOther)⟩

private theorem leastEmbeddingOrdinal_normalize {n : ℕ} (v : Fin n → M) (a o : Fin n) :
    Realize E v (leastEmbeddingOrdinal a o) ↔
      Realize E ![v a, v o] (leastEmbeddingOrdinal 0 1) := by
  have env : v ∘ ![a, o] = ![v a, v o] ∘ ![0, 1] := by
    funext i
    fin_cases i <;> rfl
  simp only [leastEmbeddingOrdinal, realize_rename, env]

/-- The value of the slice family at `i` is well-orderable. -/
def wellorderableFiber {n : ℕ} (family i : Fin n) : Formula n :=
  rename ![family, i] (.ex ((edge 0 1 2).conj (wellorderable 2)) : Formula 2)

theorem realize_wellorderableFiber {n : ℕ} (v : Fin n → M) (family i : Fin n) :
    Realize E v (wellorderableFiber family i) ↔
      ∃ T, EdgeSpec E (v family) (v i) T ∧ Realize E ![T] (wellorderable 0) := by
  simp [wellorderableFiber, Realize, realize_edge, wellorderable_normalize,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- `o` is the least embedding ordinal of the value of `family` at `i`. -/
def leastOrdinalOfFiber {n : ℕ} (family i o : Fin n) : Formula n :=
  rename ![family, i, o] (.ex ((edge 0 1 3).conj (leastEmbeddingOrdinal 3 2)) : Formula 3)

theorem realize_leastOrdinalOfFiber {n : ℕ} (v : Fin n → M) (family i o : Fin n) :
    Realize E v (leastOrdinalOfFiber family i o) ↔
      ∃ T, EdgeSpec E (v family) (v i) T ∧ Realize E ![T, v o] (leastEmbeddingOrdinal 0 1) := by
  simp [leastOrdinalOfFiber, Realize, realize_edge, leastEmbeddingOrdinal_normalize,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- Separation isolates the well-orderable slices and Replacement collects their least
embedding ordinals. The resulting graph and its domain are internal sets. -/
theorem exists_sliceOrdinalGraph (model : Models E ZF) (family domain : M)
    (hFamily : Realize E ![family, domain] (functionOn 0 1)) :
    ∃ good ordinals,
      (∀ i, E i good ↔ E i domain ∧ ∃ T, EdgeSpec E family i T ∧ Realize E ![T] (wellorderable 0)) ∧
      Realize E ![ordinals, good] (functionOn 0 1) ∧
      ∀ i o, EdgeSpec E ordinals i o ↔ E i good ∧
        ∃ T, EdgeSpec E family i T ∧ Realize E ![T, o] (leastEmbeddingOrdinal 0 1) := by
  let goodIndex : Formula 2 := wellorderableFiber 0 1
  let assignment : Formula 3 := leastOrdinalOfFiber 0 1 2
  obtain ⟨good, hGood⟩ := (realize_separation E goodIndex).mp
    (model _ (IsZFAxiom.separation goodIndex)) ![family] domain
  have inGood (i : M) : E i good ↔ E i domain ∧
      ∃ T, EdgeSpec E family i T ∧ Realize E ![T] (wellorderable 0) :=
    (hGood i).trans (and_congr_right fun _ => realize_wellorderableFiber E (Fin.snoc ![family] i) 0 1)
  have realizes (i o : M) : Realize E (Fin.snoc (Fin.snoc ![family] i) o) assignment ↔
      ∃ T, EdgeSpec E family i T ∧ Realize E ![T, o] (leastEmbeddingOrdinal 0 1) :=
    realize_leastOrdinalOfFiber E (Fin.snoc (Fin.snoc ![family] i) o) 0 1 2
  have uniqueOrdinal (i : M) (hi : E i good) :
      ∃! o, Realize E (Fin.snoc (Fin.snoc ![family] i) o) assignment := by
    obtain ⟨hiDomain, T, hT, hWellordered⟩ := (inGood i).mp hi
    obtain ⟨o, ho, oUnique⟩ := existsUnique_leastEmbeddingOrdinal E model T hWellordered
    refine ⟨o, (realizes i o).mpr ⟨T, hT, ho⟩, ?_⟩
    intro other hOther
    obtain ⟨T', hT', hOrd⟩ := (realizes i other).mp hOther
    obtain ⟨ref, _, sliceUnique⟩ := ((realize_functionOn E ![family, domain] 0 1).mp hFamily).2 i hiDomain
    have same := (sliceUnique T' hT').trans (sliceUnique T hT).symm
    exact oUnique other (same ▸ hOrd)
  obtain ⟨ordinals, hGraph, hEdges⟩ := exists_functionGraph E model assignment ![family] good uniqueOrdinal
  refine ⟨good, ordinals, inGood, hGraph, fun i o => ?_⟩
  exact (realize_edge E ![ordinals, i, o] 0 1 2).symm.trans
    ((hEdges i o).trans (and_congr_right fun _ => realizes i o))

end OAI.PartitionConsistency.InternalEmbeddingOrdinals

end

/- InternalHartogsTermination · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Terminating a Hartogs-length enumeration

For Section 4 of Frederico Cançado's fixed-field bases preprint, an internal
recursion enumerates a set until it encounters a stop marker. This module
checks the termination and extraction argument for a supplied internal run.
All graphs and ordinals belong to the model, including in ill-founded models.
-/

namespace OAI.PartitionConsistency.InternalHartogsTermination

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets
open InternalHartogs InternalCardinalMinima

variable {M : Type*} (E : M → M → Prop)

/-- A run has fresh target values until it stops. At its first stop the
earlier values cover the target. -/
theorem exists_initialSegment_bijection_of_first_stop (model : Models E ZF)
    {target bound marker graph : M}
    (boundOrdinal : Realize E ![bound] (ordinal 0))
    (noEmbedding : ¬ Injects E bound target)
    (graphOn : Realize E ![graph, bound] (functionOn 0 1))
    (values : ∀ i y, E i bound → EdgeSpec E graph i y → E y target ∨ y = marker)
    (fresh : ∀ i j y, E i bound → E j bound → E i j → E y target →
      EdgeSpec E graph i y → ¬ EdgeSpec E graph j y)
    (exhausted : ∀ i, E i bound → EdgeSpec E graph i marker →
      (∀ j y, E j i → EdgeSpec E graph j y → E y target) →
      ∀ y, E y target → ∃ j, E j i ∧ EdgeSpec E graph j y) :
    ∃ cutoff restricted,
      E cutoff bound ∧ Realize E ![cutoff] (ordinal 0) ∧
      Realize E ![restricted, cutoff, target] (injection 0 1 2) ∧
      Realize E ![restricted, cutoff, target] (surjection 0 1 2) := by
  classical
  have graphValues := ((realize_functionOn E ![graph, bound] 0 1).mp graphOn).2
  have distinct (i j y : M) (hi : E i bound) (hj : E j bound) (hy : E y target)
      (ei : EdgeSpec E graph i y) (ej : EdgeSpec E graph j y) : i = j := by
    rcases ordinal_trichotomy E model (ordinal_of_mem E model boundOrdinal hi)
      (ordinal_of_mem E model boundOrdinal hj) with same | before | after
    · exact same
    · exact (fresh i j y hi hj before hy ei ej).elim
    · exact (fresh j i y hj hi after hy ej ei).elim
  have stopExists : ∃ i, E i bound ∧ EdgeSpec E graph i marker := by
    by_contra noStop
    apply noEmbedding
    refine ⟨graph, (realize_injection E ![graph, bound, target] 0 1 2).mpr ⟨?_, ?_⟩⟩
    · apply (realize_mapsTo E ![graph, bound, target] 0 1 2).mpr
      refine ⟨graphOn, fun i y hi edge => ?_⟩
      rcases values i y hi edge with good | same
      · exact good
      · exact (noStop ⟨i, hi, same ▸ edge⟩).elim
    · intro i j y hi hj ei ej
      have hy := (values i y hi ei).resolve_right (fun same => noStop ⟨i, hi, same ▸ ei⟩)
      exact distinct i j y hi hj hy ei ej
  let stopFormula : Formula 3 := edge 0 2 1
  obtain ⟨stops, stopSpec⟩ := (realize_separation E stopFormula).mp
    (model _ (IsZFAxiom.separation stopFormula)) ![graph, marker] bound
  have isStop (i : M) : E i stops ↔ E i bound ∧ EdgeSpec E graph i marker :=
    (stopSpec i).trans (and_congr_right fun _ => realize_edge E _ 0 2 1)
  obtain ⟨cutoff, inStops, minimal⟩ := foundation_minimal E model
    (by obtain ⟨i, hi, edge⟩ := stopExists; exact ⟨i, (isStop i).mpr ⟨hi, edge⟩⟩)
  obtain ⟨inBound, stop⟩ := (isStop cutoff).mp inStops
  have sub (i : M) (hi : E i cutoff) : E i bound := ordinal_transitive E boundOrdinal inBound hi
  obtain ⟨restricted, restrictedOn, edges⟩ := exists_graphRestriction E model graphOn sub
  have maps : Realize E ![restricted, cutoff, target] (mapsTo 0 1 2) := by
    apply (realize_mapsTo E ![restricted, cutoff, target] 0 1 2).mpr
    refine ⟨restrictedOn, fun i y hi edge => ?_⟩
    have old := ((edges i y).mp edge).2
    rcases values i y (sub i hi) old with good | same
    · exact good
    · exact (minimal i ((isStop i).mpr ⟨sub i hi, same ▸ old⟩) hi).elim
  refine ⟨cutoff, restricted, inBound, ordinal_of_mem E model boundOrdinal inBound, ?_, ?_⟩
  · apply (realize_injection E ![restricted, cutoff, target] 0 1 2).mpr
    refine ⟨maps, fun i j y hi hj ei ej => ?_⟩
    have hy := ((realize_mapsTo E ![restricted, cutoff, target] 0 1 2).mp maps).2 i y hi ei
    exact distinct i j y (sub i hi) (sub j hj) hy ((edges i y).mp ei).2 ((edges j y).mp ej).2
  · apply (realize_surjection E ![restricted, cutoff, target] 0 1 2).mpr
    refine ⟨maps, fun y hy => ?_⟩
    have previous (j v : M) (hj : E j cutoff) (edge : EdgeSpec E graph j v) : E v target :=
      ((realize_mapsTo E ![restricted, cutoff, target] 0 1 2).mp maps).2 j v hj
        ((edges j v).mpr ⟨hj, edge⟩)
    obtain ⟨i, hi, edge⟩ := exhausted cutoff inBound stop previous y hy
    exact ⟨i, hi, (edges i y).mpr ⟨hi, edge⟩⟩

/-- In particular, the extraction applies when every stop records exhaustion. -/
theorem exists_initialSegment_bijection_of_run (model : Models E ZF)
    {target bound marker graph : M}
    (boundOrdinal : Realize E ![bound] (ordinal 0))
    (noEmbedding : ¬ Injects E bound target)
    (graphOn : Realize E ![graph, bound] (functionOn 0 1))
    (values : ∀ i y, E i bound → EdgeSpec E graph i y → E y target ∨ y = marker)
    (fresh : ∀ i j y, E i bound → E j bound → E i j → E y target →
      EdgeSpec E graph i y → ¬ EdgeSpec E graph j y)
    (exhausted : ∀ i, E i bound → EdgeSpec E graph i marker →
      ∀ y, E y target → ∃ j, E j i ∧ EdgeSpec E graph j y) :
    ∃ cutoff restricted,
      E cutoff bound ∧ Realize E ![cutoff] (ordinal 0) ∧
      Realize E ![restricted, cutoff, target] (injection 0 1 2) ∧
      Realize E ![restricted, cutoff, target] (surjection 0 1 2) :=
  exists_initialSegment_bijection_of_first_stop E model boundOrdinal noEmbedding graphOn values fresh
    (fun i hi stop _ => exhausted i hi stop)

/-- The first-stop formulation allows later values to stay at the marker. -/
theorem wellorderable_of_hartogs_first_stop (model : Models E ZF) {target bound marker graph : M}
    (hartogs : Realize E ![bound] (ordinal 0) ∧
      ∀ o, E o bound ↔ Realize E ![o] (ordinal 0) ∧ Injects E o target)
    (graphOn : Realize E ![graph, bound] (functionOn 0 1))
    (values : ∀ i y, E i bound → EdgeSpec E graph i y → E y target ∨ y = marker)
    (fresh : ∀ i j y, E i bound → E j bound → E i j → E y target →
      EdgeSpec E graph i y → ¬ EdgeSpec E graph j y)
    (exhausted : ∀ i, E i bound → EdgeSpec E graph i marker →
      (∀ j y, E j i → EdgeSpec E graph j y → E y target) →
      ∀ y, E y target → ∃ j, E j i ∧ EdgeSpec E graph j y) :
    Realize E ![target] (wellorderable 0) := by
  have noEmbedding : ¬ Injects E bound target := fun h =>
    mem_irrefl E model bound ((hartogs.2 bound).mpr ⟨hartogs.1, h⟩)
  obtain ⟨cutoff, f, _, ord, inj, surj⟩ :=
    exists_initialSegment_bijection_of_first_stop E model hartogs.1 noEmbedding graphOn values fresh exhausted
  obtain ⟨g, gi, _, _⟩ := exists_inverse_bijection E model inj surj
  exact (InternalEmbeddingOrdinals.realize_wellorderable E ![target] 0).mpr ⟨cutoff, ord, g, gi⟩

/-- A Hartogs-indexed run with the stated freshness and exhaustion
properties yields a well-order of the target. -/
theorem wellorderable_of_hartogs_run (model : Models E ZF) {target bound marker graph : M}
    (hartogs : Realize E ![bound] (ordinal 0) ∧
      ∀ o, E o bound ↔ Realize E ![o] (ordinal 0) ∧ Injects E o target)
    (graphOn : Realize E ![graph, bound] (functionOn 0 1))
    (values : ∀ i y, E i bound → EdgeSpec E graph i y → E y target ∨ y = marker)
    (fresh : ∀ i j y, E i bound → E j bound → E i j → E y target →
      EdgeSpec E graph i y → ¬ EdgeSpec E graph j y)
    (exhausted : ∀ i, E i bound → EdgeSpec E graph i marker →
      ∀ y, E y target → ∃ j, E j i ∧ EdgeSpec E graph j y) :
    Realize E ![target] (wellorderable 0) := by
  have noEmbedding : ¬ Injects E bound target := fun h =>
    mem_irrefl E model bound ((hartogs.2 bound).mpr ⟨hartogs.1, h⟩)
  obtain ⟨cutoff, f, _, ord, inj, surj⟩ :=
    exists_initialSegment_bijection_of_run E model hartogs.1 noEmbedding graphOn values fresh exhausted
  obtain ⟨g, gi, _, _⟩ := exists_inverse_bijection E model inj surj
  exact (InternalEmbeddingOrdinals.realize_wellorderable E ![target] 0).mpr ⟨cutoff, ord, g, gi⟩

/-- A supplied history graph records the target values chosen before each
index. Freshness and coverage can then be verified using only the current
history and value, as in the recursion from a section. -/
theorem wellorderable_of_history_run (model : Models E ZF) {target bound marker graph history : M}
    (hartogs : Realize E ![bound] (ordinal 0) ∧
      ∀ o, E o bound ↔ Realize E ![o] (ordinal 0) ∧ Injects E o target)
    (graphOn : Realize E ![graph, bound] (functionOn 0 1))
    (historyOn : Realize E ![history, bound] (functionOn 0 1))
    (historySpec : ∀ i h, E i bound → EdgeSpec E history i h → ∀ y,
      E y h ↔ E y target ∧ ∃ j, E j i ∧ EdgeSpec E graph j y)
    (values : ∀ i y, E i bound → EdgeSpec E graph i y → E y target ∨ y = marker)
    (freshAt : ∀ i h y, E i bound → EdgeSpec E history i h → EdgeSpec E graph i y →
      E y target → ¬ E y h)
    (stopAt : ∀ i h, E i bound → EdgeSpec E history i h → EdgeSpec E graph i marker →
      ∀ y, E y target → E y h) :
    Realize E ![target] (wellorderable 0) := by
  have histories := ((realize_functionOn E ![history, bound] 0 1).mp historyOn).2
  apply wellorderable_of_hartogs_run E model hartogs graphOn values
  · intro i j y hi hj before hy first second
    obtain ⟨h, edge, _⟩ := histories j hj
    exact freshAt j h y hj edge second hy ((historySpec j h hj edge y).mpr ⟨hy, i, before, first⟩)
  · intro i hi stop y hy
    obtain ⟨h, edge, _⟩ := histories i hi
    exact ((historySpec i h hi edge y).mp (stopAt i h hi edge stop y hy)).2

end OAI.PartitionConsistency.InternalHartogsTermination

end

/- InternalLeastCodes · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Least internal codes in a well-orderable set

A definable code relation covers a set if every member has a code. When
different members share no code, Replacement collects their least code
indices into an injection into an ordinal. Code relations may have many
witnesses at a single member.
-/

namespace OAI.PartitionConsistency.InternalLeastCodes

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOrdinalBounds InternalOrdinalOrder InternalEmbeddingOrdinals InternalOrderTypes
open InternalPowerSets InternalCardinalOperations InternalCardinalMinima InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

theorem wellorderable_of_injects (model : Models E ZF) {a b : M}
    (into : Injects E a b) (ordered : Realize E ![b] (wellorderable 0)) :
    Realize E ![a] (wellorderable 0) := by
  obtain ⟨o, ord, h⟩ := (realize_wellorderable E ![b] 0).mp ordered
  exact (realize_wellorderable E ![a] 0).mpr ⟨o, ord, injects_trans E model into h⟩

theorem exists_ordinalBijection_of_wellorderable (model : Models E ZF) {a : M}
    (h : Realize E ![a] (wellorderable 0)) :
    ∃ o f, Realize E ![o] (ordinal 0) ∧ Realize E ![f, a, o] (injection 0 1 2) ∧
      Realize E ![f, a, o] (surjection 0 1 2) := by
  obtain ⟨bound, ord, j, inject⟩ := (realize_wellorderable E ![a] 0).mp h
  obtain ⟨image, sub, f, fi, fs⟩ := exists_equinumerous_subset E model inject
  obtain ⟨o, g, ordO, gi, gs⟩ := exists_ordinalEnumeration_of_subset E model ord sub
  obtain ⟨v, vi, vs, _⟩ := exists_inverse_bijection E model gi gs
  obtain ⟨k, ki, ks⟩ := exists_composition_bijection E model fi fs vi vs
  exact ⟨o, k, ordO, ki, ks⟩

theorem wellorderable_ordinalProduct (model : Models E ZF) {a b prod : M}
    (aOrd : Realize E ![a] (ordinal 0)) (bOrd : Realize E ![b] (ordinal 0))
    (prodSpec : Realize E ![prod, a, b] (cartesian 0 1 2)) :
    Realize E ![prod] (wellorderable 0) := by
  obtain ⟨f, ff⟩ := injects_refl E model prod
  obtain ⟨o, reverse, ord, ri, rs⟩ :=
    exists_ordinalEnumeration_of_productInjection E model aOrd bOrd prodSpec ff
  obtain ⟨g, hG, _, _⟩ := exists_inverse_bijection E model ri rs
  exact (realize_wellorderable E ![prod] 0).mpr ⟨o, ord, g, hG⟩

theorem wellorderable_product_with_ordinal (model : Models E ZF) {a b prod : M}
    (aOrd : Realize E ![a] (ordinal 0)) (bWO : Realize E ![b] (wellorderable 0))
    (prodSpec : Realize E ![prod, a, b] (cartesian 0 1 2)) :
    Realize E ![prod] (wellorderable 0) := by
  obtain ⟨o, f, ord, fi, fs⟩ := exists_ordinalBijection_of_wellorderable E model bWO
  obtain ⟨target, targetSpec⟩ := InternalSetOperations.exists_cartesian E model a o
  obtain ⟨g, gi, _⟩ := exists_productBijection_right E model fi fs prodSpec targetSpec
  exact wellorderable_of_injects E model ⟨g, gi⟩ (wellorderable_ordinalProduct E model aOrd ord targetSpec)

def codeIndex (codeRel : Formula 2) : Formula 3 :=
  .ex ((edge 0 3 2).conj (rename ![1, 3] codeRel))

private theorem realize_codeIndex (codeRel : Formula 2) (graph x i : M) :
    Realize E (Fin.snoc ![graph, x] i) (codeIndex codeRel) ↔
      ∃ code, EdgeSpec E graph code i ∧ Realize E ![x, code] codeRel := by
  have env (code : M) : Fin.snoc (Fin.snoc ![graph, x] i) code ∘ ![1, 3] = ![x, code] := by
    funext k
    fin_cases k <;> rfl
  simp only [codeIndex, Realize, realize_edge, realize_rename, env]
  rfl

def leastCodeIndex (codeRel : Formula 2) : Formula 3 :=
  (ordinal 2).conj ((codeIndex codeRel).conj
    (.all ((Formula.mem 3 2).imp (rename ![0, 1, 3] (codeIndex codeRel)).neg)))

private theorem realize_leastCodeIndex (codeRel : Formula 2) (graph x i : M) :
    Realize E (Fin.snoc ![graph, x] i) (leastCodeIndex codeRel) ↔
      Realize E ![i] (ordinal 0) ∧ Realize E (Fin.snoc ![graph, x] i) (codeIndex codeRel) ∧
      ∀ j, E j i → ¬ Realize E (Fin.snoc ![graph, x] j) (codeIndex codeRel) := by
  let env : Fin 3 → M := Fin.snoc ![graph, x] i
  have envEq (j : M) : Fin.snoc env j ∘ ![0, 1, 3] = Fin.snoc ![graph, x] j := by
    funext k
    fin_cases k <;> rfl
  have ordEq : env ∘ ![2] = ![i] ∘ ![0] := by
    funext k
    fin_cases k
    rfl
  have ordSpec : Realize E env (ordinal 2) ↔ Realize E ![i] (ordinal 0) := by
    simp only [ordinal, transitiveSet, membershipLinear, membershipWellFounded, Realize, realize_rename, ordEq]
  change
    (Realize E env (ordinal 2) ∧ Realize E env (codeIndex codeRel) ∧
      ∀ j, E j i → ¬ Realize E (Fin.snoc env j) (rename ![0, 1, 3] (codeIndex codeRel))) ↔ _
  simp only [realize_rename, envEq]
  exact and_congr ordSpec Iff.rfl

/-- A set with separating codes in an internal well-orderable set is itself
well-orderable. The graph uses a definable least index for each member. -/
theorem wellorderable_of_separating_codes (model : Models E ZF) {domain codes : M}
    (wo : Realize E ![codes] (wellorderable 0)) (codeRel : Formula 2)
    (covers : ∀ x, E x domain → ∃ c, E c codes ∧ Realize E ![x, c] codeRel)
    (separates : ∀ {a b c}, E a domain → E b domain →
      Realize E ![a, c] codeRel → Realize E ![b, c] codeRel → a = b) :
    Realize E ![domain] (wellorderable 0) := by
  obtain ⟨bound, ord, f, fi⟩ := (realize_wellorderable E ![codes] 0).mp wo
  have fInj := (realize_injection E ![f, codes, bound] 0 1 2).mp fi
  have fMap := (realize_mapsTo E ![f, codes, bound] 0 1 2).mp fInj.1
  have fValues := (realize_functionOn E ![f, codes] 0 1).mp fMap.1
  have indexIn {x i : M} (hi : Realize E (Fin.snoc ![f, x] i) (codeIndex codeRel)) : E i bound := by
    obtain ⟨c, fc, _⟩ := (realize_codeIndex E codeRel f x i).mp hi
    exact fMap.2 c i (edge_mem_domain E fMap.1 fc) fc
  have unique (x : M) (hx : E x domain) :
      ∃! i, Realize E (Fin.snoc (Fin.snoc ![f] x) i) (leastCodeIndex codeRel) := by
    obtain ⟨c, hc, code⟩ := covers x hx
    obtain ⟨j, fj, _⟩ := fValues.2 c hc
    have jOrd := ordinal_of_mem E model ord (fMap.2 c j hc fj)
    have hJ := (realize_codeIndex E codeRel f x j).mpr ⟨c, fj, code⟩
    obtain ⟨i, ⟨iOrd, hI, least⟩, iUnique⟩ :=
      existsUnique_leastOrdinal E model (codeIndex codeRel) ![f, x] ⟨j, jOrd, hJ⟩
    have env (i : M) : (Fin.snoc (Fin.snoc ![f] x) i : Fin 3 → M) = Fin.snoc ![f, x] i := by
      funext k
      fin_cases k <;> rfl
    refine ⟨i, ?_, ?_⟩
    · change Realize E _ (leastCodeIndex codeRel)
      rw [env i]
      exact (realize_leastCodeIndex E codeRel f x i).mpr
        ⟨iOrd, hI, fun j hj hjCode => least j (ordinal_of_mem E model iOrd hj) hjCode hj⟩
    · intro j hj
      change Realize E _ (leastCodeIndex codeRel) at hj
      rw [env j] at hj
      obtain ⟨jOrd, hjCode, hjLeast⟩ := (realize_leastCodeIndex E codeRel f x j).mp hj
      exact iUnique j ⟨jOrd, hjCode, fun k _ hK before => hjLeast k before hK⟩
  obtain ⟨g, graph, edges⟩ := exists_functionGraph E model (leastCodeIndex codeRel) ![f] domain unique
  have isIndex (x i : M) (h : EdgeSpec E g x i) : Realize E (Fin.snoc ![f, x] i) (codeIndex codeRel) := by
    have v := ((edges x i).mp ((realize_edge E ![g, x, i] 0 1 2).mpr h)).2
    have env : (Fin.snoc (Fin.snoc ![f] x) i : Fin 3 → M) = Fin.snoc ![f, x] i := by
      funext k
      fin_cases k <;> rfl
    exact ((realize_leastCodeIndex E codeRel f x i).mp (env ▸ v)).2.1
  refine (realize_wellorderable E ![domain] 0).mpr ⟨bound, ord, g,
    (realize_injection E ![g, domain, bound] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · exact (realize_mapsTo E ![g, domain, bound] 0 1 2).mpr
      ⟨graph, fun x i _ h => indexIn (isIndex x i h)⟩
  · intro a b i ha hb hA hB
    obtain ⟨c, fc, hC⟩ := (realize_codeIndex E codeRel f a i).mp (isIndex a i hA)
    obtain ⟨d, fd, hD⟩ := (realize_codeIndex E codeRel f b i).mp (isIndex b i hB)
    have eq := fInj.2 c d i (edge_mem_domain E fMap.1 fc) (edge_mem_domain E fMap.1 fd) fc fd
    exact separates ha hb (eq ▸ hC) hD

end OAI.PartitionConsistency.InternalLeastCodes

end

/- InternalOmegaIteration · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Sequential iteration inside the model's omega

A total first-order transition gives runs on all finite internal ordinals.
The comparison principle handles equality or other preserved invariants
without an assumption that the membership model is externally well-founded.
-/

namespace OAI.PartitionConsistency.InternalOmegaIteration

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFiniteSets InternalFinitePreimages InternalOmegaInduction InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

def Run (transition : Formula 2) (zero initial d f : M) : Prop :=
  Realize E ![f, d] (functionOn 0 1) ∧ (E zero d → EdgeSpec E f zero initial) ∧
    ∀ i j x y, E i d → E j d → SuccessorSpec E j i →
      EdgeSpec E f i x → EdgeSpec E f j y → Realize E ![x, y] transition

def run {n : ℕ} (transition : Formula 2) (z a d f : Fin n) : Formula n :=
  let step : Formula 8 := (Formula.mem 4 2).imp ((Formula.mem 5 2).imp ((successor 5 4).imp
    ((edge 3 4 6).imp ((edge 3 5 7).imp (rename ![6, 7] transition)))))
  rename ![z, a, d, f] ((functionOn 3 2).conj (((Formula.mem 0 2).imp (edge 3 0 1)).conj
    (.all (.all (.all (.all step))))))

theorem realize_run {n : ℕ} (transition : Formula 2) (v : Fin n → M) (z a d f : Fin n) :
    Realize E v (run transition z a d f) ↔ Run E transition (v z) (v a) (v d) (v f) := by
  let params := v ∘ ![z, a, d, f]
  have env (i j x y : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params i) j) x) y ∘ ![6, 7] = ![x, y] := by
    funext k
    fin_cases k <;> rfl
  simp only [run, Run, realize_rename, Realize, realize_edge, realize_successor]
  change
    (Realize E params (functionOn 3 2) ∧ (E (v z) (v d) → EdgeSpec E (v f) (v z) (v a)) ∧
      ∀ i j x y, E i (v d) → E j (v d) → SuccessorSpec E j i → EdgeSpec E (v f) i x →
        EdgeSpec E (v f) j y →
        Realize E (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params i) j) x) y ∘ ![6, 7]) transition) ↔ _
  simp only [env]
  exact and_congr ((realize_functionOn E params 3 2).trans
    (realize_functionOn E ![v f, v d] 0 1).symm) Iff.rfl

theorem predecessor_unique (model : Models E ZF) {d i j : M}
    (hi : SuccessorSpec E d i) (hj : SuccessorSpec E d j) : i = j := by
  classical
  by_contra different
  have iJ : E i j := ((hj i).mp ((hi i).mpr (.inr rfl))).resolve_right different
  have jI : E j i := ((hi j).mp ((hj j).mpr (.inr rfl))).resolve_right (fun h => different h.symm)
  obtain ⟨p, hp⟩ := unorderedPair_exists E model i j
  have iP := (hp i).mpr (.inl rfl)
  have jP := (hp j).mpr (.inr rfl)
  obtain ⟨m, hm, minimal⟩ := InternalOrdinalBounds.foundation_minimal E model ⟨i, iP⟩
  rcases (hp m).mp hm with eq | eq
  · exact minimal j jP (eq.symm ▸ jI)
  · exact minimal i iP (eq.symm ▸ iJ)

theorem successor_mem_omega (model : Models E ZF) {w d s : M}
    (hW : Realize E ![w] (omega 0)) (hd : E d w) (hs : SuccessorSpec E s d) : E s w := by
  obtain ⟨s', hs', next⟩ := ((realize_omega E ![w] 0).mp hW).1.2 d hd
  have eq : s' = s := model_extensionality E model fun x => (next x).trans (hs x).symm
  exact eq ▸ hs'

theorem exists_run (model : Models E ZF) (step : Formula 2)
    (total : ∀ x, ∃ y, Realize E ![x, y] step) {w zero : M} (hW : Realize E ![w] (omega 0))
    (hZero : EmptySpec E zero) (initial : M) {d : M} (hd : E d w) :
    ∃ f, Run E step zero initial d f := by
  let φ : Formula 3 := .ex (run step 0 1 2 3)
  have meaning (n : M) : Realize E (Fin.snoc ![zero, initial] n) φ ↔ ∃ f, Run E step zero initial n f := by
    refine exists_congr fun f => ?_
    exact realize_run E step (Fin.snoc (Fin.snoc ![zero, initial] n) f) 0 1 2 3
  apply (meaning d).mp
  apply omega_induction E model hW φ ![zero, initial] _ _ d hd
  · intro n _ emptyN
    apply (meaning n).mpr
    exact ⟨n, (realize_functionOn E ![n, n] 0 1).mpr
      ⟨fun x hx => (emptyN x hx).elim, fun x hx => (emptyN x hx).elim⟩, fun h => (emptyN zero h).elim,
      fun i _ _ _ hi => (emptyN i hi).elim⟩
  · intro n s hn _ hs ih
    apply (meaning s).mpr
    obtain ⟨f, graph, hInitial, hStep⟩ := (meaning n).mp ih
    have applyF := ((realize_functionOn E ![f, n] 0 1).mp graph).2
    have next : ∃ y, (n = zero → y = initial) ∧ ∀ i x, SuccessorSpec E n i →
        EdgeSpec E f i x → Realize E ![x, y] step := by
      rcases omega_zero_or_successor E model hW hn with empty | ⟨i, _, hi⟩
      · exact ⟨initial, fun _ => rfl, fun i _ succ _ => (empty i ((succ i).mpr (.inr rfl))).elim⟩
      · have inN := (hi i).mpr (.inr rfl)
        obtain ⟨x, ex, unique⟩ := applyF i inN
        obtain ⟨y, nextValue⟩ := total x
        refine ⟨y, fun eq => (hZero i (eq ▸ inN)).elim, fun j u hj eu => ?_⟩
        have same := predecessor_unique E model hj hi
        subst j
        exact (unique u eu).symm ▸ nextValue
    obtain ⟨y, atZero, atNext⟩ := next
    obtain ⟨g, hg, edges⟩ := exists_extendedGraph E model graph (mem_irrefl E model n) hs
    have old (i u : M) (hi : E i n) (eg : EdgeSpec E g i u) : EdgeSpec E f i u := by
      rcases (edges i u).mp eg with h | h
      · exact (mem_irrefl E model n (h.1 ▸ hi)).elim
      · exact h.2
    refine ⟨g, hg, ?_, ?_⟩
    · intro hz
      rcases (hs zero).mp hz with hzN | eq
      · exact (edges zero initial).mpr (.inr ⟨hzN, hInitial hzN⟩)
      · exact (edges zero initial).mpr (.inl ⟨eq, (atZero eq.symm).symm⟩)
    · intro i j u v _ hj succ eu ev
      have ij := (succ i).mpr (.inr rfl)
      rcases (hs j).mp hj with hjN | eq
      · have hiN := ordinal_transitive E (ordinal_of_omega_mem E model hW hn) hjN ij
        exact hStep i j u v hiN hjN succ (old i u hiN eu) (old j v hjN ev)
      · subst j
        have same : v = y := ((edges n v).mp ev).elim And.right (fun h => (mem_irrefl E model n h.1).elim)
        exact same.symm ▸ atNext i u succ (old i u ij eu)

def relationAt (r : Formula 2) : Formula 5 :=
  ((Formula.mem 4 2).conj (Formula.mem 4 3)).imp
    (.all (.all (((edge 0 4 5).conj (edge 1 4 6)).imp (rename ![5, 6] r))))

private theorem realize_relationAt (r : Formula 2) (f g d e k : M) :
    Realize E (Fin.snoc ![f, g, d, e] k) (relationAt r) ↔
      E k d → E k e → ∀ u v, EdgeSpec E f k u → EdgeSpec E g k v → Realize E ![u, v] r := by
  have env (u v : M) : Fin.snoc (Fin.snoc (Fin.snoc ![f, g, d, e] k) u) v ∘ ![5, 6] = ![u, v] := by
    funext i
    fin_cases i <;> simp
  simp only [relationAt, Realize, realize_edge, realize_rename, and_imp, env]
  rfl

/-- A first-order invariant preserved by a single step holds between two runs at a common index. -/
theorem runs_compare (model : Models E ZF) (transition : Formula 2) {w zero a b d e f g : M}
    (hW : Realize E ![w] (omega 0)) (empty : EmptySpec E zero) (hd : E d w) (he : E e w)
    (hf : Run E transition zero a d f) (hg : Run E transition zero b e g)
    (r : Formula 2) (initial : Realize E ![a, b] r)
    (step : ∀ x y p q, Realize E ![x, y] r → Realize E ![x, p] transition → Realize E ![y, q] transition → Realize E ![p, q] r) :
    ∀ k, E k w → E k d → E k e → ∀ u v, EdgeSpec E f k u → EdgeSpec E g k v → Realize E ![u, v] r := by
  have applyF := ((realize_functionOn E ![f, d] 0 1).mp hf.1).2
  have applyG := ((realize_functionOn E ![g, e] 0 1).mp hg.1).2
  have all := omega_induction E model hW (relationAt r) ![f, g, d, e] (by
    intro z _ hz
    apply (realize_relationAt E r f g d e z).mpr
    have same : z = zero := model_extensionality E model fun x =>
      ⟨fun hx => (hz x hx).elim, fun hx => (empty x hx).elim⟩
    subst z
    intro hD hE u v hu hv
    obtain ⟨x, _, xUnique⟩ := applyF zero hD
    obtain ⟨y, _, yUnique⟩ := applyG zero hE
    have left := (xUnique a (hf.2.1 hD)).trans (xUnique u hu).symm
    have right := (yUnique b (hg.2.1 hE)).trans (yUnique v hv).symm
    exact right ▸ left ▸ initial) (by
    intro i j _ _ next ih
    apply (realize_relationAt E r f g d e j).mpr
    intro jD jE u v hu hv
    have hiJ := (next i).mpr (.inr rfl)
    have iD := ordinal_transitive E (ordinal_of_omega_mem E model hW hd) jD hiJ
    have iE := ordinal_transitive E (ordinal_of_omega_mem E model hW he) jE hiJ
    obtain ⟨x, hx, _⟩ := applyF i iD
    obtain ⟨y, hy, _⟩ := applyG i iE
    exact step x y u v ((realize_relationAt E r f g d e i).mp ih iD iE x y hx hy)
      (hf.2.2 i j x u iD jD next hx hu) (hg.2.2 i j y v iE jE next hy hv))
  exact fun k hk => (realize_relationAt E r f g d e k).mp (all k hk)

def IterationAt (transition : Formula 2) (w zero initial i x : M) : Prop :=
  ∃ d f, E d w ∧ E i d ∧ Run E transition zero initial d f ∧ EdgeSpec E f i x

def iterationAt (transition : Formula 2) : Formula 5 :=
  .ex (.ex ((Formula.mem 5 0).conj ((Formula.mem 3 5).conj
    ((run transition 1 2 5 6).conj (edge 6 3 4)))))

private theorem realize_iterationAt (transition : Formula 2) (w zero initial i x : M) :
    Realize E (Fin.snoc (Fin.snoc ![w, zero, initial] i) x) (iterationAt transition) ↔
      IterationAt E transition w zero initial i x := by
  simp only [iterationAt, IterationAt, Realize, realize_run, realize_edge]
  rfl

/-- Replacement assembles the values of a uniquely determined sequential
iteration into one graph on the model's entire omega. -/
theorem exists_iterationGraph (model : Models E ZF) (transition : Formula 2)
    (total : ∀ x, ∃! y, Realize E ![x, y] transition)
    {w zero : M} (omegaSpec : Realize E ![w] (omega 0))
    (zeroMem : E zero w) (empty : EmptySpec E zero) (initial : M) :
    ∃ graph, Run E transition zero initial w graph := by
  have atUnique {i a b : M} (hi : E i w)
      (aAt : IterationAt E transition w zero initial i a)
      (bAt : IterationAt E transition w zero initial i b) : a = b := by
    obtain ⟨d, F, hd, hID, runF, fEdge⟩ := aAt
    obtain ⟨e, G, he, hIE, runG, gEdge⟩ := bAt
    exact runs_compare E model transition omegaSpec empty hd he runF runG (Formula.equal 0 1) rfl (by
      intro x y p q eq hP hQ
      change x = y at eq
      subst y
      obtain ⟨_, _, unique⟩ := total x
      exact (unique p hP).trans (unique q hQ).symm) i hi hID hIE a b fEdge gEdge
  have existsAt (i : M) (hi : E i w) :
      ∃! x, Realize E (Fin.snoc (Fin.snoc ![w, zero, initial] i) x) (iterationAt transition) := by
    obtain ⟨d, hD, succ⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 i hi
    obtain ⟨f, trace⟩ := exists_run E model transition (fun x => (total x).exists) omegaSpec empty initial hD
    have iMem := (succ i).mpr (.inr rfl)
    obtain ⟨x, hx, _⟩ := ((realize_functionOn E ![f, d] 0 1).mp trace.1).2 i iMem
    have witness : IterationAt E transition w zero initial i x := ⟨d, f, hD, iMem, trace, hx⟩
    exact ⟨x, (realize_iterationAt E transition w zero initial i x).mpr witness, fun y hy =>
      atUnique hi ((realize_iterationAt E transition w zero initial i y).mp hy) witness⟩
  obtain ⟨graph, onOmega, edges⟩ := exists_functionGraph E model (iterationAt transition) ![w, zero, initial] w existsAt
  have spec (i x : M) : EdgeSpec E graph i x ↔ E i w ∧ IterationAt E transition w zero initial i x :=
    ((realize_edge E ![graph, i, x] 0 1 2).symm.trans (edges i x)).trans
      (and_congr_right fun _ => realize_iterationAt E transition w zero initial i x)
  refine ⟨graph, onOmega, fun _ => ?_, ?_⟩
  · obtain ⟨d, hD, next⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 zero zeroMem
    obtain ⟨f, trace⟩ := exists_run E model transition (fun x => (total x).exists) omegaSpec empty initial hD
    have inD := (next zero).mpr (.inr rfl)
    exact (spec zero initial).mpr ⟨zeroMem, d, f, hD, inD, trace, trace.2.1 inD⟩
  · intro i j x y hi hj succ hX hY
    obtain ⟨d, hd, next⟩ := ((realize_omega E ![w] 0).mp omegaSpec).1.2 j hj
    obtain ⟨f, trace⟩ := exists_run E model transition (fun x => (total x).exists) omegaSpec empty initial hd
    have jD := (next j).mpr (.inr rfl)
    have iD := ordinal_transitive E (ordinal_of_omega_mem E model omegaSpec hd) jD ((succ i).mpr (.inr rfl))
    have values := (realize_functionOn E ![f, d] 0 1).mp trace.1
    obtain ⟨a, ha, _⟩ := values.2 i iD
    obtain ⟨b, hb, _⟩ := values.2 j jD
    have left := atUnique hi ((spec i x).mp hX).2 ⟨d, f, hd, iD, trace, ha⟩
    have right := atUnique hj ((spec j y).mp hY).2 ⟨d, f, hd, jD, trace, hb⟩
    exact left.symm ▸ right.symm ▸ trace.2.2 i j a b iD jD succ ha hb

end OAI.PartitionConsistency.InternalOmegaIteration

end

/- InternalTransitiveClosures · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Transitive closures in arbitrary models of ZF

The union of the internal sequence of stages (adjoining each stage's union
at the next step) is the least transitive superset. Applied to a singleton,
this is the pointed transitive closure used to code membership structures.
-/

namespace OAI.PartitionConsistency.InternalTransitiveClosures

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalSetOperations InternalOrdinalBounds
open InternalOmegaIteration InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

def unionStep : Formula 2 :=
  .all ((Formula.mem 2 1).iff ((Formula.mem 2 0).disj
    (.ex ((Formula.mem 3 0).conj (Formula.mem 2 3)))))

private theorem realize_unionStep (a b : M) :
    Realize E ![a, b] unionStep ↔ ∀ x, E x b ↔ E x a ∨ ∃ y, E y a ∧ E x y := by
  simp only [unionStep, Realize, ← iff_def]
  rfl

private theorem existsUnique_unionStep (model : Models E ZF) (a : M) :
    ∃! b, Realize E ![a, b] unionStep := by
  obtain ⟨u, uSpec⟩ := exists_union E model a
  obtain ⟨b, bSpec⟩ := exists_binaryUnion E model a u
  have spec (x : M) := (bSpec x).trans (or_congr_right (uSpec x))
  refine ⟨b, (realize_unionStep E a b).mpr spec, fun c hc => ?_⟩
  exact model_extensionality E model fun x => ((realize_unionStep E a c).mp hc x).trans (spec x).symm

def stageIn : Formula 3 := .all ((edge 0 2 3).imp (subset 3 1))

private theorem realize_stageIn (graph bound n : M) :
    Realize E (Fin.snoc ![graph, bound] n) stageIn ↔
      ∀ a, EdgeSpec E graph n a → ∀ x, E x a → E x bound := by
  simp [stageIn, Realize, realize_edge, realize_subset]

/-- Every set has a least transitive superset in the model. -/
theorem exists_transitiveClosure (model : Models E ZF) (a : M) :
    ∃ t, (∀ x, E x a → E x t) ∧ (∀ x y, E x t → E y x → E y t) ∧
      ∀ b, (∀ x, E x a → E x b) → (∀ x y, E x b → E y x → E y b) → ∀ x, E x t → E x b := by
  obtain ⟨w, hOmega⟩ := exists_omega E model
  have wSpec := (realize_omega E ![w] 0).mpr hOmega
  have inductiveOmega := hOmega.1
  obtain ⟨zero, hz, empty⟩ := inductiveOmega.1
  obtain ⟨graph, trace⟩ := exists_iterationGraph E model unionStep (existsUnique_unionStep E model) wSpec hz empty a
  have eval := (realize_functionOn E ![graph, w] 0 1).mp trace.1
  obtain ⟨stages, stagesSpec⟩ := exists_image E model trace.1 (fun _ h => h)
  obtain ⟨t, tSpec⟩ := exists_union E model stages
  have fromStage (x : M) : E x t ↔ ∃ i stage, E i w ∧ EdgeSpec E graph i stage ∧ E x stage := by
    constructor
    · intro hx
      obtain ⟨stage, hm, hStage⟩ := (tSpec x).mp hx
      obtain ⟨i, hi, edge⟩ := (stagesSpec stage).mp hm
      exact ⟨i, stage, hi, edge, hStage⟩
    · rintro ⟨i, stage, hi, edge, hx⟩
      exact (tSpec x).mpr ⟨stage, (stagesSpec stage).mpr ⟨i, hi, edge⟩, hx⟩
  refine ⟨t, fun x hx => (fromStage x).mpr ⟨zero, a, hz, trace.2.1 hz, hx⟩, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨i, stage, hi, hiEdge, hStage⟩ := (fromStage x).mp hx
    obtain ⟨j, hj, succ⟩ := inductiveOmega.2 i hi
    obtain ⟨next, hNext, _⟩ := eval.2 j hj
    have step := (realize_unionStep E stage next).mp (trace.2.2 i j stage next hi hj succ hiEdge hNext)
    exact (fromStage y).mpr ⟨j, next, hj, hNext, (step y).mpr (.inr ⟨x, hStage, hy⟩)⟩
  · intro b sub trans x hx
    have all := omega_induction E model wSpec stageIn ![graph, b] (by
      intro z hZ emptyZ
      have eq : z = zero := model_extensionality E model fun y =>
        ⟨fun hy => (emptyZ y hy).elim, fun hy => (empty y hy).elim⟩
      subst z
      apply (realize_stageIn E graph b zero).mpr
      intro value hv y hy
      obtain ⟨_, _, unique⟩ := eval.2 zero hz
      have same := (unique value hv).trans (unique a (trace.2.1 hz)).symm
      exact sub y (same ▸ hy)) (by
      intro i j hi hj next ih
      apply (realize_stageIn E graph b j).mpr
      intro value hv y hy
      obtain ⟨u, hu, _⟩ := eval.2 i hi
      have uIn := (realize_stageIn E graph b i).mp ih u hu
      have step := (realize_unionStep E u value).mp (trace.2.2 i j u value hi hj next hu hv)
      rcases (step y).mp hy with prior | ⟨z, hz, below⟩
      · exact uIn y prior
      · exact trans z y (uIn z hz) below)
    obtain ⟨i, stage, hi, hStage, hX⟩ := (fromStage x).mp hx
    exact (realize_stageIn E graph b i).mp (all i hi) stage hStage x hX

structure PointClosure (x t : M) : Prop where
  contains : E x t
  trans : ∀ a b, E a t → E b a → E b t
  least : ∀ s, E x s → (∀ a b, E a s → E b a → E b s) → ∀ a, E a t → E a s

def pointClosure {n : ℕ} (x t : Fin n) : Formula n :=
  rename ![x, t] ((Formula.mem 0 1).conj ((transitiveSet 1).conj
    (.all ((Formula.mem 0 2).imp ((transitiveSet 2).imp (subset 1 2))))))

theorem realize_pointClosure {n : ℕ} (v : Fin n → M) (x t : Fin n) :
    Realize E v (pointClosure x t) ↔ PointClosure E (v x) (v t) := by
  simp only [pointClosure, realize_rename, Realize, realize_transitiveSet, realize_subset]
  exact ⟨fun ⟨contains, hTrans, least⟩ => ⟨contains, hTrans, least⟩,
    fun h => ⟨h.contains, h.trans, h.least⟩⟩

theorem existsUnique_pointClosure (model : Models E ZF) (x : M) : ∃! t, PointClosure E x t := by
  obtain ⟨single, sSpec⟩ := unorderedPair_exists E model x x
  obtain ⟨t, sub, trans, least⟩ := exists_transitiveClosure E model single
  have contains := sub x ((sSpec x).mpr (.inl rfl))
  have minimal (b : M) (hx : E x b) (tB : ∀ a c, E a b → E c a → E c b) (a : M) (ha : E a t) : E a b :=
    least b (fun y hy => (((sSpec y).mp hy).elim id id).symm ▸ hx) tB a ha
  refine ⟨t, ⟨contains, trans, minimal⟩, fun s hs => model_extensionality E model fun a => ?_⟩
  exact ⟨hs.least t contains trans a, minimal s hs.contains hs.trans a⟩

def inChildClosure : Formula 2 := .ex (.ex ((Formula.mem 2 0).conj
  ((pointClosure 2 3).conj (Formula.mem 1 3))))

private theorem realize_inChildClosure (x a : M) :
    Realize E (Fin.snoc ![x] a) inChildClosure ↔
      ∃ y s, E y x ∧ PointClosure E y s ∧ E a s := by
  simp only [inChildClosure, Realize, realize_pointClosure]
  rfl

/-- Every member of a pointed closure is its root or belongs to the
pointed closure of one of the root's immediate members. -/
theorem pointClosure_unfold (model : Models E ZF) {x t : M} (h : PointClosure E x t) (z : M) :
    E z t ↔ z = x ∨ ∃ y s, E y x ∧ PointClosure E y s ∧ E z s := by
  let φ : Formula 2 := (Formula.equal 1 0).disj inChildClosure
  obtain ⟨part, spec⟩ := (realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![x] t
  have mem (a : M) : E a part ↔ E a t ∧ (a = x ∨ ∃ y s, E y x ∧ PointClosure E y s ∧ E a s) := by
    exact (spec a).trans (and_congr_right fun _ => or_congr_right (realize_inChildClosure E x a))
  have root := (mem x).mpr ⟨h.contains, .inl rfl⟩
  have trans (a b : M) (ha : E a part) (hb : E b a) : E b part := by
    obtain ⟨aMem, rootOrChild⟩ := (mem a).mp ha
    refine (mem b).mpr ⟨h.trans a b aMem hb, .inr ?_⟩
    rcases rootOrChild with eq | ⟨y, s, hy, hs, member⟩
    · have bx : E b x := eq ▸ hb
      obtain ⟨s, hs, _⟩ := existsUnique_pointClosure E model b
      exact ⟨b, s, bx, hs, hs.contains⟩
    · exact ⟨y, s, hy, hs, hs.trans a b member hb⟩
  constructor
  · intro hz
    exact ((mem z).mp (h.least part root trans z hz)).2
  · rintro (rfl | ⟨y, s, hy, hs, hZ⟩)
    · exact h.contains
    · exact hs.least t (h.trans x y h.contains hy) h.trans z hZ

end OAI.PartitionConsistency.InternalTransitiveClosures

end

/- InternalPointedCodes · Frederico Cançado, CC BY 4.0. -/
section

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

def presentsPoint : Formula 7 :=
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

def markedPair : Formula 3 :=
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

end

/- InternalPowersetWellOrdering · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Well-orderable powersets of ordinals imply that every set is well-orderable

Closes the pure-set step in Section 4 of Frederico Cançado's fixed-field
bases preprint. Instead of a minimum bad rank, Foundation selects a
membership-minimal point whose pointed transitive closure is not
well-orderable. The descendants lie in the union of its immediate
members' well-orderable pointed closures. Pointed codes then give a
well-order of that union.
-/

namespace OAI.PartitionConsistency.InternalPowersetWellOrdering

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOrdinalOrder InternalOrdinalBounds InternalFiniteSets InternalSetOperations
open InternalLeastCodes InternalPointedCodes InternalTransitiveClosures InternalHartogs
open InternalPowerSets InternalCardinalMinima InternalEmbeddingOrdinals

variable {M : Type*} (E : M → M → Prop)

def OrdinalPowersetsWellOrderable : Prop :=
  ∀ a p, Realize E ![a] (ordinal 0) → PowerSetSpec E a p → Realize E ![p] (wellorderable 0)

theorem wellorderable_powerset_of_wellorderable (model : Models E ZF)
    (hyp : OrdinalPowersetsWellOrderable E) {a p : M}
    (wo : Realize E ![a] (wellorderable 0)) (hP : PowerSetSpec E a p) :
    Realize E ![p] (wellorderable 0) := by
  obtain ⟨o, ord, f, fi⟩ := (realize_wellorderable E ![a] 0).mp wo
  obtain ⟨q, hQ⟩ := exists_powerSet E model o
  exact wellorderable_of_injects E model (powerSet_mono E model hP hQ fi) (hyp o q ord hQ)

theorem wellorderable_of_subset (model : Models E ZF) {a b : M}
    (sub : ∀ x, E x a → E x b) (wo : Realize E ![b] (wellorderable 0)) :
    Realize E ![a] (wellorderable 0) :=
  wellorderable_of_injects E model (exists_inclusion_injection E model sub) wo

/-- All points of a transitive set can be coded in one well-orderable
product, using one common Hartogs bound. -/
theorem wellorderable_from_pointClosures (model : Models E ZF)
    (hyp : OrdinalPowersetsWellOrderable E) {domain : M}
    (transitiveDomain : ∀ a b, E a domain → E b a → E b domain)
    (localClosures : ∀ x, E x domain → ∃ t, PointClosure E x t ∧ Realize E ![t] (wellorderable 0)) :
    Realize E ![domain] (wellorderable 0) := by
  obtain ⟨limit, ⟨ord, below⟩, _⟩ := existsUnique_hartogs E model domain
  obtain ⟨square, sq⟩ := exists_cartesian E model limit limit
  obtain ⟨power, pow⟩ := exists_powerSet E model square
  obtain ⟨codes, codeSpec⟩ := exists_cartesian E model limit power
  have powWO := wellorderable_powerset_of_wellorderable E model hyp
    (wellorderable_ordinalProduct E model ord ord sq) pow
  have codeWO := wellorderable_product_with_ordinal E model ord powWO codeSpec
  refine wellorderable_of_separating_codes E model codeWO pointedCode ?_
    (fun _ _ => pointedCode_separates E model)
  intro x hx
  obtain ⟨t, closure, wo⟩ := localClosures x hx
  obtain ⟨a, f, aOrd, fi, fs⟩ := exists_ordinalBijection_of_wellorderable E model wo
  obtain ⟨g, gi, gs, _⟩ := exists_inverse_bijection E model fi fs
  have sub := closure.least domain hx transitiveDomain
  have inLimit := (below a).mpr ⟨aOrd, g, injection_of_codomain_subset E gi sub⟩
  exact exists_pointedCode E model closure gi gs ord inLimit sq pow codeSpec

def extensionValue : Formula 5 :=
  ((Formula.equal 3 1).conj (Formula.equal 4 2)).disj
    ((Formula.equal 3 1).neg.conj (edge 0 3 4))

private theorem realize_extensionValue (f special bound x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, special, bound] x) y) extensionValue ↔
      (x = special ∧ y = bound) ∨ (x ≠ special ∧ EdgeSpec E f x y) := by
  simp [extensionValue, Realize, realize_edge]

private theorem wellorderable_of_one_extra_point (model : Models E ZF) {a b point : M}
    (covered : ∀ x, E x a → E x b ∨ x = point)
    (wo : Realize E ![b] (wellorderable 0)) : Realize E ![a] (wellorderable 0) := by
  obtain ⟨bound, boundOrd, f, fi⟩ := (realize_wellorderable E ![b] 0).mp wo
  have inj := (realize_injection E ![f, b, bound] 0 1 2).mp fi
  have fm := (realize_mapsTo E ![f, b, bound] 0 1 2).mp inj.1
  have values := (realize_functionOn E ![f, b] 0 1).mp fm.1
  have inB {x : M} (hx : E x a) (ne : x ≠ point) : E x b :=
    (covered x hx).resolve_right ne
  obtain ⟨next, nextSpec⟩ := exists_adjoin E model bound bound
  have unique (x : M) (hx : E x a) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, point, bound] x) y) extensionValue := by
    classical
    by_cases eq : x = point
    · exact ⟨bound, (realize_extensionValue E f point bound x bound).mpr (.inl ⟨eq, rfl⟩),
        fun y hy => ((realize_extensionValue E f point bound x y).mp hy).elim And.right
          (fun h => (h.1 eq).elim)⟩
    · obtain ⟨y, hy, single⟩ := values.2 x (inB hx eq)
      exact ⟨y, (realize_extensionValue E f point bound x y).mpr (.inr ⟨eq, hy⟩),
        fun z hz => ((realize_extensionValue E f point bound x z).mp hz).elim
          (fun h => (eq h.1).elim) (fun h => single z h.2)⟩
  obtain ⟨g, graph, edges⟩ := exists_functionGraph E model extensionValue ![f, point, bound] a unique
  have spec (x y : M) (h : EdgeSpec E g x y) :
      (x = point ∧ y = bound) ∨ (x ≠ point ∧ EdgeSpec E f x y) :=
    (realize_extensionValue E f point bound x y).mp
      (((edges x y).mp ((realize_edge E ![g, x, y] 0 1 2).mpr h)).2)
  refine (realize_wellorderable E ![a] 0).mpr ⟨next, ordinal_successor E model boundOrd nextSpec, g,
    (realize_injection E ![g, a, next] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · refine (realize_mapsTo E ![g, a, next] 0 1 2).mpr ⟨graph, fun x y hx he => (nextSpec y).mpr ?_⟩
    exact (spec x y he).elim (fun same => .inr same.2) (fun old => .inl (fm.2 x y (inB hx old.1) old.2))
  · intro x y z hx hy gx gy
    rcases spec x z gx with ⟨xp, zb⟩ | ⟨xp, fx⟩ <;> rcases spec y z gy with ⟨yp, zb'⟩ | ⟨yp, fy⟩
    · exact xp.trans yp.symm
    · exact (mem_irrefl E model bound (zb ▸ fm.2 y z (inB hy yp) fy)).elim
    · exact (mem_irrefl E model bound (zb' ▸ fm.2 x z (inB hx xp) fx)).elim
    · exact inj.2 x y z (inB hx xp) (inB hy yp) fx fy

def badPoint : Formula 1 :=
  .ex ((pointClosure 0 1).conj (wellorderable 1).neg)

private theorem realize_badPoint (x : M) :
    Realize E (Fin.snoc Fin.elim0 x) badPoint ↔ ∃ t, PointClosure E x t ∧ ¬ Realize E ![t] (wellorderable 0) := by
  simp only [badPoint, Realize, realize_pointClosure, realize_wellorderable]
  rfl

/-- The powerset hypothesis implies that every set has an internal
well-order. Only the model's own Foundation and Separation are used to
select the minimal counterexample. -/
theorem all_sets_wellorderable_of_ordinal_powersets (model : Models E ZF)
    (hyp : OrdinalPowersetsWellOrderable E) (a : M) : Realize E ![a] (wellorderable 0) := by
  classical
  by_contra fail
  obtain ⟨container, sub, transitiveContainer, _⟩ := exists_transitiveClosure E model a
  obtain ⟨bad, badSpec⟩ := (realize_separation E badPoint).mp
    (model _ (IsZFAxiom.separation badPoint)) Fin.elim0 container
  have mem (x : M) : E x bad ↔ E x container ∧
      ∃ t, PointClosure E x t ∧ ¬ Realize E ![t] (wellorderable 0) :=
    (badSpec x).trans (and_congr_right fun _ => realize_badPoint E x)
  have nonempty : ∃ x, E x bad := by
    by_contra empty
    apply fail
    apply wellorderable_of_subset E model sub
    apply wellorderable_from_pointClosures E model hyp transitiveContainer
    intro x hx
    obtain ⟨t, closure, _⟩ := existsUnique_pointClosure E model x
    refine ⟨t, closure, ?_⟩
    by_contra notWO
    exact empty ⟨x, (mem x).mpr ⟨hx, t, closure, notWO⟩⟩
  obtain ⟨x, hx, minimal⟩ := foundation_minimal E model nonempty
  obtain ⟨xIn, t, closure, noWellorder⟩ := (mem x).mp hx
  let memberOfChild : Formula 2 := .ex (.ex ((Formula.mem 2 0).conj
    ((pointClosure 2 3).conj (Formula.mem 1 3))))
  have meaning (z : M) : Realize E (Fin.snoc ![x] z) memberOfChild ↔
      ∃ y s, E y x ∧ PointClosure E y s ∧ E z s := by
    simp only [memberOfChild, Realize, realize_pointClosure]
    rfl
  obtain ⟨descendants, hDescendants⟩ := (realize_separation E memberOfChild).mp
    (model _ (IsZFAxiom.separation memberOfChild)) ![x] t
  have desc (z : M) : E z descendants ↔ E z t ∧ ∃ y s, E y x ∧ PointClosure E y s ∧ E z s :=
    (hDescendants z).trans (and_congr_right fun _ => meaning z)
  have transitiveDescendants (z w : M) (hz : E z descendants) (hw : E w z) : E w descendants := by
    obtain ⟨zIn, y, s, hy, hs, hzS⟩ := (desc z).mp hz
    exact (desc w).mpr ⟨closure.trans z w zIn hw, y, s, hy, hs, hs.trans z w hzS hw⟩
  have ordered : Realize E ![descendants] (wellorderable 0) := by
    apply wellorderable_from_pointClosures E model hyp transitiveDescendants
    intro z hz
    obtain ⟨_, y, s, hy, hs, inS⟩ := (desc z).mp hz
    have sWO : Realize E ![s] (wellorderable 0) := by
      by_contra notWO
      exact minimal y ((mem y).mpr ⟨transitiveContainer x y xIn hy, s, hs, notWO⟩) hy
    obtain ⟨zClosure, hzClosure, _⟩ := existsUnique_pointClosure E model z
    exact ⟨zClosure, hzClosure, wellorderable_of_subset E model (hzClosure.least s inS hs.trans) sWO⟩
  apply noWellorder
  apply wellorderable_of_one_extra_point E model (point := x) _ ordered
  intro z hz
  exact ((pointClosure_unfold E model closure z).mp hz).elim Or.inr
    (fun child => .inl ((desc z).mpr ⟨hz, child⟩))

def ordinalImage : Formula 3 :=
  .ex ((Formula.mem 3 1).conj (edge 0 3 2))

private theorem realize_ordinalImage (f a i : M) :
    Realize E (Fin.snoc ![f, a] i) ordinalImage ↔ ∃ y, E y a ∧ EdgeSpec E f y i := by
  simp only [ordinalImage, Realize, realize_edge]
  rfl

def leastMember : Formula 3 :=
  (Formula.mem 2 1).conj (.ex ((edge 0 2 3).conj
    (.all ((Formula.mem 4 1).imp (.all ((edge 0 4 5).imp (Formula.mem 5 3).neg))))))

private theorem realize_leastMember (f a y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f] a) y) leastMember ↔
      E y a ∧ ∃ i, EdgeSpec E f y i ∧ ∀ z, E z a → ∀ j, EdgeSpec E f z j → ¬ E j i := by
  simp only [leastMember, Realize, realize_edge]
  rfl

private theorem realize_choiceOn_model {n : ℕ} (v : Fin n → M) (c a : Fin n) :
    Realize E v (choiceOn c a) ↔ Realize E v (functionOn c a) ∧
      ∀ x, E x (v a) → ∃ y, EdgeSpec E (v c) x y ∧ E y x := by
  simp [choiceOn, Realize, realize_functionOn, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

set_option maxHeartbeats 400000 in
/-- The ordering of the union of a family determines a first-order choice
function by Replacement of the uniquely specified least elements. -/
theorem realize_AC_of_all_sets_wellorderable (model : Models E ZF)
    (allSets : ∀ a, Realize E ![a] (wellorderable 0)) : Realize E Fin.elim0 AC := by
  change ∀ family : M,
    (∀ a : M, E a family → Realize E (Fin.snoc (Fin.snoc Fin.elim0 family) a) (nonempty 1)) →
    ∃ c : M, Realize E (Fin.snoc (Fin.snoc Fin.elim0 family) c) (choiceOn 1 0)
  intro family hFamily
  have nonempty (a : M) (ha : E a family) : ∃ y, E y a :=
    (realize_nonempty E _ 1).mp (hFamily a ha)
  obtain ⟨union, hUnion⟩ := exists_union E model family
  obtain ⟨bound, boundOrd, f, fi⟩ := (realize_wellorderable E ![union] 0).mp (allSets union)
  have inj := (realize_injection E ![f, union, bound] 0 1 2).mp fi
  have fm := (realize_mapsTo E ![f, union, bound] 0 1 2).mp inj.1
  have values := (realize_functionOn E ![f, union] 0 1).mp fm.1
  have inUnion {a y : M} (ha : E a family) (hy : E y a) : E y union :=
    (hUnion y).mpr ⟨a, ha, hy⟩
  have ordinalValue {a y j : M} (ha : E a family) (hy : E y a) (edgeY : EdgeSpec E f y j) :
      Realize E ![j] (ordinal 0) := ordinal_of_mem E model boundOrd (fm.2 y j (inUnion ha hy) edgeY)
  have unique (a : M) (ha : E a family) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f] a) y) leastMember := by
    obtain ⟨w, hw⟩ := nonempty a ha
    obtain ⟨j, hj, _⟩ := values.2 w (inUnion ha hw)
    obtain ⟨i, ⟨ordI, imageI, minimum⟩, _⟩ := existsUnique_leastOrdinal E model ordinalImage ![f, a]
      ⟨j, ordinalValue ha hw hj, (realize_ordinalImage E f a j).mpr ⟨w, hw, hj⟩⟩
    obtain ⟨y, hy, edgeY⟩ := (realize_ordinalImage E f a i).mp imageI
    refine ⟨y, (realize_leastMember E f a y).mpr ⟨hy, i, edgeY, fun z hz k edgeZ =>
      minimum k (ordinalValue ha hz edgeZ) ((realize_ordinalImage E f a k).mpr ⟨z, hz, edgeZ⟩)⟩, ?_⟩
    intro z hz
    obtain ⟨hz, k, edgeZ, minimalZ⟩ := (realize_leastMember E f a z).mp hz
    have ordK := ordinalValue ha hz edgeZ
    rcases ordinal_trichotomy E model ordK ordI with rfl | before | after
    · exact inj.2 z y k (inUnion ha hz) (inUnion ha hy) edgeZ edgeY
    · exact (minimum k ordK ((realize_ordinalImage E f a k).mpr ⟨z, hz, edgeZ⟩) before).elim
    · exact (minimalZ y hy i edgeY after).elim
  obtain ⟨choice, graph, edges⟩ := exists_functionGraph E model leastMember ![f] family unique
  refine ⟨choice, ?_⟩
  have norm : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) family) choice = ![family, choice] := by
    funext i
    fin_cases i <;> rfl
  rw [norm, realize_choiceOn_model]
  refine ⟨(realize_functionOn E ![family, choice] 1 0).mpr
    ((realize_functionOn E ![choice, family] 0 1).mp graph), fun a ha => ?_⟩
  obtain ⟨y, hy, _⟩ := unique a ha
  exact ⟨y, (realize_edge E ![choice, a, y] 0 1 2).mp ((edges a y).mpr ⟨ha, hy⟩),
    ((realize_leastMember E f a y).mp hy).1⟩

def ordinalPowersetWellOrdering : Sentence :=
  .all ((ordinal 0).imp (.all ((powerSetOf 0 1).imp (wellorderable 1))))

theorem realize_ordinalPowersetWellOrdering :
    Realize E Fin.elim0 ordinalPowersetWellOrdering ↔ OrdinalPowersetsWellOrderable E := by
  constructor
  · intro h a p ord power
    exact (realize_wellorderable E ![p] 0).mpr
      ((realize_wellorderable E (Fin.snoc (Fin.snoc Fin.elim0 a) p) 1).mp
        (h a ord p ((realize_powerSetOf E (Fin.snoc (Fin.snoc Fin.elim0 a) p) 0 1).mpr power)))
  · intro h a ord p power
    exact (realize_wellorderable E (Fin.snoc (Fin.snoc Fin.elim0 a) p) 1).mpr
      ((realize_wellorderable E ![p] 0).mp
        (h a p ord ((realize_powerSetOf E (Fin.snoc (Fin.snoc Fin.elim0 a) p) 0 1).mp power)))

theorem realize_ordinalPowersetWellOrdering_implies_AC (model : Models E ZF) :
    Realize E Fin.elim0 (ordinalPowersetWellOrdering.imp AC) := fun h =>
  realize_AC_of_all_sets_wellorderable E model
    (all_sets_wellorderable_of_ordinal_powersets E model ((realize_ordinalPowersetWellOrdering E).mp h))

/-- The pure-set conclusion of the fixed-field argument is a closed
first-order derivation from ZF. -/
theorem derives_ordinalPowersetWellOrdering_implies_AC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 (ordinalPowersetWellOrdering.imp AC)) := by
  classical
  let sentence := ordinalPowersetWellOrdering.imp AC
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_ordinalPowersetWellOrdering_implies_AC member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalPowersetWellOrdering

end

/- InternalEnumerationSelector · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Enumerating an internal set from a selector on partial enumerations

The first paragraph of Section 4 of Frederico Cançado's fixed-field bases
preprint uses a section assigning a fresh value to each injective partial
enumeration. Here the section is supplied as an internal graph. The
transfinite recursion and Hartogs termination are carried out inside an
arbitrary model of ZF.
-/

namespace OAI.PartitionConsistency.InternalEnumerationSelector

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets InternalHartogs
open InternalOrdinalRecursion InternalHartogsTermination

variable {M : Type*} (E : M → M → Prop)

/-- A proper partial enumeration is an injection with an unvisited target. -/
def Proper (target index history : M) : Prop :=
  Realize E ![history, index, target] (injection 0 1 2) ∧
    ∃ y, E y target ∧ ∀ j, E j index → ¬ EdgeSpec E history j y

def properFormula : Formula 5 :=
  (injection 4 3 0).conj
    (.ex ((Formula.mem 5 0).conj (.all ((Formula.mem 6 3).imp (edge 4 6 5).neg))))

theorem realize_properFormula (target marker selector index history : M) :
    Realize E ![target, marker, selector, index, history] properFormula ↔ Proper E target index history := by
  simp only [properFormula, Proper, Realize, realize_injection, realize_edge]
  rfl

/-- A selector is a functional graph choosing a fresh target for every
proper partial enumeration below the specified ordinal bound. -/
def Selector (target bound selector : M) : Prop :=
  ∀ index history, E index bound → Proper E target index history →
    (∃! y, EdgeSpec E selector history y) ∧
    ∀ y, EdgeSpec E selector history y →
      E y target ∧ ∀ j, E j index → ¬ EdgeSpec E history j y

def step : Formula 6 :=
  (((Formula.mem 3 1).conj (rename ![0, 1, 2, 3, 4] properFormula)).conj (edge 2 4 5)).disj
    (((Formula.mem 3 1).conj (rename ![0, 1, 2, 3, 4] properFormula)).neg.conj
      (Formula.equal 5 0))

private theorem realize_step (target bound selector index history value : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc ![target, bound, selector] index) history) value) step ↔
      ((E index bound ∧ Proper E target index history) ∧ EdgeSpec E selector history value) ∨
        (¬ (E index bound ∧ Proper E target index history) ∧ value = target) := by
  have env : Fin.snoc (Fin.snoc (Fin.snoc ![target, bound, selector] index) history) value ∘
      ![0, 1, 2, 3, 4] = ![target, bound, selector, index, history] := by
    funext i
    fin_cases i <;> rfl
  simp only [step, Realize, realize_rename, env, realize_properFormula, realize_edge]
  rfl

/-- The selector recurses until it has enumerated the entire target. -/
theorem wellorderable_of_selector (model : Models E ZF) {target bound selector : M}
    (hartogs : Realize E ![bound] (ordinal 0) ∧
      ∀ o, E o bound ↔ Realize E ![o] (ordinal 0) ∧ InternalCardinalMinima.Injects E o target)
    (selection : Selector E target bound selector) :
    Realize E ![target] (wellorderable 0) := by
  classical
  let params : Fin 3 → M := ![target, bound, selector]
  have total (i h : M) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc (Fin.snoc params i) h) y) step := by
    by_cases good : E i bound ∧ Proper E target i h
    · obtain ⟨y, chosen, single⟩ := (selection i h good.1 good.2).1
      refine ⟨y, (realize_step E target bound selector i h y).mpr (.inl ⟨good, chosen⟩), ?_⟩
      intro z hz
      rcases (realize_step E target bound selector i h z).mp hz with ⟨_, edge⟩ | ⟨bad, _⟩
      · exact single z edge
      · exact (bad good).elim
    · refine ⟨target, (realize_step E target bound selector i h target).mpr (.inr ⟨good, rfl⟩), ?_⟩
      intro z hz
      rcases (realize_step E target bound selector i h z).mp hz with ⟨valid, _⟩ | ⟨_, same⟩
      · exact (good valid).elim
      · exact same
  obtain ⟨graph, run⟩ := exists_ordinalRecursion E model step params total hartogs.1
  have markerOutside : ¬ E target target := mem_irrefl E model target
  have selected (i y : M) (hi : E i bound) (edge : EdgeSpec E graph i y) :
      ∃ h, History E graph i h ∧
        (((E i bound ∧ Proper E target i h) ∧ EdgeSpec E selector h y) ∨
          (¬ (E i bound ∧ Proper E target i h) ∧ y = target)) := by
    obtain ⟨h, history, output⟩ := run.2 i y hi edge
    exact ⟨h, history, (realize_step E target bound selector i h y).mp output⟩
  have values (i y : M) (hi : E i bound) (edge : EdgeSpec E graph i y) :
      E y target ∨ y = target := by
    obtain ⟨h, _, good | stop⟩ := selected i y hi edge
    · exact .inl ((selection i h hi good.1.2).2 y good.2).1
    · exact .inr stop.2
  have fresh (i j y : M) (hi : E i bound) (hj : E j bound) (before : E i j)
      (hy : E y target) (first : EdgeSpec E graph i y) (second : EdgeSpec E graph j y) : False := by
    obtain ⟨h, history, good | stop⟩ := selected j y hj second
    · have forbidden := (selection j h hj good.1.2).2 y good.2
      exact forbidden.2 i before ((history.2 i y).mpr ⟨before, first⟩)
    · exact markerOutside (stop.2 ▸ hy)
  apply wellorderable_of_hartogs_first_stop E model hartogs run.1 values
    (fun i j y hi hj before hy first second => fresh i j y hi hj before hy first second)
  intro i hi stop previous y hy
  obtain ⟨h, history, good | bad⟩ := selected i target hi stop
  · exact ((mem_irrefl E model target) ((selection i h hi good.1.2).2 target good.2).1).elim
  · have ordI := ordinal_of_mem E model hartogs.1 hi
    have valid : Realize E ![h, i, target] (injection 0 1 2) := by
      apply (realize_injection E ![h, i, target] 0 1 2).mpr
      refine ⟨(realize_mapsTo E ![h, i, target] 0 1 2).mpr ⟨history.1, ?_⟩, ?_⟩
      · intro j v hj edge
        exact previous j v hj ((history.2 j v).mp edge).2
      · intro j k v hj hk edgeJ edgeK
        have jBound := ordinal_transitive E hartogs.1 hi hj
        have kBound := ordinal_transitive E hartogs.1 hi hk
        have vTarget := previous j v hj ((history.2 j v).mp edgeJ).2
        rcases ordinal_trichotomy E model (ordinal_of_mem E model ordI hj)
          (ordinal_of_mem E model ordI hk) with same | before | after
        · exact same
        · exact (fresh j k v jBound kBound before vTarget ((history.2 j v).mp edgeJ).2
            ((history.2 k v).mp edgeK).2).elim
        · exact (fresh k j v kBound jBound after vTarget ((history.2 k v).mp edgeK).2
            ((history.2 j v).mp edgeJ).2).elim
    have noFresh : ¬ ∃ z, E z target ∧ ∀ j, E j i → ¬ EdgeSpec E h j z :=
      fun possible => bad.1 ⟨hi, valid, possible⟩
    by_contra noPrevious
    apply noFresh
    refine ⟨y, hy, fun j hj hjEdge => ?_⟩
    exact noPrevious ⟨j, hj, ((history.2 j y).mp hjEdge).2⟩

/-- First-order assertion that a graph selects a fresh value from each
proper partial enumeration indexed below the bound. -/
def selectorFor {n : ℕ} (target bound selector : Fin n) : Formula n :=
  let uniqueEdge : Formula 5 :=
    .ex ((edge 2 4 5).conj (.all ((edge 2 4 6).imp (Formula.equal 6 5))))
  let freshEdges : Formula 5 :=
    .all ((edge 2 4 5).imp ((Formula.mem 5 0).conj
      (.all ((Formula.mem 6 3).imp (edge 4 6 5).neg))))
  rename ![target, bound, selector]
    (.all (.all (((Formula.mem 3 1).conj properFormula).imp (uniqueEdge.conj freshEdges))) : Formula 3)

theorem realize_selectorFor {n : ℕ} (env : Fin n → M) (target bound selector : Fin n) :
    Realize E env (selectorFor target bound selector) ↔ Selector E (env target) (env bound) (env selector) := by
  simp [selectorFor, Selector, properFormula, Proper, Realize, realize_injection, realize_edge,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, ExistsUnique, and_imp]

/-- Every powerset of an ordinal has a Hartogs-indexed selector. -/
def ordinalPowersetSelectors : Sentence :=
  .all ((ordinal 0).imp (.all ((InternalPowerSets.powerSetOf 0 1).imp
    (.ex ((hartogsFor 1 2).conj (.ex (selectorFor 1 2 3)))))))

/-- Selectors for ordinal powersets imply the existing first-order
well-orderability hypothesis. -/
theorem realize_ordinalPowersetSelectors_implies_wellordering (model : Models E ZF) :
    Realize E Fin.elim0 (ordinalPowersetSelectors.imp
      InternalPowersetWellOrdering.ordinalPowersetWellOrdering) := by
  intro selectors a ord p power
  obtain ⟨bound, hartogs, selector, selected⟩ := selectors a ord p power
  have spec := (realize_hartogsFor E _ 1 2).mp hartogs
  have choose := (realize_selectorFor E _ 1 2 3).mp selected
  have ordered := wellorderable_of_selector E model spec choose
  exact (InternalEmbeddingOrdinals.realize_wellorderable E _ 1).mpr
    ((InternalEmbeddingOrdinals.realize_wellorderable E ![p] 0).mp ordered)

/-- In ZF, the selector principle for ordinal powersets entails Choice. -/
theorem realize_ordinalPowersetSelectors_implies_AC (model : Models E ZF) :
    Realize E Fin.elim0 (ordinalPowersetSelectors.imp AC) := fun h =>
  InternalPowersetWellOrdering.realize_ordinalPowersetWellOrdering_implies_AC E model
    (realize_ordinalPowersetSelectors_implies_wellordering E model h)

/-- A finite first-order ZF derivation of the selector-to-Choice implication. -/
theorem derives_ordinalPowersetSelectors_implies_AC :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 (ordinalPowersetSelectors.imp AC)) := by
  classical
  let sentence := ordinalPowersetSelectors.imp AC
  let T : Theory := insert sentence.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model sentence.neg (Set.mem_insert _ _) (realize_ordinalPowersetSelectors_implies_AC member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalEnumerationSelector

end

/- InternalPartialEnumeration · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal families of proper partial enumerations

Section 4 of Frederico Cançado's fixed-field bases preprint takes a section
of the map forgetting a fresh target value. Separation forms both the
partial-enumeration set and the set of pairs. Replacement constructs their
projection as an actual graph inside an arbitrary model of ZF.
-/

namespace OAI.PartitionConsistency.InternalPartialEnumeration

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets InternalSetOperations InternalPowerSets
open InternalWordInduction InternalEnumerationSelector InternalHartogs

variable {M : Type*} (E : M → M → Prop)

/-- The domain of an internal function is uniquely determined by its graph. -/
theorem graph_domain_unique (model : Models E ZF) {graph a b : M}
    (onA : Realize E ![graph, a] (functionOn 0 1))
    (onB : Realize E ![graph, b] (functionOn 0 1)) : a = b := by
  have aValues := ((realize_functionOn E ![graph, a] 0 1).mp onA).2
  have bValues := ((realize_functionOn E ![graph, b] 0 1).mp onB).2
  apply model_extensionality E model
  intro x
  constructor
  · intro hx
    obtain ⟨y, edge, _⟩ := aValues x hx
    exact edge_mem_domain E onB edge
  · intro hx
    obtain ⟨y, edge, _⟩ := bValues x hx
    exact edge_mem_domain E onA edge

def properHistory : Formula 3 :=
  .ex ((Formula.mem 3 1).conj (rename ![0, 1, 1, 3, 2] properFormula))

private theorem realize_properHistory (target bound history : M) :
    Realize E (Fin.snoc ![target, bound] history) properHistory ↔
      ∃ index, E index bound ∧ Proper E target index history := by
  have env (index : M) : Fin.snoc (Fin.snoc ![target, bound] history) index ∘
      ![0, 1, 1, 3, 2] = ![target, bound, bound, index, history] := by
    funext i
    fin_cases i <;> rfl
  simp only [properHistory, Realize, realize_rename, env, realize_properFormula]
  rfl

/-- All proper partial enumerations indexed below the bound form an internal set. -/
theorem exists_properHistories (model : Models E ZF) {target bound : M}
    (ord : Realize E ![bound] (ordinal 0)) :
    ∃ histories, ∀ history, E history histories ↔
      ∃ index, E index bound ∧ Proper E target index history := by
  obtain ⟨product, hProduct⟩ := exists_cartesian E model bound target
  obtain ⟨power, hPower⟩ := exists_powerSet E model product
  obtain ⟨histories, hHistories⟩ := (realize_separation E properHistory).mp
    (model _ (IsZFAxiom.separation properHistory)) ![target, bound] power
  refine ⟨histories, fun history => (hHistories history).trans ?_⟩
  rw [realize_properHistory]
  constructor
  · exact And.right
  · rintro ⟨index, hi, proper⟩
    refine ⟨(hPower history).mpr ?_, index, hi, proper⟩
    intro pair pairIn
    have inj := (realize_injection E ![history, index, target] 0 1 2).mp proper.1
    have maps := (realize_mapsTo E ![history, index, target] 0 1 2).mp inj.1
    obtain ⟨j, hj, y, pairSpec⟩ := ((realize_functionOn E ![history, index] 0 1).mp maps.1).1 pair pairIn
    have jy : EdgeSpec E history j y := ⟨pair, pairIn, pairSpec⟩
    exact ((realize_cartesian E ![product, bound, target] 0 1 2).mp hProduct pair).mpr
      ⟨j, y, ordinal_transitive E ord hi hj, maps.2 j y hj jy, pairSpec⟩

/-- A value is eligible when it is outside the range of a proper partial
enumeration of the target. -/
def Eligible (target bound history value : M) : Prop :=
  ∃ index, E index bound ∧ Proper E target index history ∧ E value target ∧
    ∀ j, E j index → ¬ EdgeSpec E history j value

def eligibleFormula : Formula 4 :=
  .ex ((Formula.mem 4 1).conj ((rename ![0, 1, 1, 4, 2] properFormula).conj
    ((Formula.mem 3 0).conj (.all ((Formula.mem 5 4).imp (edge 2 5 3).neg)))))

private theorem realize_eligibleFormula (target bound history value : M) :
    Realize E (Fin.snoc (Fin.snoc ![target, bound] history) value) eligibleFormula ↔
      Eligible E target bound history value := by
  have env (index : M) : Fin.snoc (Fin.snoc (Fin.snoc ![target, bound] history) value) index ∘
      ![0, 1, 1, 4, 2] = ![target, bound, bound, index, history] := by
    funext i
    fin_cases i <;> rfl
  simp only [eligibleFormula, Eligible, Realize, realize_rename, env, realize_properFormula, realize_edge]
  rfl

def eligiblePair : Formula 3 :=
  .ex (.ex ((orderedPair 2 3 4).conj (rename ![0, 1, 3, 4] eligibleFormula)))

private theorem realize_eligiblePair (target bound pair : M) :
    Realize E (Fin.snoc ![target, bound] pair) eligiblePair ↔
      ∃ history value, OrderedPairSpec E pair history value ∧ Eligible E target bound history value := by
  have env (history value : M) :
      Fin.snoc (Fin.snoc (Fin.snoc ![target, bound] pair) history) value ∘
        ![0, 1, 3, 4] = Fin.snoc (Fin.snoc ![target, bound] history) value := by
    funext i
    fin_cases i <;> rfl
  simp only [eligiblePair, Realize, realize_orderedPair, realize_rename, env, realize_eligibleFormula]
  rfl

/-- The set of pairs of partial enumerations and fresh values has exactly
the bounded eligible members. -/
theorem exists_eligiblePairs (model : Models E ZF) {target bound histories : M}
    (historiesSpec : ∀ history, E history histories ↔
      ∃ index, E index bound ∧ Proper E target index history) :
    ∃ pairs, ∀ pair, E pair pairs ↔
      ∃ history value, E history histories ∧ E value target ∧
        OrderedPairSpec E pair history value ∧ Eligible E target bound history value := by
  obtain ⟨product, hProduct⟩ := exists_cartesian E model histories target
  obtain ⟨pairs, hPairs⟩ := (realize_separation E eligiblePair).mp
    (model _ (IsZFAxiom.separation eligiblePair)) ![target, bound] product
  refine ⟨pairs, fun pair => (hPairs pair).trans ?_⟩
  rw [realize_eligiblePair]
  constructor
  · rintro ⟨_, history, value, pairSpec, eligible⟩
    obtain ⟨index, inBound, proper, inTarget, fresh⟩ := eligible
    exact ⟨history, value, (historiesSpec history).mpr ⟨index, inBound, proper⟩,
      inTarget, pairSpec, index, inBound, proper, inTarget, fresh⟩
  · rintro ⟨history, value, inHistories, inTarget, pairSpec, eligible⟩
    exact ⟨((realize_cartesian E ![product, histories, target] 0 1 2).mp hProduct pair).mpr
      ⟨history, value, inHistories, inTarget, pairSpec⟩, history, value, pairSpec, eligible⟩

def firstCoordinate : Formula 2 := .ex (orderedPair 0 1 2)

private theorem realize_firstCoordinate (pair history : M) :
    Realize E (Fin.snoc (Fin.snoc Fin.elim0 pair) history) firstCoordinate ↔
      ∃ value, OrderedPairSpec E pair history value := by
  simp only [firstCoordinate, Realize, realize_orderedPair]
  rfl

/-- Forgetting the fresh value is an internal surjection onto the family of
proper partial enumerations. -/
theorem exists_forgetSurjection (model : Models E ZF) {target bound histories pairs : M}
    (historiesSpec : ∀ history, E history histories ↔
      ∃ index, E index bound ∧ Proper E target index history)
    (pairsSpec : ∀ pair, E pair pairs ↔
      ∃ history value, E history histories ∧ E value target ∧
        OrderedPairSpec E pair history value ∧ Eligible E target bound history value) :
    ∃ projection, Realize E ![projection, pairs, histories] (surjection 0 1 2) ∧
      ∀ pair history, EdgeSpec E projection pair history ↔
        E pair pairs ∧ ∃ value, OrderedPairSpec E pair history value := by
  have total (pair : M) (inPairs : E pair pairs) :
      ∃! history, Realize E (Fin.snoc (Fin.snoc Fin.elim0 pair) history) firstCoordinate := by
    obtain ⟨history, value, _, _, pairSpec, _⟩ := (pairsSpec pair).mp inPairs
    refine ⟨history, (realize_firstCoordinate E pair history).mpr ⟨value, pairSpec⟩, ?_⟩
    rintro other h
    obtain ⟨otherValue, otherPair⟩ := (realize_firstCoordinate E pair other).mp h
    exact (orderedPair_injective E otherPair pairSpec).1
  obtain ⟨projection, graph, edges⟩ := exists_functionGraph E model firstCoordinate Fin.elim0 pairs total
  have spec (pair history : M) : EdgeSpec E projection pair history ↔
      E pair pairs ∧ ∃ value, OrderedPairSpec E pair history value :=
    ((realize_edge E ![projection, pair, history] 0 1 2).symm.trans (edges pair history)).trans
      (and_congr_right fun _ => realize_firstCoordinate E pair history)
  refine ⟨projection, (realize_surjection E ![projection, pairs, histories] 0 1 2).mpr ⟨?_, ?_⟩, spec⟩
  · refine (realize_mapsTo E ![projection, pairs, histories] 0 1 2).mpr ⟨graph, fun pair history _ h => ?_⟩
    obtain ⟨inPairs, value, pairSpec⟩ := (spec pair history).mp h
    obtain ⟨h', value', inH, _, pairSpec', _⟩ := (pairsSpec pair).mp inPairs
    have eq := (orderedPair_injective E pairSpec pairSpec').1
    exact eq.symm ▸ inH
  · intro history inH
    obtain ⟨index, inBound, proper⟩ := (historiesSpec history).mp inH
    obtain ⟨value, inTarget, fresh⟩ := proper.2
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model history value
    have eligible : Eligible E target bound history value := ⟨index, inBound, proper, inTarget, fresh⟩
    have inPairs := (pairsSpec pair).mpr ⟨history, value, inH, inTarget, pairSpec, eligible⟩
    exact ⟨pair, inPairs, (spec pair history).mpr ⟨inPairs, value, pairSpec⟩⟩

def chosenSecond : Formula 3 :=
  .ex ((edge 0 1 3).conj (orderedPair 3 1 2))

private theorem realize_chosenSecond (sectionGraph history value : M) :
    Realize E (Fin.snoc (Fin.snoc ![sectionGraph] history) value) chosenSecond ↔
      ∃ pair, EdgeSpec E sectionGraph history pair ∧ OrderedPairSpec E pair history value := by
  simp only [chosenSecond, Realize, realize_edge, realize_orderedPair]
  rfl

/-- A section of the forgetful surjection produces the selector used by the
ordinal recursion. No simultaneous external choice is used. -/
theorem exists_selector_of_section (model : Models E ZF) {target bound histories pairs projection sectionGraph : M}
    (historiesSpec : ∀ history, E history histories ↔
      ∃ index, E index bound ∧ Proper E target index history)
    (pairsSpec : ∀ pair, E pair pairs ↔
      ∃ history value, E history histories ∧ E value target ∧
        OrderedPairSpec E pair history value ∧ Eligible E target bound history value)
    (projectionSpec : ∀ pair history, EdgeSpec E projection pair history ↔
      E pair pairs ∧ ∃ value, OrderedPairSpec E pair history value)
    (sectionMap : Realize E ![sectionGraph, histories, pairs] (mapsTo 0 1 2))
    (rightInverse : ∀ history pair, E history histories → EdgeSpec E sectionGraph history pair →
      EdgeSpec E projection pair history) :
    ∃ selector, Selector E target bound selector := by
  have sectionMaps := (realize_mapsTo E ![sectionGraph, histories, pairs] 0 1 2).mp sectionMap
  have sectionValues := ((realize_functionOn E ![sectionGraph, histories] 0 1).mp sectionMaps.1).2
  have total (history : M) (inHistories : E history histories) :
      ∃! value, Realize E (Fin.snoc (Fin.snoc ![sectionGraph] history) value) chosenSecond := by
    obtain ⟨pair, edge, onlyPair⟩ := sectionValues history inHistories
    obtain ⟨_, value, pairSpec⟩ := (projectionSpec pair history).mp (rightInverse history pair inHistories edge)
    refine ⟨value, (realize_chosenSecond E sectionGraph history value).mpr ⟨pair, edge, pairSpec⟩, ?_⟩
    intro other h
    obtain ⟨otherPair, otherEdge, otherSpec⟩ := (realize_chosenSecond E sectionGraph history other).mp h
    have same := onlyPair otherPair otherEdge
    subst otherPair
    exact (orderedPair_injective E otherSpec pairSpec).2
  obtain ⟨selector, graph, edges⟩ := exists_functionGraph E model chosenSecond ![sectionGraph] histories total
  have spec (history value : M) : EdgeSpec E selector history value ↔
      E history histories ∧ ∃ pair, EdgeSpec E sectionGraph history pair ∧ OrderedPairSpec E pair history value :=
    ((realize_edge E ![selector, history, value] 0 1 2).symm.trans (edges history value)).trans
      (and_congr_right fun _ => realize_chosenSecond E sectionGraph history value)
  refine ⟨selector, fun index history inBound proper => ?_⟩
  have inHistories := (historiesSpec history).mpr ⟨index, inBound, proper⟩
  constructor
  · exact ((realize_functionOn E ![selector, histories] 0 1).mp graph).2 history inHistories
  · intro value edge
    obtain ⟨_, pair, sectionEdge, pairSpec⟩ := (spec history value).mp edge
    have pairIn := sectionMaps.2 history pair inHistories sectionEdge
    obtain ⟨h', value', _, _, pairSpec', index', bound', proper', target', fresh'⟩ :=
      (pairsSpec pair).mp pairIn
    obtain ⟨sameHistory, sameValue⟩ := orderedPair_injective E pairSpec' pairSpec
    subst h'
    subst value'
    have onIndex := ((realize_mapsTo E ![history, index, target] 0 1 2).mp
      ((realize_injection E ![history, index, target] 0 1 2).mp proper.1).1).1
    have onIndex' := ((realize_mapsTo E ![history, index', target] 0 1 2).mp
      ((realize_injection E ![history, index', target] 0 1 2).mp proper'.1).1).1
    have sameIndex := graph_domain_unique E model onIndex' onIndex
    change index' = index at sameIndex
    subst index'
    exact ⟨target', fresh'⟩

/-- If the canonical map forgetting the fresh point has an internal section,
then the target is well-orderable. -/
theorem wellorderable_of_forgetSection (model : Models E ZF) (target : M)
    (sectionExists : ∀ bound histories pairs projection,
      Realize E ![bound] (ordinal 0) →
      (∀ history, E history histories ↔ ∃ index, E index bound ∧ Proper E target index history) →
      (∀ pair, E pair pairs ↔ ∃ history value, E history histories ∧ E value target ∧
        OrderedPairSpec E pair history value ∧ Eligible E target bound history value) →
      Realize E ![projection, pairs, histories] (surjection 0 1 2) →
      (∀ pair history, EdgeSpec E projection pair history ↔
        E pair pairs ∧ ∃ value, OrderedPairSpec E pair history value) →
      ∃ sectionGraph, Realize E ![sectionGraph, histories, pairs] (mapsTo 0 1 2) ∧
        ∀ history pair, E history histories → EdgeSpec E sectionGraph history pair →
          EdgeSpec E projection pair history) :
    Realize E ![target] (wellorderable 0) := by
  obtain ⟨bound, hartogs, _⟩ := existsUnique_hartogs E model target
  obtain ⟨histories, historiesSpec⟩ := exists_properHistories E model hartogs.1
  obtain ⟨pairs, pairsSpec⟩ := exists_eligiblePairs E model historiesSpec
  obtain ⟨projection, surjection, projectionSpec⟩ := exists_forgetSurjection E model historiesSpec pairsSpec
  obtain ⟨sectionGraph, sectionMap, inverse⟩ :=
    sectionExists bound histories pairs projection hartogs.1 historiesSpec pairsSpec surjection projectionSpec
  obtain ⟨selector, selects⟩ :=
    exists_selector_of_section E model historiesSpec pairsSpec projectionSpec sectionMap inverse
  exact wellorderable_of_selector E model hartogs selects

end OAI.PartitionConsistency.InternalPartialEnumeration

end

/- InternalEnumerationCoding · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Coding partial enumerations by subsets of a well-order

This formalizes the coding in Section 4 of Frederico Cançado's fixed-field
bases preprint. The first column records the ordinal length, the middle
columns record the previously enumerated subsets, and the final row records
the fresh subset. The two boundary points are the ordinals themselves.
-/

namespace OAI.PartitionConsistency.InternalEnumerationCoding

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets InternalSetOperations InternalPowerSets
open InternalWordInduction InternalWordOperations InternalHartogs InternalLeastCodes
open InternalEnumerationSelector InternalPartialEnumeration

variable {M : Type*} (E : M → M → Prop)

def codeElement : Formula 6 :=
  .ex (.ex ((orderedPair 5 6 7).conj
    (((Formula.mem 6 2).conj (Formula.equal 7 4)).disj
      ((Formula.ex ((edge 0 6 8).conj (Formula.mem 7 8))).disj
        ((Formula.equal 6 3).conj (Formula.mem 7 1))))))

private theorem realize_codeElement (history value index bound kappa element : M) :
    Realize E (Fin.snoc ![history, value, index, bound, kappa] element) codeElement ↔
      ∃ j z, OrderedPairSpec E element j z ∧
        ((E j index ∧ z = kappa) ∨ (∃ v, EdgeSpec E history j v ∧ E z v) ∨
          (j = bound ∧ E z value)) := by
  simp only [codeElement, Realize, realize_orderedPair, realize_edge]
  rfl

/-- The code is the subset of the specified rectangular column space
selected by the three disjoint cases. -/
def CodeSpec (history value index bound kappa columns code : M) : Prop :=
  ∀ element, E element code ↔ E element columns ∧
    ∃ j z, OrderedPairSpec E element j z ∧
      ((E j index ∧ z = kappa) ∨ (∃ v, EdgeSpec E history j v ∧ E z v) ∨
        (j = bound ∧ E z value))

/-- Separation constructs the unique code for any supplied data. -/
theorem existsUnique_code (model : Models E ZF) (history value index bound kappa columns : M) :
    ∃! code, CodeSpec E history value index bound kappa columns code := by
  obtain ⟨code, codeMem⟩ := (realize_separation E codeElement).mp
    (model _ (IsZFAxiom.separation codeElement)) ![history, value, index, bound, kappa] columns
  have spec : CodeSpec E history value index bound kappa columns code := fun p =>
    (codeMem p).trans (and_congr_right fun _ => realize_codeElement E history value index bound kappa p)
  exact ⟨code, spec, fun other h => model_extensionality E model fun p => (h p).trans (spec p).symm⟩

private theorem present_at (_model : Models E ZF) {history value index bound kappa columns code : M}
    (codeSpec : CodeSpec E history value index bound kappa columns code)
    {j z : M} (inColumns : ∃ p, E p columns ∧ OrderedPairSpec E p j z) :
    ∃ p, OrderedPairSpec E p j z ∧
      (E p code ↔ (E j index ∧ z = kappa) ∨ (∃ v, EdgeSpec E history j v ∧ E z v) ∨
        (j = bound ∧ E z value)) := by
  obtain ⟨p, hp, pair⟩ := inColumns
  refine ⟨p, pair, (codeSpec p).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, x, y, another, body⟩
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E another pair
    exact body
  · intro body
    exact ⟨hp, j, z, pair, body⟩

/-- A code records the domain ordinal in its boundary column. -/
theorem code_domain_column (model : Models E ZF) {history value index bound kappa columns code : M}
    (_ordBound : Realize E ![bound] (ordinal 0))
    (_inBound : E index bound)
    (historyMap : Realize E ![history, index] (functionOn 0 1))
    (valuesSubset : ∀ j v, E j index → EdgeSpec E history j v → ∀ z, E z v → E z kappa)
    (codeSpec : CodeSpec E history value index bound kappa columns code)
    {j : M} (jBound : E j bound)
    (inColumns : ∃ p, E p columns ∧ OrderedPairSpec E p j kappa) :
    ∃ p, OrderedPairSpec E p j kappa ∧ (E p code ↔ E j index) := by
  obtain ⟨p, pair, spec⟩ := present_at E model codeSpec inColumns
  refine ⟨p, pair, spec.trans ⟨?_, fun hj => .inl ⟨hj, rfl⟩⟩⟩
  rintro (first | ⟨v, edge, kv⟩ | last)
  · exact first.1
  · have hj := edge_mem_domain E historyMap edge
    exact (mem_irrefl E model kappa (valuesSubset j v hj edge kappa kv)).elim
  · exact (mem_irrefl E model bound (last.1 ▸ jBound)).elim

/-- A code records the distinguished subset in its boundary row. -/
theorem code_value_row (model : Models E ZF) {history value index bound kappa columns code : M}
    (ordBound : Realize E ![bound] (ordinal 0))
    (inBound : E index bound)
    (historyMap : Realize E ![history, index] (functionOn 0 1))
    (codeSpec : CodeSpec E history value index bound kappa columns code)
    {z : M} (_zKappa : E z kappa)
    (inColumns : ∃ p, E p columns ∧ OrderedPairSpec E p bound z) :
    ∃ p, OrderedPairSpec E p bound z ∧ (E p code ↔ E z value) := by
  obtain ⟨p, pair, spec⟩ := present_at E model codeSpec inColumns
  have notBoundIndex : ¬ E bound index :=
    fun h => mem_irrefl E model bound (ordinal_transitive E ordBound inBound h)
  refine ⟨p, pair, spec.trans ⟨?_, fun hz => .inr (.inr ⟨rfl, hz⟩)⟩⟩
  rintro (first | ⟨v, edge, _⟩ | last)
  · exact (notBoundIndex first.1).elim
  · exact (notBoundIndex (edge_mem_domain E historyMap edge)).elim
  · exact last.2

/-- The interior columns record the membership of each earlier value. -/
theorem code_history_column (model : Models E ZF) {history value index bound kappa columns code : M}
    (ordBound : Realize E ![bound] (ordinal 0))
    (inBound : E index bound)
    (codeSpec : CodeSpec E history value index bound kappa columns code)
    {j z : M} (jIndex : E j index) (zKappa : E z kappa)
    (inColumns : ∃ p, E p columns ∧ OrderedPairSpec E p j z) :
    ∃ p, OrderedPairSpec E p j z ∧
      (E p code ↔ ∃ v, EdgeSpec E history j v ∧ E z v) := by
  obtain ⟨p, pair, spec⟩ := present_at E model codeSpec inColumns
  have jBound := ordinal_transitive E ordBound inBound jIndex
  refine ⟨p, pair, spec.trans ⟨?_, fun h => .inr (.inl h)⟩⟩
  rintro (first | second | last)
  · exact (mem_irrefl E model kappa (first.2 ▸ zKappa)).elim
  · exact second
  · exact (mem_irrefl E model bound (last.1 ▸ jBound)).elim

/-- The code determines the length, the function graph, and the fresh value.
The rectangular space is the product of the two successor ordinals. -/
theorem code_separates (model : Models E ZF)
    {target bound kappa boundNext kappaNext columns code i j f g x y : M}
    (ordBound : Realize E ![bound] (ordinal 0))
    (inI : E i bound) (inJ : E j bound)
    (nextBound : SuccessorSpec E boundNext bound) (nextKappa : SuccessorSpec E kappaNext kappa)
    (cart : Realize E ![columns, boundNext, kappaNext] (cartesian 0 1 2))
    (power : PowerSetSpec E kappa target)
    (fInj : Realize E ![f, i, target] (injection 0 1 2))
    (gInj : Realize E ![g, j, target] (injection 0 1 2))
    (xTarget : E x target) (yTarget : E y target)
    (first : CodeSpec E f x i bound kappa columns code)
    (second : CodeSpec E g y j bound kappa columns code) :
    i = j ∧ f = g ∧ x = y := by
  have fMap := (realize_mapsTo E ![f, i, target] 0 1 2).mp
    ((realize_injection E ![f, i, target] 0 1 2).mp fInj).1
  have gMap := (realize_mapsTo E ![g, j, target] 0 1 2).mp
    ((realize_injection E ![g, j, target] 0 1 2).mp gInj).1
  have col (a b : M) (ha : E a bound ∨ a = bound) (hb : E b kappa ∨ b = kappa) :
      ∃ p, E p columns ∧ OrderedPairSpec E p a b := by
    obtain ⟨p, pair⟩ := orderedPair_exists E model a b
    exact ⟨p, ((realize_cartesian E ![columns, boundNext, kappaNext] 0 1 2).mp cart p).mpr
      ⟨a, b, (nextBound a).mpr ha, (nextKappa b).mpr hb, pair⟩, pair⟩
  have fSubset (a v : M) (ha : E a i) (edge : EdgeSpec E f a v) :
      ∀ z, E z v → E z kappa := (power v).mp (fMap.2 a v ha edge)
  have gSubset (a v : M) (ha : E a j) (edge : EdgeSpec E g a v) :
      ∀ z, E z v → E z kappa := (power v).mp (gMap.2 a v ha edge)
  have domainEq : i = j := by
    apply model_extensionality E model
    intro a
    constructor
    · intro ha
      have aBound := ordinal_transitive E ordBound inI ha
      obtain ⟨p, pair, firstColumn⟩ := code_domain_column E model ordBound inI fMap.1 fSubset first aBound
        (col a kappa (.inl aBound) (.inr rfl))
      obtain ⟨q, pair', secondColumn⟩ := code_domain_column E model ordBound inJ gMap.1 gSubset second aBound
        (col a kappa (.inl aBound) (.inr rfl))
      have pq := orderedPair_unique E model pair pair'
      subst q
      exact secondColumn.mp (firstColumn.mpr ha)
    · intro ha
      have aBound := ordinal_transitive E ordBound inJ ha
      obtain ⟨p, pair, firstColumn⟩ := code_domain_column E model ordBound inI fMap.1 fSubset first aBound
        (col a kappa (.inl aBound) (.inr rfl))
      obtain ⟨q, pair', secondColumn⟩ := code_domain_column E model ordBound inJ gMap.1 gSubset second aBound
        (col a kappa (.inl aBound) (.inr rfl))
      have pq := orderedPair_unique E model pair pair'
      subst q
      exact firstColumn.mp (secondColumn.mpr ha)
  subst j
  have valueEq : x = y := by
    apply model_extensionality E model
    intro z
    by_cases hz : E z kappa
    · obtain ⟨p, pair, firstRow⟩ := code_value_row E model ordBound inI fMap.1 first hz
        (col bound z (.inr rfl) (.inl hz))
      obtain ⟨q, pair', secondRow⟩ := code_value_row E model ordBound inI gMap.1 second hz
        (col bound z (.inr rfl) (.inl hz))
      have pq := orderedPair_unique E model pair pair'
      subst q
      exact firstRow.symm.trans secondRow
    · exact ⟨fun h => (hz ((power x).mp xTarget z h)).elim,
        fun h => (hz ((power y).mp yTarget z h)).elim⟩
  have graphEq : f = g := by
    apply functionGraph_ext E model fMap.1 gMap.1
    intro a v
    by_cases ha : E a i
    · obtain ⟨fValue, fEdge, fUnique⟩ := ((realize_functionOn E ![f, i] 0 1).mp fMap.1).2 a ha
      obtain ⟨gValue, gEdge, gUnique⟩ := ((realize_functionOn E ![g, i] 0 1).mp gMap.1).2 a ha
      have same : fValue = gValue := by
        apply model_extensionality E model
        intro z
        by_cases hz : E z kappa
        · have aBound := ordinal_transitive E ordBound inI ha
          obtain ⟨p, pair, firstCol⟩ := code_history_column E model ordBound inI first ha hz
            (col a z (.inl aBound) (.inl hz))
          obtain ⟨q, pair', secondCol⟩ := code_history_column E model ordBound inI second ha hz
            (col a z (.inl aBound) (.inl hz))
          have pq := orderedPair_unique E model pair pair'
          subst q
          have fRead : (∃ u, EdgeSpec E f a u ∧ E z u) ↔ E z fValue := by
            constructor
            · rintro ⟨u, edge, member⟩
              exact (fUnique u edge) ▸ member
            · exact fun member => ⟨fValue, fEdge, member⟩
          have gRead : (∃ u, EdgeSpec E g a u ∧ E z u) ↔ E z gValue := by
            constructor
            · rintro ⟨u, edge, member⟩
              exact (gUnique u edge) ▸ member
            · exact fun member => ⟨gValue, gEdge, member⟩
          exact fRead.symm.trans (firstCol.symm.trans (secondCol.trans gRead))
        · exact ⟨fun member => (hz (fSubset a fValue ha fEdge z member)).elim,
            fun member => (hz (gSubset a gValue ha gEdge z member)).elim⟩
      constructor
      · intro edge
        have eq := fUnique v edge
        exact eq.symm ▸ same ▸ gEdge
      · intro edge
        have eq := gUnique v edge
        exact eq.symm ▸ same.symm ▸ fEdge
    · exact ⟨fun edge => (ha (edge_mem_domain E fMap.1 edge)).elim,
        fun edge => (ha (edge_mem_domain E gMap.1 edge)).elim⟩
  exact ⟨rfl, graphEq, valueEq⟩

def codeFor : Formula 7 :=
  .all ((Formula.mem 7 6).iff ((Formula.mem 7 5).conj (rename ![0, 1, 2, 3, 4, 7] codeElement)))

private theorem realize_codeFor (history value index bound kappa columns code : M) :
    Realize E ![history, value, index, bound, kappa, columns, code] codeFor ↔
      CodeSpec E history value index bound kappa columns code := by
  have env (element : M) :
      Fin.snoc ![history, value, index, bound, kappa, columns, code] element ∘
        ![0, 1, 2, 3, 4, 7] = Fin.snoc ![history, value, index, bound, kappa] element := by
    funext j
    fin_cases j <;> rfl
  simp only [codeFor, CodeSpec, Realize, realize_rename, env, realize_codeElement]
  exact forall_congr' fun _ => iff_def.symm

def pairCode : Formula 6 :=
  .ex (.ex (.ex ((orderedPair 4 6 7).conj ((Formula.mem 8 1).conj
    ((rename ![0, 1, 1, 8, 6] properFormula).conj ((Formula.mem 7 0).conj
      (rename ![6, 7, 8, 1, 2, 3, 5] codeFor)))))))

private theorem realize_pairCode (target bound kappa columns pair code : M) :
    Realize E (Fin.snoc (Fin.snoc ![target, bound, kappa, columns] pair) code) pairCode ↔
      ∃ history value index, OrderedPairSpec E pair history value ∧ E index bound ∧
        Proper E target index history ∧ E value target ∧
        CodeSpec E history value index bound kappa columns code := by
  have properEnv (history value index : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![target, bound, kappa, columns] pair) code) history) value) index ∘
          ![0, 1, 1, 8, 6] = ![target, bound, bound, index, history] := by
    funext j
    fin_cases j <;> rfl
  have codeEnv (history value index : M) :
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        ![target, bound, kappa, columns] pair) code) history) value) index ∘
          ![6, 7, 8, 1, 2, 3, 5] = ![history, value, index, bound, kappa, columns, code] := by
    funext j
    fin_cases j <;> rfl
  simp only [pairCode, Realize, realize_orderedPair, realize_rename, properEnv, codeEnv,
    realize_properFormula, realize_codeFor]
  rfl

/-- Pairs of proper partial enumerations and fresh subsets embed in the
powerset of an ordinal. -/
theorem exists_ordinalPowersetCoding (model : Models E ZF) {target bound kappa histories pairs : M}
    (ordBound : Realize E ![bound] (ordinal 0)) (ordKappa : Realize E ![kappa] (ordinal 0))
    (powerTarget : PowerSetSpec E kappa target)
    (pairsSpec : ∀ pair, E pair pairs ↔
      ∃ history value, E history histories ∧ E value target ∧
        OrderedPairSpec E pair history value ∧ Eligible E target bound history value) :
    ∃ o power graph, Realize E ![o] (ordinal 0) ∧ PowerSetSpec E o power ∧
      Realize E ![graph, pairs, power] (injection 0 1 2) := by
  obtain ⟨boundNext, nextBound⟩ := exists_adjoin E model bound bound
  obtain ⟨kappaNext, nextKappa⟩ := exists_adjoin E model kappa kappa
  obtain ⟨columns, cart⟩ := exists_cartesian E model boundNext kappaNext
  obtain ⟨codes, codesPower⟩ := exists_powerSet E model columns
  have unique (pair : M) (inPairs : E pair pairs) :
      ∃! code, Realize E (Fin.snoc (Fin.snoc ![target, bound, kappa, columns] pair) code) pairCode := by
    obtain ⟨history, value, _, inTarget, pairSpec, index, hi, proper, _, _⟩ := (pairsSpec pair).mp inPairs
    obtain ⟨code, codeSpec, _⟩ := existsUnique_code E model history value index bound kappa columns
    refine ⟨code, (realize_pairCode E target bound kappa columns pair code).mpr
      ⟨history, value, index, pairSpec, hi, proper, inTarget, codeSpec⟩, ?_⟩
    intro other h
    obtain ⟨otherHistory, otherValue, otherIndex, otherPair, _, otherProper, _, otherCode⟩ :=
      (realize_pairCode E target bound kappa columns pair other).mp h
    obtain ⟨histEq, valueEq⟩ := orderedPair_injective E otherPair pairSpec
    subst otherHistory
    subst otherValue
    have onFirst := ((realize_mapsTo E ![history, index, target] 0 1 2).mp
      ((realize_injection E ![history, index, target] 0 1 2).mp proper.1).1).1
    have onOther := ((realize_mapsTo E ![history, otherIndex, target] 0 1 2).mp
      ((realize_injection E ![history, otherIndex, target] 0 1 2).mp otherProper.1).1).1
    have indexEq := graph_domain_unique E model onOther onFirst
    change otherIndex = index at indexEq
    subst otherIndex
    exact model_extensionality E model fun p => (otherCode p).trans (codeSpec p).symm
  obtain ⟨coded, graphOn, graphEdges⟩ :=
    exists_functionGraph E model pairCode ![target, bound, kappa, columns] pairs unique
  have edges (pair code : M) : EdgeSpec E coded pair code ↔ E pair pairs ∧
      ∃ history value index, OrderedPairSpec E pair history value ∧ E index bound ∧
        Proper E target index history ∧ E value target ∧
        CodeSpec E history value index bound kappa columns code :=
    ((realize_edge E ![coded, pair, code] 0 1 2).symm.trans (graphEdges pair code)).trans
      (and_congr_right fun _ => realize_pairCode E target bound kappa columns pair code)
  have injectsCodes : Realize E ![coded, pairs, codes] (injection 0 1 2) := by
    refine (realize_injection E ![coded, pairs, codes] 0 1 2).mpr ⟨?_, ?_⟩
    · refine (realize_mapsTo E ![coded, pairs, codes] 0 1 2).mpr ⟨graphOn, fun pair code _ edge => ?_⟩
      obtain ⟨_, history, value, index, _, _, _, _, spec⟩ := (edges pair code).mp edge
      exact (codesPower code).mpr fun element member => ((spec element).mp member).1
    · intro firstPair secondPair code _ _ firstEdge secondEdge
      obtain ⟨_, f, x, i, firstPairSpec, hi, firstProper, hx, firstCode⟩ := (edges firstPair code).mp firstEdge
      obtain ⟨_, g, y, j, secondPairSpec, hj, secondProper, hy, secondCode⟩ := (edges secondPair code).mp secondEdge
      obtain ⟨_, sameGraph, sameValue⟩ := code_separates E model ordBound hi hj nextBound nextKappa
        cart powerTarget firstProper.1 secondProper.1 hx hy firstCode secondCode
      subst g
      subst y
      exact orderedPair_unique E model firstPairSpec secondPairSpec
  have columnWO := wellorderable_ordinalProduct E model
    (ordinal_successor E model ordBound nextBound) (ordinal_successor E model ordKappa nextKappa) cart
  obtain ⟨ordinal, fromColumns, ord, fromInj, _⟩ := exists_ordinalBijection_of_wellorderable E model columnWO
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model ordinal
  obtain ⟨lift, liftInj, _⟩ := powerSet_imageInjection E model codesPower powerSpec fromInj
  obtain ⟨graph, graphInj⟩ := exists_composition_injection E model injectsCodes liftInj
  exact ⟨ordinal, power, graph, ord, powerSpec, graphInj⟩

end OAI.PartitionConsistency.InternalEnumerationCoding

end

/- InternalIndexedBijection · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Assembling disjoint internal copies of one set

An internal family of injections with disjoint images and a common domain
gives a single internal bijection from the Cartesian product of the domain
and index set onto the union of the images.
-/

namespace OAI.PartitionConsistency.InternalIndexedBijection

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations

variable {M : Type*} (E : M → M → Prop)

def evaluateAtIndex : Formula 3 := .ex (.ex (.ex
  ((orderedPair 1 3 4).conj ((edge 0 4 5).conj (edge 5 3 2)))))

theorem realize_evaluateAtIndex (family pair y : M) :
    Realize E (Fin.snoc (Fin.snoc ![family] pair) y) evaluateAtIndex ↔
      ∃ a i f, OrderedPairSpec E pair a i ∧ EdgeSpec E family i f ∧ EdgeSpec E f a y := by
  simp [evaluateAtIndex, Realize, realize_orderedPair, realize_edge]

/-- Assemble the internal function graph whose value at `(a,i)` is the value
of the `i`-th injection at `a`. -/
theorem exists_indexedBijection (model : Models E ZF) {family A I P X : M}
    (product : Realize E ![P, A, I] (cartesian 0 1 2))
    (function : Realize E ![family, I] (functionOn 0 1))
    (injective : ∀ i, E i I → ∀ f, EdgeSpec E family i f →
      Realize E ![f, A, X] (injection 0 1 2))
    (covers : ∀ y, E y X → ∃ i, E i I ∧ ∃ f, EdgeSpec E family i f ∧ ∃ a, E a A ∧ EdgeSpec E f a y)
    (disjoint : ∀ i j f g, E i I → E j I → EdgeSpec E family i f → EdgeSpec E family j g →
      ∀ a b y, E a A → E b A → EdgeSpec E f a y → EdgeSpec E g b y → i = j) :
    ∃ h, Realize E ![h, P, X] (surjection 0 1 2) ∧ Realize E ![h, P, X] (injection 0 1 2) := by
  have cart := (realize_cartesian E ![P, A, I] 0 1 2).mp product
  have lookup := ((realize_functionOn E ![family, I] 0 1).mp function).2
  have maps (i : M) (hi : E i I) (f : M) (hf : EdgeSpec E family i f) :=
    ((realize_injection E ![f, A, X] 0 1 2).mp (injective i hi f hf)).1
  have total (p : M) (hp : E p P) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![family] p) y) evaluateAtIndex := by
    obtain ⟨a, i, ha, hi, hPair⟩ := (cart p).mp hp
    obtain ⟨f, hf, uniqueF⟩ := lookup i hi
    have hFun := ((realize_mapsTo E ![f, A, X] 0 1 2).mp (maps i hi f hf)).1
    obtain ⟨y, hy, uniqueY⟩ := ((realize_functionOn E ![f, A] 0 1).mp hFun).2 a ha
    refine ⟨y, (realize_evaluateAtIndex E family p y).mpr ⟨a, i, f, hPair, hf, hy⟩, ?_⟩
    intro z hz
    obtain ⟨a', i', f', hp', hf', hy'⟩ := (realize_evaluateAtIndex E family p z).mp hz
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E hp' hPair
    exact uniqueY z (uniqueF f' hf' ▸ hy')
  obtain ⟨h, hh, graph⟩ := exists_functionGraph E model evaluateAtIndex ![family] P total
  have edge (p y : M) : EdgeSpec E h p y ↔ E p P ∧
      ∃ a i f, OrderedPairSpec E p a i ∧ EdgeSpec E family i f ∧ EdgeSpec E f a y :=
    (realize_edge E ![h, p, y] 0 1 2).symm.trans
      ((graph p y).trans (and_congr_right fun _ => realize_evaluateAtIndex E family p y))
  have coordinates {p a i : M} (hp : E p P) (pair : OrderedPairSpec E p a i) : E a A ∧ E i I := by
    obtain ⟨a', i', ha, hi, pair'⟩ := (cart p).mp hp
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair' pair
    exact ⟨ha, hi⟩
  have into : Realize E ![h, P, X] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![h, P, X] 0 1 2).mpr ⟨hh, fun p y hp hy => ?_⟩
    obtain ⟨_, a, i, f, pair, hf, hy'⟩ := (edge p y).mp hy
    obtain ⟨ha, hi⟩ := coordinates hp pair
    exact ((realize_mapsTo E ![f, A, X] 0 1 2).mp (maps i hi f hf)).2 a y ha hy'
  refine ⟨h, (realize_surjection E ![h, P, X] 0 1 2).mpr ⟨into, ?_⟩,
    (realize_injection E ![h, P, X] 0 1 2).mpr ⟨into, ?_⟩⟩
  · intro y hy
    obtain ⟨i, hi, f, hf, a, ha, hValue⟩ := covers y hy
    obtain ⟨p, pair⟩ := orderedPair_exists E model a i
    have hp := (cart p).mpr ⟨a, i, ha, hi, pair⟩
    exact ⟨p, hp, (edge p y).mpr ⟨hp, a, i, f, pair, hf, hValue⟩⟩
  · intro p q y hp hq hPy hQy
    obtain ⟨_, a, i, f, pair, hf, hValue⟩ := (edge p y).mp hPy
    obtain ⟨_, b, j, g, pair', hg, hValue'⟩ := (edge q y).mp hQy
    obtain ⟨ha, hi⟩ := coordinates hp pair
    obtain ⟨hb, hj⟩ := coordinates hq pair'
    have eq := disjoint i j f g hi hj hf hg a b y ha hb hValue hValue'
    subst j
    obtain ⟨chosen, _, unique⟩ := lookup i hi
    have same := (unique g hg).trans (unique f hf).symm
    subst g
    have sameArgument := ((realize_injection E ![f, A, X] 0 1 2).mp (injective i hi f hf)).2
      a b y ha hb hValue hValue'
    exact orderedPair_unique E model pair (sameArgument.symm ▸ pair')

end OAI.PartitionConsistency.InternalIndexedBijection

end

/- InternalOrdinalChoice · Frederico Cançado, CC BY 4.0. -/
section

/-!
# Internal choice graphs for definable ordinal-indexed families

Replacement assembles a first-order definable family of internal candidate
sets. The original `ACwo` sentence, when true in the model, then supplies an
internal choice graph. Separation gives the corresponding result for a
definable relation whose candidates are bounded by a fixed internal set.
-/

namespace OAI.PartitionConsistency.InternalOrdinalChoice

open Formula SetLanguage InternalGraphs

variable {M : Type*} (E : M → M → Prop)

/-- A graph consists of ordered pairs and is total and single-valued on `domain`. -/
def IsGraphOn (graph domain : M) : Prop :=
  (∀ pair, E pair graph → ∃ i, E i domain ∧ ∃ y, OrderedPairSpec E pair i y) ∧
    ∀ i, E i domain → ∃! y, EdgeSpec E graph i y

/-- A graph of candidate sets indexed by `domain`, with every value nonempty. -/
def IsNonemptyFamily (family domain : M) : Prop :=
  IsGraphOn E family domain ∧
    ∀ i, E i domain → ∀ set, EdgeSpec E family i set → ∃ y, E y set

/-- A graph on the same domain that picks a member of each set of candidates. -/
def IsChoiceForFamily (choice domain family : M) : Prop :=
  IsGraphOn E choice domain ∧
    ∀ i, E i domain → ∀ set, EdgeSpec E family i set →
      ∃ y, EdgeSpec E choice i y ∧ E y set

theorem realize_graphOn {n : ℕ} (v : Fin n → M) (f d : Fin n) :
    Realize E v (functionOn f d) ↔ IsGraphOn E (v f) (v d) :=
  realize_functionOn E v f d

theorem realize_nonemptyFamily {n : ℕ} (v : Fin n → M) (f d : Fin n) :
    Realize E v (nonemptyFamily f d) ↔ IsNonemptyFamily E (v f) (v d) := by
  simp [nonemptyFamily, IsNonemptyFamily, nonempty, Realize, realize_graphOn,
    realize_edge, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]
  intro _
  exact ⟨fun h i hi set hs => h i set hi hs, fun h i set hi hs => h i hi set hs⟩

theorem realize_choiceForFamily {n : ℕ} (v : Fin n → M) (c d f : Fin n) :
    Realize E v (choiceForFamily c d f) ↔ IsChoiceForFamily E (v c) (v d) (v f) := by
  simp [choiceForFamily, IsChoiceForFamily, Realize, realize_graphOn, realize_edge,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]
  intro _
  exact ⟨fun h i hi set hs => h i set hi hs, fun h i set hi hs => h i hi set hs⟩

/-- The original sentence requires an internal choice graph for each ordinal-indexed family. -/
theorem realize_ACwo : Realize E Fin.elim0 ACwo ↔
    ∀ domain, Realize E ![domain] (ordinal 0) → ∀ family, IsNonemptyFamily E family domain →
      ∃ choice, IsChoiceForFamily E choice domain family := by
  have singleton_env (a : M) : Fin.snoc (Fin.elim0 : Fin 0 → M) a = ![a] := by
    funext i
    fin_cases i
    rfl
  have pair_env (a b : M) : Fin.snoc ![a] b = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  have triple_env (a b c : M) : Fin.snoc ![a, b] c = ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  simp [ACwo, Realize, singleton_env, pair_env, triple_env, realize_nonemptyFamily,
    realize_choiceForFamily]

/-- Assemble the definable nonempty candidate sets and select from them using ordinal choice. -/
theorem exists_definable_choiceGraph {n : ℕ} (model : Models E ZF)
    (ordinalChoice : Realize E Fin.elim0 ACwo) (domain : M)
    (isOrdinal : Realize E ![domain] (ordinal 0)) (p : Formula (n + 2)) (v : Fin n → M)
    (sets : ∀ i, E i domain → ∃! set, Realize E (Fin.snoc (Fin.snoc v i) set) p)
    (nonemptySets : ∀ i, E i domain → ∀ set, Realize E (Fin.snoc (Fin.snoc v i) set) p →
      ∃ y, E y set) :
    ∃ choice, IsGraphOn E choice domain ∧
      ∀ i, E i domain → ∀ y, EdgeSpec E choice i y →
        ∀ set, Realize E (Fin.snoc (Fin.snoc v i) set) p → E y set := by
  obtain ⟨family, hGraph, hEdges⟩ := exists_functionGraph E model p v domain sets
  have familyEdge (i set : M) : EdgeSpec E family i set ↔
      E i domain ∧ Realize E (Fin.snoc (Fin.snoc v i) set) p :=
    (realize_edge E ![family, i, set] 0 1 2).symm.trans (hEdges i set)
  have hFamily : IsNonemptyFamily E family domain := by
    refine ⟨(realize_graphOn E ![family, domain] 0 1).mp hGraph, ?_⟩
    intro i hi set hEdge
    exact nonemptySets i hi set ((familyEdge i set).mp hEdge).2
  obtain ⟨choice, hChoice⟩ := (realize_ACwo E).mp ordinalChoice domain isOrdinal family hFamily
  refine ⟨choice, hChoice.1, ?_⟩
  intro i hi y hEdge set hSet
  obtain ⟨chosen, hChosen, hMember⟩ :=
    hChoice.2 i hi set ((familyEdge i set).mpr ⟨hi, hSet⟩)
  obtain ⟨first, _, unique⟩ := hChoice.1.2 i hi
  have same := (unique chosen hChosen).trans (unique y hEdge).symm
  exact same ▸ hMember

/-- `set` is the subset of `bound` cut out by the candidate predicate at index `i`. -/
def boundedCandidates {n : ℕ} (p : Formula (n + 2)) : Formula (n + 3) :=
  let bound : Fin (n + 4) := (Fin.last n).castSucc.castSucc.castSucc
  let i : Fin (n + 4) := (Fin.last (n + 1)).castSucc.castSucc
  let set : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let y : Fin (n + 4) := Fin.last (n + 3)
  .all ((Formula.mem y set).iff ((Formula.mem y bound).conj
    (relation p (fun j => j.castSucc.castSucc.castSucc.castSucc) i y)))

theorem realize_boundedCandidates {n : ℕ} (p : Formula (n + 2)) (v : Fin n → M)
    (bound i set : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc v bound) i) set) (boundedCandidates p) ↔
      ∀ y, E y set ↔ E y bound ∧ Realize E (Fin.snoc (Fin.snoc v i) y) p := by
  have env (y : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v bound) i) set) y ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j
    simp
  simp [boundedCandidates, Realize, realize_relation, env]
  constructor
  · intro h y
    exact ⟨(h y).1, fun hy => (h y).2 hy.1 hy.2⟩
  · intro h y
    exact ⟨(h y).mp, fun hy hp => (h y).mpr ⟨hy, hp⟩⟩

/-- Separation followed by ordinal choice selects a candidate from a bounded definable
relation. The witness remains a graph inside the membership structure. -/
theorem exists_bounded_choiceGraph {n : ℕ} (model : Models E ZF)
    (ordinalChoice : Realize E Fin.elim0 ACwo) (domain bound : M)
    (isOrdinal : Realize E ![domain] (ordinal 0)) (p : Formula (n + 2)) (v : Fin n → M)
    (candidates : ∀ i, E i domain → ∃ y, E y bound ∧ Realize E (Fin.snoc (Fin.snoc v i) y) p) :
    ∃ choice, IsGraphOn E choice domain ∧
      ∀ i, E i domain → ∃! y, EdgeSpec E choice i y ∧ E y bound ∧
        Realize E (Fin.snoc (Fin.snoc v i) y) p := by
  have uniqueSet (i : M) :
      ∃! set, Realize E (Fin.snoc (Fin.snoc (Fin.snoc v bound) i) set) (boundedCandidates p) := by
    obtain ⟨set, spec⟩ := (realize_separation E p).mp
      (model _ (IsZFAxiom.separation p)) (Fin.snoc v i) bound
    refine ⟨set, (realize_boundedCandidates E p v bound i set).mpr spec, ?_⟩
    intro other hOther
    exact model_extensionality E model fun y =>
      ((realize_boundedCandidates E p v bound i other).mp hOther y).trans (spec y).symm
  have nonemptySets (i : M) (hi : E i domain) (set : M)
      (hSet : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v bound) i) set) (boundedCandidates p)) :
      ∃ y, E y set := by
    obtain ⟨y, h⟩ := candidates i hi
    exact ⟨y, ((realize_boundedCandidates E p v bound i set).mp hSet y).mpr h⟩
  obtain ⟨choice, hGraph, selects⟩ := exists_definable_choiceGraph E model ordinalChoice domain
    isOrdinal (boundedCandidates p) (Fin.snoc v bound) (fun i _ => uniqueSet i) nonemptySets
  refine ⟨choice, hGraph, ?_⟩
  intro i hi
  obtain ⟨y, hY, unique⟩ := hGraph.2 i hi
  obtain ⟨set, hSet, _⟩ := uniqueSet i
  have member := selects i hi y hY set hSet
  exact ⟨y, ⟨hY, ((realize_boundedCandidates E p v bound i set).mp hSet y).mp member⟩,
    fun other hOther => unique other hOther.1⟩




end OAI.PartitionConsistency.InternalOrdinalChoice

end
