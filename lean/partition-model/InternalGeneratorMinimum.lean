import InternalHomogeneousNormalForm
import InternalPowersetWellOrdering

/-!
# The least non-well-orderable cardinal under the generator hypotheses

The October 7 report observes that each non-well-orderable set admits an
injection from the homogeneous generator. The copied part of its presentation
must have a slice, since the other part embeds in a product of two ordinals.
-/

namespace OAI.PartitionConsistency.InternalGeneratorMinimum

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalCardinalMinima InternalCardinalNormalForm InternalLeastCodes InternalNormalFormParts
open InternalOrdinalOrder InternalOrdinalBounds InternalPowersetWellOrdering

variable {M : Type*} (E : M → M → Prop)

/-- The copy of the first factor at a specified second coordinate is internal. -/
private theorem injects_into_slice (model : Models E ZF) {prod a b i : M}
    (hProd : Realize E ![prod, a, b] (cartesian 0 1 2)) (hi : E i b) :
    Injects E a prod := by
  let pairAt : Formula 3 := orderedPair 2 1 0
  have meaning (x y : M) :
      Realize E (Fin.snoc (Fin.snoc ![i] x) y) pairAt ↔ OrderedPairSpec E y x i :=
    realize_orderedPair E _ 2 1 0
  have unique (x : M) (_ : E x a) : ∃! y, Realize E (Fin.snoc (Fin.snoc ![i] x) y) pairAt := by
    obtain ⟨y, hy⟩ := orderedPair_exists E model x i
    exact ⟨y, (meaning x y).mpr hy, fun z hz => orderedPair_unique E model ((meaning x z).mp hz) hy⟩
  obtain ⟨f, graph, edges⟩ := exists_functionGraph E model pairAt ![i] a unique
  have pair (x y : M) (h : EdgeSpec E f x y) : OrderedPairSpec E y x i :=
    (meaning x y).mp (((edges x y).mp ((realize_edge E ![f, x, y] 0 1 2).mpr h)).2)
  refine ⟨f, (realize_injection E ![f, a, prod] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · exact (realize_mapsTo E ![f, a, prod] 0 1 2).mpr ⟨graph, fun x y hx h =>
      ((realize_cartesian E ![prod, a, b] 0 1 2).mp hProd y).mpr ⟨x, i, hx, hi, pair x y h⟩⟩
  · exact fun x z y _ _ hx hz => (orderedPair_injective E (pair x y hx) (pair z y hz)).1

/-- The homogeneous generator embeds in every non-well-orderable set. -/
theorem generator_injects_of_not_wellorderable (model : Models E ZF) {a x : M}
    (ordinalChoice : Realize E Fin.elim0 ACwo)
    (products : Realize E ![a] ordinalProductImages)
    (homogeneous : Realize E ![a] homogeneousImages)
    (notWO : ¬ Realize E ![x] (wellorderable 0)) : Injects E a x := by
  classical
  have nonempty : ∃ y, E y x := by
    by_contra none
    have ord := InternalFinitePreimages.empty_is_ordinal E model (x := x) (fun y hy => none ⟨y, hy⟩)
    exact notWO ((InternalEmbeddingOrdinals.realize_wellorderable E ![x] 0).mpr
      ⟨x, ord, injects_refl E model x⟩)
  obtain ⟨eta, etaOrd, prod, hProd, f, onto⟩ := (realize_ordinalProductImages E a).mp products x nonempty
  obtain ⟨j, copied, other, p, q, bound, b, g, _, cover, _, hp, bs, bi, boundOrd, hq, gi⟩ :=
    exists_normalFormParts E model ordinalChoice etaOrd homogeneous hProd onto
  have otherWO := wellorderable_of_injects E model ⟨g, gi⟩ (wellorderable_ordinalProduct E model etaOrd boundOrd hq)
  have someIndex : ∃ i, E i j := by
    by_contra none
    have emptyProduct (t : M) (ht : E t p) : False := by
      obtain ⟨_, i, _, hi, _⟩ := ((realize_cartesian E ![p, a, j] 0 1 2).mp hp t).mp ht
      exact none ⟨i, hi⟩
    have noCopy (y : M) (hy : E y copied) : False := by
      obtain ⟨pair, hPair, _⟩ := ((realize_surjection E ![b, p, copied] 0 1 2).mp bs).2 y hy
      exact emptyProduct pair hPair
    have subset (y : M) (hy : E y x) : E y other :=
      ((cover y).mp hy).elim (fun hc => (noCopy y hc).elim) id
    exact notWO (wellorderable_of_injects E model (exists_inclusion_injection E model subset) otherWO)
  obtain ⟨i, hi⟩ := someIndex
  exact injects_trans E model (injects_into_slice E model hp hi)
    (injects_trans E model ⟨b, bi⟩ (exists_inclusion_injection E model (fun y hy => (cover y).mpr (.inl hy))))

private def reversedPair : Formula 2 :=
  .ex (.ex ((orderedPair 0 2 3).conj (orderedPair 1 3 2)))

private theorem realize_reversedPair (p q : M) :
    Realize E ![p, q] reversedPair ↔ ∃ x y, OrderedPairSpec E p x y ∧ OrderedPairSpec E q y x := by
  simp only [reversedPair, Realize, realize_orderedPair]
  rfl

private theorem wellorderable_of_swapped_product (model : Models E ZF) {a b p q : M}
    (left : Realize E ![p, a, b] (cartesian 0 1 2)) (right : Realize E ![q, b, a] (cartesian 0 1 2))
    (qWO : Realize E ![q] (wellorderable 0)) : Realize E ![p] (wellorderable 0) := by
  refine wellorderable_of_separating_codes E model qWO reversedPair ?_ ?_
  · intro point hPoint
    obtain ⟨x, y, hx, hy, pair⟩ := ((realize_cartesian E ![p, a, b] 0 1 2).mp left point).mp hPoint
    obtain ⟨code, reversed⟩ := orderedPair_exists E model y x
    exact ⟨code, ((realize_cartesian E ![q, b, a] 0 1 2).mp right code).mpr ⟨y, x, hy, hx, reversed⟩,
      (realize_reversedPair E point code).mpr ⟨x, y, pair, reversed⟩⟩
  · intro point other code _ _ hPoint hOther
    obtain ⟨x, y, pair, reversed⟩ := (realize_reversedPair E point code).mp hPoint
    obtain ⟨z, w, pair', reversed'⟩ := (realize_reversedPair E other code).mp hOther
    obtain ⟨eqY, eqX⟩ := orderedPair_injective E reversed reversed'
    subst z
    subst w
    exact orderedPair_unique E model pair pair'

private def leastPreimage : Formula 3 :=
  (edge 0 2 1).conj (.all ((Formula.mem 3 2).imp (edge 0 3 1).neg))

private theorem realize_leastPreimage (f y i : M) :
    Realize E (Fin.snoc ![f, y] i) leastPreimage ↔
      EdgeSpec E f i y ∧ ∀ j, E j i → ¬ EdgeSpec E f j y := by
  simp only [leastPreimage, Realize, realize_edge]
  rfl

/-- A surjective image of an internal ordinal is well-orderable in ZF.
Replacement collects the least preimage of each point. -/
theorem wellorderable_of_ordinal_surjection (model : Models E ZF) {o x f : M}
    (ord : Realize E ![o] (ordinal 0)) (onto : Realize E ![f, o, x] (surjection 0 1 2)) :
    Realize E ![x] (wellorderable 0) := by
  let preimage : Formula 3 := edge 0 2 1
  let values := (realize_surjection E ![f, o, x] 0 1 2).mp onto
  have fGraph := (realize_functionOn E ![f, o] 0 1).mp
    ((realize_mapsTo E ![f, o, x] 0 1 2).mp values.1).1
  let boundedLeast : Formula 4 := (Formula.mem 3 1).conj (rename ![0, 2, 3] leastPreimage)
  have meaning (y i : M) : Realize E (Fin.snoc (Fin.snoc ![f, o] y) i) boundedLeast ↔
      E i o ∧ EdgeSpec E f i y ∧ ∀ j, E j i → ¬ EdgeSpec E f j y := by
    have env : Fin.snoc (Fin.snoc ![f, o] y) i ∘ ![0, 2, 3] = Fin.snoc ![f, y] i := by
      funext k
      fin_cases k <;> rfl
    simp only [boundedLeast, Realize, realize_rename, env, realize_leastPreimage]
    rfl
  have unique (y : M) (hy : E y x) :
      ∃! i, Realize E (Fin.snoc (Fin.snoc ![f, o] y) i) boundedLeast := by
    obtain ⟨i, hi, edgeI⟩ := values.2 y hy
    have reads (j : M) : Realize E (Fin.snoc ![f, y] j) preimage ↔ EdgeSpec E f j y :=
      realize_edge E _ 0 2 1
    obtain ⟨j, ⟨ordJ, edgeJ, minimum⟩, only⟩ := existsUnique_leastOrdinal E model preimage ![f, y]
      ⟨i, ordinal_of_mem E model ord hi, (reads i).mpr edgeI⟩
    have jIn : E j o := by
      rcases ordinal_trichotomy E model ordJ (ordinal_of_mem E model ord hi) with same | before | after
      · exact same ▸ hi
      · exact ordinal_transitive E ord hi before
      · exact (minimum i (ordinal_of_mem E model ord hi) ((reads i).mpr edgeI) after).elim
    refine ⟨j, (meaning y j).mpr ⟨jIn, (reads j).mp edgeJ, fun k hk he =>
      minimum k (ordinal_of_mem E model ordJ hk) ((reads k).mpr he) hk⟩, ?_⟩
    intro k hk
    obtain ⟨inO, hEdge, least⟩ := (meaning y k).mp hk
    exact only k ⟨ordinal_of_mem E model ord inO, (reads k).mpr hEdge,
      fun m _ h => fun hm => least m hm ((reads m).mp h)⟩
  obtain ⟨g, graph, edges⟩ := exists_functionGraph E model boundedLeast ![f, o] x unique
  have spec (y i : M) (h : EdgeSpec E g y i) :
      E i o ∧ EdgeSpec E f i y ∧ ∀ j, E j i → ¬ EdgeSpec E f j y :=
    (meaning y i).mp (((edges y i).mp ((realize_edge E ![g, y, i] 0 1 2).mpr h)).2)
  refine (InternalEmbeddingOrdinals.realize_wellorderable E ![x] 0).mpr ⟨o, ord, g,
    (realize_injection E ![g, x, o] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · exact (realize_mapsTo E ![g, x, o] 0 1 2).mpr ⟨graph, fun y i _ h => (spec y i h).1⟩
  · intro y z i _ _ hy hz
    obtain ⟨_, _, single⟩ := fGraph.2 i (spec y i hy).1
    exact (single y (spec y i hy).2.1).trans (single z (spec z i hz).2.1).symm

/-- In the absence of Choice, an ordinal-product generator is itself
non-well-orderable. Together with the injection theorem this shows it has
the least non-well-orderable cardinal. -/
theorem generator_not_wellorderable_of_not_AC (model : Models E ZF) {a : M}
    (products : Realize E ![a] ordinalProductImages) (notAC : ¬ Realize E Fin.elim0 AC) :
    ¬ Realize E ![a] (wellorderable 0) := by
  classical
  intro aWO
  apply notAC
  apply realize_AC_of_all_sets_wellorderable E model
  intro x
  by_cases has : ∃ y, E y x
  · obtain ⟨eta, etaOrd, prod, hProd, f, onto⟩ := (realize_ordinalProductImages E a).mp products x has
    obtain ⟨swap, hSwap⟩ := InternalSetOperations.exists_cartesian E model eta a
    have prodWO := wellorderable_of_swapped_product E model hProd hSwap
      (wellorderable_product_with_ordinal E model etaOrd aWO hSwap)
    obtain ⟨o, g, ord, gi, gs⟩ := exists_ordinalBijection_of_wellorderable E model prodWO
    obtain ⟨rev, _, rs, _⟩ := exists_inverse_bijection E model gi gs
    obtain ⟨_, hs⟩ := exists_composition_surjection E model rs onto
    exact wellorderable_of_ordinal_surjection E model ord hs
  · have ord := InternalFinitePreimages.empty_is_ordinal E model (x := x) (fun y hy => has ⟨y, hy⟩)
    exact (InternalEmbeddingOrdinals.realize_wellorderable E ![x] 0).mpr ⟨x, ord, injects_refl E model x⟩

def leastGeneratorCardinal : Sentence :=
  (ACwo.conj AC.neg).imp (.all ((ordinalProductImages.conj homogeneousImages).imp
    ((wellorderable 0).neg.conj (.all ((wellorderable 1).neg.imp (embeds 0 1))))))

theorem realize_leastGeneratorCardinal (model : Models E ZF) :
    Realize E Fin.elim0 leastGeneratorCardinal := by
  intro hypothesis a generator
  have aEnv : Fin.snoc (Fin.elim0 : Fin 0 → M) a = ![a] := by
    funext i
    fin_cases i
    rfl
  have products : Realize E ![a] ordinalProductImages := aEnv ▸ generator.1
  have homogeneous : Realize E ![a] homogeneousImages := aEnv ▸ generator.2
  refine ⟨?_, ?_⟩
  · rw [aEnv]
    exact generator_not_wellorderable_of_not_AC E model products hypothesis.2
  · intro x xNotWO
    let env : Fin 2 → M := Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → M) a) x
    apply (realize_embeds E env 0 1).mpr
    apply generator_injects_of_not_wellorderable E model hypothesis.1 products homogeneous
    exact fun wo => xNotWO ((InternalEmbeddingOrdinals.realize_wellorderable E env 1).mpr
      ((InternalEmbeddingOrdinals.realize_wellorderable E ![x] 0).mp wo))

/-- The report's least-cardinal assertion follows from the homogeneous
generator assumptions and the original model's choice hypotheses. -/
theorem derives_leastGeneratorCardinal :
    ∃ n, Derives (ZF.at n) (rename Fin.elim0 leastGeneratorCardinal) := by
  classical
  let T : Theory := insert leastGeneratorCardinal.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model leastGeneratorCardinal.neg (Set.mem_insert _ _) (realize_leastGeneratorCardinal member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalGeneratorMinimum
