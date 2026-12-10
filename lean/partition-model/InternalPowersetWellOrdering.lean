import InternalPointedCodes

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

private def extensionValue : Formula 5 :=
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

private def badPoint : Formula 1 :=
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

private def ordinalImage : Formula 3 :=
  .ex ((Formula.mem 3 1).conj (edge 0 3 2))

private theorem realize_ordinalImage (f a i : M) :
    Realize E (Fin.snoc ![f, a] i) ordinalImage ↔ ∃ y, E y a ∧ EdgeSpec E f y i := by
  simp only [ordinalImage, Realize, realize_edge]
  rfl

private def leastMember : Formula 3 :=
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
