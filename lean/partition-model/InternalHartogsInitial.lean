import InternalOwnerHartogs
import InternalGeneratorMinimum

/-! Initiality and infinitude of the finite-subset Hartogs bound. -/

namespace OAI.PartitionConsistency.InternalHartogsInitial

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalFiniteOrdinalTypes InternalOmegaBounds
open InternalOrdinalBounds InternalOrdinalOrder InternalHartogs InternalOwnerHartogs
open InternalCardinalMinima

variable {M : Type*} (E : M → M → Prop)

/-- The Hartogs ordinal does not inject into its defining set. -/
theorem hartogs_not_injects (model : Models E ZF) {target theta : M}
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1)) : ¬ Injects E theta target := by
  have spec := (realize_hartogsFor E ![target, theta] 0 1).mp hartogs
  intro injection
  exact mem_irrefl E model theta ((spec.2 theta).mpr ⟨spec.1, injection⟩)

/-- The Hartogs ordinal is initial: it cannot inject into a smaller ordinal. -/
theorem hartogs_initial (model : Models E ZF) {target theta below : M}
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1)) (belowTheta : E below theta) :
    ¬ Injects E theta below := by
  have spec := (realize_hartogsFor E ![target, theta] 0 1).mp hartogs
  intro injection
  exact hartogs_not_injects E model hartogs (injects_trans E model injection ((spec.2 below).mp belowTheta).2)

/-- Any set embedding into an ordinal below a Hartogs ordinal is too small
to admit an injection from that Hartogs ordinal. -/
theorem hartogs_not_injects_of_bound (model : Models E ZF) {target theta small bound : M}
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1)) (boundBelow : E bound theta)
    (smallIntoBound : Injects E small bound) : ¬ Injects E theta small := by
  intro injection
  exact hartogs_initial E model hartogs boundBelow (injects_trans E model injection smallIntoBound)

/-- Fixing a member of the left factor embeds the right factor in a product. -/
theorem injects_right_factor (model : Models E ZF) {left right product point : M}
    (cart : Realize E ![product, left, right] (cartesian 0 1 2)) (pointIn : E point left) :
    Injects E right product := by
  let pairAt : Formula 3 := orderedPair 2 0 1
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc ![point] x) y) pairAt ↔ OrderedPairSpec E y point x :=
    realize_orderedPair E _ 2 0 1
  have unique (x : M) (_ : E x right) : ∃! y, Realize E (Fin.snoc (Fin.snoc ![point] x) y) pairAt := by
    obtain ⟨y, hy⟩ := orderedPair_exists E model point x
    exact ⟨y, (meaning x y).mpr hy, fun z hz => orderedPair_unique E model ((meaning x z).mp hz) hy⟩
  obtain ⟨f, graph, edges⟩ := exists_functionGraph E model pairAt ![point] right unique
  have pair (x y : M) (h : EdgeSpec E f x y) : OrderedPairSpec E y point x :=
    (meaning x y).mp (((edges x y).mp ((realize_edge E ![f, x, y] 0 1 2).mpr h)).2)
  refine ⟨f, (realize_injection E ![f, right, product] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · exact (realize_mapsTo E ![f, right, product] 0 1 2).mpr ⟨graph, fun x y hx h =>
      ((realize_cartesian E ![product, left, right] 0 1 2).mp cart y).mpr ⟨point, x, pointIn, hx, pair x y h⟩⟩
  · exact fun x z y _ _ hx hz => (orderedPair_injective E (pair x y hx) (pair z y hz)).2

/-- The manuscript's finite-subset Hartogs ordinal contains omega, even when
the character set is empty. -/
theorem omega_mem_finiteSubsetHartogs (model : Models E ZF)
    {characters finiteSets w target theta : M}
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, finiteSets, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1)) : E w theta := by
  obtain ⟨empty, emptyRealize⟩ := model emptySet IsZFAxiom.emptySet
  have emptySpec := (realize_empty E ![empty] 0).mp emptyRealize
  have emptyIn : E empty finiteSets := (finiteSpec empty).mpr
    ⟨fun b hb => (emptySpec b hb).elim, empty_is_finite E model emptySpec⟩
  have omegaIntoTarget := injects_right_factor E model product emptyIn
  exact ((realize_hartogsFor E ![target, theta] 0 1).mp hartogs).2 w |>.mpr
    ⟨omega_is_ordinal E model hw, omegaIntoTarget⟩

/-- The same Hartogs ordinal is not internally finite, and contains every
internally finite ordinal. -/
theorem finite_ordinals_below_finiteSubsetHartogs (model : Models E ZF)
    {characters finiteSets w target theta : M}
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, finiteSets, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1)) :
    ¬ Realize E ![theta] finiteFormula ∧
    ∀ o, Realize E ![o] (ordinal 0) → Realize E ![o] finiteFormula → E o theta := by
  have wIn := omega_mem_finiteSubsetHartogs E model finiteSpec hw product hartogs
  have thetaOrd := ((realize_hartogsFor E ![target, theta] 0 1).mp hartogs).1
  constructor
  · intro finite
    have thetaInW := finiteOrdinal_mem_omega E model hw thetaOrd finite
    exact mem_irrefl E model w (ordinal_transitive E (omega_is_ordinal E model hw) thetaInW wIn)
  · intro o ord finite
    exact ordinal_transitive E thetaOrd wIn (finiteOrdinal_mem_omega E model hw ord finite)

/-- The finite-subset Hartogs ordinal cannot inject into any internally
countable target. This gives the recursion obstruction once its label-rank
target is shown to embed into omega. -/
theorem finiteSubsetHartogs_not_injects_countable (model : Models E ZF)
    {characters finiteSets w target theta small : M}
    (finiteSpec : ∀ a, E a finiteSets ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, finiteSets, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (smallCountable : Injects E small w) : ¬ Injects E theta small :=
  hartogs_not_injects_of_bound E model hartogs
    (omega_mem_finiteSubsetHartogs E model finiteSpec hw product hartogs) smallCountable

/-- Second coordinate of a Kuratowski pair. -/
private def secondCoordinate : Formula 2 := .ex (orderedPair 0 2 1)

private theorem realize_secondCoordinate (pair second : M) :
    Realize E ![pair, second] secondCoordinate ↔ ∃ first, OrderedPairSpec E pair first second := by
  simp [secondCoordinate, Realize, realize_orderedPair]

/-- A product with at most one left coordinate injects into its right factor. -/
theorem product_injects_right_of_subsingleton (model : Models E ZF) {left right product : M}
    (cart : Realize E ![product, left, right] (cartesian 0 1 2))
    (subsingleton : ∀ a b, E a left → E b left → a = b) : Injects E product right := by
  have env (pair second : M) : Fin.snoc (Fin.snoc Fin.elim0 pair) second = ![pair, second] := by
    funext i; fin_cases i <;> rfl
  have total (pair : M) (hp : E pair product) : ∃! second,
      Realize E (Fin.snoc (Fin.snoc Fin.elim0 pair) second) secondCoordinate := by
    simp only [env]
    obtain ⟨first, second, _, _, pairSpec⟩ := ((realize_cartesian E ![product, left, right] 0 1 2).mp cart pair).mp hp
    refine ⟨second, (realize_secondCoordinate E pair second).mpr ⟨first, pairSpec⟩, ?_⟩
    intro other otherSpec
    obtain ⟨otherFirst, otherPair⟩ := (realize_secondCoordinate E pair other).mp otherSpec
    exact (orderedPair_injective E otherPair pairSpec).2
  obtain ⟨f, on, edgeSpec⟩ := exists_functionGraph E model secondCoordinate Fin.elim0 product total
  have spec (pair second : M) : EdgeSpec E f pair second ↔ E pair product ∧
      ∃ first, OrderedPairSpec E pair first second := by
    exact (realize_edge E ![f, pair, second] 0 1 2).symm.trans
      ((edgeSpec pair second).trans (and_congr_right fun _ => (env pair second) ▸ realize_secondCoordinate E pair second))
  have cartSpec := (realize_cartesian E ![product, left, right] 0 1 2).mp cart
  refine ⟨f, (realize_injection E ![f, product, right] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · refine (realize_mapsTo E ![f, product, right] 0 1 2).mpr ⟨on, ?_⟩
    intro pair second hp edge
    obtain ⟨_, first, pairSpec⟩ := (spec pair second).mp edge
    obtain ⟨a, b, _, hb, pairSpec'⟩ := cartSpec pair |>.mp hp
    have equal := (orderedPair_injective E pairSpec pairSpec').2
    exact equal.symm ▸ hb
  · intro p q second hp hq ep eq
    obtain ⟨_, a, pPair⟩ := (spec p second).mp ep
    obtain ⟨_, b, qPair⟩ := (spec q second).mp eq
    obtain ⟨a', _, ha, _, pa⟩ := cartSpec p |>.mp hp
    obtain ⟨b', _, hb, _, qb⟩ := cartSpec q |>.mp hq
    have sameA := (orderedPair_injective E pPair pa).1
    have sameB := (orderedPair_injective E qPair qb).1
    have ab : a = b := sameA.trans ((subsingleton a' b' ha hb).trans sameB.symm)
    exact orderedPair_unique E model pPair (ab.symm ▸ qPair)

/-- The ordinal nonembedding required by the proposal recursion holds at
the empty initial stage. -/
theorem emptyStage_nonembedding (model : Models E ZF)
    {characters characterFinite w target theta previous : M}
    (characterFiniteSpec : ∀ a, E a characterFinite ↔
      (∀ b, E b a → E b characters) ∧ Realize E ![a] finiteFormula)
    (hw : Realize E ![w] (omega 0))
    (product : Realize E ![target, characterFinite, w] (cartesian 0 1 2))
    (hartogs : Realize E ![target, theta] (hartogsFor 0 1))
    (previousEmpty : EmptySpec E previous) :
    ∀ finiteSets stageTarget,
      (∀ a, E a finiteSets ↔ (∀ i, E i a → E i previous) ∧ Realize E ![a] finiteFormula) →
      Realize E ![stageTarget, finiteSets, w] (cartesian 0 1 2) →
      ¬ ∃ f, Realize E ![f, theta, stageTarget] (injection 0 1 2) := by
  intro finiteSets stageTarget finiteSpec stageProduct
  have subsingleton (a b : M) (ha : E a finiteSets) (hb : E b finiteSets) : a = b := by
    apply model_extensionality E model
    intro x
    have noA (hx : E x a) : False := previousEmpty x (((finiteSpec a).mp ha).1 x hx)
    have noB (hx : E x b) : False := previousEmpty x (((finiteSpec b).mp hb).1 x hx)
    exact ⟨fun hx => (noA hx).elim, fun hx => (noB hx).elim⟩
  have countable := product_injects_right_of_subsingleton E model stageProduct subsingleton
  exact finiteSubsetHartogs_not_injects_countable E model characterFiniteSpec hw product hartogs countable

#print axioms emptyStage_nonembedding
#print axioms product_injects_right_of_subsingleton
#print axioms finiteSubsetHartogs_not_injects_countable
#print axioms finite_ordinals_below_finiteSubsetHartogs
#print axioms omega_mem_finiteSubsetHartogs
#print axioms hartogs_initial
#print axioms hartogs_not_injects_of_bound

end OAI.PartitionConsistency.InternalHartogsInitial
