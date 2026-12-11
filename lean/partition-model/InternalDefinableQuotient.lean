import InternalGraphOperations
import InternalSetOperations
import InternalWordFold

/-!
# Quotients by internal equivalence relations

The carrier of equivalence classes and the quotient projection are constructed
inside an arbitrary ZF model. This is groundwork for the quotient by a
functional kernel; no vector-space quotient is asserted here.
-/

namespace OAI.PartitionConsistency.InternalDefinableQuotient

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalWordFold InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

def EquivalenceOn (relation domain : M) : Prop :=
  (∀ x, E x domain → EdgeSpec E relation x x) ∧
  (∀ x y, E x domain → E y domain → EdgeSpec E relation x y → EdgeSpec E relation y x) ∧
  ∀ x y z, E x domain → E y domain → E z domain →
    EdgeSpec E relation x y → EdgeSpec E relation y z → EdgeSpec E relation x z

def equivalenceOn {n : ℕ} (relation domain : Fin n) : Formula n :=
  let reflexive : Formula 2 := .all ((mem 2 1).imp (edge 0 2 2))
  let symmetric : Formula 2 := .all (.all ((mem 2 1).imp ((mem 3 1).imp
    ((edge 0 2 3).imp (edge 0 3 2)))))
  let transitive : Formula 2 := .all (.all (.all ((mem 2 1).imp ((mem 3 1).imp ((mem 4 1).imp
    ((edge 0 2 3).imp ((edge 0 3 4).imp (edge 0 2 4))))))))
  rename ![relation, domain] (reflexive.conj (symmetric.conj transitive))

theorem realize_equivalenceOn {n : ℕ} (v : Fin n → M) (relation domain : Fin n) :
    Realize E v (equivalenceOn relation domain) ↔ EquivalenceOn E (v relation) (v domain) := by
  simp [equivalenceOn, EquivalenceOn, Realize, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

def EquivalenceClass (relation domain x cls : M) : Prop :=
  ∀ y, E y cls ↔ E y domain ∧ EdgeSpec E relation x y

def equivalenceClass : Formula 4 :=
  .all ((mem 4 3).iff ((mem 4 1).conj (edge 0 2 4)))

theorem realize_equivalenceClass (relation domain x cls : M) :
    Realize E (Fin.snoc (Fin.snoc ![relation, domain] x) cls) equivalenceClass ↔
      EquivalenceClass E relation domain x cls := by
  simp [equivalenceClass, EquivalenceClass, Realize, realize_edge, iff_def,
    Fin.snoc, Fin.castPred, Fin.castLT]

/-- Separation constructs each class uniquely, without any choice of
representatives. -/
theorem existsUnique_equivalenceClass (model : Models E ZF) (relation domain x : M) :
    ∃! cls, EquivalenceClass E relation domain x cls := by
  let p : Formula 3 := edge 0 1 2
  obtain ⟨cls, spec⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) ![relation, x] domain
  have clsSpec : EquivalenceClass E relation domain x cls := fun y =>
    (spec y).trans (and_congr_right fun _ => realize_edge E (Fin.snoc ![relation, x] y) 0 1 2)
  exact ⟨cls, clsSpec, fun other h => model_extensionality E model fun y => (h y).trans (clsSpec y).symm⟩

/-- Replacement constructs the quotient map and its set of equivalence
classes. Its equality criterion is the original relation. -/
theorem exists_quotientByEquivalence (model : Models E ZF) {relation domain : M}
    (equiv : EquivalenceOn E relation domain) :
    ∃ quotient projection,
      Realize E ![projection, domain, quotient] (surjection 0 1 2) ∧
      (∀ x cls, EdgeSpec E projection x cls ↔ E x domain ∧ EquivalenceClass E relation domain x cls) ∧
      ∀ x y clsX clsY, E x domain → E y domain → EdgeSpec E projection x clsX →
        EdgeSpec E projection y clsY → (clsX = clsY ↔ EdgeSpec E relation x y) := by
  have total (x : M) (_ : E x domain) : ∃! cls,
      Realize E (Fin.snoc (Fin.snoc ![relation, domain] x) cls) equivalenceClass := by
    obtain ⟨cls, spec, unique⟩ := existsUnique_equivalenceClass E model relation domain x
    exact ⟨cls, (realize_equivalenceClass E relation domain x cls).mpr spec,
      fun other h => unique other ((realize_equivalenceClass E relation domain x other).mp h)⟩
  obtain ⟨projection, graph, edges⟩ := exists_functionGraph E model equivalenceClass ![relation, domain] domain total
  have projectionEdges (x cls : M) : EdgeSpec E projection x cls ↔
      E x domain ∧ EquivalenceClass E relation domain x cls :=
    (realize_edge E ![projection, x, cls] 0 1 2).symm.trans
      ((edges x cls).trans (and_congr_right fun _ => realize_equivalenceClass E relation domain x cls))
  obtain ⟨quotient, quotientSpec⟩ := exists_image E model graph (fun _ h => h)
  have maps : Realize E ![projection, domain, quotient] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![projection, domain, quotient] 0 1 2).mpr
      ⟨graph, fun x cls hx edge => (quotientSpec cls).mpr ⟨x, hx, edge⟩⟩
  refine ⟨quotient, projection, (realize_surjection E ![projection, domain, quotient] 0 1 2).mpr
    ⟨maps, fun cls hc => (quotientSpec cls).mp hc⟩, projectionEdges, ?_⟩
  intro x y clsX clsY hx hy px py
  have classX := ((projectionEdges x clsX).mp px).2
  have classY := ((projectionEdges y clsY).mp py).2
  constructor
  · intro equal
    have self : E y clsY := (classY y).mpr ⟨hy, equiv.1 y hy⟩
    exact ((classX y).mp (equal.symm ▸ self)).2
  · intro xy
    apply model_extensionality E model
    intro z
    rw [classX z, classY z]
    apply and_congr_right
    intro hz
    constructor
    · intro xz
      exact equiv.2.2 y x z hy hx hz (equiv.2.1 x y hx hy xy) xz
    · intro yz
      exact equiv.2.2 x y z hx hy hz xy yz

private def liftedOperationValue : Formula 4 :=
  .ex (.ex (.ex (.ex (.ex ((orderedPair 2 4 5).conj
    ((edge 1 6 4).conj ((edge 1 7 5).conj
      ((stepValue 0 6 7 8).conj (edge 1 8 3)))))))))

private theorem realize_liftedOperationValue (op projection pair result : M) :
    Realize E (Fin.snoc (Fin.snoc ![op, projection] pair) result) liftedOperationValue ↔
      ∃ a b x y z, OrderedPairSpec E pair a b ∧ EdgeSpec E projection x a ∧
        EdgeSpec E projection y b ∧ StepValue E op x y z ∧ EdgeSpec E projection z result := by
  simp [liftedOperationValue, Realize, realize_orderedPair, realize_edge, realize_stepValue]

/-- A binary operation that respects a surjective projection descends to an
internal operation on its quotient. The representatives are quantified
inside the defining formula; no global selection is made. -/
theorem exists_descendedBinaryOperation (model : Models E ZF)
    {domain quotient projection product op : M}
    (projectionSurj : Realize E ![projection, domain, quotient] (surjection 0 1 2))
    (cart : Realize E ![product, domain, domain] (cartesian 0 1 2))
    (opMap : Realize E ![op, product, domain] (mapsTo 0 1 2))
    (congruent : ∀ x x' y y' z z' a b c c', E x domain → E x' domain → E y domain → E y' domain →
      EdgeSpec E projection x a → EdgeSpec E projection x' a →
      EdgeSpec E projection y b → EdgeSpec E projection y' b →
      StepValue E op x y z → StepValue E op x' y' z' →
      EdgeSpec E projection z c → EdgeSpec E projection z' c' → c = c') :
    ∃ quotientProduct quotientOp,
      Realize E ![quotientProduct, quotient, quotient] (cartesian 0 1 2) ∧
      Realize E ![quotientOp, quotientProduct, quotient] (mapsTo 0 1 2) ∧
      ∀ a b c, StepValue E quotientOp a b c ↔ E a quotient ∧ E b quotient ∧
        ∃ x y z, E x domain ∧ E y domain ∧ EdgeSpec E projection x a ∧
          EdgeSpec E projection y b ∧ StepValue E op x y z ∧ EdgeSpec E projection z c := by
  have onto := (realize_surjection E ![projection, domain, quotient] 0 1 2).mp projectionSurj
  have pm := (realize_mapsTo E ![projection, domain, quotient] 0 1 2).mp onto.1
  have opInfo := (realize_mapsTo E ![op, product, domain] 0 1 2).mp opMap
  have opOutput (x y z : M) (hx : E x domain) (hy : E y domain) (step : StepValue E op x y z) : E z domain := by
    obtain ⟨pair, ordered, edge⟩ := step
    have inProduct := ((realize_cartesian E ![product, domain, domain] 0 1 2).mp cart pair).mpr
      ⟨x, y, hx, hy, ordered⟩
    exact opInfo.2 pair z inProduct edge
  obtain ⟨quotientProduct, quotientCart⟩ := exists_cartesian E model quotient quotient
  have total (pair : M) (hp : E pair quotientProduct) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![op, projection] pair) result) liftedOperationValue := by
    obtain ⟨a, b, ha, hb, ordered⟩ :=
      ((realize_cartesian E ![quotientProduct, quotient, quotient] 0 1 2).mp quotientCart pair).mp hp
    obtain ⟨x, hx, px⟩ := onto.2 a ha
    obtain ⟨y, hy, py⟩ := onto.2 b hb
    obtain ⟨z, ⟨hz, step⟩, _⟩ := existsUnique_stepValue E model cart opMap hx hy
    obtain ⟨result, output, _⟩ := ((realize_functionOn E ![projection, domain] 0 1).mp pm.1).2 z hz
    refine ⟨result, (realize_liftedOperationValue E op projection pair result).mpr ⟨a, b, x, y, z, ordered, px, py, step, output⟩, ?_⟩
    intro other h
    obtain ⟨a', b', x', y', z', ordered', px', py', step', output'⟩ :=
      (realize_liftedOperationValue E op projection pair other).mp h
    obtain ⟨eqA, eqB⟩ := orderedPair_injective E ordered' ordered
    subst a'
    subst b'
    have hx' := edge_mem_domain E pm.1 px'
    have hy' := edge_mem_domain E pm.1 py'
    exact (congruent x x' y y' z z' a b result other hx hx' hy hy' px px' py py' step step' output output').symm
  obtain ⟨quotientOp, graph, edges⟩ := exists_functionGraph E model liftedOperationValue ![op, projection] quotientProduct total
  have opEdges (pair result : M) : EdgeSpec E quotientOp pair result ↔ E pair quotientProduct ∧
      ∃ a b x y z, OrderedPairSpec E pair a b ∧ EdgeSpec E projection x a ∧
        EdgeSpec E projection y b ∧ StepValue E op x y z ∧ EdgeSpec E projection z result :=
    (realize_edge E ![quotientOp, pair, result] 0 1 2).symm.trans
      ((edges pair result).trans (and_congr_right fun _ => realize_liftedOperationValue E op projection pair result))
  have maps : Realize E ![quotientOp, quotientProduct, quotient] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![quotientOp, quotientProduct, quotient] 0 1 2).mpr ⟨graph, ?_⟩
    intro pair result _ edge
    obtain ⟨_, _, _, x, y, z, _, px, py, step, output⟩ := (opEdges pair result).mp edge
    have hx := edge_mem_domain E pm.1 px
    have hy := edge_mem_domain E pm.1 py
    exact pm.2 z result (opOutput x y z hx hy step) output
  refine ⟨quotientProduct, quotientOp, quotientCart, maps, ?_⟩
  intro a b c
  constructor
  · rintro ⟨pair, ordered, edge⟩
    obtain ⟨inProduct, a', b', x, y, z, ordered', px, py, step, output⟩ := (opEdges pair c).mp edge
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered' ordered
    obtain ⟨a', b', ha, hb, ordered'⟩ :=
      ((realize_cartesian E ![quotientProduct, quotient, quotient] 0 1 2).mp quotientCart pair).mp inProduct
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered' ordered
    exact ⟨ha, hb, x, y, z, edge_mem_domain E pm.1 px, edge_mem_domain E pm.1 py, px, py, step, output⟩
  · rintro ⟨ha, hb, x, y, z, hx, hy, px, py, step, output⟩
    obtain ⟨pair, ordered⟩ := orderedPair_exists E model a b
    have inProduct := ((realize_cartesian E ![quotientProduct, quotient, quotient] 0 1 2).mp quotientCart pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ⟨pair, ordered, (opEdges pair c).mpr ⟨inProduct, a, b, x, y, z, ordered, px, py, step, output⟩⟩

#print axioms exists_descendedBinaryOperation

#print axioms exists_quotientByEquivalence

end OAI.PartitionConsistency.InternalDefinableQuotient
