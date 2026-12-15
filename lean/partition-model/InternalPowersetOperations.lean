import InternalPowersetPrinciples
import InternalWordFold

/-!
# Internal powerset operations

The complement, intersection and union tables are sets constructed in every
model of ZF. This prepares, but does not yet encode, a general Boolean algebra.
-/

namespace OAI.PartitionConsistency.InternalPowersetOperations

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
  InternalSetOperations InternalPowersetDuality InternalPowersetPrinciples
  InternalDiscreteCoverEquivalence InternalWordFold

variable {M : Type*} (E : M → M → Prop)

def SetOperation (join : Bool) (A B C : M) : Prop :=
  ∀ x, E x C ↔ if join then E x A ∨ E x B else E x A ∧ E x B

def operationFormula (join : Bool) : Formula 2 :=
  .ex (.ex ((orderedPair 0 2 3).conj
    (if join then binaryUnion 2 3 1 else intersectionSet 2 3 1)))

theorem realize_operationFormula (join : Bool) (pair result : M) :
    Realize E ![pair, result] (operationFormula join) ↔
      ∃ A B, OrderedPairSpec E pair A B ∧ SetOperation E join A B result := by
  cases join <;>
    simp [operationFormula, SetOperation, Realize, realize_orderedPair,
      realize_binaryUnion, realize_intersectionSet]

/-- The model has a function table for either binary powerset operation. -/
theorem exists_binaryPowersetOperation (model : Models E ZF)
    {space power square : M}
    (powerSpec : ∀ A, E A power ↔ ∀ x, E x A → E x space)
    (cart : Realize E ![square, power, power] (cartesian 0 1 2))
    (join : Bool) :
    ∃ op, Realize E ![op, square, power] (mapsTo 0 1 2) ∧
      ∀ A B C, E A power → E B power →
        (StepValue E op A B C ↔ SetOperation E join A B C) := by
  classical
  have cartSpec := (realize_cartesian E ![square, power, power] 0 1 2).mp cart
  have env (p r : M) : Fin.snoc (Fin.snoc Fin.elim0 p) r = ![p, r] := by
    funext i
    fin_cases i <;> rfl
  have total (p : M) (hp : E p square) :
      ∃! C, Realize E (Fin.snoc (Fin.snoc Fin.elim0 p) C) (operationFormula join) := by
    obtain ⟨A, B, hA, hB, ordered⟩ := (cartSpec p).mp hp
    have existsOut : ∃ C, SetOperation E join A B C := by
      cases join with
      | false =>
        obtain ⟨C, spec⟩ := exists_intersection E model A B
        exact ⟨C, spec⟩
      | true =>
        obtain ⟨C, spec⟩ := exists_binaryUnion E model A B
        exact ⟨C, spec⟩
    obtain ⟨C, spec⟩ := existsOut
    refine ⟨C, ?_, ?_⟩
    · change Realize E (Fin.snoc (Fin.snoc Fin.elim0 p) C) (operationFormula join)
      rw [env]
      exact (realize_operationFormula E join p C).mpr ⟨A, B, ordered, spec⟩
    · intro other h
      rw [env] at h
      obtain ⟨A', B', ordered', spec'⟩ := (realize_operationFormula E join p other).mp h
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered' ordered
      exact model_extensionality E model fun x => (spec' x).trans (spec x).symm
  obtain ⟨op, graph, edge⟩ := exists_functionGraph E model (operationFormula join) Fin.elim0 square total
  have edgeSpec (p C : M) : EdgeSpec E op p C ↔ E p square ∧
      ∃ A B, OrderedPairSpec E p A B ∧ SetOperation E join A B C := by
    have h := edge p C
    rw [env] at h
    exact (realize_edge E ![op, p, C] 0 1 2).symm.trans
      (h.trans (and_congr_right fun _ => realize_operationFormula E join p C))
  have maps : Realize E ![op, square, power] (mapsTo 0 1 2) := by
    apply (realize_mapsTo E ![op, square, power] 0 1 2).mpr
    refine ⟨graph, ?_⟩
    intro p C hp edgeC
    obtain ⟨_, A, B, ordered, spec⟩ := (edgeSpec p C).mp edgeC
    obtain ⟨A', B', hA, hB, ordered'⟩ := (cartSpec p).mp hp
    obtain ⟨eqA, eqB⟩ := orderedPair_injective E ordered' ordered
    have subA : ∀ x, E x A → E x space := eqA ▸ (powerSpec A').mp hA
    have subB : ∀ x, E x B → E x space := eqB ▸ (powerSpec B').mp hB
    apply (powerSpec C).mpr
    intro x hx
    have members := (spec x).mp hx
    cases join with
    | false => exact subA x members.1
    | true => exact members.elim (subA x) (subB x)
  refine ⟨op, maps, ?_⟩
  intro A B C hA hB
  constructor
  · rintro ⟨p, ordered, edgeC⟩
    obtain ⟨_, A', B', ordered', spec⟩ := (edgeSpec p C).mp edgeC
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E ordered' ordered
    exact spec
  · intro spec
    obtain ⟨p, ordered⟩ := orderedPair_exists E model A B
    have hp : E p square := (cartSpec p).mpr ⟨A, B, hA, hB, ordered⟩
    exact ⟨p, ordered, (edgeSpec p C).mpr ⟨hp, A, B, ordered, spec⟩⟩

/-- The model has a function table for relative complement on its powerset. -/
theorem exists_complementPowersetOperation (model : Models E ZF)
    {space power : M}
    (powerSpec : ∀ A, E A power ↔ ∀ x, E x A → E x space) :
    ∃ op, Realize E ![op, power, power] (mapsTo 0 1 2) ∧
      ∀ A B, E A power → (EdgeSpec E op A B ↔ Complement E space A B) := by
  let p : Formula 3 := complementFormula 0 1 2
  have total (A : M) (_ : E A power) :
      ∃! B, Realize E (Fin.snoc (Fin.snoc ![space] A) B) p := by
    obtain ⟨B, comp, unique⟩ := existsUnique_complement E model space A
    refine ⟨B, ?_, ?_⟩
    · exact (realize_complementFormula E _ 0 1 2).mpr comp
    · intro other h
      exact unique other ((realize_complementFormula E _ 0 1 2).mp h)
  obtain ⟨op, graph, edges⟩ := exists_functionGraph E model p ![space] power total
  have spec (A B : M) : EdgeSpec E op A B ↔ E A power ∧ Complement E space A B :=
    (realize_edge E ![op, A, B] 0 1 2).symm.trans
      ((edges A B).trans (and_congr_right fun _ => realize_complementFormula E _ 0 1 2))
  have maps : Realize E ![op, power, power] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![op, power, power] 0 1 2).mpr
      ⟨graph, fun A B _ edge => (powerSpec B).mpr fun x hx =>
        (((spec A B).mp edge).2 x |>.mp hx).1⟩
  exact ⟨op, maps, fun A B hA => (spec A B).trans (and_iff_right hA)⟩

/-- Every model of ZF contains a powerset with internal complement,
intersection and union function tables. -/
theorem exists_powersetOperations (model : Models E ZF) (space : M) :
    ∃ power square complement meet join,
      (∀ A, E A power ↔ ∀ x, E x A → E x space) ∧
      Realize E ![square, power, power] (cartesian 0 1 2) ∧
      Realize E ![complement, power, power] (mapsTo 0 1 2) ∧
      Realize E ![meet, square, power] (mapsTo 0 1 2) ∧
      Realize E ![join, square, power] (mapsTo 0 1 2) ∧
      (∀ A B, E A power → (EdgeSpec E complement A B ↔ Complement E space A B)) ∧
      (∀ A B C, E A power → E B power →
        (StepValue E meet A B C ↔ SetOperation E false A B C)) ∧
      ∀ A B C, E A power → E B power →
        (StepValue E join A B C ↔ SetOperation E true A B C) := by
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model space
  obtain ⟨square, cart⟩ := exists_cartesian E model power power
  obtain ⟨complement, compMaps, compSpec⟩ :=
    exists_complementPowersetOperation E model powerSpec
  obtain ⟨meet, meetMaps, meetSpec⟩ :=
    exists_binaryPowersetOperation E model powerSpec cart false
  obtain ⟨join, joinMaps, joinSpec⟩ :=
    exists_binaryPowersetOperation E model powerSpec cart true
  exact ⟨power, square, complement, meet, join, powerSpec, cart, compMaps, meetMaps,
    joinMaps, compSpec, meetSpec, joinSpec⟩

/-- The internal meet and join operations are commutative and associative. -/
theorem setOperation_comm_assoc (model : Models E ZF) {join : Bool}
    {A B C AB BA BC left right : M}
    (ab : SetOperation E join A B AB) (ba : SetOperation E join B A BA)
    (bc : SetOperation E join B C BC) (l : SetOperation E join AB C left)
    (r : SetOperation E join A BC right) :
    AB = BA ∧ left = right := by
  constructor
  · apply model_extensionality E model
    intro x
    rw [ab x, ba x]
    cases join <;> simp [and_comm, or_comm]
  · apply model_extensionality E model
    intro x
    rw [l x, r x, ab x, bc x]
    cases join <;> simp [and_assoc, or_assoc]

/-- Intersection distributes over union for internally presented sets. -/
theorem intersection_distributes_over_union (model : Models E ZF)
    {A B C BC left AB AC right : M}
    (bc : SetOperation E true B C BC) (l : SetOperation E false A BC left)
    (ab : SetOperation E false A B AB) (ac : SetOperation E false A C AC)
    (r : SetOperation E true AB AC right) : left = right := by
  apply model_extensionality E model
  intro x
  rw [l x, r x, bc x, ab x, ac x]
  change (E x A ∧ (E x B ∨ E x C)) ↔
    (E x A ∧ E x B) ∨ (E x A ∧ E x C)
  tauto

/-- A set and its relative complement are disjoint and cover the space. -/
theorem complement_partition (model : Models E ZF)
    {space A B meet join empty : M}
    (sub : ∀ x, E x A → E x space) (comp : Complement E space A B)
    (hm : SetOperation E false A B meet) (hj : SetOperation E true A B join)
    (emptySpec : ∀ x, ¬ E x empty) :
    meet = empty ∧ join = space := by
  classical
  constructor
  · apply model_extensionality E model
    intro x
    rw [hm x, comp x]
    change (E x A ∧ (E x space ∧ ¬ E x A)) ↔ E x empty
    exact ⟨fun h => (h.2.2 h.1).elim, fun h => (emptySpec x h).elim⟩
  · apply model_extensionality E model
    intro x
    rw [hj x, comp x]
    change (E x A ∨ (E x space ∧ ¬ E x A)) ↔ E x space
    constructor
    · rintro (h | h)
      · exact sub x h
      · exact h.1
    · intro hx
      by_cases ha : E x A
      · exact Or.inl ha
      · exact Or.inr ⟨hx, ha⟩

end OAI.PartitionConsistency.InternalPowersetOperations
