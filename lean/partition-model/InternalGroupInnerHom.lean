import InternalGroupBridge
import InternalGroupConjugation
import InternalEvaluationHomomorphism

/-! Inner automorphisms represented by internal function graphs. -/

namespace OAI.PartitionConsistency.InternalGroupInnerHom

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalWordFold
  InternalGroupTable InternalGroupBridge InternalGroupConjugation InternalSignedLetterValues
  InternalEvaluationHomomorphism

variable {M : Type*} (E : M → M → Prop)

def innerFormula : Formula 6 := rename ![0, 1, 2, 4, 3, 5] conjugatesFormula

theorem realize_innerFormula (carrier op unit fixed x result : M) :
    Realize E (Fin.snoc (Fin.snoc ![carrier, op, unit, fixed] x) result) innerFormula ↔
      Conjugates E carrier op unit x fixed result := by
  have env : (Fin.snoc (Fin.snoc ![carrier, op, unit, fixed] x) result) ∘ ![0, 1, 2, 4, 3, 5] =
      Fin.snoc (Fin.snoc ![carrier, op, unit, x] fixed) result := by
    funext i
    fin_cases i <;> rfl
  rw [innerFormula, realize_rename, env, realize_conjugatesFormula]

/-- A raw internal conjugation relation agrees with the interpreted group
operation on its external carrier. -/
theorem conjugates_iff_group (model : Models E ZF) {carrier square op unit : M}
    (group : GroupTable E carrier square op unit) (fixed x result : Carrier E (carrier := carrier)) :
    letI := groupStructure E model group
    Conjugates E carrier op unit x fixed result ↔ result = fixed * x * fixed⁻¹ := by
  let := groupStructure E model group
  constructor
  · rintro ⟨inv, intermediate, invIn, gi, ig, first, last⟩
    let inv' : Carrier E (carrier := carrier) := ⟨inv, invIn⟩
    have midIn : E intermediate carrier := by
      obtain ⟨pair, ordered, edge⟩ := first
      have hp := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp (cart E group) pair).mpr
        ⟨fixed, x, fixed.property, x.property, ordered⟩
      exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1).2 pair intermediate hp edge
    let mid : Carrier E (carrier := carrier) := ⟨intermediate, midIn⟩
    have invEq : inv' = fixed⁻¹ := by
      have mulEq := (group_mul_spec E model group fixed inv' (unitEl E group)).mp gi
      exact (inv_eq_of_mul_eq_one_right mulEq).symm
    have midEq := (group_mul_spec E model group fixed x mid).mp first
    have resultEq := (group_mul_spec E model group mid inv' result).mp last
    exact resultEq.symm.trans (by rw [midEq, invEq])
  · intro eq
    let inv := invOp E group fixed
    let mid := mulOp E model group fixed x
    refine ⟨inv, mid, inv.property, (inverse_spec E group fixed).2,
      (inverse_spec E group fixed).1, mul_spec E model group fixed x, ?_⟩
    have step := mul_spec E model group mid inv
    have same : mulOp E model group mid inv = result := by
      change fixed * x * fixed⁻¹ = result
      exact eq.symm
    exact (congrArg Subtype.val same) ▸ step

/-- Conjugation by a fixed internal element is an internal group homomorphism. -/
theorem exists_innerHom (model : Models E ZF) {carrier square op unit fixed : M}
    (group : GroupTable E carrier square op unit) (fixedIn : E fixed carrier) :
    ∃ hom, GroupHomomorphism E carrier carrier op op unit unit hom ∧
      ∀ x result, EdgeSpec E hom x result ↔ E x carrier ∧ Conjugates E carrier op unit x fixed result := by
  let := groupStructure E model group
  let fixed' : Carrier E (carrier := carrier) := ⟨fixed, fixedIn⟩
  have resultIn {a b c : M} (ha : E a carrier) (hb : E b carrier) (step : StepValue E op a b c) :
      E c carrier := by
    obtain ⟨pair, ordered, edge⟩ := step
    have hp := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp (cart E group) pair).mpr
      ⟨a, b, ha, hb, ordered⟩
    exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1).2 pair c hp edge
  have relationResult (x result : M) (hx : E x carrier) (h : Conjugates E carrier op unit x fixed result) :
      E result carrier := by
    obtain ⟨inv, mid, invIn, _, _, first, last⟩ := h
    exact resultIn (resultIn fixedIn hx first) invIn last
  have total (x : M) (hx : E x carrier) : ∃! result,
      Realize E (Fin.snoc (Fin.snoc ![carrier, op, unit, fixed] x) result) innerFormula := by
    let x' : Carrier E (carrier := carrier) := ⟨x, hx⟩
    let output : Carrier E (carrier := carrier) := fixed' * x' * fixed'⁻¹
    refine ⟨output, (realize_innerFormula E carrier op unit fixed x output).mpr
      ((conjugates_iff_group E model group fixed' x' output).mpr rfl), ?_⟩
    intro other h
    have relation := (realize_innerFormula E carrier op unit fixed x other).mp h
    let other' : Carrier E (carrier := carrier) := ⟨other, relationResult x other hx relation⟩
    have eq := (conjugates_iff_group E model group fixed' x' other').mp relation
    exact congrArg Subtype.val eq
  obtain ⟨hom, on, edges⟩ := exists_functionGraph E model innerFormula ![carrier, op, unit, fixed] carrier total
  have spec (x result : M) : EdgeSpec E hom x result ↔ E x carrier ∧ Conjugates E carrier op unit x fixed result :=
    (realize_edge E ![hom, x, result] 0 1 2).symm.trans
      ((edges x result).trans (and_congr_right fun _ => realize_innerFormula E carrier op unit fixed x result))
  have maps : Realize E ![hom, carrier, carrier] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![hom, carrier, carrier] 0 1 2).mpr
      ⟨on, fun x result hx edge => relationResult x result hx ((spec x result).mp edge).2⟩
  have elementEq (x y : M) (hx : E x carrier) (edge : EdgeSpec E hom x y) :
      let x' : Carrier E (carrier := carrier) := ⟨x, hx⟩
      let y' : Carrier E (carrier := carrier) := ⟨y, (realize_mapsTo E _ 0 1 2).mp maps |>.2 x y hx edge⟩
      y' = fixed' * x' * fixed'⁻¹ := by
    exact (conjugates_iff_group E model group fixed' ⟨x, hx⟩
      ⟨y, (realize_mapsTo E _ 0 1 2).mp maps |>.2 x y hx edge⟩).mp ((spec x y).mp edge).2
  have unitEdge : EdgeSpec E hom unit unit := by
    obtain ⟨y, edge, unique⟩ := ((realize_functionOn E ![hom, carrier] 0 1).mp on).2 unit group.1
    have yEq := elementEq unit y group.1 edge
    have identityEq : fixed' * (⟨unit, group.1⟩ : Carrier E (carrier := carrier)) * fixed'⁻¹ =
        ⟨unit, group.1⟩ := by
      change fixed' * (1 : Carrier E (carrier := carrier)) * fixed'⁻¹ = 1
      simp
    have eq : y = unit := congrArg Subtype.val (yEq.trans identityEq)
    exact eq ▸ edge
  refine ⟨hom, ⟨maps, unitEdge, ?_⟩, spec⟩
  intro x y z a b c sourceStep ex ey ez
  have xIn := ((spec x a).mp ex).1
  have yIn := ((spec y b).mp ey).1
  have zIn := ((spec z c).mp ez).1
  let x' : Carrier E (carrier := carrier) := ⟨x, xIn⟩
  let y' : Carrier E (carrier := carrier) := ⟨y, yIn⟩
  let z' : Carrier E (carrier := carrier) := ⟨z, zIn⟩
  let a' : Carrier E (carrier := carrier) := ⟨a, (realize_mapsTo E _ 0 1 2).mp maps |>.2 x a xIn ex⟩
  let b' : Carrier E (carrier := carrier) := ⟨b, (realize_mapsTo E _ 0 1 2).mp maps |>.2 y b yIn ey⟩
  let c' : Carrier E (carrier := carrier) := ⟨c, (realize_mapsTo E _ 0 1 2).mp maps |>.2 z c zIn ez⟩
  apply (group_mul_spec E model group a' b' c').mpr
  have sourceEq := (group_mul_spec E model group x' y' z').mp sourceStep
  have aEq := elementEq x a xIn ex
  have bEq := elementEq y b yIn ey
  have cEq := elementEq z c zIn ez
  change a' = fixed' * x' * fixed'⁻¹ at aEq
  change b' = fixed' * y' * fixed'⁻¹ at bEq
  change c' = fixed' * z' * fixed'⁻¹ at cEq
  rw [aEq, bEq, cEq, ← sourceEq]
  simp [mul_assoc]

end OAI.PartitionConsistency.InternalGroupInnerHom
