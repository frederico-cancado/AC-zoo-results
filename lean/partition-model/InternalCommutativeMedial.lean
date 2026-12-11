import InternalCommutativeFold

/-! The four-term interchange law for an internal commutative group. -/

namespace OAI.PartitionConsistency.InternalCommutativeMedial

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalWordFold InternalGroupTable

variable {M : Type*} (E : M → M → Prop)

/-- `(a + b) + (c + d) = (a + c) + (b + d)` for supplied internal
operation-table values. -/
theorem commutative_medial (model : Models E ZF)
    {carrier square op zero a b c d ab cd ac bd left right : M}
    (group : GroupTable E carrier square op zero)
    (comm : ∀ x y xy yx, E x carrier → E y carrier →
      StepValue E op x y xy → StepValue E op y x yx → xy = yx)
    (ha : E a carrier) (hb : E b carrier) (hc : E c carrier) (hd : E d carrier)
    (hab : StepValue E op a b ab) (hcd : StepValue E op c d cd)
    (hac : StepValue E op a c ac) (hbd : StepValue E op b d bd)
    (hleft : StepValue E op ab cd left) (hright : StepValue E op ac bd right) : left = right := by
  have cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2) :=
    (realize_cartesian E ![square, carrier, carrier] 0 1 2).mpr
      ((realize_cartesian E ![square, carrier] 0 1 1).mp group.2.1)
  have resultIn {x y z : M} (hx : E x carrier) (hy : E y carrier) (step : StepValue E op x y z) : E z carrier := by
    obtain ⟨pair, spec, edge⟩ := step
    have pairIn := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart pair).mpr ⟨x, y, hx, hy, spec⟩
    exact ((realize_mapsTo E ![op, square, carrier] 0 1 2).mp group.2.2.1).2 pair z pairIn edge
  have hcdIn := resultIn hc hd hcd
  have hbdIn := resultIn hb hd hbd
  obtain ⟨bc, ⟨bcIn, hbc⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hb hc
  obtain ⟨cb, ⟨_, hcb⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hc hb
  have same := comm b c bc cb hb hc hbc hcb
  subst cb
  obtain ⟨bcd, ⟨bcdIn, hbcd⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 bcIn hd
  obtain ⟨b_cd, ⟨_, hb_cd⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hb hcdIn
  have eqB := group.2.2.2.1 b c d bc cd bcd b_cd hb hc hd hbc hcd hbcd hb_cd
  subst b_cd
  obtain ⟨c_bd, ⟨_, hc_bd⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 hc hbdIn
  have eqC := group.2.2.2.1 c b d bc bd bcd c_bd hc hb hd hcb hbd hbcd hc_bd
  subst c_bd
  obtain ⟨out, ⟨_, hout⟩, _⟩ := existsUnique_stepValue E model cart group.2.2.1 ha bcdIn
  have leftEq := group.2.2.2.1 a b cd ab bcd left out ha hb hcdIn hab hb_cd hleft hout
  have rightEq := group.2.2.2.1 a c bd ac bcd right out ha hc hbdIn hac hc_bd hright hout
  exact leftEq.trans rightEq.symm

#print axioms commutative_medial

end OAI.PartitionConsistency.InternalCommutativeMedial
