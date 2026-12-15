import InternalTwoField
import InternalEvaluationHomomorphism
import Mathlib.Data.Fintype.Prod

/-!
# A finite detector for the Nielsen–Schreier argument

We construct the unitriangular group of degree three over the two-element
field inside an arbitrary model of ZF. In coordinates (x,y,z), projecting
to x is a homomorphism. The z coordinate becomes a homomorphism on its
kernel and distinguishes the marker T from its conjugate by A.

All carriers, operation tables and coordinate graphs below are model sets.
The finite external labels only enumerate their entries.
-/

namespace OAI.PartitionConsistency.InternalNSDetector

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalSetOperations InternalWordFold InternalGroupTable InternalEvaluationHomomorphism
  InternalTwoField

variable {M : Type*} (E : M → M → Prop)

private theorem exists_image {ι : Type} [Fintype ι] (model : Models E ZF) (f : ι → M) :
    ∃ S, ∀ x, E x S ↔ ∃ i, f i = x := by
  classical
  obtain ⟨S, hs⟩ := exists_listSet E model ((Finset.univ : Finset ι).toList.map f)
  exact ⟨S, fun x => by simp [hs]⟩

/-- The graph of a map given by a finite table exists in the model. -/
private theorem exists_table {ι : Type} [Fintype ι] (model : Models E ZF)
    {source target : M} (enc out : ι → M) (inj : Function.Injective enc)
    (domain : ∀ x, E x source ↔ ∃ i, enc i = x) (range : ∀ i, E (out i) target) :
    ∃ g, Realize E ![g, source, target] (mapsTo 0 1 2) ∧
      ∀ x y, EdgeSpec E g x y ↔ ∃ i, enc i = x ∧ out i = y := by
  classical
  let entry (i : ι) := Classical.choose (orderedPair_exists E model (enc i) (out i))
  have pair (i : ι) : OrderedPairSpec E (entry i) (enc i) (out i) :=
    Classical.choose_spec (orderedPair_exists E model (enc i) (out i))
  obtain ⟨g, hg⟩ := exists_image E model entry
  have edge (x y : M) : EdgeSpec E g x y ↔ ∃ i, enc i = x ∧ out i = y := by
    constructor
    · rintro ⟨p, hp, op⟩
      obtain ⟨i, rfl⟩ := (hg p).mp hp
      exact ⟨i, orderedPair_injective E (pair i) op⟩
    · rintro ⟨i, rfl, rfl⟩
      exact ⟨entry i, (hg _).mpr ⟨i, rfl⟩, pair i⟩
  have graph : Realize E ![g, source] (functionOn 0 1) := by
    apply (realize_functionOn E ![g, source] 0 1).mpr
    constructor
    · intro p hp
      obtain ⟨i, rfl⟩ := (hg p).mp hp
      exact ⟨enc i, (domain _).mpr ⟨i, rfl⟩, out i, pair i⟩
    · intro x hx
      obtain ⟨i, rfl⟩ := (domain _).mp hx
      refine ⟨out i, (edge _ _).mpr ⟨i, rfl, rfl⟩, ?_⟩
      intro y hy
      obtain ⟨j, same, rfl⟩ := (edge _ _).mp hy
      exact congrArg out (inj same)
  refine ⟨g, (realize_mapsTo E ![g, source, target] 0 1 2).mpr ⟨graph, ?_⟩, edge⟩
  intro x y _ hy
  obtain ⟨i, _, rfl⟩ := (edge x y).mp hy
  exact range i

private theorem exists_binaryTable {ι : Type} [Fintype ι] (model : Models E ZF)
    {carrier : M} (enc : ι → M) (inj : Function.Injective enc)
    (domain : ∀ x, E x carrier ↔ ∃ i, enc i = x) (mul : ι → ι → ι) :
    ∃ square op, Realize E ![square, carrier] (cartesian 0 1 1) ∧
      Realize E ![op, square, carrier] (mapsTo 0 1 2) ∧
      ∀ a b r, StepValue E op (enc a) (enc b) r ↔ r = enc (mul a b) := by
  classical
  obtain ⟨square, hSquare⟩ := exists_cartesian E model carrier carrier
  have cart := (realize_cartesian E ![square, carrier, carrier] 0 1 2).mp hSquare
  let pair (i : ι × ι) := Classical.choose (orderedPair_exists E model (enc i.1) (enc i.2))
  have spec (i : ι × ι) : OrderedPairSpec E (pair i) (enc i.1) (enc i.2) :=
    Classical.choose_spec (orderedPair_exists E model (enc i.1) (enc i.2))
  have pairInj : Function.Injective pair := by
    intro i j h
    obtain ⟨h1, h2⟩ := orderedPair_injective E (spec i) (h.symm ▸ spec j)
    exact Prod.ext (inj h1) (inj h2)
  have pairDomain (p : M) : E p square ↔ ∃ i, pair i = p := by
    constructor
    · intro hp
      obtain ⟨x, y, hx, hy, hxy⟩ := (cart p).mp hp
      obtain ⟨a, rfl⟩ := (domain x).mp hx
      obtain ⟨b, rfl⟩ := (domain y).mp hy
      exact ⟨(a, b), orderedPair_unique E model (spec (a, b)) hxy⟩
    · rintro ⟨i, rfl⟩
      exact (cart _).mpr ⟨_, _, (domain _).mpr ⟨i.1, rfl⟩, (domain _).mpr ⟨i.2, rfl⟩, spec i⟩
  obtain ⟨op, maps, edges⟩ := exists_table E model (target := carrier)
    pair (fun i => enc (mul i.1 i.2)) pairInj pairDomain
    (fun i => (domain _).mpr ⟨mul i.1 i.2, rfl⟩)
  refine ⟨square, op, (realize_cartesian E ![square, carrier] 0 1 1).mpr cart, maps, ?_⟩
  intro a b r
  constructor
  · rintro ⟨p, hp, edge⟩
    obtain ⟨i, rfl, rfl⟩ := (edges _ _).mp edge
    obtain ⟨ha, hb⟩ := orderedPair_injective E (spec i) hp
    exact congrArg₂ (fun u v => enc (mul u v)) (inj ha) (inj hb)
  · rintro rfl
    exact ⟨pair (a, b), spec (a, b), (edges _ _).mpr ⟨(a, b), rfl, rfl⟩⟩

private abbrev D8 := Bool × Bool × Bool

private def mul (a b : D8) : D8 :=
  (a.1 ^^ b.1, a.2.1 ^^ b.2.1, a.2.2 ^^ b.2.2 ^^ (a.1 && b.2.1))

private def inv (a : D8) : D8 :=
  (a.1, a.2.1, a.2.2 ^^ (a.1 && a.2.1))

private def ident : D8 := (false, false, false)

private theorem mul_assoc (a b c : D8) : mul (mul a b) c = mul a (mul b c) := by
  simp only [mul, Bool.and_xor_distrib_left, Bool.and_xor_distrib_right, Bool.xor_assoc]
  have exchange : ∀ a b c d : Bool, (a ^^ (b ^^ (c ^^ d))) = (b ^^ (d ^^ (a ^^ c))) := by decide
  rw [exchange (a.1 && b.2.1) c.2.2 (a.1 && c.2.1) (b.1 && c.2.1)]

private theorem mul_ident (a : D8) : mul ident a = a ∧ mul a ident = a := by
  simp [mul, ident]

private theorem mul_inv (a : D8) : mul (inv a) a = ident ∧ mul a (inv a) = ident := by
  rcases a with ⟨x, y, z⟩
  cases x <;> cases y <;> cases z <;> exact ⟨rfl, rfl⟩

private theorem exists_D8 (model : Models E ZF) {zero one : M} (hne : zero ≠ one) :
    ∃ (enc : D8 → M) (carrier square op : M), GroupTable E carrier square op (enc ident) ∧
      Function.Injective enc ∧ (∀ x, E x carrier ↔ ∃ i, enc i = x) ∧
      ∀ a b r, StepValue E op (enc a) (enc b) r ↔ r = enc (mul a b) := by
  classical
  let bit (x : Bool) := if x then one else zero
  have bitInj : Function.Injective bit := by
    intro x y h
    cases x <;> cases y
    · rfl
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · rfl
  let pair (x y : M) := Classical.choose (orderedPair_exists E model x y)
  have spec (x y : M) : OrderedPairSpec E (pair x y) x y :=
    Classical.choose_spec (orderedPair_exists E model x y)
  have pairInj {x y x' y' : M} (h : pair x y = pair x' y') : x = x' ∧ y = y' :=
    orderedPair_injective E (spec x y) (h.symm ▸ spec x' y')
  let enc (a : D8) := pair (bit a.1) (pair (bit a.2.1) (bit a.2.2))
  have inj : Function.Injective enc := by
    intro a b h
    obtain ⟨hx, hyz⟩ := pairInj h
    obtain ⟨hy, hz⟩ := pairInj hyz
    exact Prod.ext (bitInj hx) (Prod.ext (bitInj hy) (bitInj hz))
  obtain ⟨carrier, domain⟩ := exists_image E model enc
  have mem (a : D8) : E (enc a) carrier := (domain _).mpr ⟨a, rfl⟩
  obtain ⟨square, op, cart, maps, step⟩ := exists_binaryTable E model enc inj domain mul
  refine ⟨enc, carrier, square, op, ⟨mem ident, cart, maps, ?_, ?_, ?_⟩, inj, domain, step⟩
  · intro x y z xy yz l r hx hy hz hxy hyz hl hr
    obtain ⟨a, rfl⟩ := (domain _).mp hx
    obtain ⟨b, rfl⟩ := (domain _).mp hy
    obtain ⟨c, rfl⟩ := (domain _).mp hz
    obtain rfl := (step a b _).mp hxy
    obtain rfl := (step b c _).mp hyz
    rw [(step _ _ _).mp hl, (step _ _ _).mp hr, mul_assoc]
  · intro x hx
    obtain ⟨a, rfl⟩ := (domain _).mp hx
    exact ⟨(step _ _ _).mpr (congrArg enc (mul_ident a).1.symm),
      (step _ _ _).mpr (congrArg enc (mul_ident a).2.symm)⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := (domain _).mp hx
    exact ⟨enc (inv a), mem _, (step _ _ _).mpr (congrArg enc (mul_inv a).2.symm),
      (step _ _ _).mpr (congrArg enc (mul_inv a).1.symm)⟩

/-- An internal group with a homomorphism to the two-element group and a
second coordinate which is multiplicative on the kernel of the first.
The generator outside the distinguished block is sent to the identity e. -/
structure Detector (C add zero one D square op e proj z A T AT q : M) : Prop where
  group : GroupTable E D square op e
  projHom : GroupHomomorphism E D C op add e zero proj
  zMaps : Realize E ![z, D, C] (mapsTo 0 1 2)
  zUnit : EdgeSpec E z e zero
  zMul : ∀ x y w a b c, StepValue E op x y w →
    EdgeSpec E proj x zero → EdgeSpec E proj y zero →
    EdgeSpec E z x a → EdgeSpec E z y b → EdgeSpec E z w c → StepValue E add a b c
  aMem : E A D
  tMem : E T D
  projA : EdgeSpec E proj A one
  projT : EdgeSpec E proj T zero
  zT : EdgeSpec E z T zero
  aa : StepValue E op A A e
  tt : StepValue E op T T e
  atStep : StepValue E op A T AT
  ata : StepValue E op AT A q
  zQ : EdgeSpec E z q one

/-- The detector exists for any specified two-element group with its given
XOR table. The elements A and T are (1,0,0) and (0,1,0), respectively. -/
theorem exists_detector (model : Models E ZF) {C add zero one : M} (hne : zero ≠ one)
    (bits : PairSpec E C zero one)
    (xorStep : ∀ a b : Bool, StepValue E add (if a then one else zero)
      (if b then one else zero) (if Bool.xor a b then one else zero)) :
    ∃ D square op e proj z A T AT q, Detector E C add zero one D square op e proj z A T AT q := by
  let bit (b : Bool) := if b then one else zero
  have bitMem (b : Bool) : E (bit b) C := by
    rw [bits]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨enc, D, square, op, group, inj, domain, step⟩ := exists_D8 E model hne
  obtain ⟨proj, projMaps, projEdges⟩ := exists_table E model
    enc (fun i => bit i.1) inj domain (fun i => bitMem i.1)
  obtain ⟨z, zMaps, zEdges⟩ := exists_table E model
    enc (fun i => bit i.2.2) inj domain (fun i => bitMem i.2.2)
  have first (a : D8) : EdgeSpec E proj (enc a) (bit a.1) :=
    (projEdges _ _).mpr ⟨a, rfl, rfl⟩
  have last (a : D8) : EdgeSpec E z (enc a) (bit a.2.2) :=
    (zEdges _ _).mpr ⟨a, rfl, rfl⟩
  have hom : GroupHomomorphism E D C op add (enc ident) zero proj := by
    refine ⟨projMaps, first ident, ?_⟩
    intro x y w a b c hxy hx hy hw
    obtain ⟨i, rfl, rfl⟩ := (projEdges _ _).mp hx
    obtain ⟨j, rfl, rfl⟩ := (projEdges _ _).mp hy
    obtain ⟨k, rfl, rfl⟩ := (projEdges _ _).mp hw
    obtain rfl := inj ((step _ _ _).mp hxy)
    exact xorStep i.1 j.1
  let A : D8 := (true, false, false)
  let T : D8 := (false, true, false)
  let AT := mul A T
  let q := mul AT A
  refine ⟨D, square, op, enc ident, proj, z, enc A, enc T, enc AT, enc q,
    ⟨group, hom, zMaps, last ident, ?_, (domain _).mpr ⟨A, rfl⟩, (domain _).mpr ⟨T, rfl⟩,
     first A, first T, last T, (step _ _ _).mpr rfl, (step _ _ _).mpr rfl,
     (step _ _ _).mpr rfl, (step _ _ _).mpr rfl, last q⟩⟩
  intro x y w a b c hxy xZero _ hx hy hw
  obtain ⟨i, rfl, rfl⟩ := (zEdges _ _).mp hx
  obtain ⟨j, rfl, rfl⟩ := (zEdges _ _).mp hy
  obtain ⟨k, rfl, rfl⟩ := (zEdges _ _).mp hw
  obtain rfl := inj ((step _ _ _).mp hxy)
  obtain ⟨i', hi, hi'⟩ := (projEdges _ _).mp xZero
  have eq := inj hi
  subst i'
  have iZero : i.1 = false := by
    cases h : i.1
    · rfl
    · rw [h] at hi'
      exact (hne hi'.symm).elim
  change StepValue E add (bit i.2.2) (bit j.2.2)
    (bit (i.2.2 ^^ j.2.2 ^^ (i.1 && j.2.1)))
  rw [iZero, Bool.false_and, Bool.xor_false]
  exact xorStep i.2.2 j.2.2

/-- Any internal homomorphism with image in the first coordinate's kernel
can be composed with z to yield a homomorphism into the two-element group. -/
theorem Detector.exists_zHom (model : Models E ZF)
    {C add zero one D square op e proj z A T AT q H m u f : M}
    (det : Detector E C add zero one D square op e proj z A T AT q)
    (h : GroupHomomorphism E H D m op u e f)
    (zeroImage : ∀ x y, EdgeSpec E f x y → EdgeSpec E proj y zero) :
    ∃ g, GroupHomomorphism E H C m add u zero g ∧
      ∀ x v, EdgeSpec E g x v ↔ E x H ∧ ∃ y, EdgeSpec E f x y ∧ EdgeSpec E z y v := by
  obtain ⟨g, maps, edges⟩ := exists_composition E model h.1 det.zMaps
  have uMem := InternalWordInduction.edge_mem_domain E
    ((realize_mapsTo E ![f, H, D] 0 1 2).mp h.1).1 h.2.1
  refine ⟨g, ⟨maps, (edges _ _).mpr ⟨uMem, e, h.2.1, det.zUnit⟩, ?_⟩, edges⟩
  intro x y w a b c mul hx hy hw
  obtain ⟨_, l, hl, zl⟩ := (edges _ _).mp hx
  obtain ⟨_, r, hr, zr⟩ := (edges _ _).mp hy
  obtain ⟨_, p, hp, zp⟩ := (edges _ _).mp hw
  exact det.zMul l r p a b c (h.2.2 x y w l r p mul hl hr hp)
    (zeroImage _ _ hl) (zeroImage _ _ hr) zl zr zp

/-- The additive group of the internal two-element field, with all four
entries of its operation table identified. -/
theorem exists_xorGroup (model : Models E ZF) :
    ∃ C square add zero one, GroupTable E C square add zero ∧ zero ≠ one ∧
      PairSpec E C zero one ∧ ∀ a b : Bool, StepValue E add
        (if a then one else zero) (if b then one else zero) (if Bool.xor a b then one else zero) := by
  obtain ⟨C, square, add, mul, zero, one, field, pair⟩ := exists_twoField E model
  have group := field.scalarLaws.addGroup
  have hOne := field.scalarLaws.oneIn
  refine ⟨C, square, add, zero, one, group, field.distinct, pair, ?_⟩
  intro a b
  cases a <;> cases b
  · exact (group.2.2.2.2.1 zero group.1).1
  · exact (group.2.2.2.2.1 one hOne).1
  · exact (group.2.2.2.2.1 one hOne).2
  · obtain ⟨v, hv, h, _⟩ := group.2.2.2.2.2 one hOne
    rcases (pair v).mp hv with h0 | h1
    · subst v
      exact (field.distinct (field.scalarLaws.addComm one zero zero one hOne group.1
        h (group.2.2.2.2.1 one hOne).1)).elim
    · subst v
      exact h

end OAI.PartitionConsistency.InternalNSDetector
