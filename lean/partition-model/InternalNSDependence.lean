import InternalNSGeneration
import InternalFiniteUnions

/-!
# Finite determination of families of evaluations

The parameters of the family are sets. Agreement of two parameters on
an internally finite set determines the value of their homomorphisms
on a given element. The determining set may depend on the element, and
no simultaneous selection of such sets is made.
-/

namespace OAI.PartitionConsistency.InternalNSDependence

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalSignedLetterValues
  InternalNSPrinciples InternalNSGeneration InternalSetOperations InternalFiniteSets
  InternalFiniteRanges InternalFiniteUnions

variable {M : Type*} (E : M → M → Prop)

def Agree (F S T : M) : Prop := ∀ a, E a F → (E a S ↔ E a T)

def Determined (family x : M) : Prop :=
  ∃ F, Realize E ![F] finiteFormula ∧
    ∀ S T f g y, EdgeSpec E family S f → EdgeSpec E family T g →
      Agree E F S T → EdgeSpec E f x y → EdgeSpec E g x y

private def agree {n : ℕ} (F S T : Fin n) : Formula n :=
  rename ![F, S, T] (.all ((Formula.mem 3 0).imp
    ((Formula.mem 3 1).iff (Formula.mem 3 2))) : Formula 3)

private theorem realize_agree {n : ℕ} (v : Fin n → M) (F S T : Fin n) :
    Realize E v (agree F S T) ↔ Agree E (v F) (v S) (v T) := by
  simp only [agree, Agree, realize_rename, Realize]
  exact forall_congr' fun _ => imp_congr_right fun _ => iff_def.symm

private def determined : Formula 2 :=
  let body : Formula 8 := (edge 0 3 5).imp ((edge 0 4 6).imp
    ((agree 2 3 4).imp ((edge 5 1 7).imp (edge 6 1 7))))
  .ex ((finiteSet 2).conj (.all (.all (.all (.all (.all body))))))

private theorem realize_determined (family x : M) :
    Realize E (Fin.snoc ![family] x) determined ↔ Determined E family x := by
  simp only [determined, Determined, Realize, realize_finiteSet, realize_edge, realize_agree]
  rfl

theorem determined_single (model : Models E ZF) {family x : M} (a : M)
    (dep : ∀ S T f g y, EdgeSpec E family S f → EdgeSpec E family T g →
      (E a S ↔ E a T) → EdgeSpec E f x y → EdgeSpec E g x y) : Determined E family x := by
  obtain ⟨z, hz⟩ := model emptySet IsZFAxiom.emptySet
  have empty : EmptySpec E z := hz
  obtain ⟨F, spec⟩ := exists_adjoin E model z a
  exact ⟨F, adjoin_is_finite E model (empty_is_finite E model empty) (empty a) spec,
    fun S T f g y hf hg same => dep S T f g y hf hg (same a ((spec a).mpr (.inr rfl)))⟩

/-- Finite determination is inherited from arbitrary generators of an
internal free group by all elements, even in a nonstandard model. -/
theorem determined_all (model : Models E ZF) {B G gs m e gen D ds n d family : M}
    (grp : GroupTable E G gs m e) (free : FreeOn E B G m e gen)
    (target : GroupTable E D ds n d)
    (homs : ∀ S f, EdgeSpec E family S f → GroupHomomorphism E G D m n e d f)
    (letters : ∀ a x, EdgeSpec E gen a x → Determined E family x) :
    ∀ x, E x G → Determined E family x := by
  obtain ⟨J, raw⟩ := (realize_separation E determined).mp
    (model _ (IsZFAxiom.separation determined)) ![family] G
  have spec (x : M) : E x J ↔ E x G ∧ Determined E family x :=
    (raw x).trans (and_congr Iff.rfl (realize_determined E family x))
  have unit : E e J := by
    obtain ⟨z, hz⟩ := model emptySet IsZFAxiom.emptySet
    refine (spec e).mpr ⟨grp.1, z, empty_is_finite E model hz, ?_⟩
    intro S T f g y hf hg _ ey
    have h := homs S f hf
    exact (single E h.1 h.2.1 ey) ▸ (homs T g hg).2.1
  have mul (x y z : M) (hx : E x J) (hy : E y J) (step : StepValue E m x y z) : E z J := by
    obtain ⟨xG, F, finF, dx⟩ := (spec x).mp hx
    obtain ⟨yG, K, finK, dy⟩ := (spec y).mp hy
    obtain ⟨U, un⟩ := exists_binaryUnion E model F K
    have zG := (prod_mem E grp step).2.2
    refine (spec z).mpr ⟨zG, U, finite_union E model finF finK un, ?_⟩
    intro S T f g c hf hg same zc
    have h := homs S f hf
    have k := homs T g hg
    obtain ⟨a, xa⟩ := val E h.1 xG
    obtain ⟨b, yb⟩ := val E h.1 yG
    obtain ⟨c', zc'⟩ := val E k.1 zG
    have xa' := dx S T f g a hf hg (fun i hi => same i ((un i).mpr (.inl hi))) xa
    have yb' := dy S T f g b hf hg (fun i hi => same i ((un i).mpr (.inr hi))) yb
    have eq := prod_eq E model target (k.2.2 x y z a b c' step xa' yb' zc')
      (h.2.2 x y z a b c step xa yb zc)
    exact eq ▸ zc'
  have inv (x y : M) (hx : E x J) (hy : E y G)
      (xy : StepValue E m x y e) (yx : StepValue E m y x e) : E y J := by
    obtain ⟨xG, F, finF, dx⟩ := (spec x).mp hx
    refine (spec y).mpr ⟨hy, F, finF, ?_⟩
    intro S T f g b hf hg same yb
    have h := homs S f hf
    have k := homs T g hg
    obtain ⟨a, xa⟩ := val E h.1 xG
    obtain ⟨c, yc⟩ := val E k.1 hy
    have xa' := dx S T f g a hf hg same xa
    have eq := groupInverse_unique E target (ran E h.1 xa) (ran E k.1 yc) (ran E h.1 yb)
      (k.2.2 y x e c a d yx yc xa' k.2.1) (h.2.2 x y e a b d xy xa yb h.2.1)
    exact eq ▸ yc
  have full := generated E model grp free (fun x hx => ((spec x).mp hx).1) unit mul inv
    (fun a x hx => (spec x).mpr ⟨ran E (free.maps E) hx, letters a x hx⟩)
  exact fun x hx => ((spec x).mp (full x hx)).2

end OAI.PartitionConsistency.InternalNSDependence
