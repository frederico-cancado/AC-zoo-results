import CoherentClosureIsomorphism
import CoherentTorsorGraph

/-!
# Torsor compactness and uniqueness of supplied algebraic closures

The finite splitting subfields in §5 of Cançado's algebraic-closures
supplement form matching systems indexed by finite polynomial families.
Their isomorphisms form regular torsors under the source automorphisms.
This module constructs that inverse system and applies graph-valued
torsor compactness to obtain a global base-field isomorphism graph.
-/

namespace ACZoo.ClosureFromTorsors

open ACZoo.FiniteTorsors
open ACZoo.CoherentClosureIsomorphism
open ACZoo.CoherentClosureIsomorphism.PolynomialStage

universe u v

variable {K : Type u} {C D : Type v} [Field K] [Field C] [Field D] [Algebra K C] [Algebra K D]
variable [Algebra.IsAlgebraic K C] [Algebra.IsAlgebraic K D] [IsAlgClosed C] [IsAlgClosed D]

private abbrev Aut (F : PolynomialStage K) := (matchingSystem K C C).LocalIso F

private abbrev Iso (F : PolynomialStage K) := (matchingSystem K C D).LocalIso F

/-- Use the same algebra isomorphism group at every source stage. -/
private def autoGroup (F : PolynomialStage K) : GroupData (Aut (C := C) F) where
  mul g h := h.trans g
  one := AlgEquiv.refl
  inv g := g.symm
  mul_assoc _ _ _ := AlgEquiv.ext fun _ => rfl
  one_mul _ := AlgEquiv.ext fun _ => rfl
  mul_one _ := AlgEquiv.ext fun _ => rfl
  inv_mul g := AlgEquiv.ext g.symm_apply_apply
  mul_inv g := AlgEquiv.ext g.apply_symm_apply

private def precompose {F : PolynomialStage K} (g : Aut (C := C) F) (e : Iso (C := C) (D := D) F) :
    Iso (C := C) (D := D) F := g.symm.trans e

/-- Source automorphisms act freely and transitively by inverse precomposition. -/
private def regular (F : PolynomialStage K) :
    RegularAction (autoGroup (C := C) F) (Iso (C := C) (D := D) F) where
  act := precompose
  one_act _ := AlgEquiv.ext fun _ => rfl
  mul_act _ _ _ := AlgEquiv.ext fun _ => rfl
  transitive e f := ⟨e.trans f.symm, AlgEquiv.ext (fun x => e.apply_symm_apply (f x))⟩
  free e {g h} same := by
    have invEqual : g.symm = h.symm := AlgEquiv.ext fun x => e.injective
      (congrArg (fun a : Iso (C := C) (D := D) F => a x) same)
    simpa only [AlgEquiv.symm_symm] using congrArg AlgEquiv.symm invEqual

private noncomputable abbrev restrictAut {F G : PolynomialStage K} (h : F ≤ G) :=
  restrictIso (C := C) (D := C) h

omit [IsAlgClosed D] in
private theorem restrict_at {F G : PolynomialStage K} (h : F ≤ G)
    (e : Iso (C := C) (D := D) G) (x : F.generatedField C) :
    IntermediateField.inclusion (generatedField_mono D h) (restrictIso h e x) =
      e (IntermediateField.inclusion (generatedField_mono C h) x) :=
  restrictIso_agrees h e x

private noncomputable def restrictHom {F G : PolynomialStage K} (h : F ≤ G) :
    Hom (autoGroup (C := C) G) (autoGroup (C := C) F) where
  map := restrictAut h
  map_one := by
    refine AlgEquiv.ext fun x => (IntermediateField.inclusion_injective (generatedField_mono C h)) ?_
    exact restrict_at h (AlgEquiv.refl : Aut (C := C) G) x
  map_mul a b := by
    refine AlgEquiv.ext fun x => (IntermediateField.inclusion_injective (generatedField_mono C h)) ?_
    exact (restrict_at h (b.trans a) x).trans
      ((congrArg (fun y : G.generatedField C => a y) (restrict_at h b x).symm).trans
        (restrict_at h a (restrictAut h b x)).symm)

omit [IsAlgClosed D] in
private theorem restrict_equivariant {F G : PolynomialStage K} (h : F ≤ G)
    (g : Aut (C := C) G) (e : Iso (C := C) (D := D) G) :
    restrictIso h (precompose g e) = precompose (restrictAut h g) (restrictIso h e) := by
  refine AlgEquiv.ext fun x => (IntermediateField.inclusion_injective (generatedField_mono D h)) ?_
  let sourceIncl := IntermediateField.inclusion (generatedField_mono C h)
  let a := restrictAut h g
  have invCommutes : sourceIncl (a.symm x) = g.symm (sourceIncl x) := by
    apply g.injective
    exact (restrict_at h g (a.symm x)).symm.trans
      ((congrArg sourceIncl (a.apply_symm_apply x)).trans (g.apply_symm_apply _).symm)
  exact (restrict_at h (precompose g e) x).trans
    ((congrArg (fun y : G.generatedField C => e y) invCommutes.symm).trans
      (restrict_at h e (a.symm x)).symm)

private theorem graphFiniteOfFinite (A : Type v) [Finite A] : FinitelyGraphEncoded A := by
  let _ := Fintype.ofFinite A
  exact FinitelyEncoded.toGraph ⟨Fintype.card A, Fintype.equivFin A, (Fintype.equivFin A).injective⟩

def polynomialOrder (K : Type u) [Field K] : DirectedOrder (PolynomialStage K) where
  le := (· ≤ ·)
  refl := le_refl
  trans := le_trans
  upper := PolynomialStage.upper

/-- The matching splitting-field isomorphisms form a surjective inverse system of finite torsors. -/
noncomputable def splittingTorsors (K : Type u) (C D : Type v) [Field K] [Field C] [Field D]
    [Algebra K C] [Algebra K D] [Algebra.IsAlgebraic K C] [Algebra.IsAlgebraic K D]
    [IsAlgClosed C] [IsAlgClosed D] : TorsorSystem (polynomialOrder K) FinitelyGraphEncoded where
  carrier := Aut (C := C)
  group := autoGroup
  finite F := by
    change FinitelyGraphEncoded (F.generatedField C ≃ₐ[K] F.generatedField C)
    let _ := localAut_finite (C := C) F
    exact graphFiniteOfFinite _
  bond := restrictHom
  bond_refl F e := restrictIso_refl F e
  bond_trans hFG hGH e := restrictIso_trans hFG hGH e
  surjective h := restrictIso_surjective h
  points := Iso (C := C) (D := D)
  finitePoints F := by
    let _ := localIso_finite (C := C) (D := D) F
    exact graphFiniteOfFinite _
  inhabitedPoints := localIso_nonempty
  action := regular
  restrict := restrictIso
  restrict_refl := restrictIso_refl
  restrict_trans := restrictIso_trans
  restrict_surjective := restrictIso_surjective
  equivariant h g x := restrict_equivariant h g x

/-- Graph-valued torsor compactness implies conditional uniqueness of supplied algebraic closures. -/
theorem closureIsoGraph_of_torsorCompactness (compact : TorsorSystem.GraphTorsorCompactness.{u, v}) :
    ∃ r : C → D → Prop, IsAlgEquivGraph K C D r := by
  let torsors := splittingTorsors K C D
  obtain ⟨point, total, compatible⟩ := compact (PolynomialStage K) (polynomialOrder K) torsors
  let S := matchingSystem K C D
  let chosen : S.LocalGraph := point
  have unique {i : PolynomialStage K} {e f : S.LocalIso i} (he : chosen i e) (hf : chosen i f) : e = f := by
    obtain ⟨g, _, hg⟩ := total i
    exact (hg e he).trans (hg f hf).symm
  have coherent : S.Coherent chosen := {
    total := fun i => by
      obtain ⟨e, he, _⟩ := total i
      exact ⟨e, he⟩
    unique := unique
    agrees := by
      intro i j h e f he hf
      have he' : chosen i (restrictIso h f) := compatible h f hf
      exact (unique he' he) ▸ restrictIso_agrees h f }
  exact ⟨globalGraph chosen, globalGraph_isAlgEquiv coherent⟩

end ACZoo.ClosureFromTorsors

#print axioms ACZoo.ClosureFromTorsors.splittingTorsors
#print axioms ACZoo.ClosureFromTorsors.closureIsoGraph_of_torsorCompactness
