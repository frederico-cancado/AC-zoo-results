/-
Adapted from Frederico Cançado’s AC ZOO archive: lean/linear-algebra/FixedFieldProductProposals.lean
Repository: https://github.com/frederico-cancado/AC-zoo-results
Source revision: 9c014f843f3ed467e6e704ec64581d160e37fcd2
Source material is licensed CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
The source formalization was developed with Codex assistance. This adaptation changes
module paths and namespaces, and removes in-source axiom reports for package tooling.
-/

module

public import Papers.cancado_fixed_field_bases.Typed.FixedFieldHartogsProposals
public import Mathlib.LinearAlgebra.StdBasis


/-!
# The product-space proposals for binary characters

In Section 2 of *Bases over one fixed field and the axiom of choice*, the
character at each generator is a binary function. The full product over
characters and the Hartogs ordinal supplies an independent family of unit
vectors for every character. A supplied basis transports these vectors and
the diagonal bit operators to the finite support coordinates used in the
proposal recursion. The proofs use Mathlib's ambient classical metatheory.
-/

@[expose] public section

namespace Papers.cancado_fixed_field_bases

namespace ACZoo.FixedFieldLinear

universe u v w x

variable (F : Type u) [Field F] {A : Type v} {J : Type w} {C : Type x}

/-- The full product space indexed by the character set and its Hartogs bound. -/
abbrev HartogsProduct (A : Type v) := (A × (finiteLabelHartogs A).ToType) → F

/-- Interpret the two bits as the scalars zero and one. -/
def bitScalar (b : Bool) : F := if b then 1 else 0

theorem bitScalar_injective : Function.Injective (bitScalar F) := by
  intro b b' h
  cases b <;> cases b' <;> simp_all [bitScalar]

/-- The scalar-valued character represented by a binary sequence. -/
def productCharacter (bits : A → J → Bool) (a : A) : J → F :=
  fun j => bitScalar F (bits a j)

/-- Distinct binary characters remain distinct over the fixed field. -/
theorem productCharacter_injective (bits : A → J → Bool) (injective : Function.Injective bits) :
    Function.Injective (productCharacter F bits) := by
  intro a b h
  apply injective
  funext j
  exact bitScalar_injective F (congrFun h j)

/-- The operator at `j` multiplies the entire row for `a` by its `j`-th bit. -/
def productBitOperator (bits : A → J →
    Bool) (j : J) : HartogsProduct F A →ₗ[F] HartogsProduct F A where
  toFun f p := productCharacter F bits p.1 j * f p
  map_add' f g := by
    funext p
    exact mul_add _ _ _
  map_smul' r f := by
    funext p
    exact mul_left_comm _ _ _

/-- The unit function at coordinate `(a, i)`. -/
noncomputable def productUnit (a : A) (i : (finiteLabelHartogs A).ToType) : HartogsProduct F A := by
  classical
  exact Pi.single (a, i) 1

theorem productUnits_independent (a : A) : LinearIndependent F (productUnit F a) := by
  classical
  exact (Pi.linearIndependent_single_one (A × (finiteLabelHartogs A).ToType) F).comp
    (fun i => (a, i)) (fun _ _ eq => congrArg Prod.snd eq)

theorem productUnit_eigen (bits : A → J →
    Bool) (a : A) (i : (finiteLabelHartogs A).ToType) (j : J) :
    productBitOperator F bits j (productUnit F a i) =
      productCharacter F bits a j • productUnit F a i := by
  classical
  funext p
  by_cases eq : p = (a, i)
  · subst p
    simp [productBitOperator, productUnit]
  · simp [productBitOperator, productUnit, Pi.single_eq_of_ne eq]

/-- Conjugate the diagonal operator by the coordinate isomorphism of the supplied basis. -/
noncomputable def basisBitOperator (basis : Module.Basis C F (HartogsProduct F A))
    (bits : A → J → Bool) (j : J) : (C →₀ F) →ₗ[F] C →₀ F :=
  basis.repr.toLinearMap.comp ((productBitOperator F bits j).comp basis.repr.symm.toLinearMap)

theorem basisProductUnits_independent (basis : Module.Basis C F (HartogsProduct F A)) (a : A) :
    LinearIndependent F (fun i => basis.repr (productUnit F a i)) :=
  (productUnits_independent F a).map' basis.repr.toLinearMap
    (LinearMap.ker_eq_bot.mpr basis.repr.injective)

theorem basisProductUnit_eigen (basis : Module.Basis C F (HartogsProduct F A))
    (bits : A → J → Bool) (a : A) (i : (finiteLabelHartogs A).ToType) (j : J) :
    basisBitOperator F basis bits j (basis.repr (productUnit F a i)) =
      productCharacter F bits a j • basis.repr (productUnit F a i) := by
  change basis.repr
    (productBitOperator F bits j (basis.repr.symm (basis.repr (productUnit F a i)))) = _
  rw [LinearEquiv.symm_apply_apply, productUnit_eigen, map_smul]

/-- The finite proposals constructed in the supplied product-space basis. -/
noncomputable def productCharacterProposals (basis : Module.Basis C F (HartogsProduct F A))
    (bits : A → J → Bool) (a : A) : (finiteLabelHartogs A).ToType → Finset C :=
  hartogsEligibleProposals A (basisProductUnits_independent F basis a)
    (basisProductUnit_eigen F basis bits a)

/-- The actual product-space construction gives a disjoint list of nonempty
finite eligible proposals for each binary character. -/
theorem productCharacterProposals_spec [DecidableEq C]
    (basis : Module.Basis C F (HartogsProduct F A)) (bits : A → J → Bool) (a : A) :
    let proposals := productCharacterProposals F basis bits a
    (∀ i, (proposals i).Nonempty) ∧ Pairwise (fun i j => Disjoint (proposals i) (proposals j)) ∧
      ∀ i c, c ∈ proposals i →
        productCharacter F bits a ∈ EligibleAt (basisBitOperator F basis bits) c :=
  hartogsEligibleProposals_spec A (basisProductUnits_independent F basis a)
    (basisProductUnit_eigen F basis bits a)


end ACZoo.FixedFieldLinear

end Papers.cancado_fixed_field_bases
