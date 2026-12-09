import InternalFiniteSets
import InternalOmegaInduction
import InternalFiniteChoice

/-!
# Finite preimage samples inside models of ZF

A finite target subset has an internal enumeration by a member of omega.
Finite choice selects a preimage at each index. Distinct enumerated target
values give distinct chosen preimages, so the image of that selection is finite.
-/

namespace OAI.PartitionConsistency.InternalFinitePreimages

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalFiniteSets InternalOmegaInduction InternalFiniteChoice
open InternalOrdinalBounds

variable {M : Type*} (E : M → M → Prop)

theorem empty_is_ordinal (model : Models E ZF) {x : M} (h : EmptySpec E x) :
    Realize E ![x] (ordinal 0) := by
  apply ordinal_of_transitive_linear E model
  · exact (realize_transitiveSet E ![x] 0).mpr fun y _ hy _ => (h y hy).elim
  · exact (realize_membershipLinear E ![x] 0).mpr
      ⟨fun y hy => (h y hy).elim, fun y _ _ hy => (h y hy).elim, fun y _ hy => (h y hy).elim⟩

theorem ordinal_of_omega_mem (model : Models E ZF) {w n : M}
    (hw : Realize E ![w] (omega 0)) (hn : E n w) : Realize E ![n] (ordinal 0) := by
  have env (x : M) : (Fin.snoc Fin.elim0 x : Fin 1 → M) = ![x] := by
    funext i
    fin_cases i
    rfl
  rw [← env n]
  apply omega_induction E model hw (ordinal 0) Fin.elim0 _ _ n hn
  · intro z _ hz
    rw [env]
    exact empty_is_ordinal E model hz
  · intro i j _ _ succ ih
    rw [env] at ih ⊢
    exact ordinal_successor E model ih succ

def preimageOfIndex : Formula 4 := .ex ((edge 0 2 4).conj (edge 1 3 4))

theorem realize_preimageOfIndex (enumeration f i x : M) :
    Realize E (Fin.snoc (Fin.snoc ![enumeration, f] i) x) preimageOfIndex ↔
      ∃ y, EdgeSpec E enumeration i y ∧ EdgeSpec E f x y := by
  simp [preimageOfIndex, Realize, realize_edge]

/-- A finite subset of the codomain of an internal surjection has a finite
sample of preimages. -/
theorem exists_finitePreimageSample (model : Models E ZF)
    {f a b r : M} (hf : Realize E ![f, a, b] (surjection 0 1 2))
    (hSub : ∀ y, E y r → E y b) (finite : Realize E ![r] finiteFormula) :
    ∃ sample, (∀ x, E x sample → E x a) ∧ Realize E ![sample] finiteFormula ∧
      ∀ y, E y r → ∃ x, E x sample ∧ EdgeSpec E f x y := by
  obtain ⟨w, hw, n, hn, enumeration, enumInj, enumSurj⟩ := (realize_finiteFormula E r).mp finite
  have ontoF := (realize_surjection E ![f, a, b] 0 1 2).mp hf
  have mapF := (realize_mapsTo E ![f, a, b] 0 1 2).mp ontoF.1
  have applyF := ((realize_functionOn E ![f, a] 0 1).mp mapF.1).2
  have injEnum := (realize_injection E ![enumeration, n, r] 0 1 2).mp enumInj
  have ontoEnum := (realize_surjection E ![enumeration, n, r] 0 1 2).mp enumSurj
  have mapEnum := (realize_mapsTo E ![enumeration, n, r] 0 1 2).mp ontoEnum.1
  have applyEnum := ((realize_functionOn E ![enumeration, n] 0 1).mp mapEnum.1).2
  obtain ⟨g, graph, selected⟩ := exists_bounded_finiteChoiceGraph E model hw hn
    preimageOfIndex ![enumeration, f] (by
      intro i hi
      obtain ⟨y, value, _⟩ := applyEnum i hi
      obtain ⟨x, hx, original⟩ := ontoF.2 y (hSub y (mapEnum.2 i y hi value))
      exact ⟨x, hx, (realize_preimageOfIndex E enumeration f i x).mpr ⟨y, value, original⟩⟩)
  have applyG := ((realize_functionOn E ![g, n] 0 1).mp graph).2
  have selection (i x : M) (hi : E i n) (edge : EdgeSpec E g i x) :
      E x a ∧ ∃ y, EdgeSpec E enumeration i y ∧ EdgeSpec E f x y := by
    have picked := selected i x hi edge
    exact ⟨picked.1, (realize_preimageOfIndex E enumeration f i x).mp picked.2⟩
  obtain ⟨sample, range⟩ := exists_image E model graph (fun _ h => h)
  have into : Realize E ![g, n, sample] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![g, n, sample] 0 1 2).mpr ⟨graph, fun i x hi hx => (range x).mpr ⟨i, hi, hx⟩⟩
  refine ⟨sample, ?_, (realize_finiteFormula E sample).mpr ⟨w, hw, n, hn, g, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi, edge⟩ := (range x).mp hx
    exact (selection i x hi edge).1
  · refine (realize_injection E ![g, n, sample] 0 1 2).mpr ⟨into, fun i j x hi hj ei ej => ?_⟩
    obtain ⟨hx, y, iY, xY⟩ := selection i x hi ei
    obtain ⟨_, z, jZ, xZ⟩ := selection j x hj ej
    obtain ⟨o, _, unique⟩ := applyF x hx
    have same := (unique z xZ).trans (unique y xY).symm
    exact injEnum.2 i j y hi hj iY (same ▸ jZ)
  · exact (realize_surjection E ![g, n, sample] 0 1 2).mpr ⟨into, fun x => (range x).mp⟩
  · intro y hy
    obtain ⟨i, hi, iY⟩ := ontoEnum.2 y hy
    obtain ⟨x, edge, _⟩ := applyG i hi
    obtain ⟨_, z, iZ, xZ⟩ := selection i x hi edge
    obtain ⟨o, _, unique⟩ := applyEnum i hi
    have same := (unique z iZ).trans (unique y iY).symm
    exact ⟨x, (range x).mpr ⟨i, hi, edge⟩, same ▸ xZ⟩

end OAI.PartitionConsistency.InternalFinitePreimages
