import RootMatching

/-!
# Optional classical packaging, separate from the constructive main theorem

Lean cannot generally eliminate a Prop-valued existential into Type-valued
data.  This file uses Classical.choose explicitly to assemble the matches
as a Lean function.  It is not a formalization of ZF Replacement, and is not
foundational evidence for the choice-free status of the source theorem.
-/

namespace ACZoo.RootMatching.ClassicalPackaging

universe u v w z
variable {I : Type u} {A : I → Type v} {C : Type w} {D : Type z}

/-- Optional noncomputable selector, visibly depending on Lean's choice axiom. -/
noncomputable def selector (r : RootSystem I A C D) : (i : I) → A i :=
  fun i => Classical.choose (unique_matching_label r i)

theorem selector_matches (r : RootSystem I A C D) :
    IsMatchingSelector r (selector r) := by
  intro i
  exact (Classical.choose_spec (unique_matching_label r i)).1

/-- The classical packaging is forced pointwise by the matching equation. -/
theorem selector_is_forced (r : RootSystem I A C D) (f : (i : I) → A i)
    (hf : IsMatchingSelector r f) : ∀ i, f i = selector r i :=
  matching_selectors_agree r f (selector r) hf (selector_matches r)

end ACZoo.RootMatching.ClassicalPackaging
