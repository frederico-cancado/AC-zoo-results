import InternalOmegaBounds

/-!
# Forward-comparable pairs inside ZF models

A finite basis of a sequence's range has a finite sample of occurrence
indices. A bound for these indices yields a forward-comparable pair. Both the
sequence and the finite sample live in the model.
-/

namespace OAI.PartitionConsistency.InternalDescendingSequences

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalFinitePreimages InternalFiniteSets InternalAntichains InternalOmegaBounds
open InternalOmegaInduction InternalOrdinalOrder

variable {M : Type*} (E : M → M → Prop)

theorem exists_forwardComparable (model : Models E ZF) (basis : Realize E Fin.elim0 finiteBasis)
    {w f : M} (hW : Realize E ![w] (omega 0)) (graph : Realize E ![f, w] (functionOn 0 1)) :
    ∃ i j x y, E i w ∧ E j w ∧ E i j ∧ EdgeSpec E f i x ∧ EdgeSpec E f j y ∧
      ∃ g, Realize E ![g, x, y] (injection 0 1 2) := by
  obtain ⟨r, range⟩ := exists_image E model graph (fun _ h => h)
  have onto : Realize E ![f, w, r] (surjection 0 1 2) := by
    refine (realize_surjection E ![f, w, r] 0 1 2).mpr ⟨?_, fun y => (range y).mp⟩
    exact (realize_mapsTo E ![f, w, r] 0 1 2).mpr
      ⟨graph, fun i x hi hx => (range x).mpr ⟨i, hi, hx⟩⟩
  have applyF := ((realize_functionOn E ![f, w] 0 1).mp graph).2
  obtain ⟨z, hz, _⟩ := ((realize_omega E ![w] 0).mp hW).1.1
  obtain ⟨x, val, _⟩ := applyF z hz
  have hNonempty := (realize_nonempty E (Fin.snoc Fin.elim0 r) 0).mpr ⟨x, (range x).mpr ⟨z, hz, val⟩⟩
  obtain ⟨R, subset, finite, coinitial⟩ := basis r hNonempty
  let env : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 r) R
  have incR := (realize_subset E env 1 0).mp subset
  have finR : Realize E ![R] finiteFormula := (realize_finiteSet E env 1).mp finite
  obtain ⟨sample, incSample, finSample, occurs⟩ := exists_finitePreimageSample E model onto incR finR
  obtain ⟨w', hw', n, hn, enumeration, inj, surj⟩ := (realize_finiteFormula E sample).mp finSample
  have same : w' = w := by
    have h1 := (realize_omega E ![w'] 0).mp hw'
    have h2 := (realize_omega E ![w] 0).mp hW
    exact model_extensionality E model fun k => ⟨h1.2 w h2.1 k, h2.2 w' h1.1 k⟩
  subst w'
  have inject := injection_of_codomain_subset E inj incSample
  have map := ((realize_injection E ![enumeration, n, w] 0 1 2).mp inject).1
  obtain ⟨j, hj, hBound⟩ := exists_bound_for_omegaMap E model hW hn map
  obtain ⟨y, ey, _⟩ := applyF j hj
  have inRange : E y r := (range y).mpr ⟨j, hj, ey⟩
  obtain ⟨a, ha, embedding⟩ := (realize_coinitial E env 1 0).mp coinitial y inRange
  obtain ⟨i, hi, ei⟩ := occurs a ha
  obtain ⟨k, hk, ek⟩ := ((realize_surjection E ![enumeration, n, sample] 0 1 2).mp surj).2 i hi
  exact ⟨i, j, a, y, incSample i hi, hj, hBound k i hk ek, ei, ey, embedding⟩

def embeddingAlong {n : ℕ} (f i j : Fin n) : Formula n :=
  rename ![f, i, j] (.all (.all (((edge 0 1 3).conj (edge 0 2 4)).imp (embeds 3 4))) : Formula 3)

theorem realize_embeddingAlong {n : ℕ} (v : Fin n → M) (f i j : Fin n) :
    Realize E v (embeddingAlong f i j) ↔ ∀ x y, EdgeSpec E (v f) (v i) x → EdgeSpec E (v f) (v j) y →
      ∃ g, Realize E ![g, x, y] (injection 0 1 2) := by
  simp [embeddingAlong, Realize, realize_edge, realize_embeds, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT, and_imp]

def weaklyDescendingThrough : Formula 3 := .all
  (((Formula.mem 3 1).conj ((Formula.mem 3 2).disj (Formula.equal 3 2))).imp (embeddingAlong 0 2 3))

theorem realize_weaklyDescendingThrough (f w j : M) :
    Realize E (Fin.snoc ![f, w] j) weaklyDescendingThrough ↔
      ∀ i, E i w → (E i j ∨ i = j) → ∀ x y, EdgeSpec E f j x → EdgeSpec E f i y →
        ∃ g, Realize E ![g, x, y] (injection 0 1 2) := by
  simp only [weaklyDescendingThrough, Realize, realize_embeddingAlong, and_imp]
  rfl

def strictlyDescending {n : ℕ} (f w : Fin n) : Formula n :=
  let step : Formula 6 := ((edge 0 2 4).conj (edge 0 3 5)).imp ((embeds 5 4).conj (embeds 4 5).neg)
  let pair : Formula 4 := ((Formula.mem 2 1).conj ((Formula.mem 3 1).conj (successor 3 2))).imp
    (.all (.all step))
  rename ![f, w] (.all (.all pair))

def StrictlyDescending (f w : M) : Prop :=
  ∀ i j, E i w → E j w → SuccessorSpec E j i → ∀ x y, EdgeSpec E f i x → EdgeSpec E f j y →
    (∃ g, Realize E ![g, y, x] (injection 0 1 2)) ∧ ¬ ∃ g, Realize E ![g, x, y] (injection 0 1 2)

theorem realize_strictlyDescending {n : ℕ} (v : Fin n → M) (f w : Fin n) :
    Realize E v (strictlyDescending f w) ↔ StrictlyDescending E (v f) (v w) := by
  simp [strictlyDescending, StrictlyDescending, Realize, realize_successor, realize_edge,
    realize_embeds, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT, and_imp]

theorem weaklyDescending_of_strictlyDescending (model : Models E ZF) {f w : M}
    (hW : Realize E ![w] (omega 0)) (graph : Realize E ![f, w] (functionOn 0 1))
    (drops : StrictlyDescending E f w) :
    ∀ j, E j w → Realize E (Fin.snoc ![f, w] j) weaklyDescendingThrough := by
  have applyF := ((realize_functionOn E ![f, w] 0 1).mp graph).2
  have reflexive (i x y : M) (hi : E i w) (hX : EdgeSpec E f i x) (hY : EdgeSpec E f i y) :
      ∃ g, Realize E ![g, x, y] (injection 0 1 2) := by
    obtain ⟨v, _, unique⟩ := applyF i hi
    have same := (unique x hX).trans (unique y hY).symm
    subst y
    exact exists_inclusion_injection E model (fun _ h => h)
  apply omega_induction E model hW weaklyDescendingThrough ![f, w]
  · intro z hz empty
    apply (realize_weaklyDescendingThrough E f w z).mpr
    rintro i hi (old | eq) x y hX hY
    · exact (empty i old).elim
    · subst i
      exact reflexive z x y hz hX hY
  · intro k j hk hj succ ih
    apply (realize_weaklyDescendingThrough E f w j).mpr
    rintro i hi (old | eq) x y hX hY
    · obtain ⟨z, hZ, _⟩ := applyF k hk
      obtain ⟨down, hDown⟩ := (drops k j hk hj succ z x hZ hX).1
      obtain ⟨tail, hTail⟩ := (realize_weaklyDescendingThrough E f w k).mp ih i hi
        ((succ i).mp old) z y hZ hY
      exact exists_composition_injection E model hDown hTail
    · subst i
      exact reflexive j x y hj hX hY

def noDescendingSequences : Sentence :=
  .all (.all (((omega 0).conj (functionOn 1 0)).imp (strictlyDescending 1 0).neg))

/-- The archive's no-descending-sequence consequence of the finite-basis
principle, with no internal choice assumption. -/
theorem noDescendingSequences_of_finiteBasis (model : Models E ZF)
    (basis : Realize E Fin.elim0 finiteBasis) : Realize E Fin.elim0 noDescendingSequences := by
  intro w f hypotheses drop
  let v : Fin 2 → M := Fin.snoc (Fin.snoc Fin.elim0 w) f
  have hW : Realize E ![w] (omega 0) := (realize_omega E ![w] 0).mpr ((realize_omega E v 0).mp hypotheses.1)
  have graph : Realize E ![f, w] (functionOn 0 1) :=
    (realize_functionOn E ![f, w] 0 1).mpr ((realize_functionOn E v 1 0).mp hypotheses.2)
  have drops := (realize_strictlyDescending E v 1 0).mp drop
  obtain ⟨i, j, x, y, hi, hj, hij, hx, hy, up, hUp⟩ := exists_forwardComparable E model basis hW graph
  obtain ⟨k, hk, succ⟩ := ((realize_omega E ![w] 0).mp hW).1.2 i hi
  have ordJ := ordinal_of_omega_mem E model hW hj
  have sub (t : M) (ht : E t k) : E t j :=
    ((succ t).mp ht).elim (fun h => ordinal_transitive E ordJ hij h) (fun eq => eq.symm ▸ hij)
  have kj : E k j ∨ k = j :=
    (ordinal_eq_or_mem_of_subset E model (ordinal_of_omega_mem E model hW hk) ordJ sub).elim Or.inr Or.inl
  obtain ⟨z, hz, _⟩ := ((realize_functionOn E ![f, w] 0 1).mp graph).2 k hk
  have weak := weaklyDescending_of_strictlyDescending E model hW graph drops j hj
  obtain ⟨down, hDown⟩ := (realize_weaklyDescendingThrough E f w j).mp weak k hk kj y z hy hz
  exact (drops i k hi hk succ x z hx hz).2 (exists_composition_injection E model hUp hDown)

end OAI.PartitionConsistency.InternalDescendingSequences
