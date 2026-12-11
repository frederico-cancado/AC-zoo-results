import InternalVectorSupports
import InternalSetOperations

/-!
# Internal products and finitely supported coefficient functions

For sets `domain`, `scalars`, and a distinguished scalar `zero`, this module
constructs the model's own set of all coefficient functions and its subset of
finitely supported functions. No basis or field axioms are assumed here.
-/

namespace OAI.PartitionConsistency.InternalFunctionSpaces

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalFiniteSets

variable {M : Type*} (E : M → M → Prop)

/-- The exact nonzero support of a coefficient graph. -/
def SupportSpec (domain zero vector support : M) : Prop := ∀ x, E x support ↔
  E x domain ∧ ∃ c, EdgeSpec E vector x c ∧ c ≠ zero

def supportSpec {n : ℕ} (domain zero vector support : Fin n) : Formula n :=
  rename ![domain, zero, vector, support] (.all ((Formula.mem 4 3).iff
    ((Formula.mem 4 0).conj (.ex ((edge 2 4 5).conj ((Formula.equal 5 1).neg))))) : Formula 4)

theorem realize_supportSpec {n : ℕ} (v : Fin n → M) (domain zero vector support : Fin n) :
    Realize E v (supportSpec domain zero vector support) ↔
      SupportSpec E (v domain) (v zero) (v vector) (v support) := by
  simp [supportSpec, SupportSpec, Realize, realize_edge, Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]
  constructor
  · intro h x
    exact ⟨(h x).1, fun ⟨hd, c, hc, hn⟩ => (h x).2 hd c hc hn⟩
  · intro h x
    exact ⟨(h x).mp, fun hd c hc hn => (h x).mpr ⟨hd, c, hc, hn⟩⟩

def finitelySupported {n : ℕ} (domain zero vector : Fin n) : Formula n :=
  rename ![domain, zero, vector] (.ex ((finiteSet 3).conj (supportSpec 0 1 2 3)) : Formula 3)

theorem realize_finitelySupported {n : ℕ} (v : Fin n → M) (domain zero vector : Fin n) :
    Realize E v (finitelySupported domain zero vector) ↔
      ∃ support, Realize E ![support] finiteFormula ∧
        SupportSpec E (v domain) (v zero) (v vector) support := by
  simp [finitelySupported, Realize, realize_finiteSet, realize_supportSpec, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred]

/-- Every internal product `scalars ^ domain` is a set of function graphs. -/
theorem exists_functionSpace (model : Models E ZF) (domain scalars : M) :
    ∃ product, ∀ f, E f product ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2) := by
  obtain ⟨pairs, pairSpec⟩ := exists_cartesian E model domain scalars
  obtain ⟨bound, boundSpec⟩ := exists_powerSet E model pairs
  let φ : Formula 3 := mapsTo 2 0 1
  obtain ⟨product, spec⟩ := (realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![domain, scalars] bound
  refine ⟨product, fun f => ?_⟩
  have hs : E f product ↔ E f bound ∧ Realize E ![f, domain, scalars] (mapsTo 0 1 2) := by
    simpa [φ, realize_mapsTo] using spec f
  refine hs.trans ⟨And.right, fun hf => ⟨?_, hf⟩⟩
  apply (boundSpec f).mpr
  intro p hp
  have maps := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp hf
  obtain ⟨x, hx, y, ordered⟩ := ((realize_functionOn E ![f, domain] 0 1).mp maps.1).1 p hp
  exact ((realize_cartesian E ![pairs, domain, scalars] 0 1 2).mp pairSpec p).mpr
    ⟨x, y, hx, maps.2 x y hx ⟨p, hp, ordered⟩, ordered⟩

/-- The finitely supported functions form an internal subset of the product. -/
theorem exists_finitelySupportedSpace (model : Models E ZF) (domain scalars zero : M) :
    ∃ vectors, ∀ f, E f vectors ↔
      Realize E ![f, domain, scalars] (mapsTo 0 1 2) ∧
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support := by
  obtain ⟨product, hProduct⟩ := exists_functionSpace E model domain scalars
  let φ : Formula 3 := finitelySupported 0 1 2
  obtain ⟨vectors, spec⟩ := (realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![domain, zero] product
  refine ⟨vectors, fun f => ?_⟩
  have supportMeaning : Realize E (Fin.snoc ![domain, zero] f) φ ↔
      ∃ support, Realize E ![support] finiteFormula ∧ SupportSpec E domain zero f support := by
    change Realize E (Fin.snoc ![domain, zero] f) (finitelySupported 0 1 2) ↔ _
    simpa [Fin.snoc, Fin.castLT, Fin.castPred] using
      (realize_finitelySupported E (Fin.snoc ![domain, zero] f) 0 1 2)
  exact (spec f).trans (and_congr (hProduct f) supportMeaning)

end OAI.PartitionConsistency.InternalFunctionSpaces
