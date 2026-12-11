import InternalProjectionLinearity

/-!
# First-order linear endomorphism predicate

The predicate expresses preservation of the two operation tables by an
internal function graph. Its meaning is checked against `LinearMapSpec`.
-/

namespace OAI.PartitionConsistency.InternalLinearMapFormulas

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalWordFold InternalProjectionLinearity

variable {M : Type*} (E : M → M → Prop)

def preservesAdd {n : ℕ} (scalars vectors addOp action map : Fin n) : Formula n :=
  rename ![scalars, vectors, addOp, action, map] ((.all (.all (.all (.all (.all (.all (.all ((Formula.mem 5 1).imp ((Formula.mem 6 1).imp ((stepValue 2 5 6 7).imp ((edge 4 5 8).imp ((edge 4 6 9).imp ((edge 4 7 10).imp ((stepValue 2 8 9 11).imp (Formula.equal 10 11))))))))))))))) : Formula 5)

theorem realize_preservesAdd {n : ℕ} (v : Fin n → M) (scalars vectors addOp action map : Fin n) :
    Realize E v (preservesAdd scalars vectors addOp action map) ↔
      ∀ f g fg pf pg pfg sumProj, E f (v vectors) → E g (v vectors) →
        StepValue E (v addOp) f g fg → EdgeSpec E (v map) f pf → EdgeSpec E (v map) g pg →
        EdgeSpec E (v map) fg pfg → StepValue E (v addOp) pf pg sumProj → pfg = sumProj := by
  simp [preservesAdd, Realize, realize_stepValue, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred]

def preservesScale {n : ℕ} (scalars vectors addOp action map : Fin n) : Formula n :=
  rename ![scalars, vectors, addOp, action, map] ((.all (.all (.all (.all (.all (.all ((Formula.mem 5 0).imp ((Formula.mem 6 1).imp ((stepValue 3 5 6 7).imp ((edge 4 6 8).imp ((edge 4 7 9).imp ((stepValue 3 5 8 10).imp (Formula.equal 9 10))))))))))))) : Formula 5)

theorem realize_preservesScale {n : ℕ} (v : Fin n → M) (scalars vectors addOp action map : Fin n) :
    Realize E v (preservesScale scalars vectors addOp action map) ↔
      ∀ a f af pf paf scaleProj, E a (v scalars) → E f (v vectors) →
        StepValue E (v action) a f af → EdgeSpec E (v map) f pf → EdgeSpec E (v map) af paf →
        StepValue E (v action) a pf scaleProj → paf = scaleProj := by
  simp [preservesScale, Realize, realize_stepValue, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castLT, Fin.castPred]

def linearMap {n : ℕ} (scalars vectors addOp action map : Fin n) : Formula n :=
  (mapsTo map vectors vectors).conj
    ((preservesAdd scalars vectors addOp action map).conj (preservesScale scalars vectors addOp action map))

theorem realize_linearMap {n : ℕ} (v : Fin n → M) (scalars vectors addOp action map : Fin n) :
    Realize E v (linearMap scalars vectors addOp action map) ↔
      LinearMapSpec E (v scalars) (v vectors) (v addOp) (v action) (v map) := by
  change (Realize E v (mapsTo map vectors vectors) ∧
    Realize E v (preservesAdd scalars vectors addOp action map) ∧
    Realize E v (preservesScale scalars vectors addOp action map)) ↔ _
  have mapsEq : Realize E v (mapsTo map vectors vectors) ↔
      Realize E ![v map, v vectors, v vectors] (mapsTo 0 1 2) :=
    (realize_mapsTo E v map vectors vectors).trans
      (realize_mapsTo E ![v map, v vectors, v vectors] 0 1 2).symm
  exact and_congr mapsEq (and_congr (realize_preservesAdd E v scalars vectors addOp action map)
    (realize_preservesScale E v scalars vectors addOp action map))

end OAI.PartitionConsistency.InternalLinearMapFormulas
