import InternalRewriteCongruence
import InternalSetOperations

/-!
# The least internal cancellation congruence

Separation gives the actual relation of equality of reductions. The
first-order formula for generated rewriting quantifies over model elements
that code equivalences with the required inverse-pair and append laws.
This intersection is exactly equality of reductions.
-/

namespace OAI.PartitionConsistency.InternalGeneratedRewrite

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalSetOperations
open InternalWordCodes InternalWordOperations InternalRewriteCongruence

variable {M : Type*} (E : M → M → Prop)

private def AppendSpec (before letter after : M) : Prop :=
  ∃ len f next g, OrderedPairSpec E before len f ∧ SuccessorSpec E next len ∧
    OrderedPairSpec E after next g ∧ Realize E ![g, next] (functionOn 0 1) ∧
    ∀ i a, EdgeSpec E g i a ↔ (E i len ∧ EdgeSpec E f i a) ∨ (i = len ∧ a = letter)

private theorem realize_appendSpec {n : ℕ} (v : Fin n → M) (before letter after : Fin n) :
    Realize E v (wordAppend before letter after) ↔ AppendSpec E (v before) (v letter) (v after) :=
  realize_wordAppend E v before letter after

def rewriteClosedGraph {n : ℕ} (words alphabet inverse graph : Fin n) : Formula n :=
  let reflexive : Formula 4 := .all ((Formula.mem 4 0).imp (edge 3 4 4))
  let symmetric : Formula 4 := .all (.all ((edge 3 4 5).imp (edge 3 5 4)))
  let transitive : Formula 4 := .all (.all (.all ((edge 3 4 5).imp ((edge 3 5 6).imp (edge 3 4 6)))))
  let appendLaw : Formula 9 := (Formula.mem 4 0).imp ((Formula.mem 5 0).imp ((Formula.mem 6 1).imp
    ((wordAppend 4 6 7).imp ((wordAppend 5 6 8).imp ((edge 3 4 5).imp (edge 3 7 8))))))
  let appendClosed : Formula 4 := .all (.all (.all (.all (.all appendLaw))))
  let inverseLaw : Formula 9 := (Formula.mem 4 0).imp ((Formula.mem 5 1).imp ((Formula.mem 6 1).imp
    ((edge 2 5 6).imp ((wordAppend 4 5 7).imp ((wordAppend 7 6 8).imp (edge 3 4 8))))))
  let inverseClosed : Formula 4 := .all (.all (.all (.all (.all inverseLaw))))
  rename ![words, alphabet, inverse, graph] (reflexive.conj
    (symmetric.conj (transitive.conj (appendClosed.conj inverseClosed))))

theorem realize_rewriteClosedGraph {n : ℕ} (v : Fin n → M) (words alphabet inverse graph : Fin n) :
    Realize E v (rewriteClosedGraph words alphabet inverse graph) ↔
      RewriteClosed E (v words) (v alphabet) (v inverse) (EdgeSpec E (v graph)) := by
  simp [rewriteClosedGraph, Realize, realize_edge, realize_appendSpec, Function.comp_def, Fin.snoc, Fin.castLT]
  have atAppend (x a y : M) := realize_appendSpec E ![x, a, y] 0 1 2
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun h => h1 _ h, fun h => h2 _ _ h, fun h => h3 _ _ _ h, ?_, ?_⟩
    · intro a b l c d ha hb hl hA hB h
      exact h4 a b l c d ha hb hl ((atAppend a l c).mp hA) ((atAppend b l d).mp hB) h
    · intro a l r b c ha hl hr hi hA hB
      exact h5 a l r b c ha hl hr hi ((atAppend a l b).mp hA) ((atAppend b r c).mp hB)
  · intro h
    refine ⟨fun _ => h.refl, fun _ _ => h.symm, fun _ _ _ => h.trans, ?_, ?_⟩
    · intro a b l c d ha hb hl hA hB he
      exact h.append ha hb hl ((atAppend a l c).mpr hA) ((atAppend b l d).mpr hB) he
    · intro a l r b c ha hl hr hi hA hB
      exact h.inversePair ha hl hr hi ((atAppend a l b).mpr hA) ((atAppend b r c).mpr hB)

def GeneratedRewrite (words alphabet inverse x y : M) : Prop :=
  ∀ graph, RewriteClosed E words alphabet inverse (EdgeSpec E graph) → EdgeSpec E graph x y

def generatedRewrite {n : ℕ} (words alphabet inverse x y : Fin n) : Formula n :=
  rename ![words, alphabet, inverse, x, y] (.all ((rewriteClosedGraph 0 1 2 5).imp (edge 5 3 4)) : Formula 5)

theorem realize_generatedRewrite {n : ℕ} (v : Fin n → M) (words alphabet inverse x y : Fin n) :
    Realize E v (generatedRewrite words alphabet inverse x y) ↔
      GeneratedRewrite E (v words) (v alphabet) (v inverse) (v x) (v y) := by
  simp [generatedRewrite, GeneratedRewrite, Realize, realize_rewriteClosedGraph, realize_edge,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

/-- The word product contains an internal subrelation giving equality of reductions. -/
theorem exists_reductionEqualityGraph (model : Models E ZF) (w alphabet words inverse : M) :
    ∃ graph, ∀ x y, EdgeSpec E graph x y ↔ ReductionEqual E w alphabet words inverse x y := by
  obtain ⟨product, hProduct⟩ := exists_cartesian E model words words
  let params : Fin 4 → M := ![w, alphabet, words, inverse]
  let p : Formula 5 := .ex (.ex ((orderedPair 4 5 6).conj (reductionEqual 0 1 2 3 5 6)))
  have cal (z : M) : Realize E (Fin.snoc params z) p ↔
      ∃ x y, OrderedPairSpec E z x y ∧ ReductionEqual E w alphabet words inverse x y := by
    simp [p, params, Realize, realize_orderedPair, realize_reductionEqual]
  obtain ⟨graph, hg⟩ := (realize_separation E p).mp (model _ (IsZFAxiom.separation p)) params product
  refine ⟨graph, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨pair, hp, hxy⟩
    obtain ⟨a, b, hab, heq⟩ := (cal pair).mp ((hg pair).mp hp).2
    obtain ⟨rfl, rfl⟩ := orderedPair_injective E hxy hab
    exact heq
  · intro h
    obtain ⟨pair, hPair⟩ := orderedPair_exists E model x y
    have hMember := ((realize_cartesian E ![product, words, words] 0 1 2).mp hProduct pair).mpr
      ⟨x, y, h.1, h.2.1, hPair⟩
    exact ⟨pair, (hg pair).mpr ⟨hMember, (cal pair).mpr ⟨x, y, hPair, h⟩⟩, hPair⟩

/-- First-order generated rewriting and equality of reductions coincide in the model. -/
theorem generatedRewrite_iff_reductionEqual (model : Models E ZF)
    {w alphabet words inverse x y : M}
    (hOmega : Realize E ![w] (omega 0)) (hWords : Realize E ![words, w, alphabet] (wordCodesSet 0 1 2))
    (hInv : Realize E ![inverse, alphabet, alphabet] (mapsTo 0 1 2))
    (hSymm : ∀ l r, EdgeSpec E inverse l r → EdgeSpec E inverse r l) :
    Realize E ![words, alphabet, inverse, x, y] (generatedRewrite 0 1 2 3 4) ↔
      ReductionEqual E w alphabet words inverse x y := by
  rw [realize_generatedRewrite]
  change GeneratedRewrite E words alphabet inverse x y ↔ _
  constructor
  · intro h
    obtain ⟨graph, edges⟩ := exists_reductionEqualityGraph E model w alphabet words inverse
    have closed := reductionEqual_rewriteClosed E model hOmega hWords hInv hSymm
    exact (edges x y).mp (h graph (closed.congr E fun a b => (edges a b).symm))
  · intro h graph closed
    have cal (a b : M) : Realize E (Fin.snoc (Fin.snoc (![graph] : Fin 1 → M) a) b) (edge 0 1 2) ↔
        EdgeSpec E graph a b :=
      realize_edge E (Fin.snoc (Fin.snoc (![graph] : Fin 1 → M) a) b) 0 1 2
    exact (cal x y).mp (rewriteClosed_contains_reductionEqual E model hOmega hWords (edge 0 1 2) ![graph]
      (closed.congr E fun a b => (cal a b).symm) h)

#print axioms generatedRewrite_iff_reductionEqual

end OAI.PartitionConsistency.InternalGeneratedRewrite
