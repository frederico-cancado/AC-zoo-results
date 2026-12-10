import InternalOmegaIteration
import InternalSetOperations

/-!
# Transitive closures in arbitrary models of ZF

The union of the internal sequence of stages (adjoining each stage's union
at the next step) is the least transitive superset. Applied to a singleton,
this is the pointed transitive closure used to code membership structures.
-/

namespace OAI.PartitionConsistency.InternalTransitiveClosures

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalAntichains InternalSetOperations InternalOrdinalBounds
open InternalOmegaIteration InternalOmegaInduction

variable {M : Type*} (E : M → M → Prop)

private def unionStep : Formula 2 :=
  .all ((Formula.mem 2 1).iff ((Formula.mem 2 0).disj
    (.ex ((Formula.mem 3 0).conj (Formula.mem 2 3)))))

private theorem realize_unionStep (a b : M) :
    Realize E ![a, b] unionStep ↔ ∀ x, E x b ↔ E x a ∨ ∃ y, E y a ∧ E x y := by
  simp only [unionStep, Realize, ← iff_def]
  rfl

private theorem existsUnique_unionStep (model : Models E ZF) (a : M) :
    ∃! b, Realize E ![a, b] unionStep := by
  obtain ⟨u, uSpec⟩ := exists_union E model a
  obtain ⟨b, bSpec⟩ := exists_binaryUnion E model a u
  have spec (x : M) := (bSpec x).trans (or_congr_right (uSpec x))
  refine ⟨b, (realize_unionStep E a b).mpr spec, fun c hc => ?_⟩
  exact model_extensionality E model fun x => ((realize_unionStep E a c).mp hc x).trans (spec x).symm

private def stageIn : Formula 3 := .all ((edge 0 2 3).imp (subset 3 1))

private theorem realize_stageIn (graph bound n : M) :
    Realize E (Fin.snoc ![graph, bound] n) stageIn ↔
      ∀ a, EdgeSpec E graph n a → ∀ x, E x a → E x bound := by
  simp [stageIn, Realize, realize_edge, realize_subset]

/-- Every set has a least transitive superset in the model. -/
theorem exists_transitiveClosure (model : Models E ZF) (a : M) :
    ∃ t, (∀ x, E x a → E x t) ∧ (∀ x y, E x t → E y x → E y t) ∧
      ∀ b, (∀ x, E x a → E x b) → (∀ x y, E x b → E y x → E y b) → ∀ x, E x t → E x b := by
  obtain ⟨w, hOmega⟩ := exists_omega E model
  have wSpec := (realize_omega E ![w] 0).mpr hOmega
  have inductiveOmega := hOmega.1
  obtain ⟨zero, hz, empty⟩ := inductiveOmega.1
  obtain ⟨graph, trace⟩ := exists_iterationGraph E model unionStep (existsUnique_unionStep E model) wSpec hz empty a
  have eval := (realize_functionOn E ![graph, w] 0 1).mp trace.1
  obtain ⟨stages, stagesSpec⟩ := exists_image E model trace.1 (fun _ h => h)
  obtain ⟨t, tSpec⟩ := exists_union E model stages
  have fromStage (x : M) : E x t ↔ ∃ i stage, E i w ∧ EdgeSpec E graph i stage ∧ E x stage := by
    constructor
    · intro hx
      obtain ⟨stage, hm, hStage⟩ := (tSpec x).mp hx
      obtain ⟨i, hi, edge⟩ := (stagesSpec stage).mp hm
      exact ⟨i, stage, hi, edge, hStage⟩
    · rintro ⟨i, stage, hi, edge, hx⟩
      exact (tSpec x).mpr ⟨stage, (stagesSpec stage).mpr ⟨i, hi, edge⟩, hx⟩
  refine ⟨t, fun x hx => (fromStage x).mpr ⟨zero, a, hz, trace.2.1 hz, hx⟩, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨i, stage, hi, hiEdge, hStage⟩ := (fromStage x).mp hx
    obtain ⟨j, hj, succ⟩ := inductiveOmega.2 i hi
    obtain ⟨next, hNext, _⟩ := eval.2 j hj
    have step := (realize_unionStep E stage next).mp (trace.2.2 i j stage next hi hj succ hiEdge hNext)
    exact (fromStage y).mpr ⟨j, next, hj, hNext, (step y).mpr (.inr ⟨x, hStage, hy⟩)⟩
  · intro b sub trans x hx
    have all := omega_induction E model wSpec stageIn ![graph, b] (by
      intro z hZ emptyZ
      have eq : z = zero := model_extensionality E model fun y =>
        ⟨fun hy => (emptyZ y hy).elim, fun hy => (empty y hy).elim⟩
      subst z
      apply (realize_stageIn E graph b zero).mpr
      intro value hv y hy
      obtain ⟨_, _, unique⟩ := eval.2 zero hz
      have same := (unique value hv).trans (unique a (trace.2.1 hz)).symm
      exact sub y (same ▸ hy)) (by
      intro i j hi hj next ih
      apply (realize_stageIn E graph b j).mpr
      intro value hv y hy
      obtain ⟨u, hu, _⟩ := eval.2 i hi
      have uIn := (realize_stageIn E graph b i).mp ih u hu
      have step := (realize_unionStep E u value).mp (trace.2.2 i j u value hi hj next hu hv)
      rcases (step y).mp hy with prior | ⟨z, hz, below⟩
      · exact uIn y prior
      · exact trans z y (uIn z hz) below)
    obtain ⟨i, stage, hi, hStage, hX⟩ := (fromStage x).mp hx
    exact (realize_stageIn E graph b i).mp (all i hi) stage hStage x hX

structure PointClosure (x t : M) : Prop where
  contains : E x t
  trans : ∀ a b, E a t → E b a → E b t
  least : ∀ s, E x s → (∀ a b, E a s → E b a → E b s) → ∀ a, E a t → E a s

def pointClosure {n : ℕ} (x t : Fin n) : Formula n :=
  rename ![x, t] ((Formula.mem 0 1).conj ((transitiveSet 1).conj
    (.all ((Formula.mem 0 2).imp ((transitiveSet 2).imp (subset 1 2))))))

theorem realize_pointClosure {n : ℕ} (v : Fin n → M) (x t : Fin n) :
    Realize E v (pointClosure x t) ↔ PointClosure E (v x) (v t) := by
  simp only [pointClosure, realize_rename, Realize, realize_transitiveSet, realize_subset]
  exact ⟨fun ⟨contains, hTrans, least⟩ => ⟨contains, hTrans, least⟩,
    fun h => ⟨h.contains, h.trans, h.least⟩⟩

theorem existsUnique_pointClosure (model : Models E ZF) (x : M) : ∃! t, PointClosure E x t := by
  obtain ⟨single, sSpec⟩ := unorderedPair_exists E model x x
  obtain ⟨t, sub, trans, least⟩ := exists_transitiveClosure E model single
  have contains := sub x ((sSpec x).mpr (.inl rfl))
  have minimal (b : M) (hx : E x b) (tB : ∀ a c, E a b → E c a → E c b) (a : M) (ha : E a t) : E a b :=
    least b (fun y hy => (((sSpec y).mp hy).elim id id).symm ▸ hx) tB a ha
  refine ⟨t, ⟨contains, trans, minimal⟩, fun s hs => model_extensionality E model fun a => ?_⟩
  exact ⟨hs.least t contains trans a, minimal s hs.contains hs.trans a⟩

private def inChildClosure : Formula 2 := .ex (.ex ((Formula.mem 2 0).conj
  ((pointClosure 2 3).conj (Formula.mem 1 3))))

private theorem realize_inChildClosure (x a : M) :
    Realize E (Fin.snoc ![x] a) inChildClosure ↔
      ∃ y s, E y x ∧ PointClosure E y s ∧ E a s := by
  simp only [inChildClosure, Realize, realize_pointClosure]
  rfl

/-- Every member of a pointed closure is its root or belongs to the
pointed closure of one of the root's immediate members. -/
theorem pointClosure_unfold (model : Models E ZF) {x t : M} (h : PointClosure E x t) (z : M) :
    E z t ↔ z = x ∨ ∃ y s, E y x ∧ PointClosure E y s ∧ E z s := by
  let φ : Formula 2 := (Formula.equal 1 0).disj inChildClosure
  obtain ⟨part, spec⟩ := (realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![x] t
  have mem (a : M) : E a part ↔ E a t ∧ (a = x ∨ ∃ y s, E y x ∧ PointClosure E y s ∧ E a s) := by
    exact (spec a).trans (and_congr_right fun _ => or_congr_right (realize_inChildClosure E x a))
  have root := (mem x).mpr ⟨h.contains, .inl rfl⟩
  have trans (a b : M) (ha : E a part) (hb : E b a) : E b part := by
    obtain ⟨aMem, rootOrChild⟩ := (mem a).mp ha
    refine (mem b).mpr ⟨h.trans a b aMem hb, .inr ?_⟩
    rcases rootOrChild with eq | ⟨y, s, hy, hs, member⟩
    · have bx : E b x := eq ▸ hb
      obtain ⟨s, hs, _⟩ := existsUnique_pointClosure E model b
      exact ⟨b, s, bx, hs, hs.contains⟩
    · exact ⟨y, s, hy, hs, hs.trans a b member hb⟩
  constructor
  · intro hz
    exact ((mem z).mp (h.least part root trans z hz)).2
  · rintro (rfl | ⟨y, s, hy, hs, hZ⟩)
    · exact h.contains
    · exact hs.least t (h.trans x y h.contains hy) h.trans z hZ

end OAI.PartitionConsistency.InternalTransitiveClosures
