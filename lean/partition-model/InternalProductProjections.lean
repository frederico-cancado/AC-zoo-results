import InternalProductBasis
import InternalProductExistence

/-!
# Coordinate projections on an internal product

A subset of the coordinate set determines a projection that preserves values
on the subset and is zero elsewhere. Replacement collects these projections
into an internal operation on the product. The construction is definable in
any ZF model and does not select coordinates or scalars.
-/

namespace OAI.PartitionConsistency.InternalProductProjections

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalPointwiseOperations InternalProductExistence

variable {M : Type*} (E : M → M → Prop)

private def projectValue : Formula 5 :=
  ((Formula.mem 3 1).conj (edge 0 3 4)).disj
    (((Formula.mem 3 1).neg).conj (Formula.equal 4 2))

private theorem realize_projectValue (f selected zero x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, selected, zero] x) y) projectValue ↔
      (E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero) := by
  simp only [projectValue, Realize, realize_edge]
  rfl

/-- The projection of one internal product vector exists. -/
theorem exists_projectionFunction (model : Models E ZF)
    {domain scalars zero selected f : M}
    (zeroIn : E zero scalars)
    (fm : Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ result, Realize E ![result, domain, scalars] (mapsTo 0 1 2) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)) := by
  classical
  have fMap := (realize_mapsTo E ![f, domain, scalars] 0 1 2).mp fm
  have fValues := ((realize_functionOn E ![f, domain] 0 1).mp fMap.1).2
  have total (x : M) (hx : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, selected, zero] x) y) projectValue := by
    by_cases selectedX : E x selected
    · obtain ⟨y, fy, unique⟩ := fValues x hx
      refine ⟨y, (realize_projectValue E f selected zero x y).mpr (.inl ⟨selectedX, fy⟩), ?_⟩
      intro y' hy'
      rcases (realize_projectValue E f selected zero x y').mp hy' with h | h
      · exact unique y' h.2
      · exact (h.1 selectedX).elim
    · refine ⟨zero, (realize_projectValue E f selected zero x zero).mpr (.inr ⟨selectedX, rfl⟩), ?_⟩
      intro y' hy'
      rcases (realize_projectValue E f selected zero x y').mp hy' with h | h
      · exact (selectedX h.1).elim
      · exact h.2
  obtain ⟨result, graph, edges⟩ := exists_functionGraph E model projectValue ![f, selected, zero] domain total
  have values (x y : M) : EdgeSpec E result x y ↔ E x domain ∧
      ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)) :=
    (realize_edge E ![result, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_projectValue E f selected zero x y))
  refine ⟨result, (realize_mapsTo E ![result, domain, scalars] 0 1 2).mpr ⟨graph, ?_⟩, values⟩
  intro x y hx hy
  rcases ((values x y).mp hy).2 with h | h
  · exact fMap.2 x y hx h.2
  · exact h.2.symm ▸ zeroIn

private def projectionGraphValue : Formula 5 :=
  (functionOn 4 0).conj (.all (.all ((edge 4 5 6).iff
    ((Formula.mem 5 0).conj (rename ![3, 1, 2, 5, 6] projectValue)))))

private theorem realize_projectionGraphValue (domain selected zero f result : M) :
    Realize E (Fin.snoc (Fin.snoc ![domain, selected, zero] f) result) projectionGraphValue ↔
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)) := by
  simp [projectionGraphValue, projectValue, Realize, realize_functionOn, realize_edge,
    Function.comp_def, Fin.snoc, Fin.castLT, Fin.castPred]
  intro _ _
  constructor
  · intro h x y
    refine ⟨(h x y).1, ?_⟩
    rintro ⟨hx, out⟩
    exact (h x y).2 hx out
  · intro h x y
    exact ⟨(h x y).mp, fun hx out => (h x y).mpr ⟨hx, out⟩⟩

/-- A coordinate mask is an internal function from the full product to itself. -/
theorem exists_projectionGraph (model : Models E ZF)
    {domain scalars zero selected vectors : M}
    (zeroIn : E zero scalars)
    (full : ∀ f, E f vectors ↔ Realize E ![f, domain, scalars] (mapsTo 0 1 2)) :
    ∃ projection, Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) ∧
      ∀ f result, EdgeSpec E projection f result ↔ E f vectors ∧
        Realize E ![result, domain] (functionOn 0 1) ∧
        ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
          ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)) := by
  have total (f : M) (hf : E f vectors) :
      ∃! result, Realize E (Fin.snoc (Fin.snoc ![domain, selected, zero] f) result) projectionGraphValue := by
    obtain ⟨result, maps, values⟩ := exists_projectionFunction E model zeroIn ((full f).mp hf)
    have graph := ((realize_mapsTo E ![result, domain, scalars] 0 1 2).mp maps).1
    refine ⟨result, (realize_projectionGraphValue E domain selected zero f result).mpr ⟨graph, values⟩, ?_⟩
    intro other h
    obtain ⟨otherGraph, otherValues⟩ := (realize_projectionGraphValue E domain selected zero f other).mp h
    exact graph_eq_of_edges E model otherGraph graph fun x y => (otherValues x y).trans (values x y).symm
  obtain ⟨projection, graph, edges⟩ :=
    exists_functionGraph E model projectionGraphValue ![domain, selected, zero] vectors total
  have spec (f result : M) : EdgeSpec E projection f result ↔ E f vectors ∧
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)) :=
    (realize_edge E ![projection, f, result] 0 1 2).symm.trans
      ((edges f result).trans (and_congr_right fun _ => realize_projectionGraphValue E domain selected zero f result))
  have maps : Realize E ![projection, vectors, vectors] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![projection, vectors, vectors] 0 1 2).mpr ⟨graph, ?_⟩
    intro f result hf edge
    obtain ⟨_, resultGraph, resultValues⟩ := (spec f result).mp edge
    obtain ⟨canonical, canonicalMap, canonicalValues⟩ := exists_projectionFunction E model zeroIn ((full f).mp hf)
    have eq := graph_eq_of_edges E model resultGraph
      ((realize_mapsTo E ![canonical, domain, scalars] 0 1 2).mp canonicalMap).1
      (fun x y => (resultValues x y).trans (canonicalValues x y).symm)
    exact (full result).mpr (eq.symm ▸ canonicalMap)
  exact ⟨projection, maps, spec⟩

/-- Applying a coordinate projection twice gives the same function. -/
theorem projection_idempotent (model : Models E ZF)
    {domain zero selected vectors projection f g h : M}
    (projectionSpec : ∀ f result, EdgeSpec E projection f result ↔ E f vectors ∧
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ((E x selected ∧ EdgeSpec E f x y) ∨ (¬ E x selected ∧ y = zero)))
    (fg : EdgeSpec E projection f g) (gh : EdgeSpec E projection g h) : h = g := by
  classical
  have gSpec := (projectionSpec f g).mp fg
  have hSpec := (projectionSpec g h).mp gh
  apply graph_eq_of_edges E model hSpec.2.1 gSpec.2.1
  intro x y
  rw [hSpec.2.2 x y]
  constructor
  · rintro ⟨hx, (⟨hs, he⟩ | ⟨hn, eq⟩)⟩
    · exact he
    · exact (gSpec.2.2 x y).mpr ⟨hx, .inr ⟨hn, eq⟩⟩
  · intro he
    obtain ⟨hx, (⟨hs, _⟩ | ⟨hn, eq⟩)⟩ := (gSpec.2.2 x y).mp he
    · exact ⟨hx, .inl ⟨hs, he⟩⟩
    · exact ⟨hx, .inr ⟨hn, eq⟩⟩

/-- Any two coordinate-mask projections commute. -/
theorem projections_commute (model : Models E ZF)
    {domain zero selectedP selectedQ vectors p q f pf qf left right : M}
    (pSpec : ∀ f result, EdgeSpec E p f result ↔ E f vectors ∧
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ((E x selectedP ∧ EdgeSpec E f x y) ∨ (¬ E x selectedP ∧ y = zero)))
    (qSpec : ∀ f result, EdgeSpec E q f result ↔ E f vectors ∧
      Realize E ![result, domain] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E result x y ↔ E x domain ∧
        ((E x selectedQ ∧ EdgeSpec E f x y) ∨ (¬ E x selectedQ ∧ y = zero)))
    (fp : EdgeSpec E p f pf) (fq : EdgeSpec E q f qf)
    (ql : EdgeSpec E p qf left) (pr : EdgeSpec E q pf right) : left = right := by
  classical
  have hp := (pSpec f pf).mp fp
  have hq := (qSpec f qf).mp fq
  have hl := (pSpec qf left).mp ql
  have hr := (qSpec pf right).mp pr
  apply graph_eq_of_edges E model hl.2.1 hr.2.1
  intro x y
  rw [hl.2.2 x y, hr.2.2 x y, hp.2.2 x y, hq.2.2 x y]
  by_cases xp : E x selectedP <;> by_cases xq : E x selectedQ <;> simp [xp, xq]

end OAI.PartitionConsistency.InternalProductProjections
