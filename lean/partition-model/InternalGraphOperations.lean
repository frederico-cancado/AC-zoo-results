import InternalSlices

/-!
# Composition of internal graph maps

These operations build first-order definable graphs by Replacement. The input
and output graphs are sets in the model, including when the model is not
well-founded externally.
-/

namespace OAI.PartitionConsistency.InternalGraphOperations

open Formula SetLanguage InternalGraphs InternalSlices

variable {M : Type*} (E : M → M → Prop)

theorem realize_injection {n : ℕ} (v : Fin n → M) (f a b : Fin n) :
    Realize E v (injection f a b) ↔
      Realize E ![v f, v a, v b] (mapsTo 0 1 2) ∧
      ∀ x y z, E x (v a) → E y (v a) →
        EdgeSpec E (v f) x z → EdgeSpec E (v f) y z → x = y := by
  simp [injection, Realize, realize_mapsTo, realize_edge, Function.comp_def,
    Fin.snoc, Fin.castPred, Fin.castLT, and_imp]

def composition : Formula 4 := .ex ((edge 0 2 4).conj (edge 1 4 3))

theorem realize_composition (f g x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, g] x) y) composition ↔
      ∃ z, EdgeSpec E f x z ∧ EdgeSpec E g z y := by
  simp [composition, Realize, realize_edge]

/-- Compose two actual internal function graphs. -/
theorem exists_composition (model : Models E ZF) {f g a b c : M}
    (hf : Realize E ![f, a, b] (mapsTo 0 1 2))
    (hg : Realize E ![g, b, c] (mapsTo 0 1 2)) :
    ∃ h, Realize E ![h, a, c] (mapsTo 0 1 2) ∧
      ∀ x y, EdgeSpec E h x y ↔ E x a ∧ ∃ z, EdgeSpec E f x z ∧ EdgeSpec E g z y := by
  have mapF := (realize_mapsTo E ![f, a, b] 0 1 2).mp hf
  have mapG := (realize_mapsTo E ![g, b, c] 0 1 2).mp hg
  have functionF := ((realize_functionOn E ![f, a] 0 1).mp mapF.1).2
  have functionG := ((realize_functionOn E ![g, b] 0 1).mp mapG.1).2
  have total (x : M) (hx : E x a) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, g] x) y) composition := by
    obtain ⟨z, hz, uniqueZ⟩ := functionF x hx
    obtain ⟨y, hy, uniqueY⟩ := functionG z (mapF.2 x z hx hz)
    refine ⟨y, (realize_composition E f g x y).mpr ⟨z, hz, hy⟩, ?_⟩
    intro y' h'
    obtain ⟨z', hz', hy'⟩ := (realize_composition E f g x y').mp h'
    exact uniqueY y' (uniqueZ z' hz' ▸ hy')
  obtain ⟨h, hh, hEdge⟩ := exists_functionGraph E model composition ![f, g] a total
  have edgeSpec (x y : M) : EdgeSpec E h x y ↔ E x a ∧ ∃ z, EdgeSpec E f x z ∧ EdgeSpec E g z y :=
    (realize_edge E ![h, x, y] 0 1 2).symm.trans
      ((hEdge x y).trans (and_congr_right fun _ => realize_composition E f g x y))
  refine ⟨h, (realize_mapsTo E ![h, a, c] 0 1 2).mpr ⟨hh, ?_⟩, edgeSpec⟩
  intro x y hx hy
  obtain ⟨_, z, hF, hG⟩ := (edgeSpec x y).mp hy
  exact mapG.2 z y (mapF.2 x z hx hF) hG

theorem exists_composition_injection (model : Models E ZF) {f g a b c : M}
    (hf : Realize E ![f, a, b] (injection 0 1 2))
    (hg : Realize E ![g, b, c] (injection 0 1 2)) :
    ∃ h, Realize E ![h, a, c] (injection 0 1 2) := by
  have injF := (realize_injection E ![f, a, b] 0 1 2).mp hf
  have injG := (realize_injection E ![g, b, c] 0 1 2).mp hg
  have mapF := (realize_mapsTo E ![f, a, b] 0 1 2).mp injF.1
  obtain ⟨h, hh, edge⟩ := exists_composition E model injF.1 injG.1
  refine ⟨h, (realize_injection E ![h, a, c] 0 1 2).mpr ⟨hh, ?_⟩⟩
  intro x y w hx hy hxw hyw
  obtain ⟨_, u, hxu, huw⟩ := (edge x w).mp hxw
  obtain ⟨_, v, hyv, hvw⟩ := (edge y w).mp hyw
  have same := injG.2 u v w (mapF.2 x u hx hxu) (mapF.2 y v hy hyv) huw hvw
  exact injF.2 x y u hx hy hxu (same.symm ▸ hyv)

theorem exists_composition_surjection (model : Models E ZF) {f g a b c : M}
    (hf : Realize E ![f, a, b] (surjection 0 1 2))
    (hg : Realize E ![g, b, c] (surjection 0 1 2)) :
    ∃ h, Realize E ![h, a, c] (surjection 0 1 2) := by
  have surF := (realize_surjection E ![f, a, b] 0 1 2).mp hf
  have surG := (realize_surjection E ![g, b, c] 0 1 2).mp hg
  obtain ⟨h, hh, edge⟩ := exists_composition E model surF.1 surG.1
  refine ⟨h, (realize_surjection E ![h, a, c] 0 1 2).mpr ⟨hh, fun y hy => ?_⟩⟩
  obtain ⟨z, hz, hzy⟩ := surG.2 y hy
  obtain ⟨x, hx, hxz⟩ := surF.2 z hz
  exact ⟨x, hx, (edge x y).mpr ⟨hx, z, hxz, hzy⟩⟩

/-- Invert an internal bijection by collecting its reversed edges. -/
theorem exists_inverse_bijection (model : Models E ZF) {f a b : M}
    (hf : Realize E ![f, a, b] (injection 0 1 2))
    (hs : Realize E ![f, a, b] (surjection 0 1 2)) :
    ∃ g, Realize E ![g, b, a] (injection 0 1 2) ∧ Realize E ![g, b, a] (surjection 0 1 2) ∧
      ∀ y x, EdgeSpec E g y x ↔ E y b ∧ E x a ∧ EdgeSpec E f x y := by
  let φ : Formula 4 := (Formula.mem 3 1).conj (edge 0 3 2)
  have spec (y x : M) : Realize E (Fin.snoc (Fin.snoc ![f, a] y) x) φ ↔ E x a ∧ EdgeSpec E f x y := by
    simp [φ, Realize, realize_edge, Fin.snoc, Fin.castLT]
  have injF := (realize_injection E ![f, a, b] 0 1 2).mp hf
  have surF := (realize_surjection E ![f, a, b] 0 1 2).mp hs
  have mapF := (realize_mapsTo E ![f, a, b] 0 1 2).mp injF.1
  have functionF := ((realize_functionOn E ![f, a] 0 1).mp mapF.1).2
  obtain ⟨g, hg, edge⟩ := exists_functionGraph E model φ ![f, a] b (by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := surF.2 y hy
    refine ⟨x, (spec y x).mpr ⟨hx, hxy⟩, fun x' h' => ?_⟩
    obtain ⟨hx', hxy'⟩ := (spec y x').mp h'
    exact injF.2 x' x y hx' hx hxy' hxy)
  have edgeSpec (y x : M) : EdgeSpec E g y x ↔ E y b ∧ E x a ∧ EdgeSpec E f x y :=
    (realize_edge E ![g, y, x] 0 1 2).symm.trans ((edge y x).trans (and_congr_right fun _ => spec y x))
  have maps : Realize E ![g, b, a] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![g, b, a] 0 1 2).mpr ⟨hg, fun y x _ h => ((edgeSpec y x).mp h).2.1⟩
  refine ⟨g, (realize_injection E ![g, b, a] 0 1 2).mpr ⟨maps, ?_⟩,
    (realize_surjection E ![g, b, a] 0 1 2).mpr ⟨maps, ?_⟩, edgeSpec⟩
  · intro y z x _ _ hy hz
    obtain ⟨expected, _, unique⟩ := functionF x ((edgeSpec y x).mp hy).2.1
    exact (unique y ((edgeSpec y x).mp hy).2.2).trans (unique z ((edgeSpec z x).mp hz).2.2).symm
  · intro x hx
    obtain ⟨y, hy, _⟩ := functionF x hx
    have h := mapF.2 x y hx hy
    exact ⟨y, h, (edgeSpec y x).mpr ⟨h, hx, hy⟩⟩

/-- An inclusion of internal sets has its identity-on-elements injection graph. -/
theorem exists_inclusion_injection (model : Models E ZF) {a b : M}
    (sub : ∀ x, E x a → E x b) : ∃ f, Realize E ![f, a, b] (injection 0 1 2) := by
  let φ : Formula 2 := Formula.equal 0 1
  have spec (x y : M) : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) φ ↔ x = y := by
    rfl
  obtain ⟨f, hf, hEdges⟩ := exists_functionGraph E model φ Fin.elim0 a (by
    intro x _
    exact ⟨x, (spec x x).mpr rfl, fun y hy => ((spec x y).mp hy).symm⟩)
  have edgeSpec (x y : M) : EdgeSpec E f x y ↔ E x a ∧ x = y :=
    (realize_edge E ![f, x, y] 0 1 2).symm.trans ((hEdges x y).trans (and_congr_right fun _ => spec x y))
  refine ⟨f, (realize_injection E ![f, a, b] 0 1 2).mpr
    ⟨(realize_mapsTo E ![f, a, b] 0 1 2).mpr ⟨hf, fun x y hx hy => ?_⟩, ?_⟩⟩
  · exact ((edgeSpec x y).mp hy).2 ▸ sub x hx
  · intro x y z _ _ hX hY
    exact ((edgeSpec x z).mp hX).2.trans ((edgeSpec y z).mp hY).2.symm

/-- Replacement takes the image of any internal subset of a function's domain. -/
theorem exists_image (model : Models E ZF) {f a d : M}
    (hFunc : Realize E ![f, a] (functionOn 0 1)) (sub : ∀ x, E x d → E x a) :
    ∃ image, ∀ y, E y image ↔ ∃ x, E x d ∧ EdgeSpec E f x y := by
  let φ : Formula 3 := edge 0 1 2
  have spec (x y : M) : Realize E (Fin.snoc (Fin.snoc ![f] x) y) φ ↔ EdgeSpec E f x y :=
    realize_edge E (Fin.snoc (Fin.snoc ![f] x) y) 0 1 2
  have total := ((realize_functionOn E ![f, a] 0 1).mp hFunc).2
  obtain ⟨image, hImage⟩ := (SetLanguage.realize_replacement E φ).mp
    (model _ (IsZFAxiom.replacement φ)) ![f] d (by
      intro x hx
      obtain ⟨y, hy, unique⟩ := total x (sub x hx)
      exact ⟨y, (spec x y).mpr hy, fun z hz => unique z ((spec x z).mp hz)⟩)
  refine ⟨image, fun y => (hImage y).trans ?_⟩
  exact exists_congr fun x => and_congr_right fun _ => spec x y

/-- Restrict a function graph to an internal subset of its domain. -/
theorem exists_graphRestriction (model : Models E ZF) {f a d : M}
    (graph : Realize E ![f, a] (functionOn 0 1)) (sub : ∀ x, E x d → E x a) :
    ∃ g, Realize E ![g, d] (functionOn 0 1) ∧
      ∀ x y, EdgeSpec E g x y ↔ E x d ∧ EdgeSpec E f x y := by
  let φ : Formula 3 := edge 0 1 2
  have spec (x y : M) : Realize E (Fin.snoc (Fin.snoc ![f] x) y) φ ↔ EdgeSpec E f x y :=
    realize_edge E (Fin.snoc (Fin.snoc ![f] x) y) 0 1 2
  have total := ((realize_functionOn E ![f, a] 0 1).mp graph).2
  obtain ⟨g, hg, hG⟩ := exists_functionGraph E model φ ![f] d (by
    intro x hx
    obtain ⟨y, hy, unique⟩ := total x (sub x hx)
    exact ⟨y, (spec x y).mpr hy, fun z hz => unique z ((spec x z).mp hz)⟩)
  exact ⟨g, hg, fun x y => (realize_edge E ![g, x, y] 0 1 2).symm.trans
    ((hG x y).trans (and_congr_right fun _ => spec x y))⟩

theorem injection_of_codomain_subset {f a b c : M}
    (injective : Realize E ![f, a, b] (injection 0 1 2)) (sub : ∀ x, E x b → E x c) :
    Realize E ![f, a, c] (injection 0 1 2) := by
  have inj := (realize_injection E ![f, a, b] 0 1 2).mp injective
  have map := (realize_mapsTo E ![f, a, b] 0 1 2).mp inj.1
  exact (realize_injection E ![f, a, c] 0 1 2).mpr
    ⟨(realize_mapsTo E ![f, a, c] 0 1 2).mpr ⟨map.1, fun x y hx hy => sub y (map.2 x y hx hy)⟩, inj.2⟩

end OAI.PartitionConsistency.InternalGraphOperations
