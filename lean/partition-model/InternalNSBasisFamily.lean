import InternalNSDependence

/-!
# Transporting finite determination through a subgroup basis

For each parameter S, restrict the ambient evaluation to the basis of
the subgroup, read a coordinate, and extend the resulting assignment
freely. The coordinate need not be a homomorphism on the whole group.
Its values on the basis suffice to determine the second family.
-/

namespace OAI.PartitionConsistency.InternalNSBasisFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty
  InternalNSPrinciples InternalNSGeneration InternalNSDependence

variable {M : Type*} (E : M → M → Prop)

/-- Agreement with the coordinate of the ambient map on basis values. -/
def Reads (basis z h k : M) : Prop :=
  ∀ a x y v, EdgeSpec E basis a x → EdgeSpec E h x y → EdgeSpec E z y v → EdgeSpec E k x v

private def readsCoord {n : ℕ} (basis z h k : Fin n) : Formula n :=
  let body : Formula 8 := (edge 0 4 5).imp ((edge 2 5 6).imp ((edge 1 6 7).imp (edge 3 5 7)))
  rename ![basis, z, h, k] (.all (.all (.all (.all body))))

private theorem realize_readsCoord {n : ℕ} (v : Fin n → M) (basis z h k : Fin n) :
    Realize E v (readsCoord basis z h k) ↔ Reads E (v basis) (v z) (v h) (v k) := by
  simp only [readsCoord, Reads, realize_rename, Realize, realize_edge]
  rfl

private def liftFormula : Formula 11 :=
  (groupHomomorphism 0 1 2 3 4 5 10).conj
    (.ex ((edge 8 9 11).conj (readsCoord 6 7 11 10)))

private theorem realize_liftFormula (H C n add e zero basis z ambient S k : M) :
    Realize E (Fin.snoc (Fin.snoc ![H, C, n, add, e, zero, basis, z, ambient] S) k)
      liftFormula ↔ GroupHomomorphism E H C n add e zero k ∧
        ∃ h, EdgeSpec E ambient S h ∧ Reads E basis z h k := by
  simp only [liftFormula, Realize, realize_groupHomomorphism, realize_edge, realize_readsCoord]
  rfl

theorem exists_basis_family (model : Models E ZF)
    {G m e D op d H hs n B basis C cs add zero z ambient P : M}
    (sub : Subgroup E G m H n) (hgrp : GroupTable E H hs n e)
    (hfree : FreeOn E B H n e basis) (bits : GroupTable E C cs add zero)
    (coord : Realize E ![z, D, C] (mapsTo 0 1 2))
    (on : Realize E ![ambient, P] (functionOn 0 1))
    (homs : ∀ S h, EdgeSpec E ambient S h → GroupHomomorphism E G D m op e d h)
    (dep : ∀ x, E x G → Determined E ambient x) :
    ∃ family, Realize E ![family, P] (functionOn 0 1) ∧
      (∀ S k, EdgeSpec E family S k ↔ E S P ∧ GroupHomomorphism E H C n add e zero k ∧
        ∃ h, EdgeSpec E ambient S h ∧ Reads E basis z h k) ∧
      ∀ q, E q H → Determined E family q := by
  have genMaps := hfree.maps E
  have intoG := resize E genMaps (fun _ x hx => sub.1 x (ran E genMaps hx))
  let params := ![H, C, n, add, e, zero, basis, z, ambient]
  have total (S : M) (hS : E S P) :
      ∃! k, Realize E (Fin.snoc (Fin.snoc params S) k) liftFormula := by
    obtain ⟨h, hh, unique⟩ := ((realize_functionOn E ![ambient, P] 0 1).mp on).2 S hS
    have hom := homs S h hh
    obtain ⟨track, tm, ts⟩ := exists_composition E model intoG hom.1
    obtain ⟨input, im, ispec⟩ := exists_composition E model tm coord
    obtain ⟨k, ⟨hk, ext⟩, _⟩ := hfree.2 C cs add zero input bits im
    have read : Reads E basis z h k := by
      intro a x y v ax xy yv
      have ha := dom E genMaps ax
      exact ext a x v ax ((ispec a v).mpr ⟨ha, y, (ts a y).mpr ⟨ha, x, ax, xy⟩, yv⟩)
    refine ⟨k, (realize_liftFormula E H C n add e zero basis z ambient S k).mpr
      ⟨hk, h, hh, read⟩, ?_⟩
    intro l hl
    obtain ⟨kl, g, hg, read'⟩ :=
      (realize_liftFormula E H C n add e zero basis z ambient S l).mp hl
    have eq := unique g hg
    subst g
    apply hom_ext E model hfree bits kl hk
    intro a x v ax xv
    obtain ⟨y, xy⟩ := val E hom.1 (ran E intoG ax)
    obtain ⟨w, yw⟩ := val E coord (ran E hom.1 xy)
    exact single E kl.1 (read' a x y w ax xy yw) xv ▸ read a x y w ax xy yw
  obtain ⟨family, func, raw⟩ := exists_functionGraph E model liftFormula params P total
  have spec (S k : M) : EdgeSpec E family S k ↔ E S P ∧ GroupHomomorphism E H C n add e zero k ∧
      ∃ h, EdgeSpec E ambient S h ∧ Reads E basis z h k :=
    (realize_edge E ![family, S, k] 0 1 2).symm.trans ((raw S k).trans (and_congr Iff.rfl
      (realize_liftFormula E H C n add e zero basis z ambient S k)))
  refine ⟨family, func, spec, determined_all E model hgrp hfree bits
    (fun S k h => ((spec S k).mp h).2.1) ?_⟩
  intro a x ax
  have xG := ran E intoG ax
  obtain ⟨F, fin, dx⟩ := dep x xG
  refine ⟨F, fin, ?_⟩
  intro S T k l v sk tl same xv
  obtain ⟨_, hk, h, sh, rh⟩ := (spec S k).mp sk
  obtain ⟨_, _, g, tg, rg⟩ := (spec T l).mp tl
  have hom := homs S h sh
  obtain ⟨y, xy⟩ := val E hom.1 xG
  obtain ⟨w, yw⟩ := val E coord (ran E hom.1 xy)
  have eq := single E hk.1 (rh a x y w ax xy yw) xv
  exact eq ▸ rg a x y w ax (dx S T h g y sh tg same xy) yw

end OAI.PartitionConsistency.InternalNSBasisFamily
