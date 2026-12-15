import InternalNSDetectorEndpoints
import InternalNSDependence

/-!
# The family of ambient detector maps

Every selected set S gives a unique map from the ambient free group to
the finite detector. Replacement collects these maps. A single letter
depends only on its own membership in S, hence each group element depends
on an internally finite set of membership decisions.
-/

namespace OAI.PartitionConsistency.InternalNSAmbientFamily

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalGroupTable InternalEvaluationHomomorphism InternalNSPrinciples InternalNSGeneration
  InternalNSDetector InternalNSDetectorEndpoints InternalNSDependence

variable {M : Type*} (E : M → M → Prop)

private def Ambient (G D m op e d gen marker t T A S h : M) : Prop :=
  GroupHomomorphism E G D m op e d h ∧ EdgeSpec E h t T ∧
    ∀ a x, EdgeSpec E gen a x → a ≠ marker →
      (E a S → EdgeSpec E h x A) ∧ (¬ E a S → EdgeSpec E h x d)

private def ambientFormula : Formula 13 :=
  let other : Formula 15 := (edge 6 13 14).imp ((Formula.equal 13 7).neg.imp
    (((Formula.mem 13 11).imp (edge 12 14 10)).conj ((Formula.mem 13 11).neg.imp (edge 12 14 5))))
  (groupHomomorphism 0 1 2 3 4 5 12).conj ((edge 12 8 9).conj (.all (.all other)))

private theorem realize_ambientFormula (G D m op e d gen marker t T A S h : M) :
    Realize E (Fin.snoc (Fin.snoc ![G, D, m, op, e, d, gen, marker, t, T, A] S) h) ambientFormula ↔
      Ambient E G D m op e d gen marker t T A S h := by
  simp only [ambientFormula, Ambient, Realize, realize_groupHomomorphism, realize_edge]
  rfl

private theorem letter_agreement
    {A0 G D m op e d gen marker t T A S R h k a x y : M}
    (free : FreeOn E A0 G m e gen) (markerEdge : EdgeSpec E gen marker t)
    (first : Ambient E G D m op e d gen marker t T A S h)
    (second : Ambient E G D m op e d gen marker t T A R k)
    (hx : EdgeSpec E gen a x) (agree : E a S ↔ E a R) (hy : EdgeSpec E h x y) :
    EdgeSpec E k x y := by
  by_cases ne : a = marker
  · subst a
    have eq := single E (free.maps E) hx markerEdge
    subst x
    exact single E first.1.1 first.2.1 hy ▸ second.2.1
  · have left := first.2.2 a x hx ne
    have right := second.2.2 a x hx ne
    by_cases ha : E a S
    · exact single E first.1.1 (left.1 ha) hy ▸ right.1 (agree.mp ha)
    · exact single E first.1.1 (left.2 ha) hy ▸ right.2 (mt agree.mpr ha)

/-- The detector family exists internally for any parameter set P, in
particular the model's full powerset of the non-marker letters. -/
theorem exists_ambient_family (model : Models E ZF)
    {G gs m e A0 gen C add zero one D square op d proj z A T AT Q marker t : M}
    (grp : GroupTable E G gs m e) (free : FreeOn E A0 G m e gen)
    (det : Detector E C add zero one D square op d proj z A T AT Q)
    (markerEdge : EdgeSpec E gen marker t) (P : M) :
    ∃ family, Realize E ![family, P] (functionOn 0 1) ∧
      (∀ S h, EdgeSpec E family S h ↔ E S P ∧ GroupHomomorphism E G D m op e d h ∧
        EdgeSpec E h t T ∧ ∀ a x, EdgeSpec E gen a x → a ≠ marker →
          (E a S → EdgeSpec E h x A) ∧ (¬ E a S → EdgeSpec E h x d)) ∧
      ∀ x, E x G → Determined E family x := by
  let params := ![G, D, m, op, e, d, gen, marker, t, T, A]
  have spec := realize_ambientFormula E G D m op e d gen marker t T A
  have total (S : M) (_ : E S P) : ∃! h, Realize E (Fin.snoc (Fin.snoc params S) h) ambientFormula := by
    obtain ⟨input, maps, mark, others⟩ :=
      exists_assignment E model A0 marker S det.group.1 det.tMem det.aMem
    obtain ⟨h, ⟨hom, ext⟩, _⟩ := free.2 D square op d input det.group maps
    have ambient : Ambient E G D m op e d gen marker t T A S h := by
      refine ⟨hom, ext marker t T markerEdge (mark (dom E (free.maps E) markerEdge)), ?_⟩
      intro a x hx ne
      have cond := others a (dom E (free.maps E) hx) ne
      exact ⟨fun ha => ext a x A hx (cond.1 ha), fun ha => ext a x d hx (cond.2 ha)⟩
    refine ⟨h, (spec _ _).mpr ambient, ?_⟩
    intro k hk
    have other := (spec _ _).mp hk
    exact hom_ext E model free det.group other.1 hom
      (fun _ _ _ hx => letter_agreement E free markerEdge other ambient hx Iff.rfl)
  obtain ⟨family, on, edges⟩ := exists_functionGraph E model ambientFormula params P total
  have edge (S h : M) : EdgeSpec E family S h ↔ E S P ∧ Ambient E G D m op e d gen marker t T A S h :=
    (realize_edge E ![family, S, h] 0 1 2).symm.trans
      ((edges S h).trans (and_congr_right fun _ => spec S h))
  refine ⟨family, on, edge, determined_all E model grp free det.group
    (fun _ _ h => ((edge _ _).mp h).2.1) ?_⟩
  intro a x hx
  apply determined_single E model a
  intro S R h k y hs hr
  exact letter_agreement E free markerEdge ((edge _ _).mp hs).2 ((edge _ _).mp hr).2 hx

end OAI.PartitionConsistency.InternalNSAmbientFamily
