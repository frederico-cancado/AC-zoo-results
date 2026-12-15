import InternalNSDetector
import InternalNSGeneration
import InternalGroupConjugation

/-!
# Evaluating marker conjugates with the finite detector

The assignment to ambient generators takes a special marker to T, a
selected set S to A and all other generators to the identity. On any
subgroup annihilated by the parity of S its last coordinate is an internal
homomorphism. We evaluate it on both kinds of generator conjugates.
-/

namespace OAI.PartitionConsistency.InternalNSDetectorEndpoints

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupTable InternalEvaluationHomomorphism InternalWordInduction
  InternalNSDetector InternalNSPrinciples InternalGroupHomComposition InternalGroupConjugation
  InternalSignedLetterValues InternalFreeUniversalProperty InternalNSGeneration

variable {M : Type*} (E : M → M → Prop)

abbrev Map (f X Y : M) := Realize E ![f, X, Y] (mapsTo 0 1 2)

private def assignmentFormula : Formula 7 :=
  ((Formula.equal 5 0).imp (Formula.equal 6 2)).conj
    ((Formula.equal 5 0).neg.imp (((Formula.mem 5 1).imp (Formula.equal 6 3)).conj
      ((Formula.mem 5 1).neg.imp (Formula.equal 6 4))))

theorem exists_assignment (model : Models E ZF) {D d T A : M}
    (A0 marker S : M) (dIn : E d D) (tIn : E T D) (aIn : E A D) :
    ∃ f, Map E f A0 D ∧ (E marker A0 → EdgeSpec E f marker T) ∧
      ∀ x, E x A0 → x ≠ marker → (E x S → EdgeSpec E f x A) ∧
        (¬ E x S → EdgeSpec E f x d) := by
  classical
  let val (x : M) := if x = marker then T else if E x S then A else d
  let params := ![marker, S, T, A, d]
  have spec (x y : M) : Realize E (Fin.snoc (Fin.snoc params x) y) assignmentFormula ↔ y = val x := by
    simp only [assignmentFormula, Realize]
    change ((x = marker → y = T) ∧
      (x ≠ marker → (E x S → y = A) ∧ (¬ E x S → y = d))) ↔ y = val x
    by_cases h : x = marker
    · simp [h, val]
    · by_cases hx : E x S <;> simp [h, hx, val]
  obtain ⟨f, on, edges⟩ := exists_functionGraph E model assignmentFormula params A0
    (fun x _ => ⟨val x, (spec _ _).mpr rfl, fun y h => (spec _ _).mp h⟩)
  have edge (x y : M) : EdgeSpec E f x y ↔ E x A0 ∧ y = val x :=
    (realize_edge E ![f, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => spec x y))
  refine ⟨f, (realize_mapsTo E ![f, A0, D] 0 1 2).mpr ⟨on, ?_⟩,
    fun hx => (edge _ _).mpr ⟨hx, by simp [val]⟩, ?_⟩
  · intro x y _ h
    rw [((edge _ _).mp h).2]
    unfold val
    split
    · exact tIn
    · split
      · exact aIn
      · exact dIn
  · intro x hx ne
    exact ⟨fun h => (edge _ _).mpr ⟨hx, by simp [val, ne, h]⟩,
      fun h => (edge _ _).mpr ⟨hx, by simp [val, ne, h]⟩⟩

/-- Images of conjugates can be evaluated when the conjugator maps to an
involution in the target. This includes the identity. -/
private theorem image_conjugate (model : Models E ZF)
    {G gs m e D ds op d h t g q T a b c : M}
    (grp : GroupTable E G gs m e) (target : GroupTable E D ds op d)
    (hom : GroupHomomorphism E G D m op e d h)
    (marker : EdgeSpec E h t T) (gen : EdgeSpec E h g a) (aIn : E a D)
    (aa : StepValue E op a a d) (aT : StepValue E op a T b) (ba : StepValue E op b a c)
    (conj : Conjugates E G m e t g q) : EdgeSpec E h q c := by
  obtain ⟨i, j, hi, gi, _, gt, ji⟩ := conj
  obtain ⟨v, iv⟩ := val E hom.1 hi
  have hv := ran E hom.1 iv
  have eq := groupInverse_unique E target aIn aIn hv aa (hom.2.2 g i e a v d gi gen iv hom.2.1)
  subst v
  obtain ⟨u, ju⟩ := val E hom.1 (prod_mem E grp gt).2.2
  have eq := prod_eq E model target (hom.2.2 g t j a T u gt gen marker ju) aT
  subst u
  obtain ⟨w, qw⟩ := val E hom.1 (prod_mem E grp ji).2.2
  have eq := prod_eq E model target (hom.2.2 j i q b a w ji ju iv qw) ba
  exact eq ▸ qw

/-- Restrict an ambient homomorphism to an internal subgroup before reading
the last coordinate. All values of the resulting map are described using
the original ambient homomorphism. -/
theorem exists_zHom_on_subgroup (model : Models E ZF)
    {G m e H hs n C add zero one D square op d proj z A T AT Q h : M}
    (sub : Subgroup E G m H n) (hgrp : GroupTable E H hs n e)
    (det : Detector E C add zero one D square op d proj z A T AT Q)
    (hom : GroupHomomorphism E G D m op e d h)
    (zeroImage : ∀ x y, E x H → EdgeSpec E h x y → EdgeSpec E proj y zero) :
    ∃ k, GroupHomomorphism E H C n add e zero k ∧
      ∀ x v, EdgeSpec E k x v ↔ E x H ∧ ∃ y, EdgeSpec E h x y ∧ EdgeSpec E z y v := by
  have maps := (realize_mapsTo E ![h, G, D] 0 1 2).mp hom.1
  obtain ⟨f, on, edge⟩ := exists_graphRestriction E model maps.1 sub.1
  have restrict : GroupHomomorphism E H D n op e d f := by
    refine ⟨(realize_mapsTo E ![f, H, D] 0 1 2).mpr ⟨on, ?_⟩,
      (edge _ _).mpr ⟨hgrp.1, hom.2.1⟩, ?_⟩
    · exact fun _ _ _ hx => ran E hom.1 ((edge _ _).mp hx).2
    · intro a b c x y w step ha hb hc
      exact hom.2.2 a b c x y w (sub.2 a b c step) ((edge _ _).mp ha).2
        ((edge _ _).mp hb).2 ((edge _ _).mp hc).2
  obtain ⟨k, hk, spec⟩ := det.exists_zHom E model restrict
    (fun x y hxy => (edge x y).mp hxy |>.elim (zeroImage x y))
  refine ⟨k, hk, fun x v => (spec x v).trans (and_congr_right fun hx => ?_)⟩
  exact exists_congr fun y => and_congr_left fun _ => (edge x y).trans (and_iff_right hx)

/-- For a block S and its ambient parity map, obtain an internal
homomorphism on H distinguishing conjugates by letters in S from those by
other non-marker letters. With S empty the same construction gives the
constant-zero endpoint on those conjugates. -/
theorem exists_endpoints (model : Models E ZF)
    {G gs m e A0 gen H hs n C cs add zero one D square op d proj z A T AT Q marker t S p : M}
    (grp : GroupTable E G gs m e) (free : FreeOn E A0 G m e gen)
    (sub : Subgroup E G m H n) (hgrp : GroupTable E H hs n e)
    (bits : GroupTable E C cs add zero)
    (det : Detector E C add zero one D square op d proj z A T AT Q)
    (markerEdge : EdgeSpec E gen marker t) (avoid : ¬ E marker S)
    (parity : GroupHomomorphism E G C m add e zero p)
    (parityGen : ∀ a x, EdgeSpec E gen a x →
      (E a S → EdgeSpec E p x one) ∧ (¬ E a S → EdgeSpec E p x zero))
    (parityH : ∀ x, E x H → EdgeSpec E p x zero) :
    ∃ h k, GroupHomomorphism E G D m op e d h ∧ GroupHomomorphism E H C n add e zero k ∧
      EdgeSpec E h t T ∧ (∀ a x, EdgeSpec E gen a x → a ≠ marker →
        (E a S → EdgeSpec E h x A) ∧ (¬ E a S → EdgeSpec E h x d)) ∧
      (∀ x v, EdgeSpec E k x v ↔ E x H ∧ ∃ y, EdgeSpec E h x y ∧ EdgeSpec E z y v) ∧
      ∀ a g q, EdgeSpec E gen a g → a ≠ marker → E q H → Conjugates E G m e t g q →
        (E a S → EdgeSpec E k q one) ∧ (¬ E a S → EdgeSpec E k q zero) := by
  obtain ⟨input, inputMaps, mark, others⟩ :=
    exists_assignment E model A0 marker S det.group.1 det.tMem det.aMem
  obtain ⟨h, ⟨hom, ext⟩, _⟩ := free.2 D square op d input det.group inputMaps
  have markerVal := ext marker t T markerEdge (mark (dom E (free.maps E) markerEdge))
  have genVal (a x : M) (hx : EdgeSpec E gen a x) (ne : a ≠ marker) :
      (E a S → EdgeSpec E h x A) ∧ (¬ E a S → EdgeSpec E h x d) := by
    have vals := others a (dom E (free.maps E) hx) ne
    exact ⟨fun ha => ext a x A hx (vals.1 ha), fun ha => ext a x d hx (vals.2 ha)⟩
  obtain ⟨p', comp, compEdges⟩ := exists_composedGroupHom E model hom det.projHom
  have same : p = p' := by
    apply hom_ext E model free bits parity comp
    intro a x y hx hy
    refine (compEdges _ _).mpr ⟨ran E (free.maps E) hx, ?_⟩
    by_cases ha : E a S
    · have ne : a ≠ marker := fun h => avoid (h ▸ ha)
      have eq := single E parity.1 hy ((parityGen _ _ hx).1 ha)
      subst y
      exact ⟨A, (genVal _ _ hx ne).1 ha, det.projA⟩
    · have eq := single E parity.1 hy ((parityGen _ _ hx).2 ha)
      subst y
      by_cases ne : a = marker
      · subst a
        have eq := single E (free.maps E) hx markerEdge
        subst x
        exact ⟨T, markerVal, det.projT⟩
      · exact ⟨d, (genVal _ _ hx ne).2 ha, det.projHom.2.1⟩
  have zeroImage (x y : M) (hx : E x H) (hy : EdgeSpec E h x y) : EdgeSpec E proj y zero := by
    obtain ⟨_, y', hy', hz⟩ := (compEdges x zero).mp (same ▸ parityH x hx)
    exact single E hom.1 hy' hy ▸ hz
  obtain ⟨k, hk, kEdges⟩ := exists_zHom_on_subgroup E model sub hgrp det hom zeroImage
  refine ⟨h, k, hom, hk, markerVal, genVal, kEdges, ?_⟩
  intro a g q hg ne hq conj
  constructor
  · intro ha
    have hQ := image_conjugate E model grp det.group hom markerVal ((genVal _ _ hg ne).1 ha)
      det.aMem det.aa det.atStep det.ata conj
    exact (kEdges _ _).mpr ⟨hq, Q, hQ, det.zQ⟩
  · intro ha
    have unit := det.group.2.2.2.2.1
    have hT := image_conjugate E model grp det.group hom markerVal ((genVal _ _ hg ne).2 ha)
      det.group.1 (unit d det.group.1).1 (unit T det.tMem).1 (unit T det.tMem).2 conj
    exact (kEdges _ _).mpr ⟨hq, T, hT, det.zT⟩

end OAI.PartitionConsistency.InternalNSDetectorEndpoints
