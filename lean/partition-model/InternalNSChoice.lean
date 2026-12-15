import InternalNSAmbientFamily
import InternalNSBasisFamily
import InternalNSEssential
import InternalNSKernel

/-!
# Choice from the normal-subgroup form of Nielsen–Schreier

For a surjection, add a marker and take the common kernel of the parity
characters of the fibers. Given a basis of this normal subgroup, each
subset of the domain produces a two-valued character by evaluating the
basis in a finite group and reading a coordinate.

On a marker conjugate, the character is independent of the representative
within its fiber. It changes from zero to one between the empty parameter
and that fiber. Its essential inputs form a canonical finite set meeting
the fiber. This supplies the finite supports needed for Choice in ZF.
-/

namespace OAI.PartitionConsistency.InternalNSChoice

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalSetOperations InternalFiniteSets InternalGroupTable InternalEvaluationHomomorphism
  InternalGroupHomComposition InternalNSPrinciples InternalNSGeneration InternalNSDetector
  InternalNSDetectorEndpoints InternalNSKernel InternalNSDependence InternalNSAmbientFamily
  InternalNSBasisFamily InternalNSEssential InternalCodedFiniteSupports

variable {M : Type*} (E : M → M → Prop)

/-- A basis for the parity kernel suffices to obtain finite sets meeting
all the fibers of this particular surjection. -/
theorem supports_of_kernel_basis (model : Models E ZF)
    {r X Y A0 C cs add zero one G gs m e gen H hs n t conj B basis
      D square op d proj z A T AT Q : M}
    (surj : Realize E ![r, X, Y] (surjection 0 1 2))
    (bits : GroupTable E C cs add zero) (hne : zero ≠ one)
    (det : Detector E C add zero one D square op d proj z A T AT Q)
    (ker : Kernel E r X Y A0 C add zero one G gs m e gen H hs n t conj)
    (free : FreeOn E B H n e basis) :
    ∃ supports, FiniteSupportWitness E X Y r supports := by
  have maps := ((realize_surjection E ![r, X, Y] 0 1 2).mp surj).1
  obtain ⟨P, power⟩ := exists_powerSet E model X
  obtain ⟨ambient, on, amb, adep⟩ :=
    exists_ambient_family E model ker.group ker.free det ker.markerEdge P
  obtain ⟨family, func, spec, dep⟩ :=
    exists_basis_family E model ker.sub ker.hgroup free bits det.zMaps on
      (fun S h sh => ((amb S h).mp sh).2.1) adep
  have total (S : M) (hS : E S P) : ∃ k, EdgeSpec E family S k :=
    (((realize_functionOn E ![family, P] 0 1).mp func).2 S hS).exists
  have endpoint (S p : M) (hS : E S P)
      (hom : GroupHomomorphism E G C m add e zero p)
      (letters : ∀ a x, EdgeSpec E gen a x →
        (E a S → EdgeSpec E p x one) ∧ (¬ E a S → EdgeSpec E p x zero))
      (vanish : ∀ x, E x H → EdgeSpec E p x zero) :
      ∃ k, EdgeSpec E family S k ∧
        ∀ a q, EdgeSpec E conj a q →
          (E a S → EdgeSpec E k q one) ∧ (¬ E a S → EdgeSpec E k q zero) := by
    have outside : ¬ E X S := fun h => mem_irrefl E model X ((power S).mp hS X h)
    obtain ⟨h, k, hh, hk, mark, others, read, value⟩ :=
      exists_endpoints E model ker.group ker.free ker.sub ker.hgroup bits det ker.markerEdge
        outside hom letters vanish
    have sh := (amb S h).mpr ⟨hS, hh, mark, others⟩
    have compat : Reads E basis z h k := fun _ x y v ax xy yv =>
      (read x v).mpr ⟨ran E (free.maps E) ax, y, xy, yv⟩
    refine ⟨k, (spec S k).mpr ⟨hS, hk, h, sh, compat⟩, ?_⟩
    intro a q aq
    obtain ⟨g, ag, cg⟩ := ker.conjSpec a q aq
    have ne : a ≠ X := by
      have ha := dom E ker.conjMaps aq
      intro eq
      subst a
      exact mem_irrefl E model X ha
    exact value a g q ag ne (ran E ker.conjMaps aq) cg
  obtain ⟨empty, emptySpec⟩ := model emptySet IsZFAxiom.emptySet
  have emp : EmptySpec E empty := emptySpec
  obtain ⟨const, hc, edges⟩ := exists_constantGroupHom E model ker.group bits
  obtain ⟨start, hstart, startVal⟩ := endpoint empty const
    ((power empty).mpr (fun x hx => (emp x hx).elim)) hc
    (fun a x ax => ⟨fun h => (emp a h).elim,
      fun _ => (edges x zero).mpr ⟨ran E (ker.free.maps E) ax, rfl⟩⟩)
    (fun x hx => (edges x zero).mpr ⟨ker.sub.1 x hx, rfl⟩)
  obtain ⟨_, fiber, _⟩ := exists_fibers E model maps
  apply exists_supports E model surj ker.conjMaps dep
  · intro a b i q u S k v ai bi aq bu sk
    exact ker.same a b i q u k v ai bi aq bu ((spec S k).mp sk).2.1
  intro a i q ai aq
  have hi := ran E maps ai
  obtain ⟨U, _, fibers⟩ := fiber i hi
  have subU (x : M) (hx : E x U) : E x X := dom E maps ((fibers x).mp hx)
  obtain ⟨p, hp, letters, vanish⟩ := ker.parity i hi
  obtain ⟨finish, hfinish, endVal⟩ := endpoint U p ((power U).mpr subU) hp (by
    intro b x bx
    rw [fibers b]
    exact letters b x bx) vanish
  have yes := (startVal a q aq).2 (emp a)
  have no : ¬ EdgeSpec E finish q zero := fun he =>
    hne (single E ((spec U finish).mp hfinish).2.1.1 he
      ((endVal a q aq).1 ((fibers a).mpr ai)))
  obtain ⟨b, hb, sensitive⟩ := essential_meets E model power total (dep q (ran E ker.conjMaps aq))
    subU emp hstart hfinish yes no
  exact ⟨b, (fibers b).mp hb, sensitive⟩

/-- Normal Nielsen–Schreier supplies a finite-support witness for every
internal surjection, without a coding or ordering hypothesis. -/
theorem finite_supports_of_normal_ns (model : Models E ZF) (ns : NormalNielsenSchreier E)
    {r X Y : M} (surj : Realize E ![r, X, Y] (surjection 0 1 2)) :
    ∃ supports, FiniteSupportWitness E X Y r supports := by
  obtain ⟨C, cs, add, zero, one, bits, ne, pair, xor⟩ := exists_xorGroup E model
  obtain ⟨D, ds, op, d, proj, z, A, T, AT, Q, det⟩ := exists_detector E model ne pair xor
  obtain ⟨A0, letters⟩ := exists_adjoin E model X X
  obtain ⟨G, gs, m, e, gen, H, hs, n, t, conj, ker⟩ :=
    exists_kernel E model surj letters bits ne pair
  obtain ⟨B, basis, free⟩ := ns G gs m e H hs n ker.group ⟨A0, gen, ker.free⟩
    ker.hgroup ker.sub ker.normal
  exact supports_of_kernel_basis E model surj bits ne det ker free

/-- The reverse implication works even for the normal-subgroup restriction. -/
theorem ac_of_normal_ns (model : Models E ZF) (ns : NormalNielsenSchreier E) :
    Realize E Fin.elim0 AC :=
  AC_of_codedFiniteSupports E model fun _ _ _ surj _ => finite_supports_of_normal_ns E model ns surj

theorem ac_of_ns (model : Models E ZF) (ns : NielsenSchreier E) : Realize E Fin.elim0 AC :=
  ac_of_normal_ns E model (normal_of_ns E ns)

end OAI.PartitionConsistency.InternalNSChoice
