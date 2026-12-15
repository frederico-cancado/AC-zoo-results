import InternalGroupConjugation
import InternalKernelConjugacyFibers

/-! Internal marker-conjugacy classes over fibers of a surjection. -/

namespace OAI.PartitionConsistency.InternalFiberMarkerClass

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordFold InternalGroupConjugation InternalGroupTable InternalEvaluationHomomorphism
  InternalKernelConjugacyFibers

variable {M : Type*} (E : M → M → Prop)

def fiberMarkerFormula : Formula 5 :=
  .ex ((Formula.mem 5 0).conj ((edge 1 5 2).conj (edge 3 5 4)))

theorem realize_fiberMarkerFormula (source profiles profile conjugates q : M) :
    Realize E (Fin.snoc ![source, profiles, profile, conjugates] q) fiberMarkerFormula ↔
      ∃ g, E g source ∧ EdgeSpec E profiles g profile ∧ EdgeSpec E conjugates g q := by
  simp only [fiberMarkerFormula, Realize, realize_edge]
  rfl

/-- Each fiber of a surjective internal map determines a nonempty internal
set of marker conjugates. No simultaneous choice of fiber representatives is
made. -/
theorem exists_nonempty_fiberMarkerClass (model : Models E ZF)
    {source profiles profile target conjugates kernel : M}
    (surjective : ∀ p, E p target → ∃ g, E g source ∧ EdgeSpec E profiles g p)
    (conjugatesMap : Realize E ![conjugates, source, kernel] (mapsTo 0 1 2))
    (profileIn : E profile target) :
    ∃ markerClass, (∀ q, E q markerClass ↔ E q kernel ∧
      ∃ g, E g source ∧ EdgeSpec E profiles g profile ∧ EdgeSpec E conjugates g q) ∧
      ∃ q, E q markerClass := by
  obtain ⟨markerClass, classSpec⟩ := (realize_separation E fiberMarkerFormula).mp
    (model _ (IsZFAxiom.separation fiberMarkerFormula)) ![source, profiles, profile, conjugates] kernel
  have spec (q : M) : E q markerClass ↔ E q kernel ∧
      ∃ g, E g source ∧ EdgeSpec E profiles g profile ∧ EdgeSpec E conjugates g q :=
    (classSpec q).trans (and_congr_right fun _ => realize_fiberMarkerFormula E source profiles profile conjugates q)
  obtain ⟨g, gIn, profileEdge⟩ := surjective profile profileIn
  have info := (realize_mapsTo E ![conjugates, source, kernel] 0 1 2).mp conjugatesMap
  obtain ⟨q, qEdge, _⟩ := ((realize_functionOn E ![conjugates, source] 0 1).mp info.1).2 g gIn
  exact ⟨markerClass, spec, q, (spec q).mpr ⟨info.2 g q gIn qEdge, g, gIn, profileEdge, qEdge⟩⟩

/-- Every fiber gives a nonempty internal marker class which is a single
orbit for kernel conjugation, relative to any of its representatives. -/
theorem exists_fiberMarkerClass_as_kernelOrbit (model : Models E ZF)
    {source sourceSquare sourceOp sourceOne target targetSquare targetOp targetOne profiles kernel
      marker conjugates profile : M}
    (sourceGroup : GroupTable E source sourceSquare sourceOp sourceOne)
    (targetGroup : GroupTable E target targetSquare targetOp targetOne)
    (profileHom : GroupHomomorphism E source target sourceOp targetOp sourceOne targetOne profiles)
    (kernelSpec : ∀ x, E x kernel ↔ E x source ∧ EdgeSpec E profiles x targetOne)
    (surjective : ∀ p, E p target → ∃ g, E g source ∧ EdgeSpec E profiles g p)
    (markerIn : E marker source)
    (conjugatesMap : Realize E ![conjugates, source, kernel] (mapsTo 0 1 2))
    (conjugatesSpec : ∀ g q, EdgeSpec E conjugates g q ↔ E g source ∧
      Conjugates E source sourceOp sourceOne marker g q)
    (profileIn : E profile target) :
    ∃ markerClass representative, E representative markerClass ∧
      (∀ q, E q markerClass ↔ E q kernel ∧ ∃ g, E g source ∧
        EdgeSpec E profiles g profile ∧ EdgeSpec E conjugates g q) ∧
      ∀ q, E q markerClass ↔ E q kernel ∧ ∃ k, E k kernel ∧
        Conjugates E source sourceOp sourceOne representative k q := by
  obtain ⟨markerClass, classSpec, representative, representativeIn⟩ :=
    exists_nonempty_fiberMarkerClass E model surjective conjugatesMap profileIn
  obtain ⟨representativeKernel, g, gIn, gProfile, conjugateEdge⟩ := (classSpec representative).mp representativeIn
  have representativeSource := ((kernelSpec representative).mp representativeKernel).1
  have representativeConjugate := ((conjugatesSpec g representative).mp conjugateEdge).2
  refine ⟨markerClass, representative, representativeIn, classSpec, ?_⟩
  intro q
  constructor
  · intro qClass
    have qData := (classSpec q).mp qClass
    have qSource := ((kernelSpec q).mp qData.1).1
    have equivalent := fiberMarkerClass_iff_kernelOrbit E model sourceGroup targetGroup profileHom kernelSpec
      markerIn gIn representativeSource qSource profileIn gProfile representativeConjugate
    obtain ⟨r, rIn, rProfile, edge⟩ := qData.2
    exact ⟨qData.1, equivalent.mp ⟨r, rIn, rProfile, ((conjugatesSpec r q).mp edge).2⟩⟩
  · rintro ⟨qKernel, k, kIn, conjugate⟩
    have qSource := ((kernelSpec q).mp qKernel).1
    have equivalent := fiberMarkerClass_iff_kernelOrbit E model sourceGroup targetGroup profileHom kernelSpec
      markerIn gIn representativeSource qSource profileIn gProfile representativeConjugate
    obtain ⟨r, rIn, rProfile, rConjugate⟩ := equivalent.mpr ⟨k, kIn, conjugate⟩
    exact (classSpec q).mpr ⟨qKernel, r, rIn, rProfile, (conjugatesSpec r q).mpr ⟨rIn, rConjugate⟩⟩

end OAI.PartitionConsistency.InternalFiberMarkerClass
