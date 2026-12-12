import InternalDirectSumSubspace
import InternalFiniteRanges

/-! The diagonal scalar graph of a map into an internal function product. -/

namespace OAI.PartitionConsistency.InternalDiagonalCoefficientGraph

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalFunctionSpaces InternalFiniteRanges

variable {M : Type*} (E : M → M → Prop)

def diagonalValue : Formula 4 :=
  .ex (.ex ((edge 0 2 4).conj ((edge 1 4 5).conj (edge 5 2 3))))

theorem realize_diagonalValue (f hom x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, hom] x) y) diagonalValue ↔
      ∃ a g, EdgeSpec E f x a ∧ EdgeSpec E hom a g ∧ EdgeSpec E g x y := by
  simp only [diagonalValue, Realize, realize_edge]
  rfl

/-- Evaluate the image under `hom` of the value of `f` at each index, then
read that image at the same index. If `hom` sends zero to the zero function,
this diagonal graph has finite support without choosing a family of maps. -/
theorem exists_finiteDiagonalGraph (model : Models E ZF)
    {domain values baseZero scalars scalarZero products hom f support : M}
    (homMap : Realize E ![hom, values, products] (mapsTo 0 1 2))
    (productMaps : ∀ g, E g products → Realize E ![g, domain, scalars] (mapsTo 0 1 2))
    (zeroImage : ∀ g x y, EdgeSpec E hom baseZero g → E x domain → EdgeSpec E g x y → y = scalarZero)
    (fm : Realize E ![f, domain, values] (mapsTo 0 1 2))
    (finite : Realize E ![support] finiteFormula)
    (supportSpec : SupportSpec E domain baseZero f support) :
    ∃ diagonal, Realize E ![diagonal, domain, scalars] (mapsTo 0 1 2) ∧
      (∀ x y, EdgeSpec E diagonal x y ↔ E x domain ∧
        ∃ a g, EdgeSpec E f x a ∧ EdgeSpec E hom a g ∧ EdgeSpec E g x y) ∧
      ∃ diagonalSupport, Realize E ![diagonalSupport] finiteFormula ∧
        SupportSpec E domain scalarZero diagonal diagonalSupport := by
  have fInfo := (realize_mapsTo E ![f, domain, values] 0 1 2).mp fm
  have homInfo := (realize_mapsTo E ![hom, values, products] 0 1 2).mp homMap
  have total (x : M) (hx : E x domain) :
      ∃! y, Realize E (Fin.snoc (Fin.snoc ![f, hom] x) y) diagonalValue := by
    obtain ⟨a, fa, uniqueA⟩ := ((realize_functionOn E ![f, domain] 0 1).mp fInfo.1).2 x hx
    have ha := fInfo.2 x a hx fa
    obtain ⟨g, ag, uniqueG⟩ := ((realize_functionOn E ![hom, values] 0 1).mp homInfo.1).2 a ha
    have hg := homInfo.2 a g ha ag
    have gInfo := (realize_mapsTo E ![g, domain, scalars] 0 1 2).mp (productMaps g hg)
    obtain ⟨y, gy, uniqueY⟩ := ((realize_functionOn E ![g, domain] 0 1).mp gInfo.1).2 x hx
    refine ⟨y, (realize_diagonalValue E f hom x y).mpr ⟨a, g, fa, ag, gy⟩, ?_⟩
    intro y' hy'
    obtain ⟨a', g', fa', ag', gy'⟩ := (realize_diagonalValue E f hom x y').mp hy'
    have ea := uniqueA a' fa'
    subst a'
    have eg := uniqueG g' ag'
    subst g'
    exact uniqueY y' gy'
  obtain ⟨diagonal, graph, edges⟩ := exists_functionGraph E model diagonalValue ![f, hom] domain total
  have spec (x y : M) : EdgeSpec E diagonal x y ↔ E x domain ∧
      ∃ a g, EdgeSpec E f x a ∧ EdgeSpec E hom a g ∧ EdgeSpec E g x y :=
    (realize_edge E ![diagonal, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => realize_diagonalValue E f hom x y))
  have maps : Realize E ![diagonal, domain, scalars] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![diagonal, domain, scalars] 0 1 2).mpr ⟨graph, ?_⟩
    intro x y hx dy
    obtain ⟨_, a, g, fa, ag, gy⟩ := (spec x y).mp dy
    have ha := fInfo.2 x a hx fa
    have hg := homInfo.2 a g ha ag
    exact ((realize_mapsTo E ![g, domain, scalars] 0 1 2).mp (productMaps g hg)).2 x y hx gy
  obtain ⟨diagonalSupport, dspec⟩ := InternalVectorSupports.exists_vectorSupport E model diagonal scalarZero domain
  have finiteD : Realize E ![diagonalSupport] finiteFormula := by
    apply finite_of_subset E model finite
    intro x hx
    obtain ⟨xd, y, dy, nonzero⟩ := (dspec x).mp hx
    obtain ⟨_, a, g, fa, ag, gy⟩ := (spec x y).mp dy
    have an : a ≠ baseZero := by
      intro eq
      subst a
      exact nonzero (zeroImage g x y ag xd gy)
    exact (supportSpec x).mpr ⟨xd, a, fa, an⟩
  exact ⟨diagonal, maps, spec, diagonalSupport, finiteD, dspec⟩

end OAI.PartitionConsistency.InternalDiagonalCoefficientGraph
