import InternalBoundedRemovalRecursion
import InternalOrdinalChoice
import InternalLeastCodes
import InternalWellorderedPart
import InternalPowersetWellOrdering
import InternalFullChoiceGraphs

/-!
# Ordinal-indexed choice for bounded sets

This development addresses the additional-choice equivalence in the December 6
multiple-choice note. Injection candidates are collected as internal sets;
individual injections are never silently promoted to a simultaneous family.
-/

namespace OAI.PartitionConsistency.InternalBoundedOrdinalChoice

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalSetOperations InternalOrdinalChoice InternalOrdinalCoverSelections
open InternalBoundedRemovalRecursion InternalCardinalMinima InternalLeastCodes InternalWellorderedPart
open InternalPowersetWellOrdering

variable {M : Type*} (E : M → M → Prop)

/-- Choice for ordinal-indexed families of nonempty sets that individually
inject into the fixed bound. -/
def BoundedOrdinalChoice (bound : M) : Prop :=
  ∀ eta, Realize E ![eta] (ordinal 0) → ∀ family, IsNonemptyFamily E family eta →
    (∀ i row, E i eta → EdgeSpec E family i row →
      ∃ inject, Realize E ![inject, row, bound] (injection 0 1 2)) →
    ∃ choice, IsChoiceForFamily E choice eta family

/-- An injection candidate for the piece assigned to an index. -/
def injectionCandidate : Formula 4 :=
  .ex ((edge 0 2 4).conj (injection 3 4 1))

theorem realize_injectionCandidate (parts bound index inject : M) :
    Realize E ![parts, bound, index, inject] injectionCandidate ↔
      ∃ piece, EdgeSpec E parts index piece ∧
        Realize E ![inject, piece, bound] (injection 0 1 2) := by
  simp [injectionCandidate, Realize, realize_edge, realize_injection]

/-- Collect, uniformly in the ordinal index, all injections of each piece
into the bound. Each set of candidates is a subset of a single powerset. -/
theorem exists_injectionCandidateFamily (model : Models E ZF)
    {X eta parts bound : M}
    (partsGraph : Realize E ![parts, eta] (functionOn 0 1))
    (pieceSub : ∀ i piece, E i eta → EdgeSpec E parts i piece → ∀ x, E x piece → E x X)
    (pieceBound : ∀ i piece, E i eta → EdgeSpec E parts i piece →
      ∃ inject, Realize E ![inject, piece, bound] (injection 0 1 2)) :
    ∃ family, IsNonemptyFamily E family eta ∧
      ∀ i candidates, E i eta → EdgeSpec E family i candidates →
        ∀ inject, E inject candidates ↔
          ∃ piece, EdgeSpec E parts i piece ∧ Realize E ![inject, piece, bound] (injection 0 1 2) := by
  obtain ⟨product, productSpec⟩ := exists_cartesian E model X bound
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model product
  let p : Formula 4 := injectionCandidate
  let candidates := boundedCandidates p
  have candidateMeaning (i set : M) :
      Realize E (Fin.snoc (Fin.snoc ![parts, bound, power] i) set) candidates ↔
        ∀ inject, E inject set ↔ E inject power ∧
          ∃ piece, EdgeSpec E parts i piece ∧ Realize E ![inject, piece, bound] (injection 0 1 2) := by
    have env (i set : M) : (Fin.snoc (Fin.snoc ![parts, bound, power] i) set : Fin 5 → M) =
        (Fin.snoc (Fin.snoc (Fin.snoc ![parts, bound] power) i) set : Fin 5 → M) := by
      funext k
      fin_cases k <;> rfl
    rw [env, realize_boundedCandidates]
    apply forall_congr' fun inject => iff_congr Iff.rfl (and_congr_right fun _ => ?_)
    have env' : Fin.snoc (Fin.snoc ![parts, bound] i) inject = ![parts, bound, i, inject] := by
      funext k
      fin_cases k <;> rfl
    rw [env']
    exact realize_injectionCandidate E parts bound i inject
  have total (i : M) (_hi : E i eta) :
      ∃! set, Realize E (Fin.snoc (Fin.snoc ![parts, bound, power] i) set) candidates := by
    let pred : Formula 4 := injectionCandidate
    obtain ⟨set, hset⟩ := (realize_separation E pred).mp
      (model _ (IsZFAxiom.separation pred)) ![parts, bound, i] power
    have meaning (inject : M) : Realize E (Fin.snoc ![parts, bound, i] inject) pred ↔
        ∃ piece, EdgeSpec E parts i piece ∧ Realize E ![inject, piece, bound] (injection 0 1 2) := by
      have env' : Fin.snoc ![parts, bound, i] inject = ![parts, bound, i, inject] := by
        funext k
        fin_cases k <;> rfl
      rw [env']
      exact realize_injectionCandidate E parts bound i inject
    have spec (inject : M) := (hset inject).trans (and_congr_right fun _ => meaning inject)
    refine ⟨set, (candidateMeaning i set).mpr spec, ?_⟩
    intro other hOther
    exact model_extensionality E model fun inject =>
      ((candidateMeaning i other).mp hOther inject).trans (spec inject).symm
  obtain ⟨family, graph, edges⟩ := exists_functionGraph E model candidates ![parts, bound, power] eta total
  have edgeSpec (i set : M) : EdgeSpec E family i set ↔ E i eta ∧
      ∀ inject, E inject set ↔ E inject power ∧
        ∃ piece, EdgeSpec E parts i piece ∧ Realize E ![inject, piece, bound] (injection 0 1 2) :=
    (realize_edge E ![family, i, set] 0 1 2).symm.trans
      ((edges i set).trans (and_congr_right fun _ => candidateMeaning i set))
  have powerOfCandidate (i inject : M) (hi : E i eta)
      (candidate : ∃ piece, EdgeSpec E parts i piece ∧
        Realize E ![inject, piece, bound] (injection 0 1 2)) : E inject power := by
    obtain ⟨piece, edge, inj⟩ := candidate
    have maps := ((realize_injection E ![inject, piece, bound] 0 1 2).mp inj).1
    have mapping := (realize_mapsTo E ![inject, piece, bound] 0 1 2).mp maps
    have graphForm := (realize_functionOn E ![inject, piece] 0 1).mp mapping.1
    apply (powerSpec inject).mpr
    intro pair inGraph
    obtain ⟨x, hx, y, ordered⟩ := graphForm.1 pair inGraph
    have inBound := mapping.2 x y hx ⟨pair, inGraph, ordered⟩
    exact ((realize_cartesian E ![product, X, bound] 0 1 2).mp productSpec pair).mpr
      ⟨x, y, pieceSub i piece hi edge x hx, inBound, ordered⟩
  refine ⟨family, ⟨(realize_graphOn E ![family, eta] 0 1).mp graph, ?_⟩, ?_⟩
  · intro i hi set edge
    obtain ⟨piece, pieceEdge, _⟩ := ((realize_functionOn E ![parts, eta] 0 1).mp partsGraph).2 i hi
    obtain ⟨inject, inj⟩ := pieceBound i piece hi pieceEdge
    have candidate : ∃ piece, EdgeSpec E parts i piece ∧
        Realize E ![inject, piece, bound] (injection 0 1 2) := ⟨piece, pieceEdge, inj⟩
    exact ⟨inject, ((edgeSpec i set).mp edge).2 inject |>.mpr
      ⟨powerOfCandidate i inject hi candidate, candidate⟩⟩
  · intro i set hi edge inject
    rw [((edgeSpec i set).mp edge).2 inject]
    exact ⟨And.right, fun candidate => ⟨powerOfCandidate i inject hi candidate, candidate⟩⟩


/-- Bounded multiple selection and bounded ordinal choice jointly select a
single internal family of injections for the ordinal-indexed pieces. -/
theorem exists_partitionInjectionChoice (model : Models E ZF)
    {X eta parts bound : M} (multiple : BoundedMultipleSelection E bound)
    (ordinalChoice : BoundedOrdinalChoice E bound)
    (ord : Realize E ![eta] (ordinal 0))
    (partsGraph : Realize E ![parts, eta] (functionOn 0 1))
    (pieceSub : ∀ i piece, E i eta → EdgeSpec E parts i piece → ∀ x, E x piece → E x X)
    (pieceBound : ∀ i piece, E i eta → EdgeSpec E parts i piece →
      ∃ inject, Realize E ![inject, piece, bound] (injection 0 1 2)) :
    ∃ chosen, IsGraphOn E chosen eta ∧
      ∀ i piece inject, E i eta → EdgeSpec E parts i piece → EdgeSpec E chosen i inject →
        Realize E ![inject, piece, bound] (injection 0 1 2) := by
  obtain ⟨candidates, candidateFamily, candidateSpec⟩ :=
    exists_injectionCandidateFamily E model partsGraph pieceSub pieceBound
  have candidatesGraph : Realize E ![candidates, eta] (functionOn 0 1) :=
    (realize_graphOn E ![candidates, eta] 0 1).mpr candidateFamily.1
  obtain ⟨small, smallGraph, smallSpec⟩ := boundedSelection_for_indexedFamily E model multiple
    candidatesGraph (fun i row hi edge => candidateFamily.2 i hi row edge)
  have smallFamily : IsNonemptyFamily E small eta := by
    refine ⟨(realize_graphOn E ![small, eta] 0 1).mp smallGraph, ?_⟩
    intro i hi sub edge
    exact (smallSpec i sub hi edge).choose_spec.2.1
  have smallBound (i sub : M) (hi : E i eta) (edge : EdgeSpec E small i sub) :
      ∃ inject, Realize E ![inject, sub, bound] (injection 0 1 2) := by
    obtain ⟨_, _, _, _, injection⟩ := smallSpec i sub hi edge
    exact injection
  obtain ⟨chosen, choiceSpec⟩ := ordinalChoice eta ord small smallFamily smallBound
  refine ⟨chosen, choiceSpec.1, ?_⟩
  intro i piece inject hi pieceEdge choiceEdge
  obtain ⟨sub, subEdge, _⟩ := ((realize_functionOn E ![small, eta] 0 1).mp smallGraph).2 i hi
  obtain ⟨candidateSet, candidateEdge, _, subOfCandidates, _⟩ := smallSpec i sub hi subEdge
  obtain ⟨value, valueEdge, valueIn⟩ := choiceSpec.2 i hi sub subEdge
  obtain ⟨_, _, chosenUnique⟩ := choiceSpec.1.2 i hi
  have equal : value = inject := (chosenUnique value valueEdge).trans (chosenUnique inject choiceEdge).symm
  have injectIn : E inject candidateSet := subOfCandidates inject (equal ▸ valueIn)
  obtain ⟨other, otherEdge, inj⟩ := (candidateSpec i candidateSet hi candidateEdge inject).mp injectIn
  obtain ⟨_, _, uniquePiece⟩ := ((realize_functionOn E ![parts, eta] 0 1).mp partsGraph).2 i hi
  have same : other = piece := (uniquePiece other otherEdge).trans (uniquePiece piece pieceEdge).symm
  exact same ▸ inj


/-- A disjoint ordinal-indexed family with a chosen injection for each piece
embeds its union into the product of the ordinal and the bound. -/
theorem exists_partitionCoordinateInjection (model : Models E ZF)
    {X eta parts bound chosen : M}
    (partsGraph : Realize E ![parts, eta] (functionOn 0 1))
    (cover : ∀ x, E x X → ∃ i piece, E i eta ∧ EdgeSpec E parts i piece ∧ E x piece)
    (disjoint : ∀ i j first second x, E i eta → E j eta → i ≠ j →
      EdgeSpec E parts i first → EdgeSpec E parts j second → E x first → ¬ E x second)
    (chosenGraph : IsGraphOn E chosen eta)
    (chosenInj : ∀ i piece inject, E i eta → EdgeSpec E parts i piece → EdgeSpec E chosen i inject →
      Realize E ![inject, piece, bound] (injection 0 1 2)) :
    ∃ product coordinate,
      Realize E ![product, eta, bound] (cartesian 0 1 2) ∧
      Realize E ![coordinate, X, product] (injection 0 1 2) := by
  classical
  have partValues := ((realize_functionOn E ![parts, eta] 0 1).mp partsGraph).2
  have indexUnique (x i j first second : M) (hi : E i eta) (hj : E j eta)
      (ei : EdgeSpec E parts i first) (ej : EdgeSpec E parts j second)
      (xi : E x first) (xj : E x second) : i = j := by
    by_contra different
    exact disjoint i j first second x hi hj different ei ej xi xj
  obtain ⟨product, productSpec⟩ := exists_cartesian E model eta bound
  have total (x : M) (hx : E x X) :
      ∃! pair, Realize E (Fin.snoc (Fin.snoc ![parts, eta, chosen] x) pair) coordinateValue := by
    obtain ⟨i, piece, hi, pieceEdge, inPiece⟩ := cover x hx
    obtain ⟨inject, injectEdge, uniqueInject⟩ := chosenGraph.2 i hi
    have inj := chosenInj i piece inject hi pieceEdge injectEdge
    have maps := ((realize_injection E ![inject, piece, bound] 0 1 2).mp inj).1
    have values := ((realize_functionOn E ![inject, piece] 0 1).mp
      ((realize_mapsTo E ![inject, piece, bound] 0 1 2).mp maps).1).2
    obtain ⟨y, yEdge, uniqueY⟩ := values x inPiece
    obtain ⟨pair, pairSpec⟩ := orderedPair_exists E model i y
    refine ⟨pair, (realize_coordinateValue E parts eta chosen x pair).mpr
      ⟨i, piece, inject, y, hi, pieceEdge, inPiece, injectEdge, yEdge, pairSpec⟩, ?_⟩
    intro other hOther
    obtain ⟨j, second, inject', z, hj, secondEdge, xSecond, injEdge', zEdge, otherPair⟩ :=
      (realize_coordinateValue E parts eta chosen x other).mp hOther
    have sameIndex := indexUnique x j i second piece hj hi secondEdge pieceEdge xSecond inPiece
    subst j
    obtain ⟨_, _, uniquePiece⟩ := partValues i hi
    have samePiece := (uniquePiece second secondEdge).trans (uniquePiece piece pieceEdge).symm
    subst second
    have sameInject : inject' = inject := uniqueInject inject' injEdge'
    subst inject'
    have sameValue : z = y := uniqueY z zEdge
    subst z
    exact orderedPair_unique E model otherPair pairSpec
  obtain ⟨coordinate, graph, edges⟩ := exists_functionGraph E model coordinateValue ![parts, eta, chosen] X total
  have edgeSpec (x pair : M) : EdgeSpec E coordinate x pair ↔
      E x X ∧ CoordinateValue E parts eta chosen x pair :=
    (realize_edge E ![coordinate, x, pair] 0 1 2).symm.trans
      ((edges x pair).trans (and_congr_right fun _ => realize_coordinateValue E parts eta chosen x pair))
  have maps : Realize E ![coordinate, X, product] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![coordinate, X, product] 0 1 2).mpr ⟨graph, ?_⟩
    intro x pair _ edge
    obtain ⟨_, i, piece, inject, y, hi, pieceEdge, inPiece, injectEdge, yEdge, pairSpec⟩ :=
      (edgeSpec x pair).mp edge
    have inj := chosenInj i piece inject hi pieceEdge injectEdge
    have maps := ((realize_injection E ![inject, piece, bound] 0 1 2).mp inj).1
    have inBound := ((realize_mapsTo E ![inject, piece, bound] 0 1 2).mp maps).2 x y inPiece yEdge
    exact ((realize_cartesian E ![product, eta, bound] 0 1 2).mp productSpec pair).mpr
      ⟨i, y, hi, inBound, pairSpec⟩
  refine ⟨product, coordinate, productSpec, (realize_injection E ![coordinate, X, product] 0 1 2).mpr
    ⟨maps, ?_⟩⟩
  intro x x' pair _ _ hx hx'
  obtain ⟨_, i, piece, inject, y, hi, pieceEdge, inPiece, injectEdge, yEdge, pairSpec⟩ :=
    (edgeSpec x pair).mp hx
  obtain ⟨_, j, second, inject', z, _, secondEdge, xSecond, injEdge', zEdge, pairSpec'⟩ :=
    (edgeSpec x' pair).mp hx'
  obtain ⟨rfl, rfl⟩ := orderedPair_injective E pairSpec pairSpec'
  obtain ⟨_, _, uniquePiece⟩ := partValues i hi
  have samePiece := (uniquePiece second secondEdge).trans (uniquePiece piece pieceEdge).symm
  subst second
  obtain ⟨_, _, uniqueInject⟩ := chosenGraph.2 i hi
  have sameInject := (uniqueInject inject' injEdge').trans (uniqueInject inject injectEdge).symm
  subst inject'
  exact ((realize_injection E ![inject, piece, bound] 0 1 2).mp
    (chosenInj i piece inject hi pieceEdge injectEdge)).2 x x' y inPiece xSecond yEdge zEdge


/-- Bounded multiple selection together with ordinal-indexed choice for
bounded sets implies internal Choice when the bound is an ordinal. -/
theorem AC_of_boundedMultipleSelection_and_ordinalChoice (model : Models E ZF)
    {bound : M} (boundOrd : Realize E ![bound] (ordinal 0))
    (multiple : BoundedMultipleSelection E bound)
    (ordinalChoice : BoundedOrdinalChoice E bound) : Realize E Fin.elim0 AC := by
  apply realize_AC_of_all_sets_wellorderable E model
  intro X
  have partition := ordinalNonemptyBoundedPartition_of_multipleSelection E model multiple
  obtain ⟨eta, parts, ord, partsGraph, cover, bounded, disjoint⟩ := partition X
  have pieceSub (i piece : M) (hi : E i eta) (edge : EdgeSpec E parts i piece)
      (x : M) (hx : E x piece) : E x X :=
    (cover x).mpr ⟨i, piece, hi, edge, hx⟩
  have pieceBound (i piece : M) (hi : E i eta) (edge : EdgeSpec E parts i piece) :
      ∃ inject, Realize E ![inject, piece, bound] (injection 0 1 2) :=
    (bounded i piece hi edge).2
  obtain ⟨chosen, chosenGraph, chosenInj⟩ :=
    exists_partitionInjectionChoice E model multiple ordinalChoice ord partsGraph pieceSub pieceBound
  obtain ⟨product, coordinate, productSpec, coordinateInj⟩ :=
    exists_partitionCoordinateInjection E model partsGraph (fun x hx => (cover x).mp hx)
      disjoint chosenGraph chosenInj
  exact wellorderable_of_injects E model ⟨coordinate, coordinateInj⟩
    (wellorderable_ordinalProduct E model ord boundOrd productSpec)


/-- Full Choice implies ordinal-indexed choice for bounded families. -/
theorem boundedOrdinalChoice_of_AC (model : Models E ZF) {bound : M}
    (choice : Realize E Fin.elim0 AC) : BoundedOrdinalChoice E bound := by
  intro eta ord family nonempty _
  exact (realize_ACwo E).mp (InternalFullChoiceGraphs.ACwo_of_AC E model choice) eta ord family nonempty

/-- A singleton admits an injection into any nonempty internal set. -/
theorem singleton_injects_into_nonempty (model : Models E ZF)
    {singleton element bound point : M} (singletonSpec : PairSpec E singleton element element)
    (pointIn : E point bound) : ∃ f, Realize E ![f, singleton, bound] (injection 0 1 2) := by
  let p : Formula 3 := Formula.equal 2 0
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc ![point] x) y) p ↔ y = point := by
    rfl
  obtain ⟨f, graph, edges⟩ := exists_functionGraph E model p ![point] singleton (by
    intro x _
    exact ⟨point, (meaning x point).mpr rfl, fun y hy => (meaning x y).mp hy⟩)
  have edgeSpec (x y : M) : EdgeSpec E f x y ↔ E x singleton ∧ y = point :=
    (realize_edge E ![f, x, y] 0 1 2).symm.trans
      ((edges x y).trans (and_congr_right fun _ => meaning x y))
  have maps : Realize E ![f, singleton, bound] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![f, singleton, bound] 0 1 2).mpr
      ⟨graph, fun x y _ edge => ((edgeSpec x y).mp edge).2.symm ▸ pointIn⟩
  refine ⟨f, (realize_injection E ![f, singleton, bound] 0 1 2).mpr ⟨maps, ?_⟩⟩
  intro x y _ hx hy _ _
  have hxEq := ((singletonSpec x).mp hx).elim id id
  have hyEq := ((singletonSpec y).mp hy).elim id id
  exact hxEq.trans hyEq.symm

private def chosenSingleton : Formula 3 :=
  .ex ((edge 0 1 3).conj (unorderedPair 2 3 3))

private theorem realize_chosenSingleton (choice row sub : M) :
    Realize E (Fin.snoc (Fin.snoc ![choice] row) sub) chosenSingleton ↔
      ∃ y, EdgeSpec E choice row y ∧ PairSpec E sub y y := by
  simp [chosenSingleton, Realize, realize_edge, realize_unorderedPair]

/-- Over a nonempty bound, full Choice supplies bounded multiple selection. -/
theorem boundedMultipleSelection_of_AC (model : Models E ZF)
    {bound : M} (nonemptyBound : ∃ point, E point bound)
    (choice : Realize E Fin.elim0 AC) : BoundedMultipleSelection E bound := by
  obtain ⟨point, pointIn⟩ := nonemptyBound
  intro family nonemptyFamily
  obtain ⟨selected, selectedGraph, selectSpec⟩ :=
    (InternalFullChoiceGraphs.realize_AC_model E).mp choice family nonemptyFamily
  have total (row : M) (rowIn : E row family) :
      ∃! sub, Realize E (Fin.snoc (Fin.snoc ![selected] row) sub) chosenSingleton := by
    obtain ⟨y, edge, uniqueY⟩ := selectedGraph.2 row rowIn
    obtain ⟨sub, subSpec⟩ := unorderedPair_exists E model y y
    refine ⟨sub, (realize_chosenSingleton E selected row sub).mpr ⟨y, edge, subSpec⟩, ?_⟩
    intro other hOther
    obtain ⟨z, zEdge, zSpec⟩ := (realize_chosenSingleton E selected row other).mp hOther
    have same : z = y := uniqueY z zEdge
    subst z
    exact unorderedPair_unique E model zSpec subSpec
  obtain ⟨subchoices, graph, edges⟩ :=
    exists_functionGraph E model chosenSingleton ![selected] family total
  refine ⟨subchoices, graph, ?_⟩
  intro row sub rowIn edge
  have formula := ((edges row sub).mp ((realize_edge E ![subchoices, row, sub] 0 1 2).mpr edge)).2
  obtain ⟨y, yEdge, singletonSpec⟩ := (realize_chosenSingleton E selected row sub).mp formula
  obtain ⟨chosen, chosenEdge, chosenIn⟩ := selectSpec row rowIn
  obtain ⟨_, _, uniqueY⟩ := selectedGraph.2 row rowIn
  have same : chosen = y := (uniqueY chosen chosenEdge).trans (uniqueY y yEdge).symm
  have yIn : E y row := same ▸ chosenIn
  obtain ⟨f, inj⟩ := singleton_injects_into_nonempty E model singletonSpec pointIn
  refine ⟨⟨y, (singletonSpec y).mpr (.inl rfl)⟩, ?_, f, inj⟩
  intro x hx
  have equal : x = y := ((singletonSpec x).mp hx).elim id id
  exact equal.symm ▸ yIn

/-- Over a nonempty ordinal bound, bounded multiple selection together with
bounded ordinal choice is equivalent to full Choice in each ZF model. -/
theorem boundedPrinciples_iff_AC (model : Models E ZF) {bound : M}
    (boundOrd : Realize E ![bound] (ordinal 0)) (boundNonempty : ∃ point, E point bound) :
    (BoundedMultipleSelection E bound ∧ BoundedOrdinalChoice E bound) ↔ Realize E Fin.elim0 AC := by
  constructor
  · rintro ⟨multiple, ordinalChoice⟩
    exact AC_of_boundedMultipleSelection_and_ordinalChoice E model boundOrd multiple ordinalChoice
  · intro choice
    exact ⟨boundedMultipleSelection_of_AC E model boundNonempty choice,
      boundedOrdinalChoice_of_AC E model choice⟩

end OAI.PartitionConsistency.InternalBoundedOrdinalChoice
