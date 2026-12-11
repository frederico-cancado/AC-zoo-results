import InternalWellOrderCodes
import InternalFiniteLinearOrder

/-!
# Priority from ordinal stages with finite fibers

An internal stage map into an ordinal and a strict linear tie-breaker produce
an internal well-order when every stage fiber is finite. This supplies the
order-theoretic step in the fixed-field priority construction; obtaining the
finite stages from compressed eigenvectors remains separate.
-/

namespace OAI.PartitionConsistency.InternalFiniteStagePriority

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets
open InternalFiniteRanges InternalFiniteLinearOrder InternalWellOrderCodes

variable {M : Type*} (E : M → M → Prop)

private def orderedStagePair : Formula 3 :=
  .ex (.ex (.ex (.ex ((orderedPair 2 3 4).conj
    ((edge 0 3 5).conj ((edge 0 4 6).conj
      ((Formula.mem 5 6).disj ((Formula.equal 5 6).conj (edge 1 3 4)))))))))

private theorem realize_orderedStagePair (stages tie pair : M) :
    Realize E (Fin.snoc ![stages, tie] pair) orderedStagePair ↔
      ∃ x y a b, OrderedPairSpec E pair x y ∧ EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
  simp [orderedStagePair, Realize, realize_orderedPair, realize_edge]

private def isStage : Formula 3 := edge 0 2 1

/-- Lexicographic comparison by ordinal stage and finite linear tie-breaker
is an internal well-order. -/
theorem exists_wellOrder_of_finiteStageFibers (model : Models E ZF)
    {eligible ordinalStages stages tie : M}
    (ordinal : Realize E ![ordinalStages] (ordinal 0))
    (stageMap : Realize E ![stages, eligible, ordinalStages] (mapsTo 0 1 2))
    (tieOrder : LinearOn E tie eligible)
    (finiteFibers : ∀ a, E a ordinalStages → ∃ fiber, Realize E ![fiber] finiteFormula ∧
      ∀ x, E x fiber ↔ E x eligible ∧ EdgeSpec E stages x a) :
    ∃ priority, WellOrderCode E eligible priority ∧
      ∀ x y, E x eligible → E y eligible →
        (EdgeSpec E priority x y ↔ ∃ a b, EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
          (E a b ∨ (a = b ∧ EdgeSpec E tie x y))) := by
  have sm := (realize_mapsTo E ![stages, eligible, ordinalStages] 0 1 2).mp stageMap
  have values := ((realize_functionOn E ![stages, eligible] 0 1).mp sm.1).2
  obtain ⟨square, hs⟩ := exists_cartesian E model eligible eligible
  have squareSpec := (realize_cartesian E ![square, eligible, eligible] 0 1 2).mp hs
  obtain ⟨priority, hp⟩ := (realize_separation E orderedStagePair).mp
    (model _ (IsZFAxiom.separation orderedStagePair)) ![stages, tie] square
  have pairSpec (p : M) : E p priority ↔ E p square ∧
      ∃ x y a b, OrderedPairSpec E p x y ∧ EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) :=
    (hp p).trans (and_congr_right fun _ => realize_orderedStagePair E stages tie p)
  have rel (x y : M) (hx : E x eligible) (hy : E y eligible) :
      EdgeSpec E priority x y ↔ ∃ a b, EdgeSpec E stages x a ∧ EdgeSpec E stages y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
    constructor
    · rintro ⟨p, hp, pair⟩
      obtain ⟨_, u, v, a, b, pair', ea, eb, order⟩ := (pairSpec p).mp hp
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E pair pair'
      exact ⟨a, b, ea, eb, order⟩
    · rintro ⟨a, b, ea, eb, order⟩
      obtain ⟨p, pair⟩ := orderedPair_exists E model x y
      exact ⟨p, (pairSpec p).mpr ⟨(squareSpec p).mpr ⟨x, y, hx, hy, pair⟩,
        x, y, a, b, pair, ea, eb, order⟩, pair⟩
  have compare (x y a b : M) (hx : E x eligible) (hy : E y eligible)
      (xa : EdgeSpec E stages x a) (yb : EdgeSpec E stages y b) :
      EdgeSpec E priority x y ↔ E a b ∨ (a = b ∧ EdgeSpec E tie x y) := by
    rw [rel x y hx hy]
    constructor
    · rintro ⟨a', b', xa', yb', order⟩
      obtain ⟨_, _, ux⟩ := values x hx
      obtain ⟨_, _, uy⟩ := values y hy
      have ea := (ux a' xa').trans (ux a xa).symm
      have eb := (uy b' yb').trans (uy b yb).symm
      exact ea ▸ eb ▸ order
    · exact fun h => ⟨a, b, xa, yb, h⟩
  refine ⟨priority, ⟨?_, ?_, ?_, ?_⟩, rel⟩
  · intro x hx before
    obtain ⟨a, xa, _⟩ := values x hx
    rcases (compare x x a a hx hx xa xa).mp before with h | ⟨_, h⟩
    · exact mem_irrefl E model a h
    · exact tieOrder.1 x hx h
  · intro x y z hx hy hz xy yz
    obtain ⟨a, xa, _⟩ := values x hx
    obtain ⟨b, yb, _⟩ := values y hy
    obtain ⟨c, zc, _⟩ := values z hz
    have ab := (compare x y a b hx hy xa yb).mp xy
    have bc := (compare y z b c hy hz yb zc).mp yz
    apply (compare x z a c hx hz xa zc).mpr
    rcases ab with ab | ⟨rfl, ab⟩ <;> rcases bc with bc | ⟨rfl, bc⟩
    · exact .inl (ordinal_transitive E (ordinal_of_mem E model ordinal (sm.2 z c hz zc)) bc ab)
    · exact .inl ab
    · exact .inl bc
    · exact .inr ⟨rfl, tieOrder.2.1 x y z hx hy hz ab bc⟩
  · intro x y hx hy
    obtain ⟨a, xa, _⟩ := values x hx
    obtain ⟨b, yb, _⟩ := values y hy
    have ordA := ordinal_of_mem E model ordinal (sm.2 x a hx xa)
    have ordB := ordinal_of_mem E model ordinal (sm.2 y b hy yb)
    rcases ordinal_trichotomy E model ordA ordB with same | before | after
    · rcases tieOrder.2.2 x y hx hy with eq | lt | gt
      · exact .inl eq
      · exact .inr (.inl ((compare x y a b hx hy xa yb).mpr (.inr ⟨same, lt⟩)))
      · exact .inr (.inr ((compare y x b a hy hx yb xa).mpr (.inr ⟨same.symm, gt⟩)))
    · exact .inr (.inl ((compare x y a b hx hy xa yb).mpr (.inl before)))
    · exact .inr (.inr ((compare y x b a hy hx yb xa).mpr (.inl after)))
  · intro set sub inhabited
    obtain ⟨image, himage⟩ := exists_image E model sm.1 sub
    have imageSub (a : M) (ha : E a image) : E a ordinalStages := by
      obtain ⟨x, hx, edge⟩ := (himage a).mp ha
      exact sm.2 x a (sub x hx) edge
    obtain ⟨x, hx⟩ := inhabited
    obtain ⟨a, xa, _⟩ := values x (sub x hx)
    have imageHas : ∃ a, E a image := ⟨a, (himage a).mpr ⟨x, hx, xa⟩⟩
    obtain ⟨first, firstIn, minimal⟩ :=
      (realize_membershipWellFounded E ![ordinalStages] 0).mp ordinal.2.2 image imageSub imageHas
    obtain ⟨fiber, finite, fiberSpec⟩ := finiteFibers first (imageSub first firstIn)
    obtain ⟨slice, hslice⟩ := (realize_separation E isStage).mp
      (model _ (IsZFAxiom.separation isStage)) ![stages, first] set
    have sliceSpec (x : M) : E x slice ↔ E x set ∧ EdgeSpec E stages x first := by
      simpa [isStage, realize_edge] using hslice x
    have sliceSub (x : M) (hx : E x slice) : E x eligible := sub x ((sliceSpec x).mp hx).1
    have sliceFinite : Realize E ![slice] finiteFormula := finite_of_subset E model finite (fun x hx =>
      (fiberSpec x).mpr ⟨sliceSub x hx, ((sliceSpec x).mp hx).2⟩)
    obtain ⟨u, hu, stageU⟩ := (himage first).mp firstIn
    have sliceHas : ∃ x, E x slice := ⟨u, (sliceSpec u).mpr ⟨hu, stageU⟩⟩
    obtain ⟨winner, ⟨winnerIn, least⟩, _⟩ := finite_set_has_unique_least E model sliceFinite sliceSub tieOrder sliceHas
    have ⟨winnerSet, winnerStage⟩ := (sliceSpec winner).mp winnerIn
    refine ⟨winner, winnerSet, ?_⟩
    intro other otherIn earlier
    obtain ⟨b, otherStage, _⟩ := values other (sub other otherIn)
    rcases (compare other winner b first (sub other otherIn) (sub winner winnerSet) otherStage winnerStage).mp earlier with before | ⟨eq, tieBefore⟩
    · exact minimal b ((himage b).mpr ⟨other, otherIn, otherStage⟩) before
    · have otherSlice := (sliceSpec other).mpr ⟨otherIn, eq ▸ otherStage⟩
      rcases least other otherSlice with same | tieAfter
      · exact tieOrder.1 other (sub other otherIn) (same.symm ▸ tieBefore)
      · exact tieOrder.1 other (sub other otherIn)
          (tieOrder.2.1 other winner other (sub other otherIn) (sub winner winnerSet) (sub other otherIn) tieBefore tieAfter)

private def stageContains : Formula 4 :=
  (Formula.mem 3 1).conj (.ex ((edge 0 3 4).conj (Formula.mem 2 4)))

private theorem realize_stageContains (family theta x i : M) :
    Realize E (Fin.snoc (Fin.snoc ![family, theta] x) i) stageContains ↔
      E i theta ∧ ∃ stage, EdgeSpec E family i stage ∧ E x stage := by
  simp [stageContains, Realize, realize_edge]

def firstStage : Formula 4 := stageContains.conj
  (.all ((Formula.mem 4 3).imp (rename ![0, 1, 2, 4] stageContains).neg))

theorem realize_firstStage (family theta x i : M) :
    Realize E (Fin.snoc (Fin.snoc ![family, theta] x) i) firstStage ↔
      (E i theta ∧ ∃ stage, EdgeSpec E family i stage ∧ E x stage) ∧
        ∀ j, E j i → ¬ (E j theta ∧ ∃ stage, EdgeSpec E family j stage ∧ E x stage) := by
  have env (j : M) : Fin.snoc (Fin.snoc (Fin.snoc ![family, theta] x) i) j ∘ ![0, 1, 2, 4] =
      Fin.snoc (Fin.snoc ![family, theta] x) j := by
    funext k; fin_cases k <;> rfl
  simp only [firstStage, Realize, realize_rename, env, realize_stageContains]
  simp [Fin.snoc, Fin.castPred, Fin.castLT]

/-- Replacement collects the first successful ordinal stage for every
eligible character, from a supplied finite-stage family. -/
theorem exists_firstStageGraph (model : Models E ZF) {eligible theta family : M}
    (ordinal : Realize E ![theta] (ordinal 0))
    (stages : Realize E ![family, theta] (functionOn 0 1))
    (stageFinite : ∀ i stage, E i theta → EdgeSpec E family i stage → Realize E ![stage] finiteFormula)
    (covered : ∀ x, E x eligible → ∃ i stage, E i theta ∧ EdgeSpec E family i stage ∧ E x stage) :
    ∃ first, Realize E ![first, eligible, theta] (mapsTo 0 1 2) ∧
      (∀ x i, EdgeSpec E first x i ↔ E x eligible ∧
        Realize E (Fin.snoc (Fin.snoc ![family, theta] x) i) firstStage) ∧
      ∀ i, E i theta → ∃ fiber, Realize E ![fiber] finiteFormula ∧
        ∀ x, E x fiber ↔ E x eligible ∧ EdgeSpec E first x i := by
  have total (x : M) (hx : E x eligible) : ∃! i,
      Realize E (Fin.snoc (Fin.snoc ![family, theta] x) i) firstStage := by
    obtain ⟨i, stage, hi, edge, member⟩ := covered x hx
    let env : Fin 3 → M := Fin.snoc ![family, theta] x
    have witness : ∃ i, Realize E ![i] (SetLanguage.ordinal 0) ∧ Realize E (Fin.snoc env i) stageContains :=
      ⟨i, ordinal_of_mem E model ordinal hi, (realize_stageContains E family theta x i).mpr ⟨hi, stage, edge, member⟩⟩
    obtain ⟨m, ⟨ordM, candidate, minimal⟩, unique⟩ :=
      existsUnique_leastOrdinal E model stageContains env witness
    have hFirst : Realize E (Fin.snoc (Fin.snoc ![family, theta] x) m) firstStage := by
      apply (realize_firstStage E family theta x m).mpr
      refine ⟨(realize_stageContains E family theta x m).mp candidate, ?_⟩
      intro j before candidateJ
      exact minimal j (ordinal_of_mem E model ordM before)
        ((realize_stageContains E family theta x j).mpr candidateJ) before
    refine ⟨m, hFirst, ?_⟩
    intro other hOther
    obtain ⟨candidateO, prior⟩ := (realize_firstStage E family theta x other).mp hOther
    apply unique other
    refine ⟨ordinal_of_mem E model ordinal candidateO.1,
      (realize_stageContains E family theta x other).mpr candidateO, ?_⟩
    intro j _ candidateJ before
    exact prior j before ((realize_stageContains E family theta x j).mp candidateJ)
  obtain ⟨first, graph, edges⟩ := exists_functionGraph E model firstStage ![family, theta] eligible total
  have firstSpec (x i : M) : EdgeSpec E first x i ↔ E x eligible ∧
      Realize E (Fin.snoc (Fin.snoc ![family, theta] x) i) firstStage := by
    simpa using (realize_edge E ![first, x, i] 0 1 2).symm.trans (edges x i)
  have maps : Realize E ![first, eligible, theta] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![first, eligible, theta] 0 1 2).mpr ⟨graph, ?_⟩
    intro x i _ edge
    exact ((realize_firstStage E family theta x i).mp ((firstSpec x i).mp edge).2).1.1
  refine ⟨first, maps, firstSpec, ?_⟩
  intro i hi
  obtain ⟨stage, stageEdge, stageUnique⟩ := ((realize_functionOn E ![family, theta] 0 1).mp stages).2 i hi
  obtain ⟨fiber, hf⟩ := (realize_separation E isStage).mp
    (model _ (IsZFAxiom.separation isStage)) ![first, i] eligible
  have fiberSpec (x : M) : E x fiber ↔ E x eligible ∧ EdgeSpec E first x i := by
    simpa [isStage, realize_edge] using hf x
  refine ⟨fiber, finite_of_subset E model (stageFinite i stage hi stageEdge) ?_, fiberSpec⟩
  intro x hx
  obtain ⟨_, firstEdge⟩ := (fiberSpec x).mp hx
  obtain ⟨⟨_, otherStage, otherEdge, member⟩, _⟩ :=
    (realize_firstStage E family theta x i).mp ((firstSpec x i).mp firstEdge).2
  have eq := (stageUnique otherStage otherEdge).trans (stageUnique stage stageEdge).symm
  exact eq ▸ member

/-- Finite stages and a linear tie-breaker induce an internal well-order of
the covered eligible characters, ordered by their first successful stage. -/
theorem exists_priority_of_finiteStages (model : Models E ZF) {eligible theta family tie : M}
    (ordinal : Realize E ![theta] (ordinal 0))
    (stages : Realize E ![family, theta] (functionOn 0 1))
    (stageFinite : ∀ i stage, E i theta → EdgeSpec E family i stage → Realize E ![stage] finiteFormula)
    (covered : ∀ x, E x eligible → ∃ i stage, E i theta ∧ EdgeSpec E family i stage ∧ E x stage)
    (tieOrder : LinearOn E tie eligible) :
    ∃ first priority, Realize E ![first, eligible, theta] (mapsTo 0 1 2) ∧
      WellOrderCode E eligible priority ∧
      (∀ x i, EdgeSpec E first x i ↔ E x eligible ∧
        Realize E (Fin.snoc (Fin.snoc ![family, theta] x) i) firstStage) ∧
      ∀ x y, E x eligible → E y eligible →
        (EdgeSpec E priority x y ↔ ∃ a b, EdgeSpec E first x a ∧ EdgeSpec E first y b ∧
          (E a b ∨ (a = b ∧ EdgeSpec E tie x y))) := by
  obtain ⟨first, maps, firstSpec, finiteFibers⟩ := exists_firstStageGraph E model ordinal stages stageFinite covered
  obtain ⟨priority, order, spec⟩ := exists_wellOrder_of_finiteStageFibers E model ordinal maps tieOrder finiteFibers
  exact ⟨first, priority, maps, order, firstSpec, spec⟩

end OAI.PartitionConsistency.InternalFiniteStagePriority
