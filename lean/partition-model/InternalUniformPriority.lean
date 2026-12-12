import InternalUniformFirstStage
import InternalFiniteStagePriority

/-! Uniformly collect priority relations from ordinal stages and a tie-breaker. -/

namespace OAI.PartitionConsistency.InternalUniformPriority

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalFiniteSets InternalFiniteStagePriority InternalWellOrderCodes InternalSetOperations
open InternalUniformFirstStage

set_option maxHeartbeats 400000

variable {M : Type*} (E : M → M → Prop)

private def priorityMember : Formula 4 :=
  .ex (.ex (.ex (.ex ((Formula.mem 4 0).conj ((Formula.mem 5 0).conj
    ((orderedPair 3 4 5).conj ((edge 1 4 6).conj ((edge 1 5 7).conj
      ((Formula.mem 6 7).disj ((Formula.equal 6 7).conj (edge 2 4 5)))))))))))

private theorem realize_priorityMember (eligible first tie pair : M) :
    Realize E (Fin.snoc ![eligible, first, tie] pair) priorityMember ↔
      ∃ x y a b, E x eligible ∧ E y eligible ∧ OrderedPairSpec E pair x y ∧
        EdgeSpec E first x a ∧ EdgeSpec E first y b ∧
          (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
  simp [priorityMember, Realize, realize_edge, realize_orderedPair]

private def priorityValue : Formula 4 :=
  .all ((Formula.mem 4 3).iff (rename ![0, 1, 2, 4] priorityMember))

private theorem realize_priorityValue (eligible first tie priority : M) :
    Realize E (Fin.snoc ![eligible, first, tie] priority) priorityValue ↔
      ∀ pair, E pair priority ↔ ∃ x y a b, E x eligible ∧ E y eligible ∧
        OrderedPairSpec E pair x y ∧ EdgeSpec E first x a ∧ EdgeSpec E first y b ∧
          (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
  have env (pair : M) : ![eligible, first, tie, priority, pair] ∘ ![0, 1, 2, 4] =
      Fin.snoc ![eligible, first, tie] pair := by
    funext k; fin_cases k <;> rfl
  have atPair (pair : M) : Realize E ![eligible, first, tie, pair] priorityMember ↔
      ∃ x y a b, E x eligible ∧ E y eligible ∧ OrderedPairSpec E pair x y ∧
        EdgeSpec E first x a ∧ EdgeSpec E first y b ∧
          (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
    simpa [Fin.snoc, Fin.castLT, Fin.castPred] using realize_priorityMember E eligible first tie pair
  simp [priorityValue, Realize, realize_rename, env, atPair, Fin.snoc, Fin.castLT, Fin.castPred, iff_def]

/-- Form the canonical priority relation by separation, without choosing an
order independently for each point. -/
theorem exists_canonicalPriorityRelation (model : Models E ZF) (eligible first tie : M) :
    ∃ priority, ∀ pair, E pair priority ↔ ∃ x y a b, E x eligible ∧ E y eligible ∧
      OrderedPairSpec E pair x y ∧ EdgeSpec E first x a ∧ EdgeSpec E first y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
  obtain ⟨square, squareSpec⟩ := exists_cartesian E model eligible eligible
  obtain ⟨priority, spec⟩ := (realize_separation E priorityMember).mp
    (model _ (IsZFAxiom.separation priorityMember)) ![eligible, first, tie] square
  refine ⟨priority, fun pair => (spec pair).trans ?_⟩
  rw [realize_priorityMember E eligible first tie pair]
  constructor
  · exact And.right
  · intro h
    obtain ⟨x, y, a, b, hx, hy, hp, ha, hb, order⟩ := h
    exact ⟨((realize_cartesian E ![square, eligible, eligible] 0 1 2).mp squareSpec pair).mpr
      ⟨x, y, hx, hy, hp⟩, x, y, a, b, hx, hy, hp, ha, hb, order⟩

private def graphValue : Formula 5 :=
  .ex (.ex ((edge 0 3 5).conj ((edge 1 3 6).conj
    (rename ![5, 6, 2, 4] priorityValue))))

private theorem realize_graphValue (eligibles firstGraphs tie point priority : M) :
    Realize E (Fin.snoc (Fin.snoc ![eligibles, firstGraphs, tie] point) priority) graphValue ↔
      ∃ eligible first, EdgeSpec E eligibles point eligible ∧ EdgeSpec E firstGraphs point first ∧
        Realize E (Fin.snoc ![eligible, first, tie] priority) priorityValue := by
  have env (eligible first : M) :
      ![eligibles, firstGraphs, tie, point, priority, eligible, first] ∘ ![5, 6, 2, 4] =
        Fin.snoc ![eligible, first, tie] priority := by
    funext k; fin_cases k <;> rfl
  simp [graphValue, Realize, realize_edge, realize_rename, env]

/-- Assemble the canonical priority relations into one internal graph. -/
theorem exists_uniformPriorityRelations (model : Models E ZF)
    {points eligibles firstGraphs tie : M}
    (eligibleOn : Realize E ![eligibles, points] (functionOn 0 1))
    (firstOn : Realize E ![firstGraphs, points] (functionOn 0 1)) :
    ∃ priorities, Realize E ![priorities, points] (functionOn 0 1) ∧
      ∀ point priority, EdgeSpec E priorities point priority ↔ E point points ∧ ∃ eligible first,
        EdgeSpec E eligibles point eligible ∧ EdgeSpec E firstGraphs point first ∧ ∀ pair,
          E pair priority ↔ ∃ x y a b, E x eligible ∧ E y eligible ∧ OrderedPairSpec E pair x y ∧
            EdgeSpec E first x a ∧ EdgeSpec E first y b ∧ (E a b ∨ (a = b ∧ EdgeSpec E tie x y)) := by
  have eligibleValues := ((realize_functionOn E ![eligibles, points] 0 1).mp eligibleOn).2
  have firstValues := ((realize_functionOn E ![firstGraphs, points] 0 1).mp firstOn).2
  have total (point : M) (pointIn : E point points) : ∃! priority,
      Realize E (Fin.snoc (Fin.snoc ![eligibles, firstGraphs, tie] point) priority) graphValue := by
    obtain ⟨eligible, eligibleEdge, eligibleUnique⟩ := eligibleValues point pointIn
    obtain ⟨first, firstEdge, firstUnique⟩ := firstValues point pointIn
    obtain ⟨priority, spec⟩ := exists_canonicalPriorityRelation E model eligible first tie
    refine ⟨priority, (realize_graphValue E eligibles firstGraphs tie point priority).mpr
      ⟨eligible, first, eligibleEdge, firstEdge, (realize_priorityValue E eligible first tie priority).mpr spec⟩, ?_⟩
    intro other h
    obtain ⟨eligible', first', eligibleEdge', firstEdge', otherSpec⟩ :=
      (realize_graphValue E eligibles firstGraphs tie point other).mp h
    have eqEligible := eligibleUnique eligible' eligibleEdge'
    have eqFirst := firstUnique first' firstEdge'
    subst eligible'
    subst first'
    have otherMeaning := (realize_priorityValue E eligible first tie other).mp otherSpec
    exact model_extensionality E model fun pair => (otherMeaning pair).trans (spec pair).symm
  obtain ⟨priorities, on, edges⟩ := exists_functionGraph E model graphValue ![eligibles, firstGraphs, tie] points total
  refine ⟨priorities, on, fun point priority => ?_⟩
  apply (realize_edge E ![priorities, point, priority] 0 1 2).symm.trans
  apply (edges point priority).trans
  apply and_congr_right
  intro _
  exact (realize_graphValue E eligibles firstGraphs tie point priority).trans
    (exists_congr fun eligible => exists_congr fun first =>
      and_congr_right fun _ => and_congr_right fun _ => realize_priorityValue E eligible first tie priority)

/-- The canonical relation is a well-order when the first-stage fibers are
finite and the tie-breaker is linear on the eligible characters. -/
theorem canonicalPriority_is_wellOrder (model : Models E ZF)
    {eligible theta first tie priority : M}
    (ordinal : Realize E ![theta] (ordinal 0))
    (stageMap : Realize E ![first, eligible, theta] (mapsTo 0 1 2))
    (tieOrder : InternalFiniteLinearOrder.LinearOn E tie eligible)
    (finiteFibers : ∀ a, E a theta → ∃ fiber, Realize E ![fiber] finiteFormula ∧
      ∀ x, E x fiber ↔ E x eligible ∧ EdgeSpec E first x a)
    (spec : ∀ pair, E pair priority ↔ ∃ x y a b, E x eligible ∧ E y eligible ∧
      OrderedPairSpec E pair x y ∧ EdgeSpec E first x a ∧ EdgeSpec E first y b ∧
        (E a b ∨ (a = b ∧ EdgeSpec E tie x y))) :
    WellOrderCode E eligible priority := by
  obtain ⟨expected, expectedOrder, expectedSpec⟩ :=
    exists_wellOrder_of_finiteStageFibers E model ordinal stageMap tieOrder finiteFibers
  have same (x y : M) (hx : E x eligible) (hy : E y eligible) :
      EdgeSpec E priority x y ↔ EdgeSpec E expected x y := by
    rw [expectedSpec x y hx hy]
    constructor
    · rintro ⟨pair, pairIn, hp⟩
      obtain ⟨u, v, a, b, _, _, hp', ua, vb, order⟩ := (spec pair).mp pairIn
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E hp' hp
      exact ⟨a, b, ua, vb, order⟩
    · rintro ⟨a, b, xa, yb, order⟩
      obtain ⟨pair, hp⟩ := orderedPair_exists E model x y
      exact ⟨pair, (spec pair).mpr ⟨x, y, a, b, hx, hy, hp, xa, yb, order⟩, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx h
    exact expectedOrder.irrefl x hx ((same x x hx hx).mp h)
  · intro x y z hx hy hz xy yz
    exact (same x z hx hz).mpr (expectedOrder.trans x y z hx hy hz
      ((same x y hx hy).mp xy) ((same y z hy hz).mp yz))
  · intro x y hx hy
    rcases expectedOrder.total x y hx hy with eq | before | after
    · exact .inl eq
    · exact .inr (.inl ((same x y hx hy).mpr before))
    · exact .inr (.inr ((same y x hy hx).mpr after))
  · intro subset sub inhabited
    obtain ⟨least, leastIn, minimal⟩ := expectedOrder.minimum subset sub inhabited
    refine ⟨least, leastIn, ?_⟩
    intro other otherIn before
    exact minimal other otherIn ((same other least (sub other otherIn) (sub least leastIn)).mp before)

/-- The canonical pointwise priority relations form a single internal family
of well-orders under the supplied first-stage maps and finite-fiber bounds. -/
theorem exists_uniformPriorityWellOrders (model : Models E ZF)
    {points eligibles firstGraphs tie theta : M}
    (ordinal : Realize E ![theta] (ordinal 0))
    (eligibleOn : Realize E ![eligibles, points] (functionOn 0 1))
    (firstOn : Realize E ![firstGraphs, points] (functionOn 0 1))
    (maps : ∀ point eligible first, EdgeSpec E eligibles point eligible → EdgeSpec E firstGraphs point first →
      Realize E ![first, eligible, theta] (mapsTo 0 1 2))
    (finiteFibers : ∀ point eligible first, EdgeSpec E eligibles point eligible → EdgeSpec E firstGraphs point first →
      ∀ a, E a theta → ∃ fiber, Realize E ![fiber] finiteFormula ∧
        ∀ x, E x fiber ↔ E x eligible ∧ EdgeSpec E first x a)
    (tieOrder : ∀ point eligible, EdgeSpec E eligibles point eligible →
      InternalFiniteLinearOrder.LinearOn E tie eligible) :
    ∃ priorities, Realize E ![priorities, points] (functionOn 0 1) ∧
      ∀ point eligible priority, EdgeSpec E eligibles point eligible → EdgeSpec E priorities point priority →
        WellOrderCode E eligible priority := by
  obtain ⟨priorities, on, spec⟩ := exists_uniformPriorityRelations E model eligibleOn firstOn
  refine ⟨priorities, on, ?_⟩
  intro point eligible priority eligibleEdge priorityEdge
  obtain ⟨pointMember, eligible', first, eligibleEdge', firstEdge, prioritySpec⟩ := (spec point priority).mp priorityEdge
  have unique := ((realize_functionOn E ![eligibles, points] 0 1).mp eligibleOn).2
  obtain ⟨_, _, only⟩ := unique point pointMember
  have eq := (only eligible' eligibleEdge').trans (only eligible eligibleEdge).symm
  subst eligible'
  exact canonicalPriority_is_wellOrder E model ordinal (maps point eligible first eligibleEdge firstEdge)
    (tieOrder point eligible eligibleEdge) (finiteFibers point eligible first eligibleEdge firstEdge) prioritySpec

/-- Finite ordinal stages covering each point's eligible set yield a single
internal family of priority well-orders, with one supplied linear tie-breaker. -/
theorem exists_uniformPriority_of_finiteStages (model : Models E ZF)
    {points eligibles indexedGraphs theta tie : M}
    (ordinal : Realize E ![theta] (ordinal 0))
    (eligibleOn : Realize E ![eligibles, points] (functionOn 0 1))
    (indexedOn : Realize E ![indexedGraphs, points] (functionOn 0 1))
    (stageOn : ∀ point indexed, EdgeSpec E indexedGraphs point indexed →
      Realize E ![indexed, theta] (functionOn 0 1))
    (stageFinite : ∀ point indexed i stage, EdgeSpec E indexedGraphs point indexed → E i theta →
      EdgeSpec E indexed i stage → Realize E ![stage] finiteFormula)
    (covered : ∀ point eligible indexed x, E point points → EdgeSpec E eligibles point eligible →
      EdgeSpec E indexedGraphs point indexed → E x eligible →
      ∃ i stage, E i theta ∧ EdgeSpec E indexed i stage ∧ E x stage)
    (tieOrder : ∀ point eligible, EdgeSpec E eligibles point eligible →
      InternalFiniteLinearOrder.LinearOn E tie eligible) :
    ∃ priorities, Realize E ![priorities, points] (functionOn 0 1) ∧
      ∀ point eligible priority, EdgeSpec E eligibles point eligible → EdgeSpec E priorities point priority →
        WellOrderCode E eligible priority := by
  obtain ⟨firstGraphs, firstOn, firstSpec⟩ :=
    exists_uniformFirstStageGraphs E model ordinal eligibleOn indexedOn stageOn stageFinite covered
  have firstInfo (point eligible first : M) (eligibleEdge : EdgeSpec E eligibles point eligible)
      (firstEdge : EdgeSpec E firstGraphs point first) :
      Realize E ![first, eligible, theta] (mapsTo 0 1 2) ∧
        ∀ a, E a theta → ∃ fiber, Realize E ![fiber] finiteFormula ∧
          ∀ x, E x fiber ↔ E x eligible ∧ EdgeSpec E first x a := by
    obtain ⟨pointIn, eligible', indexed, eligibleEdge', indexedEdge, on, spec⟩ := (firstSpec point first).mp firstEdge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![eligibles, points] 0 1).mp eligibleOn).2 point pointIn
    have eq := (unique eligible' eligibleEdge').trans (unique eligible eligibleEdge).symm
    subst eligible'
    exact firstStageGraph_maps_and_finiteFibers E model ordinal (stageOn point indexed indexedEdge)
      (fun i stage hi edge => stageFinite point indexed i stage indexedEdge hi edge)
      (fun x hx => covered point eligible indexed x pointIn eligibleEdge indexedEdge hx) on spec
  exact exists_uniformPriorityWellOrders E model ordinal eligibleOn firstOn
    (fun point eligible first he hf => (firstInfo point eligible first he hf).1)
    (fun point eligible first he hf => (firstInfo point eligible first he hf).2) tieOrder

#print axioms exists_uniformPriority_of_finiteStages
#print axioms exists_uniformPriorityWellOrders
#print axioms canonicalPriority_is_wellOrder
#print axioms exists_canonicalPriorityRelation
#print axioms exists_uniformPriorityRelations

end OAI.PartitionConsistency.InternalUniformPriority
