import InternalBooleanDecisionFilter

/-!
# Decision sets and positive cones for internal Boolean algebras
-/

namespace OAI.PartitionConsistency.InternalBooleanCones

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalSetOperations
  InternalWordFold InternalFiniteSets InternalBooleanTables InternalBooleanIdeals
  InternalBooleanDecisionFilter InternalBooleanBridge InternalPowersetDuality

variable {M : Type*} (E : M → M → Prop)

def decidesFormula : Formula 4 :=
  (stepValue 0 3 2 3).disj (.ex ((edge 1 2 4).conj (stepValue 0 3 4 3)))

theorem realize_decidesFormula (meet compl b state : M) :
    Realize E (Fin.snoc ![meet, compl, b] state) decidesFormula ↔ Decides E meet compl state b := by
  simp [decidesFormula, Decides, Realize, realize_stepValue, realize_edge]

/-- The set of carrier elements deciding a fixed element belongs to the
finite-decision filter. -/
theorem exists_decisionSet (model : Models E ZF)
    {carrier meet compl ideal family b : M} (bIn : E b carrier)
    (familySpec : ∀ candidate, E candidate family ↔
      (∀ x, E x candidate → E x carrier) ∧
      ∃ finiteSet, Realize E ![finiteSet] finiteFormula ∧
        (∀ c, E c finiteSet → E c carrier) ∧
        ∀ state, Good E carrier meet compl ideal finiteSet state → E state candidate) :
    ∃ decision, (∀ state, E state decision ↔ E state carrier ∧ Decides E meet compl state b) ∧
      E decision family := by
  obtain ⟨decision, spec⟩ := (realize_separation E decidesFormula).mp
    (model _ (IsZFAxiom.separation decidesFormula)) ![meet, compl, b] carrier
  have decisionSpec (state : M) : E state decision ↔ E state carrier ∧ Decides E meet compl state b :=
    (spec state).trans (and_congr_right fun _ => realize_decidesFormula E meet compl b state)
  obtain ⟨empty, raw⟩ := model emptySet IsZFAxiom.emptySet
  have emptySpec : ∀ x, ¬ E x empty := (realize_empty E _ 0).mp raw
  obtain ⟨singleton, singleSpec⟩ := exists_adjoin E model empty b
  have singletonFinite := adjoin_is_finite E model (empty_is_finite E model emptySpec) (emptySpec b) singleSpec
  refine ⟨decision, decisionSpec, (familySpec decision).mpr ⟨fun x hx => ((decisionSpec x).mp hx).1,
    singleton, singletonFinite, ?_, ?_⟩⟩
  · intro c hc
    rcases (singleSpec c).mp hc with he | eq
    · exact (emptySpec c he).elim
    · exact eq.symm ▸ bIn
  · intro state good
    have bSingle : E b singleton := (singleSpec b).mpr (.inr rfl)
    exact (decisionSpec state).mpr ⟨good.1, good.2.2 b bSingle⟩

def coneFormula : Formula 4 :=
  (Formula.mem 3 1).neg.conj (stepValue 0 3 2 3)

theorem realize_coneFormula (meet ideal b state : M) :
    Realize E (Fin.snoc ![meet, ideal, b] state) coneFormula ↔
      ¬ E state ideal ∧ StepValue E meet state b state := by
  simp [coneFormula, Realize, realize_stepValue]

/-- Positive elements below an algebra element form an internal set. -/
theorem exists_positiveCone (model : Models E ZF) (carrier meet ideal b : M) :
    ∃ cone, ∀ x, E x cone ↔ E x carrier ∧ ¬ E x ideal ∧ StepValue E meet x b x := by
  obtain ⟨cone, spec⟩ := (realize_separation E coneFormula).mp
    (model _ (IsZFAxiom.separation coneFormula)) ![meet, ideal, b] carrier
  exact ⟨cone, fun x => (spec x).trans (and_congr_right fun _ => realize_coneFormula E meet ideal b x)⟩

def coneSetFormula {n : ℕ} (carrier meet ideal b cone : Fin n) : Formula n :=
  rename ![carrier, meet, ideal, b, cone] (.all ((Formula.mem 5 4).iff
    ((Formula.mem 5 0).conj ((Formula.mem 5 2).neg.conj (stepValue 1 5 3 5)))) : Formula 5)

theorem realize_coneSetFormula {n : ℕ} (v : Fin n → M) (carrier meet ideal b cone : Fin n) :
    Realize E v (coneSetFormula carrier meet ideal b cone) ↔
      ∀ x, E x (v cone) ↔ E x (v carrier) ∧ ¬ E x (v ideal) ∧ StepValue E (v meet) x (v b) x := by
  simp [coneSetFormula, Realize, realize_stepValue, Fin.snoc, Fin.castLT,
    Fin.castPred, Function.comp_def, iff_def]

def candidateIdealMember : Formula 5 :=
  .ex ((coneSetFormula 0 1 2 4 5).conj (Formula.mem 5 3).neg)

theorem realize_candidateIdealMember (carrier meet ideal ultra b : M) :
    Realize E (Fin.snoc ![carrier, meet, ideal, ultra] b) candidateIdealMember ↔
      ∃ cone, (∀ x, E x cone ↔ E x carrier ∧ ¬ E x ideal ∧ StepValue E meet x b x) ∧ ¬ E cone ultra := by
  simp [candidateIdealMember, Realize, realize_coneSetFormula, Fin.snoc, Fin.castLT]

/-- The ideal candidate formed from cones absent from an internal family is
itself a set of the model. -/
theorem exists_coneIdeal (model : Models E ZF) (carrier meet ideal ultra : M) :
    ∃ prime, ∀ b, E b prime ↔ E b carrier ∧ ∃ cone,
      (∀ x, E x cone ↔ E x carrier ∧ ¬ E x ideal ∧ StepValue E meet x b x) ∧ ¬ E cone ultra := by
  obtain ⟨prime, spec⟩ := (realize_separation E candidateIdealMember).mp
    (model _ (IsZFAxiom.separation candidateIdealMember)) ![carrier, meet, ideal, ultra] carrier
  exact ⟨prime, fun b => (spec b).trans (and_congr_right fun _ =>
    realize_candidateIdealMember E carrier meet ideal ultra b)⟩

theorem coneIdeal_iff_not_mem (model : Models E ZF)
    {carrier meet ideal ultra prime b cone : M}
    (spec : ∀ b, E b prime ↔ E b carrier ∧ ∃ cone,
      (∀ x, E x cone ↔ E x carrier ∧ ¬ E x ideal ∧ StepValue E meet x b x) ∧ ¬ E cone ultra)
    (bIn : E b carrier)
    (coneSpec : ∀ x, E x cone ↔ E x carrier ∧ ¬ E x ideal ∧ StepValue E meet x b x) :
    E b prime ↔ ¬ E cone ultra := by
  rw [spec b]
  constructor
  · rintro ⟨_, other, otherSpec, notIn⟩
    have eq : other = cone := model_extensionality E model fun x => (otherSpec x).trans (coneSpec x).symm
    exact eq ▸ notIn
  · intro notIn
    exact ⟨bIn, cone, coneSpec, notIn⟩

/-- An ultrafilter containing a union contains one side. -/
theorem ultrafilter_union {space ultra A B union : M}
    (hu : Ultrafilter E space ultra)
    (subA : ∀ x, E x A → E x space) (subB : ∀ x, E x B → E x space)
    (unionSpec : ∀ x, E x union ↔ E x A ∨ E x B) (hUnion : E union ultra) :
    E A ultra ∨ E B ultra := by
  classical
  by_cases hA : E A ultra
  · exact .inl hA
  · rcases hu.2 A subA with h | ⟨compA, compSpec, hComp⟩
    · exact (hA h).elim
    · obtain ⟨inter, interSpec, hInter⟩ := hu.1.2.2.2.2 union compA hUnion hComp
      have interSubB : ∀ x, E x inter → E x B := by
        intro x hx
        obtain ⟨inUnion, inComp⟩ := (interSpec x).mp hx
        have notA := ((compSpec x).mp inComp).2
        exact ((unionSpec x).mp inUnion).resolve_left notA
      exact .inr (hu.1.2.2.2.1 inter B hInter interSubB subB)

/-- Any supplied representation of an intersection of two filter members is
also a filter member. -/
theorem filter_intersection (model : Models E ZF) {space filter A B inter : M}
    (hf : ProperFilter E space filter) (hA : E A filter) (hB : E B filter)
    (interSpec : Intersection E A B inter) : E inter filter := by
  obtain ⟨other, otherSpec, hOther⟩ := hf.2.2.2.2 A B hA hB
  have eq : other = inter := model_extensionality E model fun x => (otherSpec x).trans (interSpec x).symm
  exact eq ▸ hOther

/-- The value of an internal total binary operation stays in its carrier. -/
theorem binaryResult_mem {carrier square f a b c : M}
    (cart : Realize E ![square, carrier, carrier] (cartesian 0 1 2))
    (maps : Realize E ![f, square, carrier] (mapsTo 0 1 2))
    (ha : E a carrier) (hb : E b carrier) (step : StepValue E f a b c) : E c carrier := by
  obtain ⟨pair, ordered, edge⟩ := step
  have pairIn := ((realize_cartesian E ![square, carrier, carrier] 0 1 2).mp cart pair).mpr
    ⟨a, b, ha, hb, ordered⟩
  exact ((realize_mapsTo E ![f, square, carrier] 0 1 2).mp maps).2 pair c pairIn edge

/-- An ultrafilter extending the finite-decision filter yields a prime
ideal extending the original ideal of the internal Boolean algebra. -/
theorem coneIdeal_is_prime (model : Models E ZF)
    {carrier square compl meet join zero one ideal family ultra prime : M}
    (table : BooleanTable E carrier square compl meet join zero one)
    (hi : TableIdeal E carrier meet join zero one ideal)
    (familySpec : ∀ candidate, E candidate family ↔
      (∀ x, E x candidate → E x carrier) ∧
      ∃ finiteSet, Realize E ![finiteSet] finiteFormula ∧
        (∀ b, E b finiteSet → E b carrier) ∧
        ∀ state, Good E carrier meet compl ideal finiteSet state → E state candidate)
    (hu : Ultrafilter E carrier ultra)
    (extension : ∀ A, E A family → E A ultra)
    (primeSpec : ∀ b, E b prime ↔ E b carrier ∧ ∃ cone,
      (∀ x, E x cone ↔ E x carrier ∧ ¬ E x ideal ∧ StepValue E meet x b x) ∧ ¬ E cone ultra) :
    TablePrimeIdeal E carrier meet join zero one prime ∧ ∀ b, E b ideal → E b prime := by
  classical
  let := booleanStructure E model table
  let cone (b : Carrier E (carrier := carrier)) : M :=
    Classical.choose (exists_positiveCone E model carrier meet ideal b)
  have coneSpec (b : Carrier E (carrier := carrier)) (x : M) :
      E x (cone b) ↔ E x carrier ∧ ¬ E x ideal ∧ StepValue E meet x b x :=
    Classical.choose_spec (exists_positiveCone E model carrier meet ideal b) x
  have coneSub (b : Carrier E (carrier := carrier)) : ∀ x, E x (cone b) → E x carrier :=
    fun x hx => ((coneSpec b x).mp hx).1
  have coneMeaning (a b : Carrier E (carrier := carrier)) :
      E a (cone b) ↔ ¬ E a ideal ∧ a ≤ b := by
    rw [coneSpec]
    simp only [a.property, true_and]
    rw [meet_spec E model table a b a, inf_eq_left]
  have primeMeaning (b : Carrier E (carrier := carrier)) : E b prime ↔ ¬ E (cone b) ultra :=
    coneIdeal_iff_not_mem E model primeSpec b.property (coneSpec b)
  let bottom : Carrier E (carrier := carrier) := ⟨zero, table.zeroIn⟩
  let top : Carrier E (carrier := carrier) := ⟨one, table.oneIn⟩
  have coneEmpty (b : Carrier E (carrier := carrier)) (hb : E b ideal) :
      ∀ x, ¬ E x (cone b) := by
    intro x hx
    have inCarrier := (coneSpec b x).mp hx |>.1
    let x' : Carrier E (carrier := carrier) := ⟨x, inCarrier⟩
    have hx' := (coneMeaning x' b).mp hx
    exact hx'.1 (ideal_lower E model table hi x' b hx'.2 hb)
  have emptyNotUltra (s : M) (hempty : ∀ x, ¬ E x s) : ¬ E s ultra :=
    hu.1.2.2.1 s hempty
  have zeroPrime : E zero prime := (primeMeaning bottom).mpr (emptyNotUltra _ (coneEmpty bottom hi.2.1))
  have topCone : E (cone top) ultra := by
    apply extension
    apply (familySpec (cone top)).mpr
    obtain ⟨empty, raw⟩ := model emptySet IsZFAxiom.emptySet
    have emptySpec : ∀ x, ¬ E x empty := (realize_empty E _ 0).mp raw
    refine ⟨coneSub top, empty, empty_is_finite E model emptySpec, ?_, ?_⟩
    · intro x hx
      exact (emptySpec x hx).elim
    · intro x good
      let x' : Carrier E (carrier := carrier) := ⟨x, good.1⟩
      exact (coneMeaning x' top).mpr ⟨good.2.1, le_top⟩
  have oneNotPrime : ¬ E one prime := fun h => ((primeMeaning top).mp h) topCone
  have down {a b : Carrier E (carrier := carrier)} (hab : a ≤ b) (hb : E b prime) : E a prime := by
    apply (primeMeaning a).mpr
    intro hA
    have sub : ∀ x, E x (cone a) → E x (cone b) := by
      intro x hx
      let x' : Carrier E (carrier := carrier) := ⟨x, (coneSub a x hx)⟩
      obtain ⟨notI, leA⟩ := (coneMeaning x' a).mp hx
      exact (coneMeaning x' b).mpr ⟨notI, leA.trans hab⟩
    exact ((primeMeaning b).mp hb) (hu.1.2.2.2.1 _ _ hA sub (coneSub b))
  have joinClosed (a b : Carrier E (carrier := carrier)) (ha : E a prime) (hb : E b prime) :
      E (a ⊔ b : Carrier E (carrier := carrier)) prime := by
    apply (primeMeaning (a ⊔ b)).mpr
    intro hJoin
    obtain ⟨decision, decisionSpec, hDecision⟩ := exists_decisionSet E model a.property familySpec
    have hDecUltra := extension decision hDecision
    obtain ⟨inter, interSpec⟩ := exists_intersection E model (cone (a ⊔ b)) decision
    have hInter := filter_intersection E model hu.1 hJoin hDecUltra interSpec
    obtain ⟨union, unionSpec⟩ := exists_binaryUnion E model (cone a) (cone b)
    have subUnion : ∀ x, E x union → E x carrier := by
      intro x hx
      exact ((unionSpec x).mp hx).elim (coneSub a x) (coneSub b x)
    have interSub : ∀ x, E x inter → E x union := by
      intro x hx
      obtain ⟨inJoin, inDecision⟩ := (interSpec x).mp hx
      let x' : Carrier E (carrier := carrier) := ⟨x, coneSub (a ⊔ b) x inJoin⟩
      obtain ⟨notI, leJoin⟩ := (coneMeaning x' (a ⊔ b)).mp inJoin
      have decides := ((decisionSpec x).mp inDecision).2
      rcases decides with leRaw | ⟨c, edge, leRaw⟩
      · have leA : x' ≤ a := inf_eq_left.mp ((meet_spec E model table x' a x').mp leRaw)
        exact (unionSpec x).mpr (.inl ((coneMeaning x' a).mpr ⟨notI, leA⟩))
      · have cEq := InternalBooleanSplitting.complement_result_eq E table a edge
        have leComp : x' ≤ aᶜ := by
          apply inf_eq_left.mp
          apply (meet_spec E model table x' (complOp E table a) x').mp
          simpa [cEq] using leRaw
        have disjoint : x' ⊓ a = ⊥ := by
          apply le_antisymm
          · calc
              x' ⊓ a ≤ aᶜ ⊓ a := inf_le_inf_right a leComp
              _ = ⊥ := compl_inf_self a
          · exact bot_le
        have leB : x' ≤ b := by
          calc
            x' = x' ⊓ (a ⊔ b) := (inf_eq_left.mpr leJoin).symm
            _ = (x' ⊓ a) ⊔ (x' ⊓ b) := inf_sup_left x' a b
            _ = x' ⊓ b := by rw [disjoint, bot_sup_eq]
            _ ≤ b := inf_le_right
        exact (unionSpec x).mpr (.inr ((coneMeaning x' b).mpr ⟨notI, leB⟩))
    have hUnion := hu.1.2.2.2.1 inter union hInter interSub subUnion
    rcases ultrafilter_union E hu (coneSub a) (coneSub b) unionSpec hUnion with hA | hB
    · exact ((primeMeaning a).mp ha) hA
    · exact ((primeMeaning b).mp hb) hB
  have primeMeet (a b : Carrier E (carrier := carrier)) (h : E (a ⊓ b : Carrier E (carrier := carrier)) prime) :
      E a prime ∨ E b prime := by
    by_contra no
    push Not at no
    have hA : E (cone a) ultra := Classical.not_not.mp (fun hn => no.1 ((primeMeaning a).mpr hn))
    have hB : E (cone b) ultra := Classical.not_not.mp (fun hn => no.2 ((primeMeaning b).mpr hn))
    have interSpec : Intersection E (cone a) (cone b) (cone (a ⊓ b)) := by
      intro x
      constructor
      · intro hx
        let x' : Carrier E (carrier := carrier) := ⟨x, coneSub (a ⊓ b) x hx⟩
        obtain ⟨notI, leAB⟩ := (coneMeaning x' (a ⊓ b)).mp hx
        exact ⟨(coneMeaning x' a).mpr ⟨notI, leAB.trans inf_le_left⟩,
          (coneMeaning x' b).mpr ⟨notI, leAB.trans inf_le_right⟩⟩
      · rintro ⟨hxA, hxB⟩
        let x' : Carrier E (carrier := carrier) := ⟨x, coneSub a x hxA⟩
        obtain ⟨notI, leA⟩ := (coneMeaning x' a).mp hxA
        have leB := ((coneMeaning x' b).mp hxB).2
        exact (coneMeaning x' (a ⊓ b)).mpr ⟨notI, le_inf leA leB⟩
    exact ((primeMeaning (a ⊓ b)).mp h) (filter_intersection E model hu.1 hA hB interSpec)
  constructor
  · refine ⟨⟨fun b hb => ((primeSpec b).mp hb).1, zeroPrime, oneNotPrime, ?_, ?_⟩, ?_⟩
    · intro a b ha hb step
      let a' : Carrier E (carrier := carrier) := ⟨a, ha⟩
      let b' : Carrier E (carrier := carrier) := ⟨b, ((primeSpec b).mp hb).1⟩
      exact down (inf_eq_left.mp ((meet_spec E model table a' b' a').mp step)) hb
    · intro a b c ha hb step
      let a' : Carrier E (carrier := carrier) := ⟨a, ((primeSpec a).mp ha).1⟩
      let b' : Carrier E (carrier := carrier) := ⟨b, ((primeSpec b).mp hb).1⟩
      have cIn := binaryResult_mem E table.cart table.joinMap a'.property b'.property step
      let c' : Carrier E (carrier := carrier) := ⟨c, cIn⟩
      have eq := (join_spec E model table a' b' c').mp step
      have hJoin := joinClosed a' b' ha hb
      change E (↑(a' ⊔ b') : M) prime at hJoin
      change E (↑c' : M) prime
      exact congrArg Subtype.val eq ▸ hJoin
    · intro a b c ha hb step hc
      let a' : Carrier E (carrier := carrier) := ⟨a, ha⟩
      let b' : Carrier E (carrier := carrier) := ⟨b, hb⟩
      have cIn := binaryResult_mem E table.cart table.meetMap ha hb step
      let c' : Carrier E (carrier := carrier) := ⟨c, cIn⟩
      have eq := (meet_spec E model table a' b' c').mp step
      exact primeMeet a' b' ((congrArg Subtype.val eq).symm ▸ hc)
  · intro b hb
    let b' : Carrier E (carrier := carrier) := ⟨b, hi.1 b hb⟩
    exact (primeMeaning b').mpr (emptyNotUltra _ (coneEmpty b' hb))

/-- Ultrafilter extension implies Boolean prime-ideal extension in every
model of ZF, for all internally presented Boolean algebras and ideals. -/
theorem booleanPrimeIdealExtension_of_ultrafilterExtension (model : Models E ZF)
    (ultraExtension : UltrafilterExtension E) : BooleanPrimeIdealExtension E := by
  intro carrier square compl meet join zero one ideal table hi
  obtain ⟨family, familySpec⟩ := exists_decisionFamily E model carrier meet compl ideal
  have proper := decisionFamily_is_filter E model table hi familySpec
  obtain ⟨ultra, hu, extension⟩ := ultraExtension carrier family proper
  obtain ⟨prime, primeSpec⟩ := exists_coneIdeal E model carrier meet ideal ultra
  exact ⟨prime, coneIdeal_is_prime E model table hi familySpec hu extension primeSpec⟩

/-- The two explicitly presented principles are equivalent in every model
of ZF. -/
theorem booleanPrimeIdealExtension_iff_ultrafilterExtension (model : Models E ZF) :
    BooleanPrimeIdealExtension E ↔ UltrafilterExtension E :=
  ⟨ultrafilterExtension_of_booleanPrimeIdealExtension E model,
    booleanPrimeIdealExtension_of_ultrafilterExtension E model⟩

end OAI.PartitionConsistency.InternalBooleanCones
