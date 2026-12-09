import InternalGraphs

/-!
# Internal choice graphs for definable ordinal-indexed families

Replacement assembles a first-order definable family of internal candidate
sets. The original `ACwo` sentence, when true in the model, then supplies an
internal choice graph. Separation gives the corresponding result for a
definable relation whose candidates are bounded by a fixed internal set.
-/

namespace OAI.PartitionConsistency.InternalOrdinalChoice

open Formula SetLanguage InternalGraphs

variable {M : Type*} (E : M → M → Prop)

/-- A graph consists of ordered pairs and is total and single-valued on `domain`. -/
def IsGraphOn (graph domain : M) : Prop :=
  (∀ pair, E pair graph → ∃ i, E i domain ∧ ∃ y, OrderedPairSpec E pair i y) ∧
    ∀ i, E i domain → ∃! y, EdgeSpec E graph i y

/-- A graph of candidate sets indexed by `domain`, with every value nonempty. -/
def IsNonemptyFamily (family domain : M) : Prop :=
  IsGraphOn E family domain ∧
    ∀ i, E i domain → ∀ set, EdgeSpec E family i set → ∃ y, E y set

/-- A graph on the same domain that picks a member of each set of candidates. -/
def IsChoiceForFamily (choice domain family : M) : Prop :=
  IsGraphOn E choice domain ∧
    ∀ i, E i domain → ∀ set, EdgeSpec E family i set →
      ∃ y, EdgeSpec E choice i y ∧ E y set

theorem realize_graphOn {n : ℕ} (v : Fin n → M) (f d : Fin n) :
    Realize E v (functionOn f d) ↔ IsGraphOn E (v f) (v d) :=
  realize_functionOn E v f d

theorem realize_nonemptyFamily {n : ℕ} (v : Fin n → M) (f d : Fin n) :
    Realize E v (nonemptyFamily f d) ↔ IsNonemptyFamily E (v f) (v d) := by
  simp [nonemptyFamily, IsNonemptyFamily, nonempty, Realize, realize_graphOn,
    realize_edge, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]
  intro _
  exact ⟨fun h i hi set hs => h i set hi hs, fun h i set hi hs => h i hi set hs⟩

theorem realize_choiceForFamily {n : ℕ} (v : Fin n → M) (c d f : Fin n) :
    Realize E v (choiceForFamily c d f) ↔ IsChoiceForFamily E (v c) (v d) (v f) := by
  simp [choiceForFamily, IsChoiceForFamily, Realize, realize_graphOn, realize_edge,
    Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]
  intro _
  exact ⟨fun h i hi set hs => h i set hi hs, fun h i set hi hs => h i hi set hs⟩

/-- The original sentence requires an internal choice graph for each ordinal-indexed family. -/
theorem realize_ACwo : Realize E Fin.elim0 ACwo ↔
    ∀ domain, Realize E ![domain] (ordinal 0) → ∀ family, IsNonemptyFamily E family domain →
      ∃ choice, IsChoiceForFamily E choice domain family := by
  have singleton_env (a : M) : Fin.snoc (Fin.elim0 : Fin 0 → M) a = ![a] := by
    funext i
    fin_cases i
    rfl
  have pair_env (a b : M) : Fin.snoc ![a] b = ![a, b] := by
    funext i
    fin_cases i <;> rfl
  have triple_env (a b c : M) : Fin.snoc ![a, b] c = ![a, b, c] := by
    funext i
    fin_cases i <;> rfl
  simp [ACwo, Realize, singleton_env, pair_env, triple_env, realize_nonemptyFamily,
    realize_choiceForFamily]

/-- Assemble the definable nonempty candidate sets and select from them using ordinal choice. -/
theorem exists_definable_choiceGraph {n : ℕ} (model : Models E ZF)
    (ordinalChoice : Realize E Fin.elim0 ACwo) (domain : M)
    (isOrdinal : Realize E ![domain] (ordinal 0)) (p : Formula (n + 2)) (v : Fin n → M)
    (sets : ∀ i, E i domain → ∃! set, Realize E (Fin.snoc (Fin.snoc v i) set) p)
    (nonemptySets : ∀ i, E i domain → ∀ set, Realize E (Fin.snoc (Fin.snoc v i) set) p →
      ∃ y, E y set) :
    ∃ choice, IsGraphOn E choice domain ∧
      ∀ i, E i domain → ∀ y, EdgeSpec E choice i y →
        ∀ set, Realize E (Fin.snoc (Fin.snoc v i) set) p → E y set := by
  obtain ⟨family, hGraph, hEdges⟩ := exists_functionGraph E model p v domain sets
  have familyEdge (i set : M) : EdgeSpec E family i set ↔
      E i domain ∧ Realize E (Fin.snoc (Fin.snoc v i) set) p :=
    (realize_edge E ![family, i, set] 0 1 2).symm.trans (hEdges i set)
  have hFamily : IsNonemptyFamily E family domain := by
    refine ⟨(realize_graphOn E ![family, domain] 0 1).mp hGraph, ?_⟩
    intro i hi set hEdge
    exact nonemptySets i hi set ((familyEdge i set).mp hEdge).2
  obtain ⟨choice, hChoice⟩ := (realize_ACwo E).mp ordinalChoice domain isOrdinal family hFamily
  refine ⟨choice, hChoice.1, ?_⟩
  intro i hi y hEdge set hSet
  obtain ⟨chosen, hChosen, hMember⟩ :=
    hChoice.2 i hi set ((familyEdge i set).mpr ⟨hi, hSet⟩)
  obtain ⟨first, _, unique⟩ := hChoice.1.2 i hi
  have same := (unique chosen hChosen).trans (unique y hEdge).symm
  exact same ▸ hMember

/-- `set` is the subset of `bound` cut out by the candidate predicate at index `i`. -/
def boundedCandidates {n : ℕ} (p : Formula (n + 2)) : Formula (n + 3) :=
  let bound : Fin (n + 4) := (Fin.last n).castSucc.castSucc.castSucc
  let i : Fin (n + 4) := (Fin.last (n + 1)).castSucc.castSucc
  let set : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let y : Fin (n + 4) := Fin.last (n + 3)
  .all ((Formula.mem y set).iff ((Formula.mem y bound).conj
    (relation p (fun j => j.castSucc.castSucc.castSucc.castSucc) i y)))

theorem realize_boundedCandidates {n : ℕ} (p : Formula (n + 2)) (v : Fin n → M)
    (bound i set : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc v bound) i) set) (boundedCandidates p) ↔
      ∀ y, E y set ↔ E y bound ∧ Realize E (Fin.snoc (Fin.snoc v i) y) p := by
  have env (y : M) : Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v bound) i) set) y ∘
      (fun j : Fin n => j.castSucc.castSucc.castSucc.castSucc) = v := by
    funext j
    simp
  simp [boundedCandidates, Realize, realize_relation, env]
  constructor
  · intro h y
    exact ⟨(h y).1, fun hy => (h y).2 hy.1 hy.2⟩
  · intro h y
    exact ⟨(h y).mp, fun hy hp => (h y).mpr ⟨hy, hp⟩⟩

/-- Separation followed by ordinal choice selects a candidate from a bounded definable
relation. The witness remains a graph inside the membership structure. -/
theorem exists_bounded_choiceGraph {n : ℕ} (model : Models E ZF)
    (ordinalChoice : Realize E Fin.elim0 ACwo) (domain bound : M)
    (isOrdinal : Realize E ![domain] (ordinal 0)) (p : Formula (n + 2)) (v : Fin n → M)
    (candidates : ∀ i, E i domain → ∃ y, E y bound ∧ Realize E (Fin.snoc (Fin.snoc v i) y) p) :
    ∃ choice, IsGraphOn E choice domain ∧
      ∀ i, E i domain → ∃! y, EdgeSpec E choice i y ∧ E y bound ∧
        Realize E (Fin.snoc (Fin.snoc v i) y) p := by
  have uniqueSet (i : M) :
      ∃! set, Realize E (Fin.snoc (Fin.snoc (Fin.snoc v bound) i) set) (boundedCandidates p) := by
    obtain ⟨set, spec⟩ := (realize_separation E p).mp
      (model _ (IsZFAxiom.separation p)) (Fin.snoc v i) bound
    refine ⟨set, (realize_boundedCandidates E p v bound i set).mpr spec, ?_⟩
    intro other hOther
    exact model_extensionality E model fun y =>
      ((realize_boundedCandidates E p v bound i other).mp hOther y).trans (spec y).symm
  have nonemptySets (i : M) (hi : E i domain) (set : M)
      (hSet : Realize E (Fin.snoc (Fin.snoc (Fin.snoc v bound) i) set) (boundedCandidates p)) :
      ∃ y, E y set := by
    obtain ⟨y, h⟩ := candidates i hi
    exact ⟨y, ((realize_boundedCandidates E p v bound i set).mp hSet y).mpr h⟩
  obtain ⟨choice, hGraph, selects⟩ := exists_definable_choiceGraph E model ordinalChoice domain
    isOrdinal (boundedCandidates p) (Fin.snoc v bound) (fun i _ => uniqueSet i) nonemptySets
  refine ⟨choice, hGraph, ?_⟩
  intro i hi
  obtain ⟨y, hY, unique⟩ := hGraph.2 i hi
  obtain ⟨set, hSet, _⟩ := uniqueSet i
  have member := selects i hi y hY set hSet
  exact ⟨y, ⟨hY, ((realize_boundedCandidates E p v bound i set).mp hSet y).mp member⟩,
    fun other hOther => unique other hOther.1⟩

/-- info: 'OAI.PartitionConsistency.InternalOrdinalChoice.realize_ACwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms realize_ACwo

/--
info: 'OAI.PartitionConsistency.InternalOrdinalChoice.exists_definable_choiceGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_definable_choiceGraph

/--
info: 'OAI.PartitionConsistency.InternalOrdinalChoice.exists_bounded_choiceGraph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bounded_choiceGraph

end OAI.PartitionConsistency.InternalOrdinalChoice
