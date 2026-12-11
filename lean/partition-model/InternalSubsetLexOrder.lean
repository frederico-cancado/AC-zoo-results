import InternalFiniteLinearOrder
import InternalOrdinalBounds
import InternalOrdinalOrder
import InternalSetOperations
import InternalPowerSets

/-!
# Lexicographic order on an internal ordinal powerset

The fixed-field proof orders subsets of an ordinal lexicographically, then
takes minima only within finite subsets. This constructs that order inside
an arbitrary model of ZF using its own ordinal comparison and Separation.
-/

namespace OAI.PartitionConsistency.InternalSubsetLexOrder

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations InternalAntichains
open InternalOrdinalBounds InternalOrdinalOrder InternalFiniteSets InternalSetOperations InternalPowerSets
open InternalFiniteLinearOrder

variable {M : Type*} (E : M → M → Prop)

def SubsetLex (a b : M) : Prop :=
  ∃ i, E i b ∧ ¬ E i a ∧ ∀ j, E j i → (E j a ↔ E j b)

def subsetLex {n : ℕ} (a b : Fin n) : Formula n :=
  rename ![a, b] (.ex ((Formula.mem 2 1).conj ((Formula.mem 2 0).neg.conj
    (.all ((Formula.mem 3 2).imp ((Formula.mem 3 0).iff (Formula.mem 3 1)))))) : Formula 2)

theorem realize_subsetLex {n : ℕ} (env : Fin n → M) (a b : Fin n) :
    Realize E env (subsetLex a b) ↔ SubsetLex E (env a) (env b) := by
  simp [subsetLex, SubsetLex, Realize, Fin.snoc, Fin.castPred, Fin.castLT, ← iff_def]

private def differs : Formula 3 :=
  ((Formula.mem 2 0).conj (Formula.mem 2 1).neg).disj
    ((Formula.mem 2 1).conj (Formula.mem 2 0).neg)

private theorem realize_differs (a b i : M) :
    Realize E (Fin.snoc ![a, b] i) differs ↔
      (E i a ∧ ¬ E i b) ∨ (E i b ∧ ¬ E i a) := by
  rfl

/-- Any two distinct subsets of an ordinal have a least disagreement. -/
theorem least_disagreement (model : Models E ZF) {kappa a b : M}
    (ord : Realize E ![kappa] (ordinal 0))
    (aSub : ∀ x, E x a → E x kappa) (bSub : ∀ x, E x b → E x kappa)
    (different : a ≠ b) :
    ∃ i, E i kappa ∧ ((E i a ∧ ¬ E i b) ∨ (E i b ∧ ¬ E i a)) ∧
      ∀ j, E j i → (E j a ↔ E j b) := by
  classical
  have someDiff : ∃ i, (E i a ∧ ¬ E i b) ∨ (E i b ∧ ¬ E i a) := by
    by_contra none
    apply different
    apply model_extensionality E model
    intro i
    constructor
    · intro ha
      by_contra hb
      exact none ⟨i, .inl ⟨ha, hb⟩⟩
    · intro hb
      by_contra ha
      exact none ⟨i, .inr ⟨hb, ha⟩⟩
  obtain ⟨w, witness⟩ := someDiff
  have wKappa := witness.elim (fun h => aSub w h.1) (fun h => bSub w h.1)
  obtain ⟨i, ⟨ordI, di, minimal⟩, _⟩ :=
    existsUnique_leastOrdinal E model differs ![a, b]
      ⟨w, ordinal_of_mem E model ord wKappa, (realize_differs E a b w).mpr witness⟩
  have difference := (realize_differs E a b i).mp di
  have iKappa : E i kappa := by
    rcases ordinal_trichotomy E model ordI (ordinal_of_mem E model ord wKappa) with eq | before | after
    · exact eq ▸ wKappa
    · exact ordinal_transitive E ord wKappa before
    · exact (minimal w (ordinal_of_mem E model ord wKappa) ((realize_differs E a b w).mpr witness) after).elim
  refine ⟨i, iKappa, difference, fun j before => ?_⟩
  by_contra fail
  have bad : (E j a ∧ ¬ E j b) ∨ (E j b ∧ ¬ E j a) := by
    by_cases ja : E j a <;> by_cases jb : E j b
    · exact (fail ⟨fun _ => jb, fun _ => ja⟩).elim
    · exact .inl ⟨ja, jb⟩
    · exact .inr ⟨jb, ja⟩
    · exact (fail ⟨fun h => (ja h).elim, fun h => (jb h).elim⟩).elim
  exact minimal j (ordinal_of_mem E model ordI before) ((realize_differs E a b j).mpr bad) before

theorem subsetLex_irrefl (a : M) : ¬ SubsetLex E a a := by
  rintro ⟨i, yes, no, _⟩
  exact no yes

theorem subsetLex_trans (model : Models E ZF) {kappa a b c : M}
    (ord : Realize E ![kappa] (ordinal 0))
    (_aSub : ∀ x, E x a → E x kappa) (bSub : ∀ x, E x b → E x kappa)
    (cSub : ∀ x, E x c → E x kappa) (ab : SubsetLex E a b) (bc : SubsetLex E b c) :
    SubsetLex E a c := by
  obtain ⟨i, ib, notIA, priorAB⟩ := ab
  obtain ⟨j, jc, notJB, priorBC⟩ := bc
  have iOrd := ordinal_of_mem E model ord (bSub i ib)
  have jOrd := ordinal_of_mem E model ord (cSub j jc)
  rcases ordinal_trichotomy E model iOrd jOrd with same | before | after
  · exact (notJB (same ▸ ib)).elim
  · refine ⟨i, (priorBC i before).mp ib, notIA, fun k hk => ?_⟩
    have kj := ordinal_transitive E jOrd before hk
    exact (priorAB k hk).trans (priorBC k kj)
  · refine ⟨j, jc, fun ja => notJB ((priorAB j after).mp ja), fun k hk => ?_⟩
    have ki := ordinal_transitive E iOrd after hk
    exact (priorAB k ki).trans (priorBC k hk)

private def relationMember : Formula 1 :=
  .ex (.ex ((orderedPair 0 1 2).conj (subsetLex 1 2)))

private theorem realize_relationMember (p : M) :
    Realize E (Fin.snoc (Fin.elim0 : Fin 0 → M) p) relationMember ↔
      ∃ a b, OrderedPairSpec E p a b ∧ SubsetLex E a b := by
  simp only [relationMember, Realize, realize_orderedPair, realize_subsetLex]
  rfl

/-- The internal powerset has a definable strict linear order. -/
theorem exists_subsetLexOrder (model : Models E ZF) {kappa target : M}
    (ord : Realize E ![kappa] (ordinal 0)) (power : PowerSetSpec E kappa target) :
    ∃ relation, LinearOn E relation target ∧
      ∀ a b, E a target → E b target → (EdgeSpec E relation a b ↔ SubsetLex E a b) := by
  classical
  obtain ⟨square, hSquare⟩ := exists_cartesian E model target target
  obtain ⟨relation, hRel⟩ := (realize_separation E relationMember).mp
    (model _ (IsZFAxiom.separation relationMember)) Fin.elim0 square
  have edge (a b : M) (ha : E a target) (hb : E b target) :
      EdgeSpec E relation a b ↔ SubsetLex E a b := by
    constructor
    · rintro ⟨p, hp, pair⟩
      obtain ⟨a', b', another, lex⟩ := (realize_relationMember E p).mp ((hRel p).mp hp).2
      obtain ⟨rfl, rfl⟩ := orderedPair_injective E another pair
      exact lex
    · intro lex
      obtain ⟨p, pair⟩ := orderedPair_exists E model a b
      have inSquare := ((realize_cartesian E ![square, target, target] 0 1 2).mp hSquare p).mpr
        ⟨a, b, ha, hb, pair⟩
      exact ⟨p, (hRel p).mpr ⟨inSquare, (realize_relationMember E p).mpr ⟨a, b, pair, lex⟩⟩, pair⟩
  refine ⟨relation, ⟨?_, ?_, ?_⟩, edge⟩
  · intro a ha
    exact fun h => subsetLex_irrefl E a ((edge a a ha ha).mp h)
  · intro a b c ha hb hc ab bc
    exact (edge a c ha hc).mpr (subsetLex_trans E model ord ((power a).mp ha) ((power b).mp hb)
      ((power c).mp hc) ((edge a b ha hb).mp ab) ((edge b c hb hc).mp bc))
  · intro a b ha hb
    by_cases equal : a = b
    · exact .inl equal
    · obtain ⟨i, _, diff, prior⟩ := least_disagreement E model ord ((power a).mp ha) ((power b).mp hb) equal
      rcases diff with first | second
      · exact .inr (.inr ((edge b a hb ha).mpr ⟨i, first.1, first.2, fun j hj => (prior j hj).symm⟩))
      · exact .inr (.inl ((edge a b ha hb).mpr ⟨i, second.1, second.2, prior⟩))

private def inducedMember : Formula 2 :=
  .ex (.ex (.ex (.ex ((orderedPair 1 2 3).conj
    ((edge 0 2 4).conj ((edge 0 3 5).conj (subsetLex 4 5)))))))

private theorem realize_inducedMember (graph p : M) :
    Realize E (Fin.snoc ![graph] p) inducedMember ↔
      ∃ a b u v, OrderedPairSpec E p a b ∧ EdgeSpec E graph a u ∧ EdgeSpec E graph b v ∧ SubsetLex E u v := by
  simp only [inducedMember, Realize, realize_orderedPair, realize_edge, realize_subsetLex]
  rfl

/-- An internal injection into an ordinal powerset induces an internal linear
order on its domain. -/
theorem exists_order_of_subsetEmbedding (model : Models E ZF) {domain kappa target graph : M}
    (ord : Realize E ![kappa] (ordinal 0)) (power : PowerSetSpec E kappa target)
    (embedding : Realize E ![graph, domain, target] (injection 0 1 2)) :
    ∃ relation, LinearOn E relation domain := by
  obtain ⟨base, linear, baseEdge⟩ := exists_subsetLexOrder E model ord power
  have inj := (realize_injection E ![graph, domain, target] 0 1 2).mp embedding
  have maps := (realize_mapsTo E ![graph, domain, target] 0 1 2).mp inj.1
  have values := ((realize_functionOn E ![graph, domain] 0 1).mp maps.1).2
  obtain ⟨square, hSquare⟩ := exists_cartesian E model domain domain
  obtain ⟨relation, hRel⟩ := (realize_separation E inducedMember).mp
    (model _ (IsZFAxiom.separation inducedMember)) ![graph] square
  have edge (a b : M) (ha : E a domain) (hb : E b domain) :
      EdgeSpec E relation a b ↔
        ∃ u v, EdgeSpec E graph a u ∧ EdgeSpec E graph b v ∧ EdgeSpec E base u v := by
    constructor
    · rintro ⟨p, hp, pair⟩
      obtain ⟨a', b', u, v, pair', au, bv, lex⟩ :=
        (realize_inducedMember E graph p).mp ((hRel p).mp hp).2
      obtain ⟨eqA, eqB⟩ := orderedPair_injective E pair' pair
      subst a'
      subst b'
      exact ⟨u, v, au, bv, (baseEdge u v (maps.2 a u ha au) (maps.2 b v hb bv)).mpr lex⟩
    · rintro ⟨u, v, au, bv, less⟩
      obtain ⟨p, pair⟩ := orderedPair_exists E model a b
      have hp := ((realize_cartesian E ![square, domain, domain] 0 1 2).mp hSquare p).mpr
        ⟨a, b, ha, hb, pair⟩
      have lex := (baseEdge u v (maps.2 a u ha au) (maps.2 b v hb bv)).mp less
      exact ⟨p, (hRel p).mpr ⟨hp, (realize_inducedMember E graph p).mpr
        ⟨a, b, u, v, pair, au, bv, lex⟩⟩, pair⟩
  refine ⟨relation, ?_, ?_, ?_⟩
  · intro a ha h
    obtain ⟨u, v, au, av, less⟩ := (edge a a ha ha).mp h
    obtain ⟨_, _, only⟩ := values a ha
    have eq := (only u au).trans (only v av).symm
    exact linear.1 u (maps.2 a u ha au) (eq.symm ▸ less)
  · intro a b c ha hb hc hab hbc
    obtain ⟨u, v, au, bv, uv⟩ := (edge a b ha hb).mp hab
    obtain ⟨v', w, bv', cw, vw⟩ := (edge b c hb hc).mp hbc
    obtain ⟨_, _, only⟩ := values b hb
    have eq := (only v bv).trans (only v' bv').symm
    subst v'
    exact (edge a c ha hc).mpr ⟨u, w, au, cw,
      linear.2.1 u v w (maps.2 a u ha au) (maps.2 b v hb bv) (maps.2 c w hc cw) uv vw⟩
  · intro a b ha hb
    obtain ⟨u, au, _⟩ := values a ha
    obtain ⟨v, bv, _⟩ := values b hb
    rcases linear.2.2 u v (maps.2 a u ha au) (maps.2 b v hb bv) with same | less | greater
    · exact .inl (inj.2 a b u ha hb au (same.symm ▸ bv))
    · exact .inr (.inl ((edge a b ha hb).mpr ⟨u, v, au, bv, less⟩))
    · exact .inr (.inr ((edge b a hb ha).mpr ⟨v, u, bv, au, greater⟩))

end OAI.PartitionConsistency.InternalSubsetLexOrder
