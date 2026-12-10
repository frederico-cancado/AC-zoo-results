import InternalHartogs
import InternalOrdinalChoice
import InternalWordInduction

/-!
# The least nonzero ordinal without a surjection

The fibers of an internal surjection inject its target into the internal
powerset of its source. Hartogs' theorem therefore bounds the Lindenbaum
ordinal. In the presence of ordinal-indexed choice, the two ordinals
coincide, as used in the October report's cardinal calculations.
-/

namespace OAI.PartitionConsistency.InternalLindenbaum

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains
open InternalGraphOperations InternalSetOperations InternalPowerSets InternalCardinalMinima
open InternalOrdinalChoice InternalOrdinalOrder InternalOrdinalBounds InternalHartogs
open InternalWordInduction InternalFiniteSets InternalCardinalOperations

variable {M : Type*} (E : M → M → Prop)

def Surjects (x y : M) : Prop := ∃ g, Realize E ![g, x, y] (surjection 0 1 2)

private def fiberAt : Formula 4 :=
  .all ((Formula.mem 4 3).iff ((Formula.mem 4 1).conj (edge 0 4 2)))

private theorem realize_fiberAt (f x i u : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, x] i) u) fiberAt ↔
      ∀ a, E a u ↔ E a x ∧ EdgeSpec E f a i := by
  simp only [fiberAt, Realize, realize_edge]
  exact forall_congr' fun _ => iff_def.symm

/-- Nonempty disjoint fibers distinguish the targets of an internal surjection. -/
theorem injects_into_powerset_of_surjects (model : Models E ZF) {x y p : M}
    (power : PowerSetSpec E x p) (onto : Surjects E x y) : Injects E y p := by
  obtain ⟨f, hSurj⟩ := onto
  have surj := (realize_surjection E ![f, x, y] 0 1 2).mp hSurj
  have values := (realize_functionOn E ![f, x] 0 1).mp
    ((realize_mapsTo E ![f, x, y] 0 1 2).mp surj.1).1
  let predicate : Formula 3 := edge 0 2 1
  have unique (i : M) (_ : E i y) :
      ∃! u, Realize E (Fin.snoc (Fin.snoc ![f, x] i) u) fiberAt := by
    obtain ⟨u, spec⟩ := (realize_separation E predicate).mp
      (model _ (IsZFAxiom.separation predicate)) ![f, i] x
    have members (a : M) : E a u ↔ E a x ∧ EdgeSpec E f a i :=
      (spec a).trans (and_congr_right fun _ => realize_edge E _ 0 2 1)
    refine ⟨u, (realize_fiberAt E f x i u).mpr members, fun u' hu' => ?_⟩
    exact model_extensionality E model fun a => ((realize_fiberAt E f x i u').mp hu' a).trans (members a).symm
  obtain ⟨g, graph, edges⟩ := exists_functionGraph E model fiberAt ![f, x] y unique
  have graphSpec (i u : M) : EdgeSpec E g i u ↔ E i y ∧ ∀ a, E a u ↔ E a x ∧ EdgeSpec E f a i :=
    ((realize_edge E ![g, i, u] 0 1 2).symm.trans (edges i u)).trans
      (and_congr_right fun _ => realize_fiberAt E f x i u)
  refine ⟨g, (realize_injection E ![g, y, p] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · exact (realize_mapsTo E ![g, y, p] 0 1 2).mpr ⟨graph, fun i u _ edge =>
      (power u).mpr fun a ha => ((((graphSpec i u).mp edge).2 a).mp ha).1⟩
  · intro i j u hi _ hiG hjG
    obtain ⟨a, ha, fai⟩ := surj.2 i hi
    have inFiber := (((graphSpec i u).mp hiG).2 a).mpr ⟨ha, fai⟩
    have faj := ((((graphSpec j u).mp hjG).2 a).mp inFiber).2
    obtain ⟨_, _, single⟩ := values.2 a ha
    exact (single i fai).trans (single j faj).symm

/-- Ordinal-indexed choice selects one preimage of every element of an ordinal. -/
theorem injects_of_ordinal_surjection (model : Models E ZF)
    (choice : Realize E Fin.elim0 ACwo) {x o : M} (ord : Realize E ![o] (ordinal 0))
    (onto : Surjects E x o) : Injects E o x := by
  obtain ⟨f, sf⟩ := onto
  have onto := (realize_surjection E ![f, x, o] 0 1 2).mp sf
  let φ : Formula 3 := edge 0 2 1
  have meaning (i a : M) : Realize E (Fin.snoc (Fin.snoc ![f] i) a) φ ↔ EdgeSpec E f a i :=
    realize_edge E _ 0 2 1
  obtain ⟨g, graph, selected⟩ := exists_bounded_choiceGraph E model choice o x ord φ ![f] (by
    intro i hi
    obtain ⟨a, ha, preimage⟩ := onto.2 i hi
    exact ⟨a, ha, (meaning i a).mpr preimage⟩)
  have into (i a : M) (hi : E i o) (edge : EdgeSpec E g i a) : E a x ∧ EdgeSpec E f a i := by
    obtain ⟨b, ⟨hb, hbX, forward⟩, _⟩ := selected i hi
    obtain ⟨_, _, single⟩ := graph.2 i hi
    have equal := (single b hb).trans (single a edge).symm
    exact equal ▸ ⟨hbX, (meaning i b).mp forward⟩
  refine ⟨g, (realize_injection E ![g, o, x] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · exact (realize_mapsTo E ![g, o, x] 0 1 2).mpr
      ⟨(realize_functionOn E ![g, o] 0 1).mpr graph, fun i a hi he => (into i a hi he).1⟩
  · intro i j a hi hj hI hJ
    obtain ⟨ha, hFi⟩ := into i a hi hI
    have hFj := (into j a hj hJ).2
    have mapF := (realize_mapsTo E ![f, x, o] 0 1 2).mp onto.1
    obtain ⟨_, _, single⟩ := ((realize_functionOn E ![f, x] 0 1).mp mapF.1).2 a ha
    exact (single i hFi).trans (single j hFj).symm

private def inverseWithDefault : Formula 4 :=
  (edge 0 3 2).disj ((Formula.equal 3 1).conj (.all (edge 0 4 2).neg))

private theorem realize_inverseWithDefault (f defaultValue x y : M) :
    Realize E (Fin.snoc (Fin.snoc ![f, defaultValue] x) y) inverseWithDefault ↔
      EdgeSpec E f y x ∨ (y = defaultValue ∧ ∀ z, ¬ EdgeSpec E f z x) := by
  simp [inverseWithDefault, Realize, realize_edge]

/-- Invert an injection on its image and use one fixed element elsewhere. -/
theorem surjects_of_injects_into (model : Models E ZF) {o x : M}
    (inhabited : ∃ d, E d o) (injects : Injects E o x) : Surjects E x o := by
  classical
  obtain ⟨d, hd⟩ := inhabited
  obtain ⟨f, hf⟩ := injects
  have inj := (realize_injection E ![f, o, x] 0 1 2).mp hf
  have map := (realize_mapsTo E ![f, o, x] 0 1 2).mp inj.1
  have domain {i a : M} (he : EdgeSpec E f i a) : E i o := edge_mem_domain E map.1 he
  have unique (a : M) (_ : E a x) :
      ∃! t, Realize E (Fin.snoc (Fin.snoc ![f, d] a) t) inverseWithDefault := by
    by_cases hit : ∃ i, EdgeSpec E f i a
    · obtain ⟨i, hI⟩ := hit
      refine ⟨i, (realize_inverseWithDefault E f d a i).mpr (.inl hI), fun j hj => ?_⟩
      rcases (realize_inverseWithDefault E f d a j).mp hj with hJ | ⟨_, missed⟩
      · exact inj.2 j i a (domain hJ) (domain hI) hJ hI
      · exact (missed i hI).elim
    · refine ⟨d, (realize_inverseWithDefault E f d a d).mpr (.inr ⟨rfl, fun i hi => hit ⟨i, hi⟩⟩), fun j hj => ?_⟩
      exact ((realize_inverseWithDefault E f d a j).mp hj).elim
        (fun h => (hit ⟨j, h⟩).elim) And.left
  obtain ⟨g, graph, edges⟩ := exists_functionGraph E model inverseWithDefault ![f, d] x unique
  have property (a i : M) :
      EdgeSpec E g a i ↔ E a x ∧ (EdgeSpec E f i a ∨ (i = d ∧ ∀ z, ¬ EdgeSpec E f z a)) :=
    ((realize_edge E ![g, a, i] 0 1 2).symm.trans (edges a i)).trans
      (and_congr_right fun _ => realize_inverseWithDefault E f d a i)
  refine ⟨g, (realize_surjection E ![g, x, o] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · exact (realize_mapsTo E ![g, x, o] 0 1 2).mpr
      ⟨graph, fun a i _ h => ((property a i).mp h).2.elim domain (fun eq => eq.1.symm ▸ hd)⟩
  · intro i hi
    obtain ⟨a, he, _⟩ := ((realize_functionOn E ![f, o] 0 1).mp map.1).2 i hi
    have ha := map.2 i a hi he
    exact ⟨a, ha, (property a i).mpr ⟨ha, .inl he⟩⟩

private theorem hartogs_inhabited (model : Models E ZF) {x h : M}
    (spec : ∀ o, E o h ↔ Realize E ![o] (ordinal 0) ∧ Injects E o x) : ∃ o, E o h := by
  obtain ⟨zero, hz⟩ := model emptySet IsZFAxiom.emptySet
  have empty := (realize_empty E _ 0).mp hz
  have zeroOrd : Realize E ![zero] (ordinal 0) := ordinal_of_transitive_linear E model
    ((realize_transitiveSet E ![zero] 0).mpr fun y _ hy => (empty y hy).elim)
    ((realize_membershipLinear E ![zero] 0).mpr ⟨fun y hy => (empty y hy).elim,
      fun y _ _ hy => (empty y hy).elim, fun y _ hy => (empty y hy).elim⟩)
  obtain ⟨f, injective, _⟩ := exists_empty_bijection E model empty empty
  exact ⟨zero, (spec zero).mpr ⟨zeroOrd, f,
    injection_of_codomain_subset E injective fun y hy => (empty y hy).elim⟩⟩

private def positiveObstruction : Formula 2 :=
  (nonempty 1).conj (Formula.ex (surjection 2 0 1)).neg

private theorem realize_positiveObstruction (x o : M) :
    Realize E (Fin.snoc ![x] o) positiveObstruction ↔ (∃ y, E y o) ∧ ¬ Surjects E x o := by
  simp only [positiveObstruction, Realize, realize_nonempty, Surjects]
  exact and_congr_right fun _ => not_congr (exists_congr fun f =>
    (realize_surjection E _ 2 0 1).trans (realize_surjection E ![f, x, o] 0 1 2).symm)

/-- There is a unique least nonzero ordinal which is no surjective image of the set. -/
theorem existsUnique_lindenbaum (model : Models E ZF) (x : M) :
    ∃! h, Realize E ![h] (ordinal 0) ∧ (∃ y, E y h) ∧ ¬ Surjects E x h ∧
      ∀ o, E o h → (∃ y, E y o) → Surjects E x o := by
  classical
  obtain ⟨p, hp⟩ := exists_powerSet E model x
  obtain ⟨bound, ⟨ord, spec⟩, _⟩ := existsUnique_hartogs E model p
  have blocked : ¬ Surjects E x bound :=
    fun s => mem_irrefl E model bound ((spec bound).mpr ⟨ord, injects_into_powerset_of_surjects E model hp s⟩)
  have witness := (realize_positiveObstruction E x bound).mpr ⟨hartogs_inhabited E model spec, blocked⟩
  obtain ⟨h, ⟨ho, hoP, least⟩, unique⟩ :=
    existsUnique_leastOrdinal E model positiveObstruction ![x] ⟨bound, ord, witness⟩
  obtain ⟨inhabited, noSurj⟩ := (realize_positiveObstruction E x h).mp hoP
  refine ⟨h, ⟨ho, inhabited, noSurj, ?_⟩, ?_⟩
  · intro o inH hPos
    by_contra none
    exact least o (ordinal_of_mem E model (a := h) ho inH)
      ((realize_positiveObstruction E x o).mpr ⟨hPos, none⟩) inH
  · rintro k ⟨ko, kPos, kNo, kSmaller⟩
    refine unique k ⟨ko, (realize_positiveObstruction E x k).mpr ⟨kPos, kNo⟩, ?_⟩
    intro o _ obstruction before
    obtain ⟨oPos, oNo⟩ := (realize_positiveObstruction E x o).mp obstruction
    exact oNo (kSmaller o before oPos)

/-- Under ordinal-indexed choice the least positive surjective obstruction
is exactly the Hartogs ordinal. -/
theorem hartogs_is_lindenbaum_of_ordinalChoice (model : Models E ZF)
    (choice : Realize E Fin.elim0 ACwo) {x h : M}
    (hOrd : Realize E ![h] (ordinal 0))
    (spec : ∀ o, E o h ↔ Realize E ![o] (ordinal 0) ∧ Injects E o x) :
    (∃ y, E y h) ∧ ¬ Surjects E x h ∧ ∀ o, E o h → (∃ y, E y o) → Surjects E x o := by
  refine ⟨hartogs_inhabited E model spec, ?_, fun o ho hPos =>
    surjects_of_injects_into E model hPos ((spec o).mp ho).2⟩
  intro surj
  exact mem_irrefl E model h ((spec h).mpr ⟨hOrd, injects_of_ordinal_surjection E model choice hOrd surj⟩)

end OAI.PartitionConsistency.InternalLindenbaum
