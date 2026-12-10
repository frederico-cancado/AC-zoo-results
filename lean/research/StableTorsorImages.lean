import CoherentTorsorGraph

/-!
# Stable images of finite torsor diagrams

This formalizes the stable-image reduction in the proof of the fixed-group
coset correspondence in Frederico Cançado's algebraic-closures supplement.
The finite lists needed at individual stages are proved to exist from finite
graph encodings. The reductions require excluded middle as an explicit
hypothesis and do not choose enumerations or upper bounds across stages.
-/

namespace ACZoo.FiniteTorsors

universe u v

/-- An inverse diagram of finite types with bonding maps of arbitrary image. -/
structure FiniteDiagram {I : Type u} (ord : DirectedOrder I) where
  obj : I → Type v
  finite (i : I) : FinitelyGraphEncoded (obj i)
  restrict {i j : I} : ord.le i j → obj j → obj i
  restrict_refl (i : I) (x : obj i) : restrict (ord.refl i) x = x
  restrict_trans {i j k : I} (hij : ord.le i j) (hjk : ord.le j k) (x : obj k) :
    restrict hij (restrict hjk x) = restrict (ord.trans hij hjk) x

namespace FiniteDiagram

variable {I : Type u} {ord : DirectedOrder I} (D : FiniteDiagram.{u,v} ord)

def InImage {i j : I} (h : ord.le i j) (x : D.obj i) : Prop :=
  ∃ y, D.restrict h y = x

def Stable (i : I) (x : D.obj i) : Prop :=
  ∀ j (h : ord.le i j), D.InImage h x

private theorem image_shrinks {i j k : I} (hij : ord.le i j) (hjk : ord.le j k)
    {x : D.obj i} (hx : D.InImage (ord.trans hij hjk) x) : D.InImage hij x := by
  obtain ⟨y, hy⟩ := hx
  exact ⟨D.restrict hjk y, (D.restrict_trans hij hjk y).trans hy⟩

/-- Restriction preserves stability even without surjectivity at the original stages. -/
theorem restrict_stable {i j : I} (hij : ord.le i j) {y : D.obj j} (hy : D.Stable j y) :
    D.Stable i (D.restrict hij y) := by
  intro k hik
  obtain ⟨l, hjl, hkl⟩ := ord.upper j k
  obtain ⟨z, hz⟩ := hy l hjl
  exact ⟨D.restrict hkl z, (D.restrict_trans hik hkl z).trans
    ((D.restrict_trans hij hjl z).symm.trans (congrArg (D.restrict hij) hz))⟩

private theorem exists_image_stable_on_codes (em : ∀ p : Prop, p ∨ ¬ p)
    {i : I} {n : Nat} (code : D.obj i → Fin n → Prop)
    (inj : ∀ {x y k}, code x k → code y k → x = y) (codes : List (Fin n)) :
    ∃ j, ∃ h : ord.le i j,
      ∀ x k, k ∈ codes → code x k → D.InImage h x → D.Stable i x := by
  induction codes with
  | nil =>
      exact ⟨i, ord.refl i, fun _ _ h => False.elim (List.not_mem_nil h)⟩
  | cons k tail ih =>
      obtain ⟨j, hij, tailStable⟩ := ih
      rcases em (∃ x l, ∃ hil : ord.le i l, code x k ∧ ¬ D.InImage hil x) with hit | noHit
      · obtain ⟨x, l, hil, codeX, absent⟩ := hit
        obtain ⟨m, hjm, hlm⟩ := ord.upper j l
        refine ⟨m, ord.trans hij hjm, fun y c hc codeY imageY => ?_⟩
        rcases List.mem_cons.mp hc with rfl | ht
        · have eq := inj codeX codeY
          exact False.elim (absent (eq.symm ▸ D.image_shrinks hil hlm imageY))
        · exact tailStable y c ht codeY (D.image_shrinks hij hjm imageY)
      · refine ⟨j, hij, fun y c hc codeY imageY => ?_⟩
        rcases List.mem_cons.mp hc with rfl | ht
        · intro l hil
          exact (em (D.InImage hil y)).elim id (fun absent => (noHit ⟨y, l, hil, codeY, absent⟩).elim)
        · exact tailStable y c ht codeY imageY

/-- Each stable image is attained by some individual later stage. -/
theorem exists_stable_image_stage (em : ∀ p : Prop, p ∨ ¬ p) (i : I) :
    ∃ j, ∃ h : ord.le i j, ∀ x, D.InImage h x ↔ D.Stable i x := by
  obtain ⟨n, code, total, _, inj⟩ := D.finite i
  obtain ⟨j, h, completion⟩ := D.exists_image_stable_on_codes em code inj (List.finRange n)
  refine ⟨j, h, fun x => ⟨?_, fun hx => hx j h⟩⟩
  intro image
  obtain ⟨k, tag⟩ := total x
  exact completion x k (List.mem_finRange k) tag image

theorem stable_nonempty (em : ∀ p : Prop, p ∨ ¬ p) (inhabited : ∀ i, Nonempty (D.obj i))
    (i : I) : Nonempty {x : D.obj i // D.Stable i x} := by
  obtain ⟨j, h, attained⟩ := D.exists_stable_image_stage em i
  obtain ⟨y⟩ := inhabited j
  exact ⟨⟨D.restrict h y, (attained _).mp ⟨y, rfl⟩⟩⟩

/-- The bonding maps become surjective on the stable subtypes. -/
theorem stable_restrict_surjective (em : ∀ p : Prop, p ∨ ¬ p) {i j : I} (h : ord.le i j) :
    Function.Surjective (fun y : {y : D.obj j // D.Stable j y} =>
      (⟨D.restrict h y.val, D.restrict_stable h y.property⟩ : {x : D.obj i // D.Stable i x})) := by
  intro x
  obtain ⟨k, hjk, attained⟩ := D.exists_stable_image_stage em j
  obtain ⟨z, hz⟩ := x.property k (ord.trans h hjk)
  refine ⟨⟨D.restrict hjk z, (attained _).mp ⟨z, rfl⟩⟩, Subtype.ext ?_⟩
  exact (D.restrict_trans h hjk z).trans hz

end FiniteDiagram

/-- A diagram of finite regular actions, retaining arbitrary equivariant bonding maps. -/
structure FiniteTorsorDiagram {I : Type u} (ord : DirectedOrder I) where
  groups : FiniteDiagram.{u,v} ord
  points : FiniteDiagram.{u,v} ord
  group (i : I) : GroupData (groups.obj i)
  group_one {i j : I} (h : ord.le i j) :
    groups.restrict h (group j).one = (group i).one
  group_mul {i j : I} (h : ord.le i j) (x y : groups.obj j) :
    groups.restrict h ((group j).mul x y) = (group i).mul (groups.restrict h x) (groups.restrict h y)
  inhabited (i : I) : Nonempty (points.obj i)
  action (i : I) : RegularAction (group i) (points.obj i)
  equivariant {i j : I} (h : ord.le i j) (g : groups.obj j) (x : points.obj j) :
    points.restrict h ((action j).act g x) = (action i).act (groups.restrict h g) (points.restrict h x)

namespace FiniteTorsorDiagram

variable {I : Type u} {ord : DirectedOrder I} (D : FiniteTorsorDiagram.{u,v} ord)

private def bond {i j : I} (h : ord.le i j) : Hom (D.group j) (D.group i) where
  map := D.groups.restrict h
  map_one := D.group_one h
  map_mul := D.group_mul h

def stableGroup (i : I) : GroupData {g : D.groups.obj i // D.groups.Stable i g} where
  one := ⟨(D.group i).one, fun j h => ⟨(D.group j).one, D.group_one h⟩⟩
  mul x y := ⟨(D.group i).mul x.val y.val, fun j h => by
    obtain ⟨a, ha⟩ := x.property j h
    obtain ⟨b, hb⟩ := y.property j h
    exact ⟨(D.group j).mul a b, (D.group_mul h a b).trans (by rw [ha, hb])⟩⟩
  inv x := ⟨(D.group i).inv x.val, fun j h => by
    obtain ⟨a, ha⟩ := x.property j h
    exact ⟨(D.group j).inv a, ((D.bond h).map_inv a).trans (congrArg (D.group i).inv ha)⟩⟩
  mul_assoc x y z := Subtype.ext ((D.group i).mul_assoc x.val y.val z.val)
  one_mul x := Subtype.ext ((D.group i).one_mul x.val)
  mul_one x := Subtype.ext ((D.group i).mul_one x.val)
  inv_mul x := Subtype.ext ((D.group i).inv_mul x.val)
  mul_inv x := Subtype.ext ((D.group i).mul_inv x.val)

private def stableAct (i : I) (g : {g : D.groups.obj i // D.groups.Stable i g})
    (x : {x : D.points.obj i // D.points.Stable i x}) :
    {x : D.points.obj i // D.points.Stable i x} :=
  ⟨(D.action i).act g.val x.val, fun j h => by
    obtain ⟨a, ha⟩ := g.property j h
    obtain ⟨y, hy⟩ := x.property j h
    exact ⟨(D.action j).act a y, (D.equivariant h a y).trans
      (by rw [ha, hy])⟩⟩

/-- The stable acting group acts regularly on the stable point set. -/
def stableAction (i : I) : RegularAction (D.stableGroup i) {x : D.points.obj i // D.points.Stable i x} where
  act := D.stableAct i
  one_act x := Subtype.ext ((D.action i).one_act x.val)
  mul_act g h x := Subtype.ext ((D.action i).mul_act g.val h.val x.val)
  transitive x y := by
    obtain ⟨g, hg⟩ := (D.action i).transitive x.val y.val
    have stable : D.groups.Stable i g := by
      intro j h
      obtain ⟨a, ha⟩ := x.property j h
      obtain ⟨b, hb⟩ := y.property j h
      obtain ⟨t, ht⟩ := (D.action j).transitive a b
      apply Exists.intro t
      apply (D.action i).free x.val
      calc
        (D.action i).act (D.groups.restrict h t) x.val =
            (D.action i).act (D.groups.restrict h t) (D.points.restrict h a) :=
          congrArg ((D.action i).act (D.groups.restrict h t)) ha.symm
        _ = D.points.restrict h ((D.action j).act t a) := (D.equivariant h t a).symm
        _ = y.val := (congrArg (D.points.restrict h) ht).trans hb
        _ = (D.action i).act g x.val := hg.symm
    exact ⟨⟨g, stable⟩, Subtype.ext hg⟩
  free x {g h} eq := Subtype.ext ((D.action i).free x.val (congrArg Subtype.val eq))

/-- Take stable images to obtain a torsor system with surjective group
and point bonding maps on the original directed order. -/
def stabilize (em : ∀ p : Prop, p ∨ ¬ p) : TorsorSystem.{u,v} ord FinitelyGraphEncoded where
  carrier i := {g : D.groups.obj i // D.groups.Stable i g}
  group := D.stableGroup
  finite i := (D.groups.finite i).subtype
  bond {i j} h :=
    { map := fun x => ⟨D.groups.restrict h x.val, D.groups.restrict_stable h x.property⟩
      map_one := Subtype.ext (D.group_one h)
      map_mul := fun x y => Subtype.ext (D.group_mul h x.val y.val) }
  bond_refl i x := Subtype.ext (D.groups.restrict_refl i x.val)
  bond_trans hij hjk x := Subtype.ext (D.groups.restrict_trans hij hjk x.val)
  surjective h := D.groups.stable_restrict_surjective em h
  points i := {x : D.points.obj i // D.points.Stable i x}
  finitePoints i := (D.points.finite i).subtype
  inhabitedPoints i := D.points.stable_nonempty em D.inhabited i
  action := D.stableAction
  restrict h x := ⟨D.points.restrict h x.val, D.points.restrict_stable h x.property⟩
  restrict_refl i x := Subtype.ext (D.points.restrict_refl i x.val)
  restrict_trans hij hjk x := Subtype.ext (D.points.restrict_trans hij hjk x.val)
  restrict_surjective h := D.points.stable_restrict_surjective em h
  equivariant {i j} h g x := by
    apply Subtype.ext
    change D.points.restrict h ((D.action j).act g.val x.val) =
      (D.action i).act (D.groups.restrict h g.val) (D.points.restrict h x.val)
    exact D.equivariant h g.val x.val

/-- A coherent graph on the stable system supplies coherent points in the original
diagram. This is the compactness step after taking the stable images. -/
theorem pointGraph_of_stabilizedGraph (em : ∀ p : Prop, p ∨ ¬ p)
    (point : (D.stabilize em).HasPointGraph) :
    ∃ r : (i : I) → D.points.obj i → Prop,
      (∀ i, ∃ x, r i x ∧ ∀ y, r i y → y = x) ∧
      (∀ ⦃i j⦄ (h : ord.le i j) x, r j x → r i (D.points.restrict h x)) := by
  let S := D.stabilize em
  obtain ⟨graph, total, coherent⟩ := point
  refine ⟨fun i x => ∃ y : S.points i, graph i y ∧ y.val = x, ?_, ?_⟩
  · intro i
    obtain ⟨x, hx, only⟩ := total i
    refine ⟨x.val, ⟨x, hx, rfl⟩, ?_⟩
    rintro y ⟨y', hy', hy⟩
    exact hy.symm.trans (congrArg Subtype.val (only y' hy'))
  · rintro i j h _ ⟨x, hx, rfl⟩
    exact ⟨S.restrict h x, coherent h x hx, rfl⟩

theorem pointGraph_of_graphCompactness (em : ∀ p : Prop, p ∨ ¬ p)
    (compact : TorsorSystem.GraphTorsorCompactness.{u,v}) :
    ∃ r : (i : I) → D.points.obj i → Prop,
      (∀ i, ∃ x, r i x ∧ ∀ y, r i y → y = x) ∧
      (∀ ⦃i j⦄ (h : ord.le i j) x, r j x → r i (D.points.restrict h x)) :=
  D.pointGraph_of_stabilizedGraph em (compact I ord (D.stabilize em))

/-- Glue coherent local solutions into a total assignment. The hypotheses
give the variables visible at each stage and how restriction reads their
values. Every stage has a local solution matching the assignment. -/
theorem assignmentGraph_of_stabilizedGraph {V : Type u} (Value : V → Type v)
    (em : ∀ p : Prop, p ∨ ¬ p) (point : (D.stabilize em).HasPointGraph)
    (visible : I → V → Prop) (covers : ∀ v, ∃ i, visible i v)
    (upward : ∀ ⦃i j⦄, ord.le i j → ∀ v, visible i v → visible j v)
    (read : ∀ i v, visible i v → D.points.obj i → Value v)
    (readsRestriction : ∀ ⦃i j⦄ (h : ord.le i j) v (seen : visible i v) x,
      read i v seen (D.points.restrict h x) = read j v (upward h v seen) x) :
    ∃ assign : (v : V) → Value v → Prop,
      (∀ v, ∃ x, assign v x ∧ ∀ y, assign v y → y = x) ∧
      ∀ i, ∃ localSolution, ∀ v (seen : visible i v), assign v (read i v seen localSolution) := by
  obtain ⟨localGraph, total, coherent⟩ := D.pointGraph_of_stabilizedGraph em point
  let assign (v : V) (x : Value v) :=
    ∃ (i : I) (seen : visible i v) (stage : D.points.obj i),
      localGraph i stage ∧ read i v seen stage = x
  refine ⟨assign, ?_, ?_⟩
  · intro v
    obtain ⟨i, vi⟩ := covers v
    obtain ⟨a, ha, uniqueI⟩ := total i
    refine ⟨read i v vi a, ⟨i, vi, a, ha, rfl⟩, ?_⟩
    rintro y ⟨j, vj, b, hb, rfl⟩
    obtain ⟨k, ik, jk⟩ := ord.upper i j
    obtain ⟨c, hc, _⟩ := total k
    obtain ⟨z, _, uniqueJ⟩ := total j
    have restrictI := uniqueI _ (coherent ik c hc)
    have restrictJ := (uniqueJ _ (coherent jk c hc)).trans (uniqueJ b hb).symm
    calc
      read j v vj b = read j v vj (D.points.restrict jk c) := congrArg (read j v vj) restrictJ.symm
      _ = read k v (upward jk v vj) c := readsRestriction jk v vj c
      _ = read k v (upward ik v vi) c := rfl
      _ = read i v vi (D.points.restrict ik c) := (readsRestriction ik v vi c).symm
      _ = read i v vi a := congrArg (read i v vi) restrictI
  · intro i
    obtain ⟨a, ha, _⟩ := total i
    exact ⟨a, fun v seen => ⟨i, seen, a, ha, rfl⟩⟩

theorem assignmentGraph_of_graphCompactness {V : Type u} (Value : V → Type v)
    (em : ∀ p : Prop, p ∨ ¬ p) (compact : TorsorSystem.GraphTorsorCompactness.{u,v})
    (visible : I → V → Prop) (covers : ∀ v, ∃ i, visible i v)
    (upward : ∀ ⦃i j⦄, ord.le i j → ∀ v, visible i v → visible j v)
    (read : ∀ i v, visible i v → D.points.obj i → Value v)
    (readsRestriction : ∀ ⦃i j⦄ (h : ord.le i j) v (seen : visible i v) x,
      read i v seen (D.points.restrict h x) = read j v (upward h v seen) x) :
    ∃ assign : (v : V) → Value v → Prop,
      (∀ v, ∃ x, assign v x ∧ ∀ y, assign v y → y = x) ∧
      ∀ i, ∃ localSolution, ∀ v (seen : visible i v), assign v (read i v seen localSolution) :=
  D.assignmentGraph_of_stabilizedGraph Value em (compact I ord (D.stabilize em))
    visible covers upward read readsRestriction

end FiniteTorsorDiagram
end ACZoo.FiniteTorsors
