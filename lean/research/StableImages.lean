import Lean

namespace StableImages

/- All upper bounds and finite lists are propositional existentials. In
   particular, the input does not choose them simultaneously across indices. -/
structure Directed (I : Type) where
  le : I → I → Prop
  refl : ∀ i, le i i
  trans : ∀ {i j k}, le i j → le j k → le i k
  common : ∀ i j, ∃ k, le i k ∧ le j k

structure System {I : Type} (d : Directed I) where
  Obj : I → Type
  res : ∀ {i j}, d.le i j → Obj j → Obj i
  id : ∀ {i} (x : Obj i), res (d.refl i) x = x
  comp : ∀ {i j k} (ij : d.le i j) (jk : d.le j k) (x : Obj k),
    res ij (res jk x) = res (d.trans ij jk) x

variable {I : Type} {d : Directed I}

def FiniteList (X : Type) := ∃ l : List X, ∀ x, x ∈ l
def FiniteAt (a : System d) : Prop := ∀ i, FiniteList (a.Obj i)
def Onto (a : System d) : Prop := ∀ {i j} (h : d.le i j) (x : a.Obj i), ∃ y, a.res h y = x
def Image (a : System d) {i j} (ij : d.le i j) (x : a.Obj i) : Prop := ∃ y, a.res ij y = x
def Stable (a : System d) (i) (x : a.Obj i) : Prop := ∀ j (ij : d.le i j), Image a ij x
def ExcludedMiddle := ∀ P : Prop, P ∨ ¬ P

private theorem memCons {x a : X} {xs : List X} : x ∈ a::xs ↔ x=a ∨ x∈xs := by
  constructor
  · intro h
    cases h with
    | head => exact Or.inl rfl
    | tail _ k => exact Or.inr k
  · intro h
    rcases h with e | t
    · cases e
      exact .head _
    · exact .tail _ t

theorem imageShrinks (a : System d) (ij : d.le i j) (jk : d.le j k) {x : a.Obj i}
    (hx : Image a (d.trans ij jk) x) : Image a ij x := by
  obtain ⟨z, hz⟩ := hx
  exact ⟨a.res jk z, (a.comp ij jk z).trans hz⟩

private theorem absentSomewhere (em : ExcludedMiddle) (a : System d)
    {x : a.Obj i} (bad : ¬ Stable a i x) :
    ∃ j, ∃ ij : d.le i j, ¬ Image a ij x := by
  rcases em (∃ j, ∃ ij : d.le i j, ¬ Image a ij x) with yes | no
  · exact yes
  · apply False.elim
    apply bad
    intro j ij
    exact (em (Image a ij x)).elim (fun h => h) (fun h => False.elim (no ⟨j, ij, h⟩))

/- Eliminate all unstable elements of a given finite list at a single upper
   stage. This supplies a direct proof without a minimum-cardinality choice. -/
private theorem avoidList (em : ExcludedMiddle) (a : System d) (i)
    (xs : List (a.Obj i)) :
    ∃ j, ∃ ij : d.le i j, ∀ x, x ∈ xs → Image a ij x → Stable a i x := by
  induction xs with
  | nil => exact ⟨i, d.refl i, fun _ mem => by cases mem⟩
  | cons x xs ih =>
    obtain ⟨j, ij, hj⟩ := ih
    rcases em (Stable a i x) with good | bad
    · refine ⟨j, ij, ?_⟩
      intro y mem hy
      rcases memCons.mp mem with e | rest
      · exact e ▸ good
      · exact hj y rest hy
    · obtain ⟨k, ik, hk⟩ := absentSomewhere em a bad
      obtain ⟨l, jl, kl⟩ := d.common j k
      refine ⟨l, d.trans ij jl, ?_⟩
      intro y mem hy
      rcases memCons.mp mem with e | rest
      · cases e
        exact False.elim (hk (imageShrinks a ik kl hy))
      · exact hj y rest (imageShrinks a ij jl hy)

theorem attained (em : ExcludedMiddle) (a : System d) (i) (fin : FiniteList (a.Obj i)) :
    ∃ j, ∃ ij : d.le i j, ∀ x, Image a ij x ↔ Stable a i x := by
  obtain ⟨xs, full⟩ := fin
  obtain ⟨j, ij, rule⟩ := avoidList em a i xs
  exact ⟨j, ij, fun x => ⟨rule x (full x), fun s => s j ij⟩⟩

theorem mapStable (a : System d) (ij : d.le i j) {x : a.Obj j} (hx : Stable a j x) :
    Stable a i (a.res ij x) := by
  intro k ik
  obtain ⟨l, jl, kl⟩ := d.common j k
  obtain ⟨z, e⟩ := hx l jl
  exact ⟨a.res kl z, (a.comp ik kl z).trans
    ((a.comp ij jl z).symm.trans (congrArg (a.res ij) e))⟩

def stabilized (a : System d) : System d where
  Obj i := {x : a.Obj i // Stable a i x}
  res h x := ⟨a.res h x.val, mapStable a h x.property⟩
  id x := Subtype.ext (a.id x.val)
  comp ij jk x := Subtype.ext (a.comp ij jk x.val)

theorem stableSurjective (em : ExcludedMiddle) (a : System d) (fin : FiniteAt a) :
    Onto (stabilized a) := by
  intro i j ij x
  obtain ⟨k, jk, h⟩ := attained em a j (fin j)
  obtain ⟨z, e⟩ := x.property k (d.trans ij jk)
  exact ⟨⟨a.res jk z, (h _).mp ⟨z, rfl⟩⟩, Subtype.ext ((a.comp ij jk z).trans e)⟩

theorem stableNonempty (em : ExcludedMiddle) (a : System d) (fin : FiniteAt a)
    (inh : ∀ i, Nonempty (a.Obj i)) (i) : Nonempty ((stabilized a).Obj i) := by
  obtain ⟨j, ij, h⟩ := attained em a i (fin i)
  obtain ⟨y⟩ := inh j
  exact ⟨⟨a.res ij y, (h _).mp ⟨y, rfl⟩⟩⟩

private theorem coverSubtype (em : ExcludedMiddle) (p : X → Prop) (xs : List X) :
    ∃ ys : List (Subtype p), ∀ y : Subtype p, y.val ∈ xs → y ∈ ys := by
  induction xs with
  | nil => exact ⟨[], fun _ h => by cases h⟩
  | cons x xs ih =>
    obtain ⟨ys, rest⟩ := ih
    rcases em (p x) with yes | no
    · refine ⟨⟨x, yes⟩ :: ys, ?_⟩
      intro y hy
      rcases memCons.mp hy with e | h
      · exact memCons.mpr (.inl (Subtype.ext e))
      · exact memCons.mpr (.inr (rest y h))
    · refine ⟨ys, ?_⟩
      intro y hy
      rcases memCons.mp hy with e | h
      · exact False.elim (no (e ▸ y.property))
      · exact rest y h

theorem stableFinite (em : ExcludedMiddle) (a : System d) (fin : FiniteAt a) :
    FiniteAt (stabilized a) := by
  intro i
  obtain ⟨xs, full⟩ := fin i
  obtain ⟨ys, sub⟩ := coverSubtype em (Stable a i) xs
  exact ⟨ys, fun y => sub y (full y.val)⟩

#print axioms attained
#print axioms stableSurjective
#print axioms stableNonempty
#print axioms stableFinite

end StableImages

namespace StableImages

variable {I : Type} {d : Directed I}

structure GroupOn (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  leftOne : ∀ x, mul one x = x
  rightOne : ∀ x, mul x one = x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  leftInv : ∀ x, mul (inv x) x = one
  rightInv : ∀ x, mul x (inv x) = one

/- No surjectivity assumption on any restriction. Transporters exist as
   propositions, with no family of basepoints or transporters supplied. -/
structure TorsorDiagram (g x : System d) where
  group : ∀ i, GroupOn (g.Obj i)
  act : ∀ {i}, g.Obj i → x.Obj i → x.Obj i
  nonempty : ∀ i, Nonempty (x.Obj i)
  unitAct : ∀ {i} (v : x.Obj i), act (group i).one v = v
  mulAct : ∀ {i} (a b : g.Obj i) (v : x.Obj i), act ((group i).mul a b) v = act a (act b v)
  free : ∀ {i} (a b : g.Obj i) (v : x.Obj i), act a v = act b v → a = b
  transitive : ∀ {i} (v w : x.Obj i), ∃ a : g.Obj i, act a v = w
  resOne : ∀ {i j} (h : d.le i j), g.res h (group j).one = (group i).one
  resMul : ∀ {i j} (h : d.le i j) (a b : g.Obj j),
    g.res h ((group j).mul a b) = (group i).mul (g.res h a) (g.res h b)
  resInv : ∀ {i j} (h : d.le i j) (a : g.Obj j),
    g.res h ((group j).inv a) = (group i).inv (g.res h a)
  equiv : ∀ {i j} (h : d.le i j) (a : g.Obj j) (v : x.Obj j),
    x.res h (act a v) = act (g.res h a) (x.res h v)

variable {g x : System d}

theorem oneStable (t : TorsorDiagram g x) (i) : Stable g i (t.group i).one := by
  intro j h
  exact ⟨(t.group j).one, t.resOne h⟩

theorem mulStable (t : TorsorDiagram g x) {a b : g.Obj i} (ha : Stable g i a)
    (hb : Stable g i b) : Stable g i ((t.group i).mul a b) := by
  intro j h
  obtain ⟨u, eu⟩ := ha j h
  obtain ⟨v, ev⟩ := hb j h
  exact ⟨(t.group j).mul u v, eu ▸ ev ▸ t.resMul h u v⟩

theorem invStable (t : TorsorDiagram g x) {a : g.Obj i} (ha : Stable g i a) :
    Stable g i ((t.group i).inv a) := by
  intro j h
  obtain ⟨b, eb⟩ := ha j h
  exact ⟨(t.group j).inv b, eb ▸ t.resInv h b⟩

theorem actStable (t : TorsorDiagram g x) {a : g.Obj i} {v : x.Obj i}
    (ha : Stable g i a) (hv : Stable x i v) : Stable x i (t.act a v) := by
  intro j h
  obtain ⟨b, eb⟩ := ha j h
  obtain ⟨w, ew⟩ := hv j h
  exact ⟨t.act b w, eb ▸ ew ▸ t.equiv h b w⟩

def stableGroup (t : TorsorDiagram g x) (i) : GroupOn ((stabilized g).Obj i) where
  one := ⟨(t.group i).one, oneStable t i⟩
  mul a b := ⟨(t.group i).mul a.val b.val, mulStable t a.property b.property⟩
  inv a := ⟨(t.group i).inv a.val, invStable t a.property⟩
  leftOne a := Subtype.ext ((t.group i).leftOne a.val)
  rightOne a := Subtype.ext ((t.group i).rightOne a.val)
  assoc a b c := Subtype.ext ((t.group i).assoc a.val b.val c.val)
  leftInv a := Subtype.ext ((t.group i).leftInv a.val)
  rightInv a := Subtype.ext ((t.group i).rightInv a.val)

def stableAction (t : TorsorDiagram g x) {i} (a : (stabilized g).Obj i)
    (v : (stabilized x).Obj i) : (stabilized x).Obj i :=
  ⟨t.act a.val v.val, actStable t a.property v.property⟩

theorem stableTransitive (em : ExcludedMiddle) (t : TorsorDiagram g x) (fg : FiniteAt g)
    (i) (v w : (stabilized x).Obj i) :
    ∃ a : (stabilized g).Obj i, stableAction t a v = w := by
  obtain ⟨j, ij, hj⟩ := attained em g i (fg i)
  obtain ⟨y, ey⟩ := v.property j ij
  obtain ⟨z, ez⟩ := w.property j ij
  obtain ⟨b, eb⟩ := t.transitive y z
  refine ⟨⟨g.res ij b, (hj _).mp ⟨b, rfl⟩⟩, Subtype.ext ?_⟩
  change t.act (g.res ij b) v.val = w.val
  calc
    _ = t.act (g.res ij b) (x.res ij y) := congrArg (t.act (g.res ij b)) ey.symm
    _ = x.res ij (t.act b y) := (t.equiv ij b y).symm
    _ = x.res ij z := congrArg (x.res ij) eb
    _ = _ := ez

def stableTorsor (em : ExcludedMiddle) (t : TorsorDiagram g x) (fg : FiniteAt g)
    (fx : FiniteAt x) : TorsorDiagram (stabilized g) (stabilized x) where
  group := stableGroup t
  act := stableAction t
  nonempty := stableNonempty em x fx t.nonempty
  unitAct v := Subtype.ext (t.unitAct v.val)
  mulAct a b v := Subtype.ext (t.mulAct a.val b.val v.val)
  free a b v h := Subtype.ext (t.free a.val b.val v.val (congrArg Subtype.val h))
  transitive := fun {i} => stableTransitive em t fg i
  resOne h := Subtype.ext (t.resOne h)
  resMul h a b := Subtype.ext (t.resMul h a.val b.val)
  resInv h a := Subtype.ext (t.resInv h a.val)
  equiv h a v := Subtype.ext (t.equiv h a.val v.val)

def SectionOf (x : System d) : Prop :=
  ∃ f : ∀ i, x.Obj i, ∀ {i j} (h : d.le i j), x.res h (f j) = f i

/- The gluing hypothesis is the external torsor compactness principle restricted
   to diagrams over this directed index. Stabilization does not assume it. -/
def OntoTorsorsGlue (d : Directed I) : Prop :=
  ∀ g x : System d, TorsorDiagram g x → FiniteAt g → FiniteAt x →
    Onto g → Onto x → SectionOf x

theorem sectionIffStable (x : System d) : SectionOf x ↔ SectionOf (stabilized x) := by
  constructor
  · intro sec
    obtain ⟨f, hf⟩ := sec
    have hs (i) : Stable x i (f i) := fun j ij => ⟨f j, hf ij⟩
    exact ⟨fun i => ⟨f i, hs i⟩, fun h => Subtype.ext (hf h)⟩
  · intro sec
    obtain ⟨f, hf⟩ := sec
    exact ⟨fun i => (f i).val, fun h => congrArg Subtype.val (hf h)⟩

theorem glueArbitrary (em : ExcludedMiddle) (glue : OntoTorsorsGlue d)
    (t : TorsorDiagram g x) (fg : FiniteAt g) (fx : FiniteAt x) : SectionOf x :=
  (sectionIffStable x).mpr
    (glue (stabilized g) (stabilized x) (stableTorsor em t fg fx)
      (stableFinite em g fg) (stableFinite em x fx)
      (stableSurjective em g fg) (stableSurjective em x fx))

#print axioms stableGroup
#print axioms stableTransitive
#print axioms stableTorsor
#print axioms sectionIffStable
#print axioms glueArbitrary

end StableImages

namespace StableImages

variable {I A B : Type} {d : Directed I} {g x : System d}

private theorem memMap {l : List A} {a : A} (h : a ∈ l) (f : A → B) :
    f a ∈ l.map f := by
  induction h with
  | head => exact .head _
  | tail _ _ ih => exact .tail _ ih

theorem finitePoints (t : TorsorDiagram g x) (fg : FiniteAt g) : FiniteAt x := by
  intro i
  obtain ⟨v⟩ := t.nonempty i
  obtain ⟨gs, full⟩ := fg i
  refine ⟨gs.map (fun k => t.act k v), ?_⟩
  intro w
  obtain ⟨k, eq⟩ := t.transitive v w
  exact eq ▸ memMap (full k) (fun b => t.act b v)

/- A local bijection is represented by its graph on a stage. Since the output
   is a graph too, even the passage from unique witnesses to a Lean function
   uses no choice axiom. Local algebraic laws, if desired, are separate input. -/
structure LocalBijections (x : System d) (A B : Type) where
  src : I → A → Prop
  dst : I → B → Prop
  coverSrc : ∀ a, ∃ i, src i a
  coverDst : ∀ b, ∃ i, dst i b
  graph : ∀ {i}, x.Obj i → A → B → Prop
  srcOf : ∀ {i} {f : x.Obj i} {a b}, graph f a b → src i a
  dstOf : ∀ {i} {f : x.Obj i} {a b}, graph f a b → dst i b
  total : ∀ {i} (f : x.Obj i) {a}, src i a → ∃ b, graph f a b
  onto : ∀ {i} (f : x.Obj i) {b}, dst i b → ∃ a, graph f a b
  single : ∀ {i} {f : x.Obj i} {a b c}, graph f a b → graph f a c → b = c
  injective : ∀ {i} {f : x.Obj i} {a c b}, graph f a b → graph f c b → a = c
  restrictGraph : ∀ {i j} (ij : d.le i j) (f : x.Obj j) {a b},
    graph (x.res ij f) a b → graph f a b

structure IsBijectionGraph (r : A → B → Prop) : Prop where
  total : ∀ a, ∃ b, r a b
  onto : ∀ b, ∃ a, r a b
  single : ∀ {a b c}, r a b → r a c → b = c
  injective : ∀ {a c b}, r a b → r c b → a = c

theorem glueLocalGraphs (L : LocalBijections x A B) (sec : SectionOf x) :
    ∃ r : A → B → Prop, IsBijectionGraph r ∧
      ∃ f : ∀ i, x.Obj i, (∀ {i j} (h : d.le i j), x.res h (f j) = f i) ∧
        ∀ i a b, L.src i a → (r a b ↔ L.graph (f i) a b) := by
  obtain ⟨f, hf⟩ := sec
  let r := fun a b => ∃ i, L.graph (f i) a b
  have lift {i j a b} (ij : d.le i j) (h : L.graph (f i) a b) : L.graph (f j) a b := by
    apply L.restrictGraph ij (f j)
    rw [hf ij]
    exact h
  have bij : IsBijectionGraph r := {
    total := by
      intro a
      obtain ⟨i, hi⟩ := L.coverSrc a
      obtain ⟨b, hb⟩ := L.total (f i) hi
      exact ⟨b, i, hb⟩
    onto := by
      intro b
      obtain ⟨i, hi⟩ := L.coverDst b
      obtain ⟨a, ha⟩ := L.onto (f i) hi
      exact ⟨a, i, ha⟩
    single := by
      intro a b c h k
      obtain ⟨i, hi⟩ := h
      obtain ⟨j, hj⟩ := k
      obtain ⟨l, il, jl⟩ := d.common i j
      exact L.single (lift il hi) (lift jl hj)
    injective := by
      intro a c b h k
      obtain ⟨i, hi⟩ := h
      obtain ⟨j, hj⟩ := k
      obtain ⟨l, il, jl⟩ := d.common i j
      exact L.injective (lift il hi) (lift jl hj) }
  refine ⟨r, bij, f, hf, ?_⟩
  intro i a b ha
  constructor
  · intro h
    obtain ⟨c, hc⟩ := L.total (f i) ha
    have eq : c = b := bij.single ⟨i, hc⟩ h
    exact eq ▸ hc
  · intro h
    exact ⟨i, h⟩

theorem finiteLocalBijectionsGlue (em : ExcludedMiddle) (glue : OntoTorsorsGlue d)
    (t : TorsorDiagram g x) (fg : FiniteAt g) (L : LocalBijections x A B) :
    ∃ r : A → B → Prop, IsBijectionGraph r ∧
      ∃ f : ∀ i, x.Obj i, (∀ {i j} (h : d.le i j), x.res h (f j) = f i) ∧
        ∀ i a b, L.src i a → (r a b ↔ L.graph (f i) a b) :=
  glueLocalGraphs L (glueArbitrary em glue t fg (finitePoints t fg))

#print axioms finitePoints
#print axioms glueLocalGraphs
#print axioms finiteLocalBijectionsGlue

end StableImages

namespace StableImages

variable {I : Type} {d : Directed I} {g x : System d}

def Commutative (t : TorsorDiagram g x) : Prop :=
  ∀ i (a b : g.Obj i), (t.group i).mul a b = (t.group i).mul b a

theorem stableCommutative (em : ExcludedMiddle) (t : TorsorDiagram g x) (fg : FiniteAt g)
    (fx : FiniteAt x) (comm : Commutative t) : Commutative (stableTorsor em t fg fx) :=
  fun i a b => Subtype.ext (comm i a.val b.val)

def OntoAbelianTorsorsGlue (d : Directed I) : Prop :=
  ∀ (g x : System d) (t : TorsorDiagram g x), Commutative t →
    FiniteAt g → FiniteAt x → Onto g → Onto x → SectionOf x

theorem glueArbitraryAbelian (em : ExcludedMiddle) (glue : OntoAbelianTorsorsGlue d)
    (t : TorsorDiagram g x) (fg : FiniteAt g) (comm : Commutative t) : SectionOf x :=
  (sectionIffStable x).mpr
    (glue (stabilized g) (stabilized x) (stableTorsor em t fg (finitePoints t fg))
      (stableCommutative em t fg (finitePoints t fg) comm)
      (stableFinite em g fg) (stableFinite em x (finitePoints t fg))
      (stableSurjective em g fg) (stableSurjective em x (finitePoints t fg)))

#print axioms glueArbitraryAbelian

end StableImages

namespace StableImages

/- The simultaneous finite-group reduction supplies a single update on states.
   Here its numerical rank is the cardinality of the group minus one. The
   theorem represents the eventual section by a graph, as in ZF Replacement. -/
structure StrictReduction {I : Type} {d : Directed I} (x : System d) (S : Type) where
  update : S → S
  rank : S → I → Nat
  member : (s : S) → (i : I) → x.Obj i → Prop
  inhabited : ∀ s i, ∃ a, member s i a
  nested : ∀ s i a, member (update s) i a → member s i a
  compatible : ∀ s {i j} (ij : d.le i j) a, member s j a → member s i (x.res ij a)
  lower : ∀ s i, rank (update s) i ≤ (rank s i).pred
  zeroUnique : ∀ s i, rank s i = 0 → ∀ a b, member s i a → member s i b → a = b

namespace StrictReduction
variable {I S : Type} {d : Directed I} {x : System d} (r : StrictReduction x S)

def stage (s : S) (n : Nat) : S :=
  Nat.rec s (fun _ prev => r.update prev) n

theorem stageRank (s : S) (i : I) (n : Nat) :
    r.rank (r.stage s n) i ≤ r.rank s i - n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n prev =>
    have h := r.lower (r.stage s n) i
    change r.rank (r.update (r.stage s n)) i ≤ r.rank s i - (n+1)
    rw [Nat.sub_succ]
    exact Nat.le_trans h (Nat.pred_le_pred prev)

theorem earlier (s : S) (i : I) (a : x.Obj i) {m n : Nat} (h : m ≤ n) :
    r.member (r.stage s n) i a → r.member (r.stage s m) i a := by
  induction h with
  | refl => exact fun u => u
  | step _ ih =>
    intro u
    exact ih (r.nested _ _ _ u)

def survives (s : S) (i : I) (a : x.Obj i) : Prop :=
  ∀ n, r.member (r.stage s n) i a

theorem uniqueSurvivor (s : S) (i : I) :
    ∃ a, r.survives s i a ∧ ∀ b, r.survives s i b → b = a := by
  let n := r.rank s i
  have hn : r.rank (r.stage s n) i = 0 := by
    have h := r.stageRank s i n
    change r.rank (r.stage s n) i ≤ n - n at h
    rw [Nat.sub_self] at h
    exact Nat.eq_zero_of_le_zero h
  obtain ⟨a,ha⟩ := r.inhabited (r.stage s n) i
  refine ⟨a, ?_, fun b hb => r.zeroUnique _ _ hn b a (hb n) ha⟩
  intro m
  cases Nat.le_total m n with
  | inl h => exact r.earlier s i a h ha
  | inr h =>
    obtain ⟨b,hb⟩ := r.inhabited (r.stage s m) i
    have e := r.zeroUnique _ _ hn b a (r.earlier s i b h hb) ha
    exact e ▸ hb

theorem compatibleSurvivors (s : S) {i j : I} (h : d.le i j) (a : x.Obj j)
    (ha : r.survives s j a) : r.survives s i (x.res h a) :=
  fun n => r.compatible (r.stage s n) h a (ha n)

include r in
theorem coherentGraph (s : S) :
    ∃ g : (i : I) → x.Obj i → Prop,
       (∀ i, ∃ a, g i a ∧ ∀ b, g i b → b = a) ∧
       ∀ {i j} (h : d.le i j) a, g j a → g i (x.res h a) :=
  ⟨r.survives s, r.uniqueSurvivor s, fun h a ha => r.compatibleSurvivors s h a ha⟩

#print axioms stageRank
#print axioms uniqueSurvivor
#print axioms coherentGraph

end StrictReduction
end StableImages
