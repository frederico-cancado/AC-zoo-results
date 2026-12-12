import Init

namespace AffineCharacters

/-- A small additive-abelian-group interface, using Lean core only. -/
class AbGroup (A : Type) extends Add A, OfNat A 0, Neg A where
  assoc (a b c : A) : (a + b) + c = a + (b + c)
  comm (a b : A) : a + b = b + a
  zeroLeft (a : A) : 0 + a = a
  negLeft (a : A) : -a + a = 0

variable {A B G H D X Y : Type}

section Group
variable [AbGroup A]
private theorem zeroRight (a : A) : a + 0 = a :=
  (AbGroup.comm _ _).trans (AbGroup.zeroLeft _)
private theorem negRight (a : A) : a + -a = 0 :=
  (AbGroup.comm _ _).trans (AbGroup.negLeft _)
private theorem undo (a b : A) : (a + b) + -b = a := by
  rw [AbGroup.assoc, negRight, zeroRight]
private theorem redo (a b : A) : (a + -b) + b = a := by
  rw [AbGroup.assoc, AbGroup.negLeft, zeroRight]
private theorem cancel {a b c : A} (h : a + c = b + c) : a = b := by
  have h' := congrArg (fun t => t + -c) h
  simpa only [undo] using h'
private theorem interchange (a b c d : A) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [AbGroup.assoc a b, ← AbGroup.assoc b c d, AbGroup.comm b c,
      AbGroup.assoc c b d, ← AbGroup.assoc a c]
end Group

structure Hom (A B : Type) [AbGroup A] [AbGroup B] where
  val : A → B
  mapAdd (a b : A) : val (a+b) = val a + val b

namespace Hom
variable [AbGroup A] [AbGroup B]
theorem ext {f g : Hom A B} (h : ∀ a, f.val a = g.val a) : f = g := by
  cases f with
  | mk v _ =>
    cases g with
    | mk w _ =>
      have e : v = w := funext h
      cases e
      rfl

theorem mapZero (f : Hom A B) : f.val 0 = 0 := by
  apply cancel (c := f.val 0)
  rw [← f.mapAdd, AbGroup.zeroLeft, AbGroup.zeroLeft]

def plus (f g : Hom A B) : Hom A B where
  val a := f.val a + g.val a
  mapAdd a b := by rw [f.mapAdd, g.mapAdd, interchange]

def trivial : Hom A B where
  val _ := 0
  mapAdd _ _ := (AbGroup.zeroLeft _).symm
end Hom

/-- The difference is intrinsic torsor structure. Nonemptiness is a proposition.
    No origin is part of the torsor data. The conventions are act (delta x o) o = x. -/
structure Torsor (G X : Type) [AbGroup G] where
  nonempty : Nonempty X
  act : G → X → X
  delta : X → X → G
  actZero (x : X) : act 0 x = x
  actAdd (g h : G) (x : X) : act (g+h) x = act g (act h x)
  actDelta (x o : X) : act (delta x o) o = x
  deltaAct (g : G) (x : X) : delta (act g x) x = g

namespace Torsor
variable [AbGroup G] (t : Torsor G X)
theorem deltaSelf (x : X) : t.delta x x = 0 := by
  simpa only [t.actZero] using t.deltaAct 0 x

theorem deltaShift (g : G) (x o : X) : t.delta (t.act g x) o = g + t.delta x o := by
  calc
    t.delta (t.act g x) o = t.delta (t.act g (t.act (t.delta x o) o)) o :=
      congrArg (fun z => t.delta (t.act g z) o) (t.actDelta x o).symm
    _ = t.delta (t.act (g + t.delta x o) o) o := by rw [t.actAdd]
    _ = _ := t.deltaAct _ _
end Torsor

/-- Affine functions with their canonical slope. The raw unbundled
    translation-difference characterization is proved below. -/
structure Aff [AbGroup G] (t : Torsor G X) (D : Type) [AbGroup D] where
  val : X → D
  slope : Hom G D
  shift (g : G) (x : X) : val (t.act g x) = slope.val g + val x

namespace Aff
variable [AbGroup G] [AbGroup D] {t : Torsor G X}

theorem ext {a b : Aff t D} (h : ∀ x, a.val x = b.val x) : a = b := by
  obtain ⟨o⟩ := t.nonempty
  have hs : a.slope = b.slope := by
    apply Hom.ext
    intro g
    apply cancel (c := b.val o)
    rw [← h o, ← a.shift, h (t.act g o), b.shift, h o]
  cases a with
  | mk v s _ =>
    cases b with
    | mk w u _ =>
      have ev : v = w := funext h
      have es : s = u := hs
      cases ev
      cases es
      rfl

theorem raw_iff_affine (f : X → D) :
    (∀ g, ∃ d, ∀ x, f (t.act g x) = d + f x) ↔
    ∃ a : Aff t D, ∀ x, a.val x = f x := by
  constructor
  · intro h
    obtain ⟨o⟩ := t.nonempty
    let slope := fun g => f (t.act g o) + -f o
    have shift (g : G) (x : X) : f (t.act g x) = slope g + f x := by
      obtain ⟨d, hd⟩ := h g
      have hdo : slope g = d := by
        dsimp [slope]
        rw [hd o, undo]
      rw [hdo, hd x]
    have additive (g k : G) : slope (g+k) = slope g + slope k := by
      apply cancel (c := f o)
      calc
        slope (g+k) + f o = f (t.act (g+k) o) := (shift _ _).symm
        _ = f (t.act g (t.act k o)) := congrArg f (t.actAdd _ _ _)
        _ = slope g + f (t.act k o) := shift _ _
        _ = slope g + (slope k + f o) := congrArg (fun z => slope g + z) (shift k o)
        _ = (slope g + slope k) + f o := (AbGroup.assoc _ _ _).symm
    exact ⟨⟨f, ⟨slope, additive⟩, shift⟩, fun _ => rfl⟩
  · intro ⟨a, ha⟩ g
    exact ⟨a.slope.val g, fun x => by rw [← ha, a.shift, ha]⟩

def plus (a b : Aff t D) : Aff t D where
  val x := a.val x + b.val x
  slope := a.slope.plus b.slope
  shift g x := by dsimp [Hom.plus]; rw [a.shift, b.shift]; exact interchange _ _ _ _

def const (d : D) : Aff t D where
  val _ := d
  slope := Hom.trivial
  shift _ _ := (AbGroup.zeroLeft _).symm

def atOrigin (o : X) (c : Hom G D) : Aff t D where
  val x := c.val (t.delta x o)
  slope := c
  shift g x := by rw [t.deltaShift, c.mapAdd]

theorem decompose (o : X) (a : Aff t D) :
    a = plus (atOrigin o a.slope) (const (a.val o)) := by
  apply ext
  intro x
  change a.val x = a.slope.val (t.delta x o) + a.val o
  rw [← a.shift, t.actDelta]

def ModConstants (a b : Aff t D) : Prop := ∃ d, ∀ x, a.val x = b.val x + d

theorem modConstants_iff (a b : Aff t D) : ModConstants a b ↔ a.slope = b.slope := by
  obtain ⟨o⟩ := t.nonempty
  constructor
  · intro ⟨d, hd⟩
    have eq : a = plus b (const d) := ext hd
    apply Hom.ext
    intro g
    have hg := congrArg (fun z : Aff t D => z.slope.val g) eq
    simpa only [plus, Hom.plus, const, Hom.trivial, zeroRight] using hg
  · intro h
    refine ⟨a.val o + -b.val o, ?_⟩
    intro x
    have ha := a.shift (t.delta x o) o
    have hb := b.shift (t.delta x o) o
    rw [t.actDelta] at ha hb
    calc
      a.val x = b.slope.val (t.delta x o) + a.val o := by rw [ha, h]
      _ = (b.slope.val (t.delta x o) + b.val o) + (a.val o + -b.val o) := by
        rw [interchange, negRight, zeroRight]
      _ = b.val x + (a.val o + -b.val o) := by rw [hb]

def QuotConstants (t : Torsor G X) (D : Type) [AbGroup D] := Quot (@ModConstants G D X _ _ t)

def quotientSlope : QuotConstants t D → Hom G D :=
  Quot.lift Aff.slope (fun a b h => (modConstants_iff a b).mp h)

theorem quotientSlope_inj (q r : QuotConstants t D) :
    quotientSlope q = quotientSlope r → q = r := by
  induction q using Quot.ind with
  | _ a =>
    induction r using Quot.ind with
    | _ b =>
      intro h
      exact Quot.sound ((modConstants_iff a b).mpr h)

theorem quotientSlope_onto (c : Hom G D) : ∃ q : QuotConstants t D, quotientSlope q = c := by
  obtain ⟨o⟩ := t.nonempty
  exact ⟨Quot.mk _ (atOrigin o c), rfl⟩

def quotientPlus (q r : QuotConstants t D) : QuotConstants t D :=
  Quot.liftOn q (fun a =>
    Quot.liftOn r (fun b => Quot.mk _ (plus a b)) (by
      intro b b' h
      apply Quot.sound
      apply (modConstants_iff _ _).mpr
      exact congrArg (Hom.plus a.slope) ((modConstants_iff _ _).mp h)))
    (by
      intro a a' h
      induction r using Quot.ind with
      | _ b =>
        apply Quot.sound
        apply (modConstants_iff _ _).mpr
        exact congrArg (fun c => Hom.plus c b.slope) ((modConstants_iff _ _).mp h))

theorem quotientSlope_add (q r : QuotConstants t D) :
    quotientSlope (quotientPlus q r) = Hom.plus (quotientSlope q) (quotientSlope r) := by
  induction q using Quot.ind with
  | _ a =>
    induction r using Quot.ind with
    | _ b => rfl

end Aff

/-- An additive functional on the character group. -/
structure SecondDual (G D : Type) [AbGroup G] [AbGroup D] where
  val : Hom G D → D
  mapAdd (c k : Hom G D) : val (c.plus k) = val c + val k

/-- Precisely the two finite biduality inputs. Neither requires the simultaneous
    selection of representatives. -/
structure BidualEvaluation (G D : Type) [AbGroup G] [AbGroup D] : Prop where
  onto (L : SecondDual G D) : ∃ g, ∀ c, L.val c = c.val g
  separates (g h : G) : (∀ c : Hom G D, c.val g = c.val h) → g = h

variable [AbGroup G] [AbGroup D] {t : Torsor G X}

/-- A homomorphism extending the identity on the constant observables. -/
structure Normalized (r : Aff t D → D) : Prop where
  add (a b : Aff t D) : r (Aff.plus a b) = r a + r b
  constants (d : D) : r (Aff.const d) = d

def Represents (r : Aff t D → D) (x : X) : Prop := ∀ a, r a = a.val x

theorem evaluation_normalized (x : X) : Normalized (fun a : Aff t D => a.val x) :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem observables_separate (b : BidualEvaluation G D) (x y : X)
    (h : ∀ a : Aff t D, a.val x = a.val y) : x = y := by
  have hh (c : Hom G D) : c.val (t.delta x y) = c.val 0 := by
    have hc := h (Aff.atOrigin y c)
    change c.val (t.delta x y) = c.val (t.delta y y) at hc
    simpa only [t.deltaSelf] using hc
  have e := b.separates _ _ hh
  calc
    x = t.act (t.delta x y) y := (t.actDelta x y).symm
    _ = t.act 0 y := congrArg (fun g => t.act g y) e
    _ = y := t.actZero y

theorem representer_unique (b : BidualEvaluation G D) {r : Aff t D → D} {x y : X}
    (hx : Represents r x) (hy : Represents r y) : x = y :=
  observables_separate b _ _ (fun a => (hx a).symm.trans (hy a))

/-- Translate by one local origin, then apply surjectivity of bidual evaluation. -/
theorem normalized_iff_unique_evaluation (b : BidualEvaluation G D) (r : Aff t D → D) :
    Normalized r ↔ ∃ x, Represents r x ∧ ∀ y, Represents r y → y = x := by
  constructor
  · intro hr
    obtain ⟨o⟩ := t.nonempty
    let L : SecondDual G D := {
      val := fun c => r (Aff.atOrigin o c)
      mapAdd := fun c k => by
        have eq : Aff.atOrigin (t := t) o (c.plus k) =
            Aff.plus (Aff.atOrigin o c) (Aff.atOrigin o k) := Aff.ext (fun _ => rfl)
        rw [eq, hr.add]
    }
    obtain ⟨g, hg⟩ := b.onto L
    have rep : Represents r (t.act g o) := by
      intro a
      have e := congrArg r (Aff.decompose o a)
      rw [hr.add, hr.constants] at e
      exact e.trans ((congrArg (fun z => z + a.val o) (hg a.slope)).trans (a.shift g o).symm)
    exact ⟨t.act g o, rep, fun _ hy => representer_unique b hy rep⟩
  · intro ⟨x, hx, _⟩
    have e : r = fun a => a.val x := funext hx
    rw [e]
    exact evaluation_normalized x

/-- A map of torsors, with its specified underlying group homomorphism. -/
structure Arrow [AbGroup H] (s : Torsor H Y) (t : Torsor G X) where
  groupMap : Hom H G
  pointMap : Y → X
  equivariant (h : H) (y : Y) : pointMap (s.act h y) = t.act (groupMap.val h) (pointMap y)

namespace Arrow
variable [AbGroup H] {s : Torsor H Y}
def pull (f : Arrow s t) (a : Aff t D) : Aff s D where
  val y := a.val (f.pointMap y)
  slope := {
    val := fun h => a.slope.val (f.groupMap.val h)
    mapAdd := fun h k => by rw [f.groupMap.mapAdd, a.slope.mapAdd]
  }
  shift h y := by dsimp; rw [f.equivariant, a.shift]

theorem pull_add (f : Arrow s t) (a a' : Aff t D) :
    f.pull (Aff.plus a a') = Aff.plus (f.pull a) (f.pull a') := Aff.ext (fun _ => rfl)

theorem pull_const (f : Arrow s t) (d : D) :
    f.pull (Aff.const d) = Aff.const d := Aff.ext (fun _ => rfl)

theorem pull_injective (f : Arrow s t) (onto : ∀ x, ∃ y, f.pointMap y = x)
    {a a' : Aff t D} (e : f.pull a = f.pull a') : a = a' := by
  apply Aff.ext
  intro x
  obtain ⟨y, hy⟩ := onto x
  exact hy ▸ congrArg (fun w : Aff s D => w.val y) e

/-- A compatible pair of normalized functionals has compatible representing
    points. Even surjectivity of the arrow is unnecessary for this step. -/
theorem representer_natural (b : BidualEvaluation G D) (f : Arrow s t)
    {rx : Aff t D → D} {ry : Aff s D → D} {x : X} {y : Y}
    (compatible : ∀ a, rx a = ry (f.pull a)) (hx : Represents rx x)
    (hy : Represents ry y) : f.pointMap y = x :=
  representer_unique b (fun a => (compatible a).trans (hy (f.pull a))) hx
end Arrow

/-- From compatible normalized functionals we obtain the graph of a coherent
    family by unique specification. Stated in Prop, no choice over stages. -/
theorem coherent_representation_graph {I : Type} (group point : I → Type)
    [inst : ∀ i, AbGroup (group i)] (stage : ∀ i, Torsor (group i) (point i))
    (duality : ∀ i, BidualEvaluation (group i) D)
    (r : ∀ i, Aff (stage i) D → D) (norm : ∀ i, Normalized (r i))
    (arrows : ∀ j i, Arrow (stage j) (stage i) → Prop)
    (compatible : ∀ j i f, arrows j i f → ∀ a, r i a = r j (f.pull a)) :
    ∃ graph : ∀ i, point i → Prop,
      (∀ i, ∃ x, graph i x ∧ ∀ x', graph i x' → x' = x) ∧
      (∀ j i f, arrows j i f → ∀ y x, graph j y → graph i x → f.pointMap y = x) := by
  refine ⟨fun i x => Represents (r i) x, ?_, ?_⟩
  · exact fun i => ((normalized_iff_unique_evaluation (duality i) (r i)).mp (norm i))
  · intro j i f hf y x hy hx
    exact f.representer_natural (duality i) (compatible j i f hf) hx hy

#print axioms Aff.raw_iff_affine
#print axioms Aff.modConstants_iff
#print axioms Aff.quotientSlope_inj
#print axioms Aff.quotientSlope_onto
#print axioms Aff.quotientSlope_add
#print axioms normalized_iff_unique_evaluation
#print axioms Arrow.pull_injective
#print axioms Arrow.representer_natural
#print axioms coherent_representation_graph


section Multiples

private theorem neg_plus [AbGroup A] (a b : A) : -(a+b) = -a + -b := by
  apply cancel (c := a+b)
  rw [AbGroup.negLeft, interchange, AbGroup.negLeft, AbGroup.negLeft, AbGroup.zeroLeft]

def Aff.negative (a : Aff t D) : Aff t D where
  val x := -a.val x
  slope := {
    val := fun g => -a.slope.val g
    mapAdd := fun _ _ => by rw [a.slope.mapAdd, neg_plus]
  }
  shift _ _ := by dsimp; rw [a.shift, neg_plus]

instance affineGroup : AbGroup (Aff t D) where
  add := Aff.plus
  ofNat := Aff.const 0
  neg := Aff.negative
  assoc a b c := Aff.ext (fun x => AbGroup.assoc (a.val x) (b.val x) (c.val x))
  comm a b := Aff.ext (fun x => AbGroup.comm (a.val x) (b.val x))
  zeroLeft a := Aff.ext (fun x => AbGroup.zeroLeft (a.val x))
  negLeft a := Aff.ext (fun x => AbGroup.negLeft (a.val x))

def Hom.id [AbGroup A] : Hom A A := ⟨fun x => x, fun _ _ => rfl⟩

def naturalMultiple [AbGroup A] : Nat → A → A
  | 0, _ => 0
  | n+1, a => naturalMultiple n a + a

theorem multipleZero [AbGroup A] (n : Nat) : naturalMultiple n (0 : A) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [naturalMultiple, ih, AbGroup.zeroLeft]

theorem multipleAdd [AbGroup A] (m n : Nat) (a : A) :
    naturalMultiple (m+n) a = naturalMultiple m a + naturalMultiple n a := by
  induction n with
  | zero => exact (zeroRight _).symm
  | succ n ih => rw [Nat.add_succ, naturalMultiple, ih, AbGroup.assoc]; rfl

theorem multipleMul [AbGroup A] (m n : Nat) (a : A) :
    naturalMultiple (m*n) a = naturalMultiple m (naturalMultiple n a) := by
  induction m with
  | zero => rw [Nat.zero_mul]; rfl
  | succ m ih => rw [Nat.succ_mul, multipleAdd, ih]; rfl

theorem mapMultiple [AbGroup A] [AbGroup B] (f : Hom A B) (n : Nat) (a : A) :
    f.val (naturalMultiple n a) = naturalMultiple n (f.val a) := by
  induction n with
  | zero => exact f.mapZero
  | succ n ih => rw [naturalMultiple, f.mapAdd, ih]; rfl

def TorsionGroup (A : Type) [AbGroup A] : Prop :=
  ∀ a : A, ∃ n : Nat, 0 < n ∧ naturalMultiple n a = 0

def FiniteCarrier (X : Type) : Prop := ∃ l : List X, ∀ x : X, x ∈ l

/-- A joint positive period for a finite list, even if individual witnesses
    were only given propositionally. -/
theorem finite_period [AbGroup A] (tor : TorsionGroup A) (f : X → A) (l : List X) :
    ∃ n : Nat, 0 < n ∧ ∀ x, x ∈ l → naturalMultiple n (f x) = 0 := by
  induction l with
  | nil => exact ⟨1, Nat.zero_lt_succ 0, fun _ h => nomatch h⟩
  | cons y ys ih =>
    obtain ⟨m, hm, hmy⟩ := tor (f y)
    obtain ⟨n, hn, hys⟩ := ih
    refine ⟨m*n, Nat.mul_pos hm hn, ?_⟩
    intro x hx
    cases hx with
    | head => rw [Nat.mul_comm, multipleMul, hmy, multipleZero]
    | tail _ h => rw [multipleMul, hys _ h, multipleZero]

def Aff.evalHom (x : X) : Hom (Aff t D) D := ⟨fun a => a.val x, fun _ _ => rfl⟩

theorem aff_torsion (fin : FiniteCarrier X) (tor : TorsionGroup D) :
    TorsionGroup (Aff t D) := by
  intro a
  obtain ⟨l, hl⟩ := fin
  obtain ⟨n, hn, h⟩ := finite_period tor a.val l
  refine ⟨n, hn, Aff.ext (fun x => ?_)⟩
  exact (mapMultiple (Aff.evalHom x) n a).trans (h x (hl x))

end Multiples

/-- Monomorphism formulation of extension of characters in torsion abelian groups. -/
def CharacterExtension (D : Type) [AbGroup D] : Prop :=
  ∀ (A B : Type) [AbGroup A] [AbGroup B], TorsionGroup A → TorsionGroup B →
    ∀ j : Hom A B, (∀ x y, j.val x = j.val y → x = y) →
    ∀ f : Hom A D, ∃ r : Hom B D, ∀ x, r.val (j.val x) = f.val x

/-- The portion of the directed colimit used in the character argument.
    Cover and injectivity are explicit hypotheses; no colimit is silently chosen. -/
structure ObservableUnion {I : Type} (group point : I → Type) [∀ i, AbGroup (group i)]
    (stage : ∀ i, Torsor (group i) (point i)) (D M : Type) [AbGroup D] [AbGroup M]
    (arrows : ∀ j i, Arrow (stage j) (stage i) → Prop) where
  embed (i) : Hom (Aff (stage i) D) M
  mono (i) (a b) : (embed i).val a = (embed i).val b → a = b
  cover (m : M) : ∃ i a, (embed i).val a = m
  constants : Hom D M
  embed_const (i) (d) : (embed i).val (Aff.const d) = constants.val d
  embed_pull (j i) (f) : arrows j i f → ∀ a, (embed i).val a = (embed j).val (f.pull a)

theorem character_extension_gives_coherent_graph {I M : Type} [AbGroup M]
    (inh : Nonempty I) (group point : I → Type) [inst : ∀ i, AbGroup (group i)]
    (stage : ∀ i, Torsor (group i) (point i)) (fin : ∀ i, FiniteCarrier (point i))
    (duality : ∀ i, BidualEvaluation (group i) D)
    (arrows : ∀ j i, Arrow (stage j) (stage i) → Prop)
    (u : ObservableUnion group point stage D M arrows)
    (tor : TorsionGroup D) (extend : CharacterExtension D) :
    ∃ graph : ∀ i, point i → Prop,
      (∀ i, ∃ x, graph i x ∧ ∀ x', graph i x' → x' = x) ∧
      (∀ j i f, arrows j i f → ∀ y x, graph j y → graph i x → f.pointMap y = x) := by
  have torM : TorsionGroup M := by
    intro m
    obtain ⟨i, a, ha⟩ := u.cover m
    obtain ⟨n, hn, h⟩ := aff_torsion (t := stage i) (fin i) tor a
    refine ⟨n, hn, ?_⟩
    rw [← ha, ← mapMultiple, h, Hom.mapZero]
  have injConst (x y : D) (h : u.constants.val x = u.constants.val y) : x = y := by
    obtain ⟨i⟩ := inh
    obtain ⟨o⟩ := (stage i).nonempty
    have he := (u.embed_const i x).trans (h.trans (u.embed_const i y).symm)
    have ea := u.mono i _ _ he
    exact congrArg (fun a : Aff (stage i) D => a.val o) ea
  obtain ⟨r, hr⟩ := extend D M tor torM u.constants injConst Hom.id
  let rs := fun i (a : Aff (stage i) D) => r.val ((u.embed i).val a)
  have norm (i : I) : Normalized (rs i) := by
    constructor
    · intro a b
      exact (congrArg r.val ((u.embed i).mapAdd a b)).trans (r.mapAdd _ _)
    · intro d
      exact (congrArg r.val (u.embed_const i d)).trans (hr d)
  exact coherent_representation_graph group point stage duality rs norm arrows
    (fun j i f hf a => congrArg r.val (u.embed_pull j i f hf a))

#print axioms aff_torsion
#print axioms character_extension_gives_coherent_graph


section ProductDuality
variable [AbGroup H]

instance productGroup [AbGroup A] [AbGroup B] : AbGroup (A × B) where
  add p q := (p.1 + q.1, p.2 + q.2)
  ofNat := (0, 0)
  neg p := (-p.1, -p.2)
  assoc p q r := Prod.ext (AbGroup.assoc p.1 q.1 r.1) (AbGroup.assoc p.2 q.2 r.2)
  comm p q := Prod.ext (AbGroup.comm p.1 q.1) (AbGroup.comm p.2 q.2)
  zeroLeft p := Prod.ext (AbGroup.zeroLeft p.1) (AbGroup.zeroLeft p.2)
  negLeft p := Prod.ext (AbGroup.negLeft p.1) (AbGroup.negLeft p.2)

def Hom.onFirst (c : Hom G D) : Hom (G × H) D := ⟨fun x => c.val x.1, fun _ _ => c.mapAdd _ _⟩
def Hom.onSecond (c : Hom H D) : Hom (G × H) D := ⟨fun x => c.val x.2, fun _ _ => c.mapAdd _ _⟩
def Hom.firstPart (c : Hom (G × H) D) : Hom G D where
  val x := c.val (x,0)
  mapAdd x y := by
    have e : (x, (0:H)) + (y, (0:H)) = (x+y, (0:H)) := Prod.ext rfl (AbGroup.zeroLeft _)
    exact (congrArg c.val e.symm).trans (c.mapAdd _ _)
def Hom.secondPart (c : Hom (G × H) D) : Hom H D where
  val y := c.val (0,y)
  mapAdd x y := by
    have e : ((0:G),x) + ((0:G),y) = ((0:G),x+y) := Prod.ext (AbGroup.zeroLeft _) rfl
    exact (congrArg c.val e.symm).trans (c.mapAdd _ _)
theorem Hom.split (c : Hom (G × H) D) :
    c = c.firstPart.onFirst.plus c.secondPart.onSecond := by
  apply Hom.ext
  intro p
  have e : (p.1, (0:H)) + ((0:G),p.2) = p := Prod.ext (zeroRight _) (AbGroup.zeroLeft _)
  exact (congrArg c.val e.symm).trans (c.mapAdd _ _)

/-- Bidual evaluation for a finite product reduces recursively to its factors. -/
theorem bidual_product (bG : BidualEvaluation G D) (bH : BidualEvaluation H D) :
    BidualEvaluation (G × H) D := by
  constructor
  · intro L
    let LG : SecondDual G D := {
      val := fun c => L.val c.onFirst
      mapAdd := fun e f => by
        have eq : (e.plus f).onFirst = Hom.plus (A := G × H) e.onFirst f.onFirst :=
          Hom.ext (fun _ => rfl)
        exact (congrArg L.val eq).trans (L.mapAdd _ _)
    }
    let LH : SecondDual H D := {
      val := fun c => L.val c.onSecond
      mapAdd := fun e f => by
        have eq : (e.plus f).onSecond = Hom.plus (A := G × H) e.onSecond f.onSecond :=
          Hom.ext (fun _ => rfl)
        exact (congrArg L.val eq).trans (L.mapAdd _ _)
    }
    obtain ⟨g, hg⟩ := bG.onto LG
    obtain ⟨h, hh⟩ := bH.onto LH
    refine ⟨(g,h), fun c => ?_⟩
    calc
      L.val c = L.val (c.firstPart.onFirst.plus c.secondPart.onSecond) := congrArg L.val c.split
      _ = L.val c.firstPart.onFirst + L.val c.secondPart.onSecond := L.mapAdd _ _
      _ = c.firstPart.val g + c.secondPart.val h := (congrArg (fun u => u + L.val c.secondPart.onSecond) (hg _)).trans
        (congrArg (fun u => c.firstPart.val g + u) (hh _))
      _ = c.val (g,h) := congrArg (fun e : Hom (G × H) D => e.val (g,h)) c.split.symm
  · intro x y h
    exact Prod.ext (bG.separates _ _ (fun c => h c.onFirst)) (bH.separates _ _ (fun c => h c.onSecond))

#print axioms bidual_product
end ProductDuality


section CyclicDuality
instance characterGroup [AbGroup A] [AbGroup B] : AbGroup (Hom A B) where
  add := Hom.plus
  ofNat := Hom.trivial
  neg c := {
    val := fun x => -c.val x
    mapAdd := fun _ _ => by rw [c.mapAdd, neg_plus]
  }
  assoc a b c := Hom.ext (fun x => AbGroup.assoc (a.val x) (b.val x) (c.val x))
  comm a b := Hom.ext (fun x => AbGroup.comm (a.val x) (b.val x))
  zeroLeft a := Hom.ext (fun x => AbGroup.zeroLeft (a.val x))
  negLeft a := Hom.ext (fun x => AbGroup.negLeft (a.val x))

def Hom.evaluate (g : G) : Hom (Hom G D) D := ⟨fun c => c.val g, fun _ _ => rfl⟩

/-- Elementary data verified by a cyclic group of order n paired with
    Q/Z via the character that sends a generator to 1/n modulo 1. -/
structure CyclicPairing (G D : Type) [AbGroup G] [AbGroup D] where
  n : Nat
  gen : G
  chi : Hom G D
  period : naturalMultiple n gen = 0
  generates (g) : ∃ k, naturalMultiple k gen = g
  faithful (g h) : chi.val g = chi.val h → g = h
  coversRoots (x : D) : naturalMultiple n x = 0 → ∃ g, chi.val g = x

theorem cyclic_character_ext (p : CyclicPairing G D) {a b : Hom G D}
    (h : a.val p.gen = b.val p.gen) : a = b := by
  apply Hom.ext
  intro g
  obtain ⟨k, hk⟩ := p.generates g
  rw [← hk, mapMultiple, mapMultiple, h]

theorem cyclic_character_multiple (p : CyclicPairing G D) (c : Hom G D) :
    ∃ k, c = naturalMultiple k p.chi := by
  have hz : naturalMultiple p.n (c.val p.gen) = 0 := by
    rw [← mapMultiple, p.period, Hom.mapZero]
  obtain ⟨g, hg⟩ := p.coversRoots _ hz
  obtain ⟨k, hk⟩ := p.generates g
  refine ⟨k, cyclic_character_ext p ?_⟩
  calc
    c.val p.gen = p.chi.val g := hg.symm
    _ = p.chi.val (naturalMultiple k p.gen) := congrArg p.chi.val hk.symm
    _ = naturalMultiple k (p.chi.val p.gen) := mapMultiple _ _ _
    _ = (naturalMultiple k p.chi).val p.gen := (mapMultiple (Hom.evaluate p.gen) k p.chi).symm

theorem bidual_cyclic (p : CyclicPairing G D) : BidualEvaluation G D := by
  constructor
  · intro L
    let f : Hom (Hom G D) D := ⟨L.val, L.mapAdd⟩
    have kills : naturalMultiple p.n p.chi = 0 := by
      apply cyclic_character_ext p
      calc
        (naturalMultiple p.n p.chi).val p.gen =
            naturalMultiple p.n (p.chi.val p.gen) := mapMultiple (Hom.evaluate p.gen) _ _
        _ = p.chi.val (naturalMultiple p.n p.gen) := (mapMultiple _ _ _).symm
        _ = (0 : Hom G D).val p.gen := by rw [p.period, Hom.mapZero]; rfl
    have hz : naturalMultiple p.n (f.val p.chi) = 0 := by
      rw [← mapMultiple, kills, Hom.mapZero]
    obtain ⟨g, hg⟩ := p.coversRoots _ hz
    refine ⟨g, fun c => ?_⟩
    obtain ⟨k, hk⟩ := cyclic_character_multiple p c
    calc
      L.val c = f.val (naturalMultiple k p.chi) := congrArg f.val hk
      _ = naturalMultiple k (f.val p.chi) := mapMultiple _ _ _
      _ = naturalMultiple k (p.chi.val g) := congrArg (naturalMultiple k) hg.symm
      _ = (naturalMultiple k p.chi).val g := (mapMultiple (Hom.evaluate g) _ _).symm
      _ = c.val g := congrArg (fun e : Hom G D => e.val g) hk.symm
  · intro g h e
    exact p.faithful _ _ (e p.chi)

#print axioms bidual_cyclic
end CyclicDuality


section Invariance
variable [AbGroup H]
def Hom.compose [AbGroup A] [AbGroup B] (c : Hom B D) (f : Hom A B) : Hom A D where
  val x := c.val (f.val x)
  mapAdd x y := by rw [f.mapAdd, c.mapAdd]

/-- A retract of a group with bidual evaluation also has bidual evaluation. -/
theorem bidual_of_retraction (f : Hom G H) (e : Hom H G)
    (left : ∀ x, e.val (f.val x) = x)
    (b : BidualEvaluation H D) : BidualEvaluation G D := by
  constructor
  · intro L
    let lifted : SecondDual H D := {
      val := fun c => L.val (c.compose f)
      mapAdd := fun c k => by
        have eq : (c.plus k).compose f = (c.compose f).plus (k.compose f) :=
          Hom.ext (fun _ => rfl)
        exact (congrArg L.val eq).trans (L.mapAdd _ _)
    }
    obtain ⟨y, hy⟩ := b.onto lifted
    refine ⟨e.val y, fun c => ?_⟩
    have id : c = (c.compose e).compose f := Hom.ext (fun x => congrArg c.val (left x).symm)
    exact (congrArg L.val id).trans (hy (c.compose e))
  · intro x z h
    have eq := b.separates (f.val x) (f.val z) (fun c => h (c.compose f))
    exact (left x).symm.trans ((congrArg e.val eq).trans (left z))

#print axioms bidual_of_retraction
end Invariance

end AffineCharacters
