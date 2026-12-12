import Init

namespace PairLocal2SAT

inductive Vertex where
  | a | b | c
  deriving DecidableEq

/-- The empty strict order, and the six strict orders with exactly one edge. -/
inductive Pattern where
  | isolated
  | edge (lo hi : Vertex) (distinct : lo ≠ hi)

def Rel : Pattern → Vertex → Vertex → Prop
  | .isolated, _, _ => False
  | .edge lo hi _, x, y => x = lo ∧ y = hi

theorem each_pattern_is_strict_order (p : Pattern) :
    (∀ x, ¬Rel p x x) ∧ (∀ x y z, Rel p x y → Rel p y z → Rel p x z) := by
  cases p with
  | isolated => exact ⟨fun _ h => h, fun _ _ _ h _ => h.elim⟩
  | edge lo hi ne =>
    constructor
    · intro x h
      exact ne (h.1.symm.trans h.2)
    · intro _ _ _ first second
      exact False.elim (ne (second.1.symm.trans first.2))

abbrev Bits := Vertex → Vertex → Bool

/-- The diagonal is unused. Disequality is the binary negation relation. -/
def Reverses (v : Bits) : Prop := ∀ x y, x ≠ y → v x y ≠ v y x

def Distinct (x y z : Vertex) : Prop := x ≠ y ∧ y ≠ z ∧ x ≠ z

/-- The antecedent and conclusion use only the two instance variables (x,y)
    and (z,y). The input order determines whether this constraint is present. -/
def Implications (p : Pattern) (v : Bits) : Prop :=
  ∀ x y z, Distinct x y z → Rel p z x → v x y = true → v z y = true

def Solves (p : Pattern) (v : Bits) : Prop := Reverses v ∧ Implications p v

/-- A rule can depend arbitrarily on the identities of vertices (hence on
    their fixed raw labels). For a given pair it cannot distinguish two
    patterns inducing identical strict relations on that pair. -/
def PairLocal (rule : Pattern → Bits) : Prop :=
  ∀ p q x y, x ≠ y →
    (Rel p x y ↔ Rel q x y) → (Rel p y x ↔ Rel q y x) →
    rule p x y = rule q x y

private theorem reverse_true {v : Bits} (rev : Reverses v)
    {x y : Vertex} (ne : x ≠ y) (forward : v x y = false) :
    v y x = true := by
  cases back : v y x with
  | false => exact False.elim (rev x y ne (forward.trans back.symm))
  | true => rfl

def HasPath (v : Bits) : Prop :=
  ∃ x y z, Distinct x y z ∧ v x y = true ∧ v y z = true

private theorem path_from_edge {v : Bits} (rev : Reverses v)
    {x y z : Vertex} (distinct : Distinct x y z) (xy : v x y = true) :
    HasPath v := by
  obtain ⟨hneXY, hneYZ, hneXZ⟩ := distinct
  cases yz : v y z with
  | true => exact ⟨x, y, z, ⟨hneXY, hneYZ, hneXZ⟩, xy, yz⟩
  | false =>
    have zy := reverse_true rev hneYZ yz
    cases zx : v z x with
    | true => exact ⟨z, x, y, ⟨Ne.symm hneXZ, hneXY, Ne.symm hneYZ⟩, zx, xy⟩
    | false => exact ⟨x, z, y, ⟨hneXZ, Ne.symm hneYZ, hneXY⟩,
        reverse_true rev (Ne.symm hneXZ) zx, zy⟩

theorem three_point_tournament_has_path {v : Bits} (rev : Reverses v) : HasPath v := by
  cases h : v .a .b with
  | true =>
    exact path_from_edge rev (x := .a) (y := .b) (z := .c)
      ⟨by decide, by decide, by decide⟩ h
  | false =>
    exact path_from_edge rev (x := .b) (y := .a) (z := .c)
      ⟨by decide, by decide, by decide⟩ (reverse_true rev (by decide) h)

/-- The two overlapping pair decisions on (x,y) and (y,z) survive the
    single new comparison z < x. No preservation is required for (x,z). -/
theorem no_pair_local_solution (rule : Pattern → Bits) (locality : PairLocal rule)
    (solves : ∀ p, Solves p (rule p)) : False := by
  obtain ⟨x, y, z, ⟨hneXY, hneYZ, hneXZ⟩, xy, yz⟩ :=
    three_point_tournament_has_path (solves .isolated).1
  let changed := Pattern.edge z x (Ne.symm hneXZ)
  have retainXY : rule changed x y = rule .isolated x y := by
    apply locality changed .isolated x y hneXY
    · exact ⟨fun h => hneXZ h.1, False.elim⟩
    · exact ⟨fun h => hneYZ h.1, False.elim⟩
  have retainYZ : rule changed y z = rule .isolated y z := by
    apply locality changed .isolated y z hneYZ
    · exact ⟨fun h => hneYZ h.1, False.elim⟩
    · exact ⟨fun h => (Ne.symm hneXY) h.2, False.elim⟩
  have forcedZY := (solves changed).2 x y z ⟨hneXY, hneYZ, hneXZ⟩
    ⟨rfl, rfl⟩ (retainXY.trans xy)
  exact (solves changed).1 y z hneYZ ((retainYZ.trans yz).trans forcedZY.symm)

/-- Witness separately for each finite pattern: move the lower endpoint to
    the beginning of the fixed ordering a,b,c. -/
private def baseRank : Vertex → Nat
  | .a => 0
  | .b => 1
  | .c => 2

private def rank : Pattern → Vertex → Nat
  | .isolated, x => baseRank x
  | .edge lo _ _, x => if x = lo then 0 else baseRank x + 1

def individual (p : Pattern) : Bits := fun x y => decide (rank p x < rank p y)

theorem each_pattern_has_solution (p : Pattern) : Solves p (individual p) := by
  constructor
  · intro x y ne
    cases p with
    | isolated => cases x <;> cases y <;> (first | exact False.elim (ne rfl) | intro h; cases h)
    | edge lo hi distinct =>
      cases lo <;> cases x <;> cases y <;> (first | exact False.elim (ne rfl) | intro h; cases h)
  · intro x y z distinct zx xy
    have hneYZ := distinct.2.1
    cases p with
    | isolated => cases zx
    | edge lo hi ne =>
      change z = lo ∧ x = hi at zx
      obtain ⟨rfl, rfl⟩ := zx
      cases y <;> cases z <;> (first | exact False.elim (hneYZ rfl) | rfl)

#print axioms each_pattern_is_strict_order
#print axioms three_point_tournament_has_path
#print axioms each_pattern_has_solution
#print axioms no_pair_local_solution

end PairLocal2SAT
