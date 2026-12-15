import InternalSetOperations

/-!
# Powerset complement and dual families inside ZF

These constructions prepare the internal Boolean-prime-ideal and
ultrafilter comparison. All sets are internal to an arbitrary model of ZF.
-/

namespace OAI.PartitionConsistency.InternalPowersetDuality

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalSetOperations

variable {M : Type*} (E : M → M → Prop)

def Complement (space A B : M) : Prop :=
  ∀ x, E x B ↔ E x space ∧ ¬ E x A

def complementFormula {n : ℕ} (space A B : Fin n) : Formula n :=
  rename ![space, A, B] (.all ((Formula.mem 3 2).iff
    ((Formula.mem 3 0).conj (Formula.mem 3 1).neg)) : Formula 3)

theorem realize_complementFormula {n : ℕ} (v : Fin n → M) (space A B : Fin n) :
    Realize E v (complementFormula space A B) ↔ Complement E (v space) (v A) (v B) := by
  simp [complementFormula, Complement, Realize, iff_def,
    Fin.snoc, Fin.castLT]

/-- Every internal relative complement exists and is unique. -/
theorem existsUnique_complement (model : Models E ZF) (space A : M) :
    ∃! B, Complement E space A B := by
  let p : Formula 2 := (Formula.mem 1 0).neg
  obtain ⟨B, spec⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) ![A] space
  have complement : Complement E space A B := by
    intro x
    simpa [p, Realize, Fin.snoc] using spec x
  refine ⟨B, complement, ?_⟩
  intro other otherSpec
  exact model_extensionality E model fun x => (otherSpec x).trans (complement x).symm

/-- Relative complement is involutive on internal subsets. -/
theorem complement_symm {space A B : M} (sub : ∀ x, E x A → E x space)
    (comp : Complement E space A B) : Complement E space B A := by
  classical
  intro x
  rw [comp x]
  constructor
  · intro hx
    exact ⟨sub x hx, fun h => h.2 hx⟩
  · rintro ⟨hx, hnot⟩
    by_contra hA
    exact hnot ⟨hx, hA⟩

/-- A family dual contains precisely the complements of its members. -/
def DualFamily (space family dual : M) : Prop :=
  ∀ A, E A dual ↔ (∀ x, E x A → E x space) ∧
    ∃ B, Complement E space A B ∧ E B family

def dualMember : Formula 3 :=
  (subset 2 0).conj (.ex ((complementFormula 0 2 3).conj (Formula.mem 3 1)))

theorem realize_dualMember (space family A : M) :
    Realize E (Fin.snoc ![space, family] A) dualMember ↔
      (∀ x, E x A → E x space) ∧ ∃ B, Complement E space A B ∧ E B family := by
  simp [dualMember, Realize, realize_subset, realize_complementFormula, Fin.snoc, Fin.castLT]

/-- Separation from the powerset constructs a dual family uniformly. -/
theorem exists_dualFamily (model : Models E ZF) (space family : M) :
    ∃ dual, DualFamily E space family dual := by
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model space
  obtain ⟨dual, spec⟩ := (realize_separation E dualMember).mp
    (model _ (IsZFAxiom.separation dualMember)) ![space, family] power
  refine ⟨dual, fun A => ?_⟩
  rw [spec A, powerSpec A, realize_dualMember]
  tauto

/-- Membership in a dual family is membership of the unique relative
complement in the original family. -/
theorem dualFamily_member_iff (model : Models E ZF)
    {space family dual A B : M} (dualSpec : DualFamily E space family dual)
    (sub : ∀ x, E x A → E x space) (comp : Complement E space A B) :
    E A dual ↔ E B family := by
  rw [dualSpec A]
  constructor
  · rintro ⟨_, C, compC, hC⟩
    have eq : C = B := model_extensionality E model fun x => (compC x).trans (comp x).symm
    exact eq ▸ hC
  · intro hB
    exact ⟨sub, B, comp, hB⟩

/-- Complement duality preserves inclusion of internal families. -/
theorem dualFamily_mono {space first second dualFirst dualSecond : M}
    (hFirst : DualFamily E space first dualFirst)
    (hSecond : DualFamily E space second dualSecond)
    (inclusion : ∀ A, E A first → E A second) :
    ∀ A, E A dualFirst → E A dualSecond := by
  intro A hA
  obtain ⟨sub, B, comp, hB⟩ := (hFirst A).mp hA
  exact (hSecond A).mpr ⟨sub, B, comp, inclusion B hB⟩

/-- Dualizing twice recovers a family of subsets. -/
theorem dualFamily_involutive (model : Models E ZF)
    {space family dual double : M}
    (familySub : ∀ A, E A family → ∀ x, E x A → E x space)
    (hDual : DualFamily E space family dual)
    (hDouble : DualFamily E space dual double) : double = family := by
  apply model_extensionality E model
  intro A
  constructor
  · intro hA
    obtain ⟨subA, B, compAB, hB⟩ := (hDouble A).mp hA
    obtain ⟨_, C, compBC, hC⟩ := (hDual B).mp hB
    have compBA : Complement E space B A := complement_symm E subA compAB
    have eq : C = A := model_extensionality E model fun x =>
      (compBC x).trans (compBA x).symm
    exact eq ▸ hC
  · intro hA
    obtain ⟨B, compAB, _⟩ := existsUnique_complement E model space A
    have subA := familySub A hA
    have subB : ∀ x, E x B → E x space := fun x hx => ((compAB x).mp hx).1
    have compBA := complement_symm E subA compAB
    have hB : E B dual := (hDual B).mpr ⟨subB, A, compBA, hA⟩
    exact (hDouble A).mpr ⟨subA, B, compAB, hB⟩

/-- Intersection of two internal sets. -/
def Intersection (A B C : M) : Prop :=
  ∀ x, E x C ↔ E x A ∧ E x B

/-- An internal proper filter on the powerset of a space. -/
def ProperFilter (space family : M) : Prop :=
  (∀ A, E A family → ∀ x, E x A → E x space) ∧
  E space family ∧
  (∀ empty, (∀ x, ¬ E x empty) → ¬ E empty family) ∧
  (∀ A B, E A family → (∀ x, E x A → E x B) →
    (∀ x, E x B → E x space) → E B family) ∧
  ∀ A B, E A family → E B family →
    ∃ C, Intersection E A B C ∧ E C family

/-- An internal proper ideal of the powerset Boolean algebra. -/
def ProperIdeal (space family : M) : Prop :=
  (∀ A, E A family → ∀ x, E x A → E x space) ∧
  (∀ empty, (∀ x, ¬ E x empty) → E empty family) ∧
  ¬ E space family ∧
  (∀ A B, E B family → (∀ x, E x A → E x B) → E A family) ∧
  ∀ A B, E A family → E B family →
    ∃ C, (∀ x, E x C ↔ E x A ∨ E x B) ∧ E C family

/-- Dualizing an internal proper filter yields a proper powerset ideal. -/
theorem dual_of_filter_is_ideal (model : Models E ZF)
    {space filter ideal : M} (hf : ProperFilter E space filter)
    (dual : DualFamily E space filter ideal) : ProperIdeal E space ideal := by
  classical
  refine ⟨fun A hA => ((dual A).mp hA).1, ?_, ?_, ?_, ?_⟩
  · intro empty emptySpec
    have sub : ∀ x, E x empty → E x space := fun x hx => (emptySpec x hx).elim
    have comp : Complement E space empty space := by
      intro x
      exact ⟨fun hx => ⟨hx, emptySpec x⟩, And.left⟩
    exact (dualFamily_member_iff E model dual sub comp).mpr hf.2.1
  · intro hspace
    obtain ⟨empty, raw⟩ := model emptySet IsZFAxiom.emptySet
    have emptySpec : ∀ x, ¬ E x empty := (realize_empty E _ 0).mp raw
    have comp : Complement E space space empty := by
      intro x
      exact ⟨fun hx => (emptySpec x hx).elim, fun h => (h.2 h.1).elim⟩
    have inFilter := (dualFamily_member_iff E model dual (fun _ h => h) comp).mp hspace
    exact hf.2.2.1 empty emptySpec inFilter
  · intro A B hB subAB
    obtain ⟨subB, compB, hCompB, inCompB⟩ := (dual B).mp hB
    have subA : ∀ x, E x A → E x space := fun x hx => subB x (subAB x hx)
    obtain ⟨compA, hCompA, _⟩ := existsUnique_complement E model space A
    have compSub : ∀ x, E x compB → E x compA := by
      intro x hx
      obtain ⟨inSpace, notB⟩ := (hCompB x).mp hx
      exact (hCompA x).mpr ⟨inSpace, fun hA => notB (subAB x hA)⟩
    have compASub : ∀ x, E x compA → E x space := fun x hx => ((hCompA x).mp hx).1
    have inCompA := hf.2.2.2.1 compB compA inCompB compSub compASub
    exact (dual A).mpr ⟨subA, compA, hCompA, inCompA⟩
  · intro A B hA hB
    obtain ⟨subA, compA, hCompA, inCompA⟩ := (dual A).mp hA
    obtain ⟨subB, compB, hCompB, inCompB⟩ := (dual B).mp hB
    obtain ⟨inter, interSpec, inInter⟩ := hf.2.2.2.2 compA compB inCompA inCompB
    obtain ⟨union, unionSpec⟩ := exists_binaryUnion E model A B
    have subUnion : ∀ x, E x union → E x space := by
      intro x hx
      exact ((unionSpec x).mp hx).elim (subA x) (subB x)
    have unionComp : Complement E space union inter := by
      intro x
      rw [interSpec x, hCompA x, hCompB x, unionSpec x]
      tauto
    exact ⟨union, unionSpec, (dual union).mpr ⟨subUnion, inter, unionComp, inInter⟩⟩

/-- Intersection is available by Separation. -/
theorem exists_intersection (model : Models E ZF) (A B : M) :
    ∃ C, Intersection E A B C := by
  let p : Formula 2 := Formula.mem 1 0
  obtain ⟨C, spec⟩ := (realize_separation E p).mp
    (model _ (IsZFAxiom.separation p)) ![B] A
  exact ⟨C, fun x => by simpa [p, Realize, Fin.snoc] using spec x⟩

/-- Dualizing an internal proper ideal yields a proper powerset filter. -/
theorem dual_of_ideal_is_filter (model : Models E ZF)
    {space ideal filter : M} (hi : ProperIdeal E space ideal)
    (dual : DualFamily E space ideal filter) : ProperFilter E space filter := by
  classical
  refine ⟨fun A hA => ((dual A).mp hA).1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨empty, raw⟩ := model emptySet IsZFAxiom.emptySet
    have emptySpec : ∀ x, ¬ E x empty := (realize_empty E _ 0).mp raw
    have comp : Complement E space space empty := by
      intro x
      exact ⟨fun hx => (emptySpec x hx).elim, fun h => (h.2 h.1).elim⟩
    exact (dualFamily_member_iff E model dual (fun _ h => h) comp).mpr
      (hi.2.1 empty emptySpec)
  · intro empty emptySpec hEmpty
    have sub : ∀ x, E x empty → E x space := fun x hx => (emptySpec x hx).elim
    have comp : Complement E space empty space := by
      intro x
      exact ⟨fun hx => ⟨hx, emptySpec x⟩, And.left⟩
    exact hi.2.2.1 ((dualFamily_member_iff E model dual sub comp).mp hEmpty)
  · intro A B hA subAB subB
    obtain ⟨_, compA, hCompA, inCompA⟩ := (dual A).mp hA
    obtain ⟨compB, hCompB, _⟩ := existsUnique_complement E model space B
    have compSub : ∀ x, E x compB → E x compA := by
      intro x hx
      obtain ⟨inSpace, notB⟩ := (hCompB x).mp hx
      exact (hCompA x).mpr ⟨inSpace, fun hA => notB (subAB x hA)⟩
    have inCompB := hi.2.2.2.1 compB compA inCompA compSub
    exact (dual B).mpr ⟨subB, compB, hCompB, inCompB⟩
  · intro A B hA hB
    obtain ⟨subA, compA, hCompA, inCompA⟩ := (dual A).mp hA
    obtain ⟨subB, compB, hCompB, inCompB⟩ := (dual B).mp hB
    obtain ⟨union, unionSpec, inUnion⟩ := hi.2.2.2.2 compA compB inCompA inCompB
    obtain ⟨inter, interSpec⟩ := exists_intersection E model A B
    have subInter : ∀ x, E x inter → E x space := by
      intro x hx
      exact subA x ((interSpec x).mp hx).1
    have interComp : Complement E space inter union := by
      intro x
      rw [unionSpec x, hCompA x, hCompB x, interSpec x]
      have relevant : (E x A → E x space) ∧ (E x B → E x space) := ⟨subA x, subB x⟩
      tauto
    exact ⟨inter, interSpec, (dual inter).mpr ⟨subInter, union, interComp, inUnion⟩⟩

/-- An internal prime ideal on a powerset algebra. -/
def PrimeIdeal (space ideal : M) : Prop :=
  ProperIdeal E space ideal ∧
    ∀ A B C, (∀ x, E x A → E x space) → (∀ x, E x B → E x space) →
      Intersection E A B C → E C ideal → E A ideal ∨ E B ideal

/-- An internal proper filter deciding every internal subset of the space. -/
def Ultrafilter (space filter : M) : Prop :=
  ProperFilter E space filter ∧
    ∀ A, (∀ x, E x A → E x space) →
      E A filter ∨ ∃ B, Complement E space A B ∧ E B filter

/-- The dual of a prime powerset ideal is an ultrafilter. -/
theorem dual_of_prime_is_ultrafilter (model : Models E ZF)
    {space ideal filter : M} (prime : PrimeIdeal E space ideal)
    (dual : DualFamily E space ideal filter) : Ultrafilter E space filter := by
  refine ⟨dual_of_ideal_is_filter E model prime.1 dual, ?_⟩
  intro A subA
  obtain ⟨B, compAB, _⟩ := existsUnique_complement E model space A
  have subB : ∀ x, E x B → E x space := fun x hx => ((compAB x).mp hx).1
  have compBA := complement_symm E subA compAB
  obtain ⟨empty, raw⟩ := model emptySet IsZFAxiom.emptySet
  have emptySpec : ∀ x, ¬ E x empty := (realize_empty E _ 0).mp raw
  have intersectEmpty : Intersection E A B empty := by
    intro x
    constructor
    · intro hx
      exact (emptySpec x hx).elim
    · rintro ⟨hxA, hxB⟩
      exact (((compAB x).mp hxB).2 hxA).elim
  have idealEmpty := prime.1.2.1 empty emptySpec
  rcases prime.2 A B empty subA subB intersectEmpty idealEmpty with hA | hB
  · right
    exact ⟨B, compAB, (dualFamily_member_iff E model dual subB compBA).mpr hA⟩
  · left
    exact (dualFamily_member_iff E model dual subA compAB).mpr hB

/-- The dual of an ultrafilter is a prime powerset ideal. -/
theorem dual_of_ultrafilter_is_prime (model : Models E ZF)
    {space filter ideal : M} (ultra : Ultrafilter E space filter)
    (dual : DualFamily E space filter ideal) : PrimeIdeal E space ideal := by
  classical
  refine ⟨dual_of_filter_is_ideal E model ultra.1 dual, ?_⟩
  intro A B C subA subB inter hC
  by_contra neither
  have notA : ¬ E A ideal := fun h => neither (Or.inl h)
  have notB : ¬ E B ideal := fun h => neither (Or.inr h)
  obtain ⟨compA, hCompA, _⟩ := existsUnique_complement E model space A
  obtain ⟨compB, hCompB, _⟩ := existsUnique_complement E model space B
  have notCompA : ¬ E compA filter := fun h =>
    notA ((dualFamily_member_iff E model dual subA hCompA).mpr h)
  have notCompB : ¬ E compB filter := fun h =>
    notB ((dualFamily_member_iff E model dual subB hCompB).mpr h)
  have inA : E A filter := by
    rcases ultra.2 A subA with h | ⟨D, hD, inD⟩
    · exact h
    · have eq : D = compA := model_extensionality E model fun x =>
        (hD x).trans (hCompA x).symm
      exact (notCompA (eq ▸ inD)).elim
  have inB : E B filter := by
    rcases ultra.2 B subB with h | ⟨D, hD, inD⟩
    · exact h
    · have eq : D = compB := model_extensionality E model fun x =>
        (hD x).trans (hCompB x).symm
      exact (notCompB (eq ▸ inD)).elim
  obtain ⟨D, interD, inD⟩ := ultra.1.2.2.2.2 A B inA inB
  have eqDC : D = C := model_extensionality E model fun x => (interD x).trans (inter x).symm
  have inC : E C filter := eqDC ▸ inD
  obtain ⟨_, compC, hCompC, inCompC⟩ := (dual C).mp hC
  obtain ⟨empty, interEmpty, inEmpty⟩ := ultra.1.2.2.2.2 C compC inC inCompC
  have emptySpec : ∀ x, ¬ E x empty := by
    intro x hx
    obtain ⟨hxC, hxComp⟩ := (interEmpty x).mp hx
    exact ((hCompC x).mp hxComp).2 hxC
  exact ultra.1.2.2.1 empty emptySpec inEmpty

/-- Every proper ideal on a powerset extends to a prime ideal. -/
def PowersetBPI : Prop :=
  ∀ space ideal, ProperIdeal E space ideal →
    ∃ prime, PrimeIdeal E space prime ∧ ∀ A, E A ideal → E A prime

/-- Every proper filter on a powerset extends to an ultrafilter. -/
def UltrafilterExtension : Prop :=
  ∀ space filter, ProperFilter E space filter →
    ∃ ultra, Ultrafilter E space ultra ∧ ∀ A, E A filter → E A ultra

/-- Powerset prime-ideal extension gives ultrafilter extension in every
model of ZF, with all filter and ideal families internal to the model. -/
theorem ultrafilterExtension_of_powersetBPI (model : Models E ZF)
    (bpi : PowersetBPI E) : UltrafilterExtension E := by
  intro space filter hf
  obtain ⟨ideal, dualFilter⟩ := exists_dualFamily E model space filter
  obtain ⟨prime, hPrime, extension⟩ := bpi space ideal (dual_of_filter_is_ideal E model hf dualFilter)
  obtain ⟨ultra, dualPrime⟩ := exists_dualFamily E model space prime
  obtain ⟨double, dualIdeal⟩ := exists_dualFamily E model space ideal
  have doubleEq : double = filter := dualFamily_involutive E model hf.1 dualFilter dualIdeal
  refine ⟨ultra, dual_of_prime_is_ultrafilter E model hPrime dualPrime, ?_⟩
  intro A hA
  have inDouble : E A double := doubleEq.symm ▸ hA
  exact dualFamily_mono E dualIdeal dualPrime extension A inDouble

/-- Ultrafilter extension gives prime extensions of powerset ideals in every
model of ZF. -/
theorem powersetBPI_of_ultrafilterExtension (model : Models E ZF)
    (extension : UltrafilterExtension E) : PowersetBPI E := by
  intro space ideal hi
  obtain ⟨filter, dualIdeal⟩ := exists_dualFamily E model space ideal
  obtain ⟨ultra, hUltra, inclusion⟩ :=
    extension space filter (dual_of_ideal_is_filter E model hi dualIdeal)
  obtain ⟨prime, dualUltra⟩ := exists_dualFamily E model space ultra
  obtain ⟨double, dualFilter⟩ := exists_dualFamily E model space filter
  have doubleEq : double = ideal := dualFamily_involutive E model hi.1 dualIdeal dualFilter
  refine ⟨prime, dual_of_ultrafilter_is_prime E model hUltra dualUltra, ?_⟩
  intro A hA
  have inDouble : E A double := doubleEq.symm ▸ hA
  exact dualFamily_mono E dualFilter dualUltra inclusion A inDouble

/-- The powerset prime-ideal and ultrafilter-extension principles agree in
every ZF model, including externally ill-founded models. -/
theorem powersetBPI_iff_ultrafilterExtension (model : Models E ZF) :
    PowersetBPI E ↔ UltrafilterExtension E :=
  ⟨ultrafilterExtension_of_powersetBPI E model,
    powersetBPI_of_ultrafilterExtension E model⟩

end OAI.PartitionConsistency.InternalPowersetDuality
