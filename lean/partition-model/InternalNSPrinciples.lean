import InternalFreeGroupExists
import InternalGroupHomComposition
import InternalGroupBridge

/-!
# Nielsen–Schreier in the membership language

A basis is an internal injection with the universal mapping property for
all internal group tables and assignments. The subgroup multiplication
table is required to agree with the ambient one on its entire domain.
Both sentences quantify over sets of the model, including all map graphs.
-/

namespace OAI.PartitionConsistency.InternalNSPrinciples

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalGroupTable InternalWordFold InternalEvaluationHomomorphism InternalFreeUniversalProperty

variable {M : Type*} (E : M → M → Prop)

def FreeOn (B G m e gen : M) : Prop :=
  Realize E ![gen, B, G] (injection 0 1 2) ∧
    ∀ D ds n d input, GroupTable E D ds n d →
      Realize E ![input, B, D] (mapsTo 0 1 2) →
      ∃! f, GroupHomomorphism E G D m n e d f ∧ ExtendsGeneratorMap E gen input f

def Free (G m e : M) : Prop := ∃ B gen, FreeOn E B G m e gen

def Subgroup (G m H n : M) : Prop :=
  (∀ x, E x H → E x G) ∧ ∀ x y z, StepValue E n x y z → StepValue E m x y z

def Normal (G m e H : M) : Prop :=
  ∀ g i k a b, E g G → E i G → E k H → StepValue E m g i e →
    StepValue E m g k a → StepValue E m a i b → E b H

def NielsenSchreier : Prop :=
  ∀ G gs m e H hs n, GroupTable E G gs m e → Free E G m e →
    GroupTable E H hs n e → Subgroup E G m H n → Free E H n e

def NormalNielsenSchreier : Prop :=
  ∀ G gs m e H hs n, GroupTable E G gs m e → Free E G m e →
    GroupTable E H hs n e → Subgroup E G m H n → Normal E G m e H → Free E H n e

theorem normal_of_ns (h : NielsenSchreier E) : NormalNielsenSchreier E :=
  fun G gs m e H hs n group free subgroup sub _ => h G gs m e H hs n group free subgroup sub

theorem exists_free (model : Models E ZF) (B : M) :
    ∃ G gs m e gen, GroupTable E G gs m e ∧ FreeOn E B G m e gen := by
  obtain ⟨G, gs, m, e, gen, group, inj, univ⟩ := exists_freeGroup_in_model E model B
  exact ⟨G, gs, m, e, gen, (realize_groupTable E ![G, gs, m, e] 0 1 2 3).mp group,
    inj, fun D ds n d input target => univ D ds n d input
      ((realize_groupTable E ![D, ds, n, d] 0 1 2 3).mpr target)⟩

theorem FreeOn.maps {B G m e gen : M} (h : FreeOn E B G m e gen) :
    Realize E ![gen, B, G] (mapsTo 0 1 2) :=
  ((realize_injection E ![gen, B, G] 0 1 2).mp h.1).1

private def extension {n : ℕ} (G D m op e d gen input f : Fin n) : Formula n :=
  (groupHomomorphism G D m op e d f).conj (extendsGeneratorMap gen input f)

def freeOn {n : ℕ} (B G m e gen : Fin n) : Formula n :=
  let unique : Formula 10 := .ex ((extension 1 5 2 7 3 8 4 9 10).conj
    (.all ((extension 1 5 2 7 3 8 4 9 11).imp (Formula.equal 11 10))))
  let body : Formula 5 := (injection 4 0 1).conj (.all (.all (.all (.all (.all
    ((groupTable 5 6 7 8).imp ((mapsTo 9 0 5).imp unique)))))))
  rename ![B, G, m, e, gen] body

theorem realize_freeOn {n : ℕ} (v : Fin n → M) (B G m e gen : Fin n) :
    Realize E v (freeOn B G m e gen) ↔ FreeOn E (v B) (v G) (v m) (v e) (v gen) := by
  simp only [freeOn, extension, FreeOn, realize_rename, Realize, realize_injection,
    realize_groupTable, realize_groupHomomorphism, realize_extendsGeneratorMap, ExistsUnique,
    realize_mapsTo]
  rfl

def freeGroup {n : ℕ} (G m e : Fin n) : Formula n :=
  rename ![G, m, e] (.ex (.ex (freeOn 3 0 1 2 4)) : Formula 3)

theorem realize_freeGroup {n : ℕ} (v : Fin n → M) (G m e : Fin n) :
    Realize E v (freeGroup G m e) ↔ Free E (v G) (v m) (v e) := by
  simp only [freeGroup, Free, realize_rename, Realize, realize_freeOn]
  rfl

def subgroupTable {n : ℕ} (G m H op : Fin n) : Formula n :=
  rename ![G, m, H, op] ((.all ((Formula.mem 4 2).imp (Formula.mem 4 0)) : Formula 4).conj
    (.all (.all (.all ((stepValue 3 4 5 6).imp (stepValue 1 4 5 6))))))

theorem realize_subgroupTable {n : ℕ} (v : Fin n → M) (G m H op : Fin n) :
    Realize E v (subgroupTable G m H op) ↔ Subgroup E (v G) (v m) (v H) (v op) := by
  simp only [subgroupTable, Subgroup, realize_rename, Realize, realize_stepValue]
  rfl

def normalTable {n : ℕ} (G m e H : Fin n) : Formula n :=
  let body : Formula 9 := (Formula.mem 4 0).imp ((Formula.mem 5 0).imp ((Formula.mem 6 3).imp
    ((stepValue 1 4 5 2).imp ((stepValue 1 4 6 7).imp ((stepValue 1 7 5 8).imp (Formula.mem 8 3))))))
  rename ![G, m, e, H] (.all (.all (.all (.all (.all body)))))

theorem realize_normalTable {n : ℕ} (v : Fin n → M) (G m e H : Fin n) :
    Realize E v (normalTable G m e H) ↔ Normal E (v G) (v m) (v e) (v H) := by
  simp only [normalTable, Normal, realize_rename, Realize, realize_stepValue]
  rfl

private def forSubgroups (conclusion : Formula 7) : Sentence :=
  let body : Formula 7 := (groupTable 0 1 2 3).imp ((freeGroup 0 2 3).imp
    ((groupTable 4 5 6 3).imp ((subgroupTable 0 2 4 6).imp conclusion)))
  .all (.all (.all (.all (.all (.all (.all body))))))

def nielsenSchreier : Sentence := forSubgroups (freeGroup 4 6 3)
def normalNielsenSchreier : Sentence := forSubgroups ((normalTable 0 2 3 4).imp (freeGroup 4 6 3))

theorem realize_nielsenSchreier : Realize E Fin.elim0 nielsenSchreier ↔ NielsenSchreier E := by
  simp only [nielsenSchreier, forSubgroups, NielsenSchreier, Realize, realize_groupTable,
    realize_freeGroup, realize_subgroupTable]
  rfl

theorem realize_normalNielsenSchreier :
    Realize E Fin.elim0 normalNielsenSchreier ↔ NormalNielsenSchreier E := by
  simp only [normalNielsenSchreier, forSubgroups, NormalNielsenSchreier, Realize, realize_groupTable,
    realize_freeGroup, realize_subgroupTable, realize_normalTable]
  rfl

end OAI.PartitionConsistency.InternalNSPrinciples
