import InternalHartogs
import InternalEmbeddingOrdinals
import InternalWordInduction

/-!
# Least internal codes in a well-orderable set

A definable code relation covers a set if every member has a code. When
different members share no code, Replacement collects their least code
indices into an injection into an ordinal. Code relations may have many
witnesses at a single member.
-/

namespace OAI.PartitionConsistency.InternalLeastCodes

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalOrdinalBounds InternalOrdinalOrder InternalEmbeddingOrdinals InternalOrderTypes
open InternalPowerSets InternalCardinalOperations InternalCardinalMinima InternalWordInduction

variable {M : Type*} (E : M → M → Prop)

theorem wellorderable_of_injects (model : Models E ZF) {a b : M}
    (into : Injects E a b) (ordered : Realize E ![b] (wellorderable 0)) :
    Realize E ![a] (wellorderable 0) := by
  obtain ⟨o, ord, h⟩ := (realize_wellorderable E ![b] 0).mp ordered
  exact (realize_wellorderable E ![a] 0).mpr ⟨o, ord, injects_trans E model into h⟩

theorem exists_ordinalBijection_of_wellorderable (model : Models E ZF) {a : M}
    (h : Realize E ![a] (wellorderable 0)) :
    ∃ o f, Realize E ![o] (ordinal 0) ∧ Realize E ![f, a, o] (injection 0 1 2) ∧
      Realize E ![f, a, o] (surjection 0 1 2) := by
  obtain ⟨bound, ord, j, inject⟩ := (realize_wellorderable E ![a] 0).mp h
  obtain ⟨image, sub, f, fi, fs⟩ := exists_equinumerous_subset E model inject
  obtain ⟨o, g, ordO, gi, gs⟩ := exists_ordinalEnumeration_of_subset E model ord sub
  obtain ⟨v, vi, vs, _⟩ := exists_inverse_bijection E model gi gs
  obtain ⟨k, ki, ks⟩ := exists_composition_bijection E model fi fs vi vs
  exact ⟨o, k, ordO, ki, ks⟩

theorem wellorderable_ordinalProduct (model : Models E ZF) {a b prod : M}
    (aOrd : Realize E ![a] (ordinal 0)) (bOrd : Realize E ![b] (ordinal 0))
    (prodSpec : Realize E ![prod, a, b] (cartesian 0 1 2)) :
    Realize E ![prod] (wellorderable 0) := by
  obtain ⟨f, ff⟩ := injects_refl E model prod
  obtain ⟨o, reverse, ord, ri, rs⟩ :=
    exists_ordinalEnumeration_of_productInjection E model aOrd bOrd prodSpec ff
  obtain ⟨g, hG, _, _⟩ := exists_inverse_bijection E model ri rs
  exact (realize_wellorderable E ![prod] 0).mpr ⟨o, ord, g, hG⟩

theorem wellorderable_product_with_ordinal (model : Models E ZF) {a b prod : M}
    (aOrd : Realize E ![a] (ordinal 0)) (bWO : Realize E ![b] (wellorderable 0))
    (prodSpec : Realize E ![prod, a, b] (cartesian 0 1 2)) :
    Realize E ![prod] (wellorderable 0) := by
  obtain ⟨o, f, ord, fi, fs⟩ := exists_ordinalBijection_of_wellorderable E model bWO
  obtain ⟨target, targetSpec⟩ := InternalSetOperations.exists_cartesian E model a o
  obtain ⟨g, gi, _⟩ := exists_productBijection_right E model fi fs prodSpec targetSpec
  exact wellorderable_of_injects E model ⟨g, gi⟩ (wellorderable_ordinalProduct E model aOrd ord targetSpec)

private def codeIndex (codeRel : Formula 2) : Formula 3 :=
  .ex ((edge 0 3 2).conj (rename ![1, 3] codeRel))

private theorem realize_codeIndex (codeRel : Formula 2) (graph x i : M) :
    Realize E (Fin.snoc ![graph, x] i) (codeIndex codeRel) ↔
      ∃ code, EdgeSpec E graph code i ∧ Realize E ![x, code] codeRel := by
  have env (code : M) : Fin.snoc (Fin.snoc ![graph, x] i) code ∘ ![1, 3] = ![x, code] := by
    funext k
    fin_cases k <;> rfl
  simp only [codeIndex, Realize, realize_edge, realize_rename, env]
  rfl

private def leastCodeIndex (codeRel : Formula 2) : Formula 3 :=
  (ordinal 2).conj ((codeIndex codeRel).conj
    (.all ((Formula.mem 3 2).imp (rename ![0, 1, 3] (codeIndex codeRel)).neg)))

private theorem realize_leastCodeIndex (codeRel : Formula 2) (graph x i : M) :
    Realize E (Fin.snoc ![graph, x] i) (leastCodeIndex codeRel) ↔
      Realize E ![i] (ordinal 0) ∧ Realize E (Fin.snoc ![graph, x] i) (codeIndex codeRel) ∧
      ∀ j, E j i → ¬ Realize E (Fin.snoc ![graph, x] j) (codeIndex codeRel) := by
  let env : Fin 3 → M := Fin.snoc ![graph, x] i
  have envEq (j : M) : Fin.snoc env j ∘ ![0, 1, 3] = Fin.snoc ![graph, x] j := by
    funext k
    fin_cases k <;> rfl
  have ordEq : env ∘ ![2] = ![i] ∘ ![0] := by
    funext k
    fin_cases k
    rfl
  have ordSpec : Realize E env (ordinal 2) ↔ Realize E ![i] (ordinal 0) := by
    simp only [ordinal, transitiveSet, membershipLinear, membershipWellFounded, Realize, realize_rename, ordEq]
  change
    (Realize E env (ordinal 2) ∧ Realize E env (codeIndex codeRel) ∧
      ∀ j, E j i → ¬ Realize E (Fin.snoc env j) (rename ![0, 1, 3] (codeIndex codeRel))) ↔ _
  simp only [realize_rename, envEq]
  exact and_congr ordSpec Iff.rfl

/-- A set with separating codes in an internal well-orderable set is itself
well-orderable. The graph uses a definable least index for each member. -/
theorem wellorderable_of_separating_codes (model : Models E ZF) {domain codes : M}
    (wo : Realize E ![codes] (wellorderable 0)) (codeRel : Formula 2)
    (covers : ∀ x, E x domain → ∃ c, E c codes ∧ Realize E ![x, c] codeRel)
    (separates : ∀ {a b c}, E a domain → E b domain →
      Realize E ![a, c] codeRel → Realize E ![b, c] codeRel → a = b) :
    Realize E ![domain] (wellorderable 0) := by
  obtain ⟨bound, ord, f, fi⟩ := (realize_wellorderable E ![codes] 0).mp wo
  have fInj := (realize_injection E ![f, codes, bound] 0 1 2).mp fi
  have fMap := (realize_mapsTo E ![f, codes, bound] 0 1 2).mp fInj.1
  have fValues := (realize_functionOn E ![f, codes] 0 1).mp fMap.1
  have indexIn {x i : M} (hi : Realize E (Fin.snoc ![f, x] i) (codeIndex codeRel)) : E i bound := by
    obtain ⟨c, fc, _⟩ := (realize_codeIndex E codeRel f x i).mp hi
    exact fMap.2 c i (edge_mem_domain E fMap.1 fc) fc
  have unique (x : M) (hx : E x domain) :
      ∃! i, Realize E (Fin.snoc (Fin.snoc ![f] x) i) (leastCodeIndex codeRel) := by
    obtain ⟨c, hc, code⟩ := covers x hx
    obtain ⟨j, fj, _⟩ := fValues.2 c hc
    have jOrd := ordinal_of_mem E model ord (fMap.2 c j hc fj)
    have hJ := (realize_codeIndex E codeRel f x j).mpr ⟨c, fj, code⟩
    obtain ⟨i, ⟨iOrd, hI, least⟩, iUnique⟩ :=
      existsUnique_leastOrdinal E model (codeIndex codeRel) ![f, x] ⟨j, jOrd, hJ⟩
    have env (i : M) : (Fin.snoc (Fin.snoc ![f] x) i : Fin 3 → M) = Fin.snoc ![f, x] i := by
      funext k
      fin_cases k <;> rfl
    refine ⟨i, ?_, ?_⟩
    · change Realize E _ (leastCodeIndex codeRel)
      rw [env i]
      exact (realize_leastCodeIndex E codeRel f x i).mpr
        ⟨iOrd, hI, fun j hj hjCode => least j (ordinal_of_mem E model iOrd hj) hjCode hj⟩
    · intro j hj
      change Realize E _ (leastCodeIndex codeRel) at hj
      rw [env j] at hj
      obtain ⟨jOrd, hjCode, hjLeast⟩ := (realize_leastCodeIndex E codeRel f x j).mp hj
      exact iUnique j ⟨jOrd, hjCode, fun k _ hK before => hjLeast k before hK⟩
  obtain ⟨g, graph, edges⟩ := exists_functionGraph E model (leastCodeIndex codeRel) ![f] domain unique
  have isIndex (x i : M) (h : EdgeSpec E g x i) : Realize E (Fin.snoc ![f, x] i) (codeIndex codeRel) := by
    have v := ((edges x i).mp ((realize_edge E ![g, x, i] 0 1 2).mpr h)).2
    have env : (Fin.snoc (Fin.snoc ![f] x) i : Fin 3 → M) = Fin.snoc ![f, x] i := by
      funext k
      fin_cases k <;> rfl
    exact ((realize_leastCodeIndex E codeRel f x i).mp (env ▸ v)).2.1
  refine (realize_wellorderable E ![domain] 0).mpr ⟨bound, ord, g,
    (realize_injection E ![g, domain, bound] 0 1 2).mpr ⟨?_, ?_⟩⟩
  · exact (realize_mapsTo E ![g, domain, bound] 0 1 2).mpr
      ⟨graph, fun x i _ h => indexIn (isIndex x i h)⟩
  · intro a b i ha hb hA hB
    obtain ⟨c, fc, hC⟩ := (realize_codeIndex E codeRel f a i).mp (isIndex a i hA)
    obtain ⟨d, fd, hD⟩ := (realize_codeIndex E codeRel f b i).mp (isIndex b i hB)
    have eq := fInj.2 c d i (edge_mem_domain E fMap.1 fc) (edge_mem_domain E fMap.1 fd) fc fd
    exact separates ha hb (eq ▸ hC) hD

end OAI.PartitionConsistency.InternalLeastCodes
