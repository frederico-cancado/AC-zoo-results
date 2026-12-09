import InternalOrdinalCollapse
import InternalWellOrderRecursion
import InternalCardinalOperations

/-!
# Order types of definable internal well-orders

First-order internal recursion and Replacement give an actual order
isomorphism with an internal ordinal. This also gives ordinal enumerations
of subsets of an ordinal and of sets injecting into a lexicographic product.
-/

namespace OAI.PartitionConsistency.InternalOrderTypes

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalOrdinalBounds InternalLexicographicOrder InternalOrdinalCollapse
open InternalWellOrderRecursion InternalCardinalOperations

variable {M : Type*} (E : M → M → Prop)

theorem exists_orderType {n : ℕ} (model : Models E ZF) {d : M} {before : M → M → Prop}
    (r : Formula (n + 2)) (v : Fin n → M)
    (meaning : ∀ x y, Realize E (Fin.snoc (Fin.snoc v x) y) r ↔ before x y)
    (irrefl : ∀ a, E a d → ¬ before a a)
    (trans : ∀ a b c, E a d → E b d → E c d → before a b → before b c → before a c)
    (linear : ∀ x y, E x d → E y d → x = y ∨ before x y ∨ before y x)
    (minimum : ∀ a, (∀ x, E x a → E x d) → (∃ x, E x a) →
      ∃ m, E m a ∧ ∀ w, E w a → ¬ before w m) :
    ∃ o f, Realize E ![o] (ordinal 0) ∧ Realize E ![f, d, o] (injection 0 1 2) ∧
      Realize E ![f, d, o] (surjection 0 1 2) ∧
      ∀ x y u v, E x d → E y d → EdgeSpec E f x u → EdgeSpec E f y v → (before x y ↔ E u v) := by
  obtain ⟨g, graph, rec⟩ := exists_recursiveGraph E model r v meaning irrefl trans minimum
  obtain ⟨o, hO, inj, surj, preserves⟩ := ordinal_range_of_recursiveGraph E model trans linear graph rec
  exact ⟨o, g, hO, inj, surj, preserves⟩

theorem exists_ordinalEnumeration_of_subset (model : Models E ZF) {eta J : M}
    (hEta : Realize E ![eta] (ordinal 0)) (sub : ∀ x, E x J → E x eta) :
    ∃ alpha f, Realize E ![alpha] (ordinal 0) ∧
      Realize E ![f, alpha, J] (injection 0 1 2) ∧ Realize E ![f, alpha, J] (surjection 0 1 2) := by
  have order := (realize_membershipLinear E ![eta] 0).mp hEta.2.1
  have min := (realize_membershipWellFounded E ![eta] 0).mp hEta.2.2
  have meaning (x y : M) : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) (Formula.mem 0 1) ↔ E x y := by rfl
  obtain ⟨alpha, g, hAlpha, inj, surj, _⟩ := exists_orderType E model (d := J) (Formula.mem 0 1)
    Fin.elim0 meaning (fun x hx => order.1 x (sub x hx))
    (fun x y z hx hy hz => order.2.1 x y z (sub x hx) (sub y hy) (sub z hz))
    (fun x y hx hy => order.2.2 x y (sub x hx) (sub y hy))
    (fun a ha has => min a (fun x hx => sub x (ha x hx)) has)
  obtain ⟨f, fInj, fSurj, _⟩ := exists_inverse_bijection E model inj surj
  exact ⟨alpha, f, hAlpha, fInj, fSurj⟩

theorem exists_ordinalEnumeration_of_productInjection (model : Models E ZF) {eta bound P W h : M}
    (hEta : Realize E ![eta] (ordinal 0)) (hBound : Realize E ![bound] (ordinal 0))
    (hP : Realize E ![P, eta, bound] (cartesian 0 1 2))
    (inject : Realize E ![h, W, P] (injection 0 1 2)) :
    ∃ beta f, Realize E ![beta] (ordinal 0) ∧
      Realize E ![f, beta, W] (injection 0 1 2) ∧ Realize E ![f, beta, W] (surjection 0 1 2) := by
  have injH := (realize_injection E ![h, W, P] 0 1 2).mp inject
  have mapH := (realize_mapsTo E ![h, W, P] 0 1 2).mp injH.1
  obtain ⟨R, range⟩ := exists_image E model mapH.1 (fun _ h => h)
  have subset (x : M) (hx : E x R) : E x P := by
    obtain ⟨y, hy, val⟩ := (range x).mp hx
    exact mapH.2 y x hy val
  have relationSpec (x y : M) : Realize E (Fin.snoc (Fin.snoc Fin.elim0 x) y) (lex 0 1) ↔ Lex E x y :=
    realize_lex E _ 0 1
  obtain ⟨irr, trans, linear⟩ := lex_linear E model hEta hBound hP
  obtain ⟨beta, g, hBeta, injG, surjG, _⟩ := exists_orderType E model (d := R) (lex 0 1) Fin.elim0
    relationSpec (fun x hx => irr x (subset x hx))
    (fun x y z hx hy hz => trans x y z (subset x hx) (subset y hy) (subset z hz))
    (fun x y hx hy => linear x y (subset x hx) (subset y hy))
    (fun a ha has => exists_lexMinimum E model hEta hBound hP (fun x hx => subset x (ha x hx)) has)
  have ontoRange : Realize E ![h, W, R] (mapsTo 0 1 2) := (realize_mapsTo E ![h, W, R] 0 1 2).mpr
    ⟨mapH.1, fun x y hx hy => (range y).mpr ⟨x, hx, hy⟩⟩
  have iH := (realize_injection E ![h, W, R] 0 1 2).mpr ⟨ontoRange, injH.2⟩
  have sH := (realize_surjection E ![h, W, R] 0 1 2).mpr ⟨ontoRange, fun y => (range y).mp⟩
  obtain ⟨mid, iMid, sMid⟩ := exists_composition_bijection E model iH sH injG surjG
  obtain ⟨f, iF, sF, _⟩ := exists_inverse_bijection E model iMid sMid
  exact ⟨beta, f, hBeta, iF, sF⟩

end OAI.PartitionConsistency.InternalOrderTypes
