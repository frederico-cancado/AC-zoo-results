import InternalWordReduction

/-!
# Signed letters and their reduction graph inside a ZF model

The signed alphabet is the Cartesian product of two distinct tags with the
generator set. Its inverse changes the tag and preserves the generator.
The already verified cancellation fold then gives an internal reduction graph
for the signed words over any generator set.
-/

namespace OAI.PartitionConsistency.InternalSignedWordReduction

open Formula SetLanguage InternalGraphs InternalSlices InternalSetOperations InternalAntichains
open InternalWordCodes InternalWordReduction

variable {M : Type*} (E : M → M → Prop)

def Opposite (l r p q : M) : Prop := ∃ x,
  (OrderedPairSpec E p l x ∧ OrderedPairSpec E q r x) ∨
    (OrderedPairSpec E p r x ∧ OrderedPairSpec E q l x)

def opposite {n : ℕ} (l r p q : Fin n) : Formula n := rename ![l, r, p, q] (.ex
  (((orderedPair 2 0 4).conj (orderedPair 3 1 4)).disj
    ((orderedPair 2 1 4).conj (orderedPair 3 0 4))) : Formula 4)

theorem realize_opposite {n : ℕ} (v : Fin n → M) (l r p q : Fin n) :
    Realize E v (opposite l r p q) ↔ Opposite E (v l) (v r) (v p) (v q) := by
  simp [opposite, Opposite, Realize, realize_orderedPair, Function.comp_def, Fin.snoc, Fin.castLT]

theorem Opposite.symm {l r p q : M} (h : Opposite E l r p q) : Opposite E l r q p := by
  obtain ⟨x, h | h⟩ := h
  · exact ⟨x, .inr ⟨h.2, h.1⟩⟩
  · exact ⟨x, .inl ⟨h.2, h.1⟩⟩

theorem opposite_ne {l r p q : M} (distinct : l ≠ r) (h : Opposite E l r p q) : p ≠ q := by
  intro same
  subst q
  obtain ⟨x, h | h⟩ := h
  · exact distinct (orderedPair_injective E h.1 h.2).1
  · exact distinct (orderedPair_injective E h.2 h.1).1

def SignedAlphabet (A inverse G : M) : Prop := ∃ l r signed,
  l ≠ r ∧ PairSpec E signed l r ∧ Realize E ![A, signed, G] (cartesian 0 1 2) ∧
    Realize E ![inverse, A, A] (mapsTo 0 1 2) ∧
      ∀ p q, EdgeSpec E inverse p q ↔ E p A ∧ Opposite E l r p q

theorem exists_signedAlphabet (model : Models E ZF) (G : M) : ∃ A inverse, SignedAlphabet E A inverse G := by
  obtain ⟨l, hl⟩ := model emptySet IsZFAxiom.emptySet
  have empty := (realize_empty E _ 0).mp hl
  obtain ⟨r, hr⟩ := unorderedPair_exists E model l l
  have distinct : l ≠ r := fun eq => empty l (eq.symm ▸ (hr l).mpr (.inl rfl))
  obtain ⟨signs, hSigns⟩ := unorderedPair_exists E model l r
  obtain ⟨alphabet, cart⟩ := exists_cartesian E model signs G
  have cartSpec := (realize_cartesian E ![alphabet, signs, G] 0 1 2).mp cart
  let φ : Formula 4 := opposite 0 1 2 3
  have meaning (p q : M) : Realize E (Fin.snoc (Fin.snoc ![l, r] p) q) φ ↔ Opposite E l r p q :=
    realize_opposite E (Fin.snoc (Fin.snoc ![l, r] p) q) 0 1 2 3
  have unique (p : M) (hp : E p alphabet) : ∃! q, Realize E (Fin.snoc (Fin.snoc ![l, r] p) q) φ := by
    obtain ⟨s, x, hS, _, hpPair⟩ := (cartSpec p).mp hp
    rcases (hSigns s).mp hS with el | er
    · subst s
      obtain ⟨q, pairQ⟩ := orderedPair_exists E model r x
      refine ⟨q, (meaning p q).mpr ⟨x, .inl ⟨hpPair, pairQ⟩⟩, ?_⟩
      intro q' hq'
      obtain ⟨x', h | h⟩ := (meaning p q').mp hq'
      · have same := (orderedPair_injective E h.1 hpPair).2
        exact orderedPair_unique E model (same ▸ h.2) pairQ
      · exact (distinct (orderedPair_injective E hpPair h.1).1).elim
    · subst s
      obtain ⟨q, pairQ⟩ := orderedPair_exists E model l x
      refine ⟨q, (meaning p q).mpr ⟨x, .inr ⟨hpPair, pairQ⟩⟩, ?_⟩
      intro q' hq'
      obtain ⟨x', h | h⟩ := (meaning p q').mp hq'
      · exact (distinct (orderedPair_injective E h.1 hpPair).1).elim
      · have same := (orderedPair_injective E h.1 hpPair).2
        exact orderedPair_unique E model (same ▸ h.2) pairQ
  obtain ⟨inverse, graph, hEdges⟩ := exists_functionGraph E model φ ![l, r] alphabet unique
  have spec (p q : M) : EdgeSpec E inverse p q ↔ E p alphabet ∧ Opposite E l r p q :=
    (realize_edge E ![inverse, p, q] 0 1 2).symm.trans ((hEdges p q).trans (and_congr_right fun _ => meaning p q))
  refine ⟨alphabet, inverse, l, r, signs, distinct, hSigns, cart, ?_, spec⟩
  refine (realize_mapsTo E ![inverse, alphabet, alphabet] 0 1 2).mpr ⟨graph, fun p q hp edge => ?_⟩
  obtain ⟨s, generator, _, hGenerator, pair⟩ := (cartSpec p).mp hp
  obtain ⟨x, h | h⟩ := ((spec p q).mp edge).2
  · have same := (orderedPair_injective E h.1 pair).2
    exact (cartSpec q).mpr ⟨r, x, (hSigns r).mpr (.inr rfl), same.symm ▸ hGenerator, h.2⟩
  · have same := (orderedPair_injective E h.1 pair).2
    exact (cartSpec q).mpr ⟨l, x, (hSigns l).mpr (.inl rfl), same.symm ▸ hGenerator, h.2⟩

theorem signedInverse_involutive {A inverse G : M} (signed : SignedAlphabet E A inverse G) {p q : M}
    (edge : EdgeSpec E inverse p q) : EdgeSpec E inverse q p ∧ p ≠ q := by
  obtain ⟨l, r, signs, distinct, _, _, into, spec⟩ := signed
  obtain ⟨hp, opposite⟩ := (spec p q).mp edge
  have hq := ((realize_mapsTo E ![inverse, A, A] 0 1 2).mp into).2 p q hp edge
  exact ⟨(spec q p).mpr ⟨hq, Opposite.symm E opposite⟩, opposite_ne E distinct opposite⟩

theorem exists_signedWordReduction (model : Models E ZF) (G : M) :
    ∃ A inverse w words f, SignedAlphabet E A inverse G ∧ Realize E ![w] (omega 0) ∧
      Realize E ![words, w, A] (wordCodesSet 0 1 2) ∧ Realize E ![f, words, words] (mapsTo 0 1 2) ∧
      ∀ a b, EdgeSpec E f a b ↔ E a words ∧ E b words ∧
        Realize E ![w, A, words, inverse, a, b] (wordReduction 0 1 2 3 4 5) := by
  obtain ⟨A, inverse, hA⟩ := exists_signedAlphabet E model G
  obtain ⟨w, words, hW, spec⟩ := exists_finiteWordCodes E model A
  have codes := (realize_wordCodesSet E ![words, w, A] 0 1 2).mpr spec
  let φ : Formula 6 := (Formula.mem 5 2).conj (wordReduction 0 1 2 3 4 5)
  have atWord (a b : M) : Realize E (Fin.snoc (Fin.snoc ![w, A, words, inverse] a) b) φ ↔
      E b words ∧ Realize E ![w, A, words, inverse, a, b] (wordReduction 0 1 2 3 4 5) := by
    let env : Fin 6 → M := Fin.snoc (Fin.snoc ![w, A, words, inverse] a) b
    have same : env = ![w, A, words, inverse, a, b] := by
      funext i
      fin_cases i <;> rfl
    exact and_congr Iff.rfl (Iff.of_eq (congrArg
      (fun v => Realize E v (wordReduction 0 1 2 3 4 5)) same))
  obtain ⟨f, hF, edges⟩ := exists_functionGraph E model φ ![w, A, words, inverse] words (by
    intro a ha
    obtain ⟨b, hb, unique⟩ := existsUnique_wordReduction (inverse := inverse) E model hW codes ha
    exact ⟨b, (atWord a b).mpr hb, fun c hc => unique c ((atWord a c).mp hc)⟩)
  have exactEdges (a b : M) : EdgeSpec E f a b ↔ E a words ∧ E b words ∧
      Realize E ![w, A, words, inverse, a, b] (wordReduction 0 1 2 3 4 5) :=
    (realize_edge E ![f, a, b] 0 1 2).symm.trans ((edges a b).trans (and_congr_right fun _ => atWord a b))
  exact ⟨A, inverse, w, words, f, hA, hW, codes, (realize_mapsTo E ![f, words, words] 0 1 2).mpr
    ⟨hF, fun a b _ edge => ((exactEdges a b).mp edge).2.1⟩, exactEdges⟩

end OAI.PartitionConsistency.InternalSignedWordReduction
