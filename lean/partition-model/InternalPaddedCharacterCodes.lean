import InternalProductAssociativity
import InternalLeastCodes
import InternalPowerSets

/-! Coding an omega-padded family of ordinal subsets by ordinal subsets. -/

namespace OAI.PartitionConsistency.InternalPaddedCharacterCodes

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
open InternalSetOperations InternalFiniteSets InternalOrdinalOrder InternalOrdinalBounds InternalOmegaBounds
open InternalPowerSets InternalCardinalMinima InternalEmbeddingOrdinals InternalLeastCodes
open InternalFixedFieldBasis InternalProductAssociativity

variable {M : Type*} (E : M → M → Prop)

private def taggedMember {n : ℕ} (a number zero one element : Fin n) : Formula n :=
  rename ![a, number, zero, one, element] (.ex (.ex ((orderedPair 4 5 6).conj
    (((Formula.equal 6 2).conj (Formula.mem 5 0)).disj
      ((Formula.equal 6 3).conj (Formula.equal 5 1))))))

private theorem realize_taggedMember {n : ℕ} (v : Fin n → M) (a number zero one element : Fin n) :
    Realize E v (taggedMember a number zero one element) ↔
      ∃ x tag, OrderedPairSpec E (v element) x tag ∧
        ((tag = v zero ∧ E x (v a)) ∨ (tag = v one ∧ x = v number)) := by
  simp [taggedMember, Realize, realize_orderedPair, Function.comp_def, Fin.snoc, Fin.castPred, Fin.castLT]

private def pairCode : Formula 5 := .ex (.ex ((orderedPair 3 5 6).conj
  (.all ((Formula.mem 7 4).iff ((Formula.mem 7 0).conj (taggedMember 5 6 1 2 7))))))

private theorem realize_pairCode (columns zero one pair code : M) :
    Realize E (Fin.snoc (Fin.snoc ![columns, zero, one] pair) code) pairCode ↔
      ∃ a number, OrderedPairSpec E pair a number ∧ ∀ element,
        E element code ↔ E element columns ∧ ∃ x tag, OrderedPairSpec E element x tag ∧
          ((tag = zero ∧ E x a) ∨ (tag = one ∧ x = number)) := by
  simp only [pairCode, Realize, realize_orderedPair, realize_taggedMember,
    Fin.snoc, Fin.castLT]
  constructor
  · rintro ⟨a, n, pairSpec, spec⟩
    exact ⟨a, n, pairSpec, fun z => ⟨(spec z).1, fun ⟨h, x, tag, pair, value⟩ => (spec z).2 ⟨h, x, tag, pair, value⟩⟩⟩
  · rintro ⟨a, n, pairSpec, spec⟩
    exact ⟨a, n, pairSpec, fun z => ⟨(spec z).mp, (spec z).mpr⟩⟩

/-- Every padded pair has a unique finite-tag code inside the supplied column
space; the input subsets need not themselves be finite. -/
theorem exists_paddedPairCodeGraph (model : Models E ZF)
    {characters w padded indices base columns zero one : M}
    (paddedCart : Realize E ![padded, characters, w] (cartesian 0 1 2))
    (columnsCart : Realize E ![columns, base, base] (cartesian 0 1 2))
    (charactersSub : ∀ a, E a characters → ∀ x, E x a → E x indices)
    (indicesSub : ∀ x, E x indices → E x base) (omegaSub : ∀ x, E x w → E x base)
    (zeroIn : E zero base) (oneIn : E one base) (distinct : zero ≠ one) :
    ∃ codePower graph, PowerSetSpec E columns codePower ∧
      Realize E ![graph, padded, codePower] (injection 0 1 2) := by
  obtain ⟨codePower, power⟩ := exists_powerSet E model columns
  let φ : Formula 5 := taggedMember 0 1 2 3 4
  have tagged (a number z : M) : Realize E (Fin.snoc ![a, number, zero, one] z) φ ↔
      ∃ x tag, OrderedPairSpec E z x tag ∧
        ((tag = zero ∧ E x a) ∨ (tag = one ∧ x = number)) :=
    realize_taggedMember E _ 0 1 2 3 4
  have total (pair : M) (hp : E pair padded) :
      ∃! code, Realize E (Fin.snoc (Fin.snoc ![columns, zero, one] pair) code) pairCode := by
    obtain ⟨a, number, _, _, pairSpec⟩ := ((realize_cartesian E ![padded, characters, w] 0 1 2).mp paddedCart pair).mp hp
    obtain ⟨code, sep⟩ := (realize_separation E φ).mp (model _ (IsZFAxiom.separation φ)) ![a, number, zero, one] columns
    have codeSpec (z : M) : E z code ↔ E z columns ∧ ∃ x tag, OrderedPairSpec E z x tag ∧
        ((tag = zero ∧ E x a) ∨ (tag = one ∧ x = number)) :=
      (sep z).trans (and_congr_right fun _ => tagged a number z)
    refine ⟨code, (realize_pairCode E columns zero one pair code).mpr ⟨a, number, pairSpec, codeSpec⟩, ?_⟩
    intro other h
    obtain ⟨b, m, otherPair, otherSpec⟩ := (realize_pairCode E columns zero one pair other).mp h
    obtain ⟨ea, en⟩ := orderedPair_injective E otherPair pairSpec
    subst b; subst m
    exact model_extensionality E model fun z => (otherSpec z).trans (codeSpec z).symm
  obtain ⟨graph, on, edges⟩ := exists_functionGraph E model pairCode ![columns, zero, one] padded total
  have codeSpec (pair code : M) (edge : EdgeSpec E graph pair code) : E pair padded ∧
      ∃ a number, OrderedPairSpec E pair a number ∧ ∀ element,
        E element code ↔ E element columns ∧ ∃ x tag, OrderedPairSpec E element x tag ∧
          ((tag = zero ∧ E x a) ∨ (tag = one ∧ x = number)) :=
    ((edges pair code).mp ((realize_edge E ![graph, pair, code] 0 1 2).mpr edge)).imp_right
      ((realize_pairCode E columns zero one pair code).mp)
  have into : Realize E ![graph, padded, codePower] (mapsTo 0 1 2) := by
    refine (realize_mapsTo E ![graph, padded, codePower] 0 1 2).mpr ⟨on, ?_⟩
    intro pair code hp edge
    obtain ⟨_, a, n, _, spec⟩ := codeSpec pair code edge
    exact (power code).mpr fun z hz => ((spec z).mp hz).1
  refine ⟨codePower, graph, power, (realize_injection E ![graph, padded, codePower] 0 1 2).mpr ⟨into, ?_⟩⟩
  intro p q code hp hq ep eq
  obtain ⟨_, a, n, pp, sp⟩ := codeSpec p code ep
  obtain ⟨_, b, m, qp, sq⟩ := codeSpec q code eq
  obtain ⟨a', n', ha, hn, pp'⟩ := ((realize_cartesian E ![padded, characters, w] 0 1 2).mp paddedCart p).mp hp
  obtain ⟨b', m', hb, hm, qp'⟩ := ((realize_cartesian E ![padded, characters, w] 0 1 2).mp paddedCart q).mp hq
  obtain ⟨ea, en⟩ := orderedPair_injective E pp' pp
  obtain ⟨eb, em⟩ := orderedPair_injective E qp' qp
  subst a'; subst n'; subst b'; subst m'
  have tagColumn (x tag : M) (hx : E x base) (ht : E tag base) :
      ∃ z, OrderedPairSpec E z x tag ∧ E z columns := by
    obtain ⟨z, hz⟩ := orderedPair_exists E model x tag
    exact ⟨z, hz, ((realize_cartesian E ![columns, base, base] 0 1 2).mp columnsCart z).mpr ⟨x, tag, hx, ht, hz⟩⟩
  have sameN : n = m := by
    obtain ⟨z, zp, zIn⟩ := tagColumn n one (omegaSub n hn) oneIn
    have zCode := (sp z).mpr ⟨zIn, n, one, zp, .inr ⟨rfl, rfl⟩⟩
    obtain ⟨_, x, tag, other, branch⟩ := (sq z).mp zCode
    obtain ⟨ex, et⟩ := orderedPair_injective E other zp
    rcases branch with ⟨tagZero, _⟩ | ⟨_, xEq⟩
    · exact (distinct (tagZero.symm.trans et)).elim
    · exact ex.symm.trans xEq
  have sameA : a = b := by
    apply model_extensionality E model
    intro x
    constructor
    · intro hx
      obtain ⟨z, zp, zIn⟩ := tagColumn x zero (indicesSub x (charactersSub a ha x hx)) zeroIn
      have zCode := (sp z).mpr ⟨zIn, x, zero, zp, .inl ⟨rfl, hx⟩⟩
      obtain ⟨_, y, tag, other, branch⟩ := (sq z).mp zCode
      obtain ⟨ey, et⟩ := orderedPair_injective E other zp
      rcases branch with ⟨_, hy⟩ | ⟨tagOne, _⟩
      · exact ey ▸ hy
      · exact (distinct (et.symm.trans tagOne)).elim
    · intro hx
      obtain ⟨z, zp, zIn⟩ := tagColumn x zero (indicesSub x (charactersSub b hb x hx)) zeroIn
      have zCode := (sq z).mpr ⟨zIn, x, zero, zp, .inl ⟨rfl, hx⟩⟩
      obtain ⟨_, y, tag, other, branch⟩ := (sp z).mp zCode
      obtain ⟨ey, et⟩ := orderedPair_injective E other zp
      rcases branch with ⟨_, hy⟩ | ⟨tagOne, _⟩
      · exact ey ▸ hy
      · exact (distinct (et.symm.trans tagOne)).elim
  subst b; subst m
  exact orderedPair_unique E model pp qp

/-- The omega-padded family of subsets of an ordinal has a bijective copy
whose members are subsets of one internally constructed ordinal. -/
theorem exists_ordinalCodedPadding (model : Models E ZF)
    {characters w padded indices : M}
    (hw : Realize E ![w] (omega 0))
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ a, E a characters → ∀ x, E x a → E x indices)
    (paddedCart : Realize E ![padded, characters, w] (cartesian 0 1 2)) :
    ∃ codeOrdinal codes f, Realize E ![codeOrdinal] (ordinal 0) ∧
      (∀ code, E code codes → ∀ x, E x code → E x codeOrdinal) ∧
      Realize E ![f, padded, codes] (injection 0 1 2) ∧
      Realize E ![f, padded, codes] (surjection 0 1 2) := by
  have ordinalW := omega_is_ordinal E model hw
  obtain ⟨family, familySpec⟩ := unorderedPair_exists E model indices w
  obtain ⟨base, ordinalBase, cover⟩ := exists_ordinalCover E model (s := family) (by
    intro x hx
    rcases (familySpec x).mp hx with eq | eq
    · exact eq.symm ▸ ordinalIndices
    · exact eq.symm ▸ ordinalW)
  have indicesIn : E indices base := cover indices ((familySpec indices).mpr (.inl rfl))
  have wIn : E w base := cover w ((familySpec w).mpr (.inr rfl))
  have indicesSub (x : M) (hx : E x indices) : E x base := ordinal_transitive E ordinalBase indicesIn hx
  have omegaSub (x : M) (hx : E x w) : E x base := ordinal_transitive E ordinalBase wIn hx
  obtain ⟨zero, zeroIn, zeroEmpty⟩ := ((realize_omega E ![w] 0).mp hw).1.1
  obtain ⟨one, oneIn, oneSpec⟩ := ((realize_omega E ![w] 0).mp hw).1.2 zero zeroIn
  have distinct : zero ≠ one := by
    intro eq
    exact zeroEmpty zero (eq.symm ▸ (oneSpec zero).mpr (.inr rfl))
  obtain ⟨columns, columnsCart⟩ := exists_cartesian E model base base
  obtain ⟨columnPower, codeGraph, columnPowerSpec, codeInjection⟩ :=
    exists_paddedPairCodeGraph E model paddedCart columnsCart charactersSub indicesSub omegaSub
      (omegaSub zero zeroIn) (omegaSub one oneIn) distinct
  have columnWO := wellorderable_ordinalProduct E model ordinalBase ordinalBase columnsCart
  obtain ⟨codeOrdinal, ordinalSpec, embedding, embeddingInj⟩ :=
    (realize_wellorderable E ![columns] 0).mp columnWO
  obtain ⟨power, powerSpec⟩ := exists_powerSet E model codeOrdinal
  obtain ⟨lift, liftInj, _⟩ := powerSet_imageInjection E model columnPowerSpec powerSpec embeddingInj
  obtain ⟨g, gInj⟩ := injects_trans E model ⟨codeGraph, codeInjection⟩ ⟨lift, liftInj⟩
  have gi := (realize_injection E ![g, padded, power] 0 1 2).mp gInj
  have gm := (realize_mapsTo E ![g, padded, power] 0 1 2).mp gi.1
  obtain ⟨codes, codesSpec⟩ := exists_image E model gm.1 (fun x hx => hx)
  have into : Realize E ![g, padded, codes] (mapsTo 0 1 2) :=
    (realize_mapsTo E ![g, padded, codes] 0 1 2).mpr
      ⟨gm.1, fun x y hx edge => (codesSpec y).mpr ⟨x, hx, edge⟩⟩
  have gCodesInj : Realize E ![g, padded, codes] (injection 0 1 2) :=
    (realize_injection E ![g, padded, codes] 0 1 2).mpr ⟨into, gi.2⟩
  have gCodesSurj : Realize E ![g, padded, codes] (surjection 0 1 2) :=
    (realize_surjection E ![g, padded, codes] 0 1 2).mpr ⟨into, fun y hy => (codesSpec y).mp hy⟩
  refine ⟨codeOrdinal, codes, g, ordinalSpec, ?_, gCodesInj, gCodesSurj⟩
  intro code hc x hx
  obtain ⟨p, hp, edge⟩ := (codesSpec code).mp hc
  exact (powerSpec code).mp (gm.2 p code hp edge) x hx

/-- The encoded field-basis hypothesis yields finite disjoint nonempty
allocations for every internal family of subsets of an ordinal. -/
theorem bases_allocate_ordinalCharacters (model : Models E ZF)
    {scalars scalarSquare scalarAdd scalarMul scalarZero one indices characters : M}
    (field : InternalFields.FieldTable E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (bases : BasesForField E scalars scalarSquare scalarAdd scalarMul scalarZero one)
    (ordinalIndices : Realize E ![indices] (ordinal 0))
    (charactersSub : ∀ c, E c characters → ∀ i, E i c → E i indices) :
    ∃ basis allocation, Realize E ![allocation, characters] (functionOn 0 1) ∧
      (∀ c set, E c characters → EdgeSpec E allocation c set →
        Realize E ![set] finiteFormula ∧ (∃ b, E b set) ∧ ∀ b, E b set → E b basis) ∧
      ∀ a b as bs x, E a characters → E b characters →
        EdgeSpec E allocation a as → EdgeSpec E allocation b bs → E x as → E x bs → a = b := by
  obtain ⟨w, wInductive, least⟩ := exists_omega E model
  have hw := (realize_omega E ![w] 0).mpr ⟨wInductive, least⟩
  obtain ⟨padded, paddedCart⟩ := exists_cartesian E model characters w
  obtain ⟨ordinal, codes, f, ordinalSpec, codesSub, codeInj, codeSurj⟩ :=
    exists_ordinalCodedPadding E model hw ordinalIndices charactersSub paddedCart
  exact bases_allocate_of_coded_padding E model field bases hw paddedCart ordinalSpec codesSub codeInj codeSurj

#print axioms exists_paddedPairCodeGraph
#print axioms exists_ordinalCodedPadding
#print axioms bases_allocate_ordinalCharacters

end OAI.PartitionConsistency.InternalPaddedCharacterCodes
