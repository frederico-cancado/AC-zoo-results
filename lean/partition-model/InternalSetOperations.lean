import InternalSlices

/-!
# Bounded constructions in the internal set language

These constructions supply internal bounds for families of graphs. They apply
in arbitrary models of ZF, using the model's Union, Power Set and Separation.
-/

namespace OAI.PartitionConsistency.InternalSetOperations

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices

variable {M : Type*} (E : M → M → Prop)

theorem exists_union (model : Models E ZF) (a : M) :
    ∃ u, ∀ x, E x u ↔ ∃ y, E y a ∧ E x y := by
  have axiomTrue := model union IsZFAxiom.union
  have atA : Realize E (Fin.snoc Fin.elim0 a) (.ex (.all
    ((Formula.mem 2 1).iff (.ex ((Formula.mem 3 0).conj (Formula.mem 2 3)))))) := axiomTrue a
  obtain ⟨u, hu⟩ := atA
  exact ⟨u, fun x => ⟨(hu x).1, (hu x).2⟩⟩

theorem exists_powerSet (model : Models E ZF) (a : M) :
    ∃ p, ∀ x, E x p ↔ ∀ y, E y x → E y a := by
  have axiomTrue := model powerSet IsZFAxiom.powerSet
  have atA : Realize E (Fin.snoc Fin.elim0 a) (.ex (.all
    ((Formula.mem 2 1).iff (subset 2 0)))) := axiomTrue a
  obtain ⟨p, hp⟩ := atA
  exact ⟨p, fun x => Iff.trans ⟨(hp x).1, (hp x).2⟩ (realize_subset E _ 2 0)⟩

theorem exists_binaryUnion (model : Models E ZF) (a b : M) :
    ∃ u, ∀ x, E x u ↔ E x a ∨ E x b := by
  obtain ⟨pair, hp⟩ := unorderedPair_exists E model a b
  obtain ⟨u, hu⟩ := exists_union E model pair
  refine ⟨u, fun x => (hu x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, hx⟩
    rcases (hp y).mp hy with h | h
    · exact .inl (h ▸ hx)
    · exact .inr (h ▸ hx)
  · intro hx
    exact hx.elim (fun ha => ⟨a, (hp a).mpr (.inl rfl), ha⟩)
      (fun hb => ⟨b, (hp b).mpr (.inr rfl), hb⟩)

theorem exists_cartesian (model : Models E ZF) (a b : M) :
    ∃ c, Realize E ![c, a, b] (cartesian 0 1 2) := by
  obtain ⟨u, hu⟩ := exists_binaryUnion E model a b
  obtain ⟨p, hp⟩ := exists_powerSet E model u
  obtain ⟨q, hq⟩ := exists_powerSet E model p
  let φ : Formula 3 := productMember 0 1 2
  obtain ⟨c, hc⟩ := (SetLanguage.realize_separation E φ).mp
    (model _ (IsZFAxiom.separation φ)) ![a, b] q
  refine ⟨c, (realize_cartesian E ![c, a, b] 0 1 2).mpr fun z => ?_⟩
  have specification := realize_productMember E (Fin.snoc ![a, b] z) 0 1 2
  refine ⟨fun hz => specification.mp ((hc z).mp hz).2, ?_⟩
  intro pair
  refine (hc z).mpr ⟨?_, specification.mpr pair⟩
  obtain ⟨x, y, hx, hy, s, d, hs, hd, hz⟩ := pair
  have xs := (hu x).mpr (.inl hx)
  have ys := (hu y).mpr (.inr hy)
  have sing : E s p := (hp s).mpr fun t ht => ((hs t).mp ht).elim (· ▸ xs) (· ▸ xs)
  have doub : E d p := (hp d).mpr fun t ht => ((hd t).mp ht).elim (· ▸ xs) (· ▸ ys)
  exact (hq z).mpr fun t ht => ((hz t).mp ht).elim (· ▸ sing) (· ▸ doub)

/-- Every function from `A` into a subset of `X` belongs to the internal
powerset of `A × X`, independently of the size of its codomain. -/
theorem graph_mem_cartesianPowerSet {f A T X C P : M}
    (hMaps : Realize E ![f, A, T] (mapsTo 0 1 2))
    (hSub : ∀ x, E x T → E x X)
    (hCart : Realize E ![C, A, X] (cartesian 0 1 2))
    (hPower : ∀ z, E z P ↔ ∀ v, E v z → E v C) : E f P := by
  have maps := (realize_mapsTo E ![f, A, T] 0 1 2).mp hMaps
  have form := (realize_functionOn E ![f, A] 0 1).mp maps.1
  have elements := (realize_cartesian E ![C, A, X] 0 1 2).mp hCart
  refine (hPower f).mpr fun p hp => ?_
  obtain ⟨a, ha, z, hPair⟩ := form.1 p hp
  exact (elements p).mpr ⟨a, z, ha, hSub z (maps.2 a z ha ⟨p, hp, hPair⟩), hPair⟩

end OAI.PartitionConsistency.InternalSetOperations
