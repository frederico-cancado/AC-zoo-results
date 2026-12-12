import InternalFinitePowerGraph

/-! First-order ZF derivation of finite powerset existence. -/

namespace OAI.PartitionConsistency.InternalFinitePowerExistence

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations InternalSetOperations
open InternalFiniteSets InternalFinitePowerSet InternalPowerSets

variable {M : Type*} (E : M → M → Prop)

/-- Every finite set has a finite power set. -/
def finitePowerSetExists : Sentence :=
  .all ((finiteSet 0).imp (.ex ((powerSetOf 0 1).conj (finiteSet 1))))

theorem realize_finitePowerSetExists (model : Models E ZF) : Realize E Fin.elim0 finitePowerSetExists := by
  intro s hs
  have finite : Realize E ![s] finiteFormula := by
    exact (realize_finiteSet E (Fin.snoc Fin.elim0 s) 0).mp hs
  obtain ⟨p, power⟩ := exists_powerSet E model s
  have finiteP := finite_powerSet E model finite power
  have powerMeaning := (realize_powerSetOf E (Fin.snoc (Fin.snoc Fin.elim0 s) p) 0 1).mpr power
  have finiteMeaning := (realize_finiteSet E (Fin.snoc (Fin.snoc Fin.elim0 s) p) 1).mpr finiteP
  exact ⟨p, powerMeaning, finiteMeaning⟩

/-- A finite first-order derivation from ZF, obtained via completeness. -/
theorem derives_finitePowerSetExists : ∃ n, Derives (ZF.at n) (rename Fin.elim0 finitePowerSetExists) := by
  classical
  let T : Theory := insert finitePowerSetExists.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model finitePowerSetExists.neg (Set.mem_insert _ _) (realize_finitePowerSetExists member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

#print axioms derives_finitePowerSetExists

end OAI.PartitionConsistency.InternalFinitePowerExistence
