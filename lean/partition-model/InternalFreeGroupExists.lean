import InternalFreeUniversalProperty

/-!
# First-order ZF proves that every set generates a free group

The internal free-group construction gives a closed sentence in the
membership language. Countable-model completeness yields a finite formal
derivation from ZF.
-/

namespace OAI.PartitionConsistency.InternalFreeGroupExists

open Formula SetLanguage InternalGraphs InternalSlices InternalGraphOperations
open InternalGroupTable InternalEvaluationHomomorphism InternalFreeUniversalProperty

variable {M : Type*} (E : M → M → Prop)

private def extendsAsHomomorphism {n : ℕ}
    (source carrier op targetOp zero unit genMap input hom : Fin n) : Formula n :=
  (groupHomomorphism source carrier op targetOp zero unit hom).conj (extendsGeneratorMap genMap input hom)

private def extendsUniquely : Formula 11 :=
  .ex ((extendsAsHomomorphism 1 6 3 8 4 9 5 10 11).conj
    (.all ((extendsAsHomomorphism 1 6 3 8 4 9 5 10 12).imp (Formula.equal 12 11))))

private def universalProperty : Formula 6 :=
  .all (.all (.all (.all (.all ((groupTable 6 7 8 9).imp
    ((mapsTo 10 0 6).imp extendsUniquely))))))

/-- Existence of a group with the free universal property and an injective
generator map, for each set of generators. -/
def freeGroupsExist : Sentence :=
  .all (.ex (.ex (.ex (.ex (.ex ((groupTable 1 2 3 4).conj
    ((injection 5 0 1).conj universalProperty)))))))

private theorem realize_extendsUniquely
    (generators source square op zero genMap carrier targetSquare targetOp unit assignment : M) :
    Realize E ![generators, source, square, op, zero, genMap, carrier, targetSquare, targetOp, unit, assignment]
      extendsUniquely ↔
      ∃! hom, GroupHomomorphism E source carrier op targetOp zero unit hom ∧
        ExtendsGeneratorMap E genMap assignment hom := by
  simp only [extendsUniquely, extendsAsHomomorphism, Realize, realize_groupHomomorphism,
    realize_extendsGeneratorMap, ExistsUnique]
  rfl

theorem realize_freeGroupsExist (model : Models E ZF) : Realize E Fin.elim0 freeGroupsExist := by
  intro generators
  obtain ⟨source, square, op, zero, genMap, group, inj, universality⟩ :=
    exists_freeGroup_in_model E model generators
  refine ⟨source, square, op, zero, genMap, ?_, ?_, ?_⟩
  · exact (realize_groupTable E _ 1 2 3 4).mpr
      ((realize_groupTable E ![source, square, op, zero] 0 1 2 3).mp group)
  · exact (realize_injection E _ 5 0 1).mpr
      ((realize_injection E ![genMap, generators, source] 0 1 2).mp inj)
  · intro carrier targetSquare targetOp unit targetAssign targetGroup assignment
    have sameTarget : Realize E ![carrier, targetSquare, targetOp, unit] (groupTable 0 1 2 3) :=
      (realize_groupTable E _ 0 1 2 3).mpr ((realize_groupTable E _ 6 7 8 9).mp targetGroup)
    have sameAssignment : Realize E ![targetAssign, generators, carrier] (mapsTo 0 1 2) :=
      (realize_mapsTo E _ 0 1 2).mpr ((realize_mapsTo E _ 10 0 6).mp assignment)
    have extension := (realize_extendsUniquely E generators source square op zero genMap
      carrier targetSquare targetOp unit targetAssign).mpr
      (universality carrier targetSquare targetOp unit targetAssign sameTarget sameAssignment)
    have sameEnv : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 generators)
          source) square) op) zero) genMap) carrier) targetSquare) targetOp) unit) targetAssign : Fin 11 → M) =
        ![generators, source, square, op, zero, genMap, carrier, targetSquare, targetOp, unit, targetAssign] := by
      funext i
      fin_cases i <;> rfl
    exact sameEnv.symm ▸ extension

/-- A finite first-order derivation of the existence of free groups in ZF. -/
theorem derives_freeGroupsExist : ∃ n, Derives (ZF.at n) (rename Fin.elim0 freeGroupsExist) := by
  classical
  let T : Theory := insert freeGroupsExist.neg ZF
  have inconsistent : ¬ Consistent T := by
    intro consistent
    obtain ⟨_, _, _, member, model⟩ := Completeness.exists_countable_model consistent
    have zf : Models member ZF := fun p hp => model p (Set.mem_insert_of_mem _ hp)
    exact model freeGroupsExist.neg (Set.mem_insert _ _) (realize_freeGroupsExist member zf)
  have derivation : ∃ n, Derives (T.at n) .bot := by
    by_contra h
    exact inconsistent (fun n contradiction => h ⟨n, contradiction⟩)
  obtain ⟨n, contradiction⟩ := derivation
  refine ⟨n, Derives.classical (contradiction.weaken ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  rcases Set.mem_insert_iff.mp hq with rfl | hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end OAI.PartitionConsistency.InternalFreeGroupExists
