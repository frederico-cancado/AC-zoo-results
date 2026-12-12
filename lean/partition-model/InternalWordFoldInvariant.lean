import InternalWordFoldSimulation
import InternalPivotEliminationOperation

/-! First-order invariants of internal finite-word fold runs. -/

namespace OAI.PartitionConsistency.InternalWordFoldInvariant

open Formula SetLanguage InternalGraphs InternalAntichains InternalSlices InternalGraphOperations
open InternalFiniteSets InternalOmegaInduction InternalOmegaBounds InternalOrdinalOrder InternalOrdinalBounds
open InternalWordCodes InternalWordOperations InternalWordInduction InternalWordFold
open InternalFunctionVectorSpace InternalFields InternalScalarActionLaws InternalPointwiseLaws
open InternalSubspaceCosets InternalPivotEliminationOperation

variable {M : Type*} (E : M → M → Prop)

private def traceInvariant {n : ℕ} (p : Formula (n + 1)) : Formula (n + 3) :=
  let k : Fin (n + 4) := (Fin.last n).castSucc.castSucc.castSucc
  let trace : Fin (n + 4) := (Fin.last (n + 1)).castSucc.castSucc
  let index : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let state : Fin (n + 4) := Fin.last (n + 3)
  let env : Fin (n + 1) → Fin (n + 4) :=
    Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc) state
  .all (((Formula.mem index k).conj (edge trace index state)).imp (rename env p))

private theorem realize_traceInvariant {n : ℕ} (p : Formula (n + 1)) (params : Fin n → M)
    (k trace index : M) :
    Realize E (Fin.snoc (Fin.snoc (Fin.snoc params k) trace) index) (traceInvariant p) ↔
      ∀ state, E index k → EdgeSpec E trace index state → Realize E (Fin.snoc params state) p := by
  have env (state : M) :
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc params k) trace) index) state) ∘
        Fin.snoc (fun i : Fin n => i.castSucc.castSucc.castSucc.castSucc) (Fin.last (n + 3)) =
          Fin.snoc params state := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  simp only [traceInvariant, Realize, realize_rename, realize_edge, Fin.snoc_castSucc, Fin.snoc_last, env]
  exact forall_congr' fun _ => and_imp

/-- Every state of an internal finite run satisfies a first-order invariant
that holds initially and is preserved by each letter actually in the word. -/
theorem wordRun_preserves_formula {n : ℕ} (model : Models E ZF)
    (p : Formula (n + 1)) (params : Fin n → M)
    {w alphabet op states initial length word k trace : M}
    (hOmega : Realize E ![w] (omega 0)) (lengthIn : E length w)
    (wordMap : Realize E ![word, length, alphabet] (mapsTo 0 1 2))
    (run : RunOn E op states initial length word k trace)
    (base : Realize E (Fin.snoc params initial) p)
    (step : ∀ i state letter next, E i length → E state states → EdgeSpec E word i letter →
      Realize E (Fin.snoc params state) p → StepValue E op state letter next →
        Realize E (Fin.snoc params next) p) :
    ∀ i, E i k → ∀ state, EdgeSpec E trace i state → Realize E (Fin.snoc params state) p := by
  obtain ⟨k', hk', nextK⟩ := ((realize_omega E ![w] 0).mp hOmega).1.2 length lengthIn
  have kIn : E k w := (successor_unique E model run.1 nextK).symm ▸ hk'
  have ordW := omega_is_ordinal E model hOmega
  have ordK := ordinal_of_mem E model ordW kIn
  have wordInfo := (realize_mapsTo E ![word, length, alphabet] 0 1 2).mp wordMap
  have traceInfo := (realize_mapsTo E ![trace, k, states] 0 1 2).mp run.2.1
  let invariantParams : Fin (n + 2) → M := Fin.snoc (Fin.snoc params k) trace
  have all := omega_induction E model hOmega (traceInvariant p) invariantParams (by
    intro i _ empty
    apply (realize_traceInvariant E p params k trace i).mpr
    intro state hi edge
    obtain ⟨_, _, unique⟩ := ((realize_functionOn E ![trace, k] 0 1).mp traceInfo.1).2 i hi
    have same := (unique state edge).trans (unique initial (run.2.2.1 i empty)).symm
    exact same.symm ▸ base) (by
    intro i j _ _ successor ih
    apply (realize_traceInvariant E p params k trace j).mpr
    intro next hj edgeNext
    have hiK := ordinal_transitive E ordK hj ((successor i).mpr (.inr rfl))
    have hiLength : E i length := ((run.1 i).mp hiK).elim id (fun eq => by
      subst length
      have same := successor_unique E model successor run.1
      exact (mem_irrefl E model k (same ▸ hj)).elim)
    obtain ⟨state, stateEdge, _⟩ := ((realize_functionOn E ![trace, k] 0 1).mp traceInfo.1).2 i hiK
    obtain ⟨letter, letterEdge, _⟩ := ((realize_functionOn E ![word, length] 0 1).mp wordInfo.1).2 i hiLength
    have old := (realize_traceInvariant E p params k trace i).mp ih state hiK stateEdge
    exact step i state letter next hiLength (traceInfo.2 i state hiK stateEdge) letterEdge old
      (run.2.2.2 i j state letter next hiLength successor stateEdge letterEdge edgeNext))
  intro i hi state edge
  exact (realize_traceInvariant E p params k trace i).mp (all i (ordinal_transitive E ordW kIn hi)) state hi edge

/-- The result of an internal word fold satisfies every such invariant. -/
theorem wordFold_preserves_formula {n : ℕ} (model : Models E ZF)
    (p : Formula (n + 1)) (params : Fin n → M)
    {w alphabet op states initial code result length word : M}
    (hOmega : Realize E ![w] (omega 0))
    (pair : OrderedPairSpec E code length word)
    (fold : WordFold E w alphabet op states initial code result)
    (base : Realize E (Fin.snoc params initial) p)
    (step : ∀ i state letter next, E i length → E state states → EdgeSpec E word i letter →
      Realize E (Fin.snoc params state) p → StepValue E op state letter next →
        Realize E (Fin.snoc params next) p) :
    Realize E (Fin.snoc params result) p := by
  obtain ⟨n', word', trace, wordRun, pair', finalEdge⟩ := fold
  obtain ⟨sameN, sameWord⟩ := orderedPair_injective E pair' pair
  subst n'
  subst word'
  obtain ⟨n', word', k, hn, pair', wordMap, run⟩ := wordRun
  obtain ⟨sameN, sameWord⟩ := orderedPair_injective E pair' pair
  subst n'
  subst word'
  exact wordRun_preserves_formula E model p params hOmega hn wordMap run base step
    length ((run.1 length).mpr (.inr rfl)) result finalEdge

private def stableAt : Formula 4 := (Formula.mem 3 0).conj (edge 3 1 2)

private theorem realize_stableAt (subspace coordinate value vector : M) :
    Realize E (Fin.snoc ![subspace, coordinate, value] vector) stableAt ↔
      E vector subspace ∧ EdgeSpec E vector coordinate value := by
  simp [stableAt, Realize, realize_edge]

/-- A finite sequence of normalized pivot clearings stays in the subspace
and preserves any coordinate where every clearing row is zero. -/
theorem pivotClearFold_preserves_coordinate (model : Models E ZF)
    {w domain scalars scalarSquare add mul zero one vectors vectorAdd zeroVector action
      alphabet operation subspace initial code result length word fixed value : M}
    (hOmega : Realize E ![w] (omega 0))
    (field : FieldTable E scalars scalarSquare add mul zero one)
    (actionSpec : ActionSpec E domain scalars vectors mul action)
    (pointwise : PointwiseSpec E domain scalars vectors add vectorAdd)
    (sub : SubspaceClosure E scalars vectors vectorAdd zeroVector action subspace)
    (operationSpec : ∀ vector letter pivot row result, E vector vectors → E pivot domain → E row vectors →
      OrderedPairSpec E letter pivot row → (StepValue E operation vector letter result ↔
        PivotClear E scalars add zero action vectorAdd vector pivot row result))
    (pair : OrderedPairSpec E code length word)
    (fold : WordFold E w alphabet operation vectors initial code result)
    (initialSub : E initial subspace) (fixedIn : E fixed domain)
    (initialValue : EdgeSpec E initial fixed value)
    (letters : ∀ i letter, E i length → EdgeSpec E word i letter →
      ∃ pivot row, E pivot domain ∧ E row subspace ∧ OrderedPairSpec E letter pivot row ∧
        EdgeSpec E row pivot one ∧ EdgeSpec E row fixed zero) :
    E result subspace ∧ EdgeSpec E result fixed value := by
  apply (realize_stableAt E subspace fixed value result).mp
  apply wordFold_preserves_formula E model stableAt ![subspace, fixed, value] hOmega pair fold
    ((realize_stableAt E subspace fixed value initial).mpr ⟨initialSub, initialValue⟩)
  intro i state letter next hi stateIn wordEdge invariant operationStep
  obtain ⟨stateSub, stateValue⟩ := (realize_stableAt E subspace fixed value state).mp invariant
  obtain ⟨pivot, row, pivotIn, rowSub, letterPair, rowOne, rowZero⟩ := letters i letter hi wordEdge
  have clear := (operationSpec state letter pivot row next stateIn pivotIn (sub.subset row rowSub) letterPair).mp operationStep
  obtain ⟨nextSub, _, preserve⟩ :=
    pivotClear_normalized_properties E model field actionSpec pointwise sub pivotIn stateSub rowSub rowOne clear
  exact (realize_stableAt E subspace fixed value next).mpr
    ⟨nextSub, preserve fixed value fixedIn rowZero stateValue⟩

#print axioms wordRun_preserves_formula
#print axioms wordFold_preserves_formula
#print axioms pivotClearFold_preserves_coordinate

end OAI.PartitionConsistency.InternalWordFoldInvariant
