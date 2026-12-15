import InternalSignedWordSupport

/-!
# Finitely many disjoint blocks meet a finite set

The set of blocks touched by an internal finite set is internally finite
when the blocks are pairwise disjoint. Replacement uses each point's unique
owner and does not choose points from the blocks.
-/

namespace OAI.PartitionConsistency.InternalFiniteTouchedBlocks

open Formula SetLanguage InternalGraphs InternalSlices InternalAntichains InternalGraphOperations
  InternalWordCodes InternalFiniteRanges InternalSignedWordSupport

variable {M : Type*} (E : M → M → Prop)

def hasOwner : Formula 2 := .ex ((Formula.mem 2 0).conj (Formula.mem 1 2))

theorem realize_hasOwner (blocks x : M) :
    Realize E (Fin.snoc ![blocks] x) hasOwner ↔ ∃ block, E block blocks ∧ E x block := by
  simp [hasOwner, Realize, Fin.snoc, Fin.castLT]

def ownerRelation : Formula 3 := (Formula.mem 2 0).conj (Formula.mem 1 2)

theorem realize_ownerRelation (blocks x block : M) :
    Realize E (Fin.snoc (Fin.snoc ![blocks] x) block) ownerRelation ↔ E block blocks ∧ E x block := by
  rfl

/-- Pairwise disjoint internal blocks meeting a finite internal set form an
internal finite set of blocks. -/
theorem exists_finiteTouchedBlocks (model : Models E ZF) {blocks support : M}
    (finite : Realize E ![support] finiteFormula)
    (disjoint : ∀ a b x, E a blocks → E b blocks → E x a → E x b → a = b) :
    ∃ touched, Realize E ![touched] finiteFormula ∧
      ∀ block, E block touched ↔ E block blocks ∧ ∃ x, E x support ∧ E x block := by
  obtain ⟨hit, hitSpec⟩ := (realize_separation E hasOwner).mp
    (model _ (IsZFAxiom.separation hasOwner)) ![blocks] support
  have hitMeaning (x : M) : E x hit ↔ E x support ∧ ∃ block, E block blocks ∧ E x block :=
    (hitSpec x).trans (and_congr_right fun _ => realize_hasOwner E blocks x)
  have hitFinite : Realize E ![hit] finiteFormula :=
    finite_of_subset E model finite fun x hx => ((hitMeaning x).mp hx).1
  have total (x : M) (hx : E x hit) : ∃! block,
      Realize E (Fin.snoc (Fin.snoc ![blocks] x) block) ownerRelation := by
    obtain ⟨_, block, inBlocks, member⟩ := (hitMeaning x).mp hx
    refine ⟨block, (realize_ownerRelation E blocks x block).mpr ⟨inBlocks, member⟩, ?_⟩
    intro other h
    obtain ⟨otherIn, otherMember⟩ := (realize_ownerRelation E blocks x other).mp h
    exact disjoint other block x otherIn inBlocks otherMember member
  obtain ⟨owner, on, edges⟩ := exists_functionGraph E model ownerRelation ![blocks] hit total
  have ownerSpec (x block : M) : EdgeSpec E owner x block ↔
      E x hit ∧ E block blocks ∧ E x block :=
    (realize_edge E ![owner, x, block] 0 1 2).symm.trans (edges x block)
  obtain ⟨touched, touchedSpec⟩ := exists_image E model on (fun _ h => h)
  have finiteTouched := finite_image_of_finite_domain E model on hitFinite touchedSpec
  refine ⟨touched, finiteTouched, ?_⟩
  intro block
  rw [touchedSpec block]
  constructor
  · rintro ⟨x, _, edge⟩
    obtain ⟨inHit, inBlocks, member⟩ := (ownerSpec x block).mp edge
    exact ⟨inBlocks, x, ((hitMeaning x).mp inHit).1, member⟩
  · rintro ⟨inBlocks, x, inSupport, member⟩
    have inHit := (hitMeaning x).mpr ⟨inSupport, block, inBlocks, member⟩
    exact ⟨x, inHit, (ownerSpec x block).mpr ⟨inHit, inBlocks, member⟩⟩

/-- A finite internal signed word touches only finitely many pairwise disjoint
internal blocks of generators. -/
theorem signedWord_touches_finitelyManyBlocks (model : Models E ZF)
    {w signs generators alphabet code blocks : M}
    (omegaSpec : Realize E ![w] (omega 0))
    (alphabetCart : Realize E ![alphabet, signs, generators] (cartesian 0 1 2))
    (wordSpec : Realize E ![w, alphabet, code] (wordCode 0 1 2))
    (disjoint : ∀ a b x, E a blocks → E b blocks → E x a → E x b → a = b) :
    ∃ length word generatorSupport touched,
      E length w ∧ OrderedPairSpec E code length word ∧
      Realize E ![word, length, alphabet] (mapsTo 0 1 2) ∧
      Realize E ![generatorSupport] finiteFormula ∧ Realize E ![touched] finiteFormula ∧
      (∀ generator, E generator generatorSupport ↔ E generator generators ∧
        ∃ i letter sign, E i length ∧ EdgeSpec E word i letter ∧ OrderedPairSpec E letter sign generator) ∧
      ∀ block, E block touched ↔ E block blocks ∧ ∃ x, E x generatorSupport ∧ E x block := by
  obtain ⟨length, word, support, lengthIn, pair, wordMap, finite, supportSpec⟩ :=
    exists_signedWordGeneratorSupport E model omegaSpec alphabetCart wordSpec
  obtain ⟨touched, touchedFinite, touchedSpec⟩ := exists_finiteTouchedBlocks E model finite disjoint
  exact ⟨length, word, support, touched, lengthIn, pair, wordMap, finite, touchedFinite, supportSpec, touchedSpec⟩

end OAI.PartitionConsistency.InternalFiniteTouchedBlocks
