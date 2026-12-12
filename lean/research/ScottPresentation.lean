import Scott
open Diagonals

namespace Scott

/-- An explicit finite presentation in one universe for each factor. -/
structure Factor where
  Ty : Type
  ops : GroupOps Ty
  dec : DecidableEq Ty
  elems : List Ty
  covers : ∀ s, s ∈ elems
  simple : @Simple Ty ops
  nonabelian : @Nonabelian Ty ops

instance (a : Factor) : GroupOps a.Ty := a.ops
instance (a : Factor) : DecidableEq a.Ty := a.dec

inductive Shape : Type 1 where
  | empty
  | add (old : Shape) (last : Factor)

namespace Shape
def Tuple : Shape → Type
  | .empty => Unit
  | .add l a => Tuple l × a.Ty

instance : GroupOps Unit where
  one := ()
  mul _ _ := ()
  inv _ := ()
  assoc _ _ _ := rfl
  one_mul x := by cases x; rfl
  mul_one x := by cases x; rfl
  inv_mul _ := rfl
  mul_inv _ := rfl

instance tupleOps (l : Shape) : GroupOps (Tuple l) :=
  match l with
  | .empty => inferInstanceAs (GroupOps Unit)
  | .add t a => @prodOps (Tuple t) a.Ty (tupleOps t) a.ops

def Slot : Shape → Type
  | .empty => Empty
  | .add t _ => Option (Slot t)

def factor : (l : Shape) → Slot l → Factor
  | .empty, i => nomatch i
  | .add _ a, none => a
  | .add t _, some i => factor t i

def read : (l : Shape) → (x : Tuple l) → (i : Slot l) → (factor l i).Ty
  | .empty, _, i => nomatch i
  | .add _ _, x, none => x.2
  | .add t _, x, some i => read t x.1 i

end Shape

/-- A full-strip presentation. Each coordinate is an isomorphic copy of EXACTLY
    one of the independent parameter factors. Every parameter is used, and
    precisely all simultaneous evaluations of those parameters lie in H. -/
structure Presentation (l : Shape) (H : l.Tuple → Prop) where
  Block : Type
  decBlock : DecidableEq Block
  blocks : List Block
  covers : ∀ b, b ∈ blocks
  kind : Block → Factor
  blockAt : l.Slot → Block
  used : ∀ b, ∃ i, blockAt i = b
  frame : (i : l.Slot) → Frame (kind (blockAt i)).Ty (l.factor i).Ty
  param : Hom ((b : Block) → (kind b).Ty) l.Tuple
  onAxis : ∀ w i, l.read (param.map w) i = (frame i).map (w (blockAt i))
  exactImage : ∀ x : l.Tuple, H x ↔ ∃ w, param.map w = x

def idFrame (a : Factor) : Frame a.Ty a.Ty where
  map := id
  mapMul _ _ := rfl
  mapInv _ := rfl
  unmap := id
  unmapMap _ := rfl
  mapUnmap _ := rfl

theorem ProjectionSub {P S : Type} [GroupOps P] [GroupOps S] {H : P × S → Prop}
    (sub : IsSub H) : IsSub (fun p => ∃ s, H (p,s)) where
  idMem := ⟨unit,sub.idMem⟩
  mulMem := by rintro _ _ ⟨s,hs⟩ ⟨t,ht⟩; exact ⟨s ⋆ t,sub.mulMem hs ht⟩
  invMem := by rintro _ ⟨s,hs⟩; exact ⟨⁻s,sub.invMem hs⟩

def existsInDec {S : Type} (P : S → Prop) [DecidablePred P] :
    (l : List S) → Decidable (∃ s, s ∈ l ∧ P s)
  | [] => isFalse (by rintro ⟨_,h,_⟩; cases h)
  | s::l =>
    if hs : P s then isTrue ⟨s,List.Mem.head _,hs⟩ else
    match existsInDec P l with
    | isTrue ht => isTrue (by obtain ⟨z,hz,hp⟩ := ht; exact ⟨z,List.Mem.tail _ hz,hp⟩)
    | isFalse hn => isFalse (by
        rintro ⟨z,hz,hp⟩
        cases hz with
        | head => exact hs hp
        | tail _ mem => exact hn ⟨z,mem,hp⟩)

def finiteExistsDec {S : Type} (P : S → Prop) [DecidablePred P]
    (l : List S) (covers : ∀ s, s ∈ l) : Decidable (∃ s, P s) :=
  match existsInDec P l with
  | isTrue h => isTrue (by obtain ⟨s,_,hs⟩ := h; exact ⟨s,hs⟩)
  | isFalse h => isFalse (by rintro ⟨s,hs⟩; exact h ⟨s,covers s,hs⟩)

namespace Presentation

def empty (H : Shape.empty.Tuple → Prop) (sub : IsSub H) : Presentation .empty H where
  Block := Empty
  decBlock a := nomatch a
  blocks := []
  covers a := nomatch a
  kind a := nomatch a
  blockAt a := nomatch a
  used a := nomatch a
  frame a := nomatch a
  param := {map := fun _ => (), mapMul := fun _ _ => rfl, mapInv := fun _ => rfl}
  onAxis _ i := nomatch i
  exactImage := by
    intro x
    cases x
    exact ⟨fun _ => ⟨(fun b => nomatch b),rfl⟩,fun _ => sub.idMem⟩

variable {l : Shape} {a : Factor} {H : (l.add a).Tuple → Prop}
  (p : Presentation l (fun x => ∃ s, H (x,s)))

/-- Add an independent coordinate to the block partition. -/
def addFree (free : ∀ w s, H (p.param.map w,s)) : Presentation (l.add a) H := by
  let _ := p.decBlock
  let kind' : Option p.Block → Factor := fun b => match b with
    | none => a
    | some e => p.kind e
  let loc : (l.add a).Slot → Option p.Block := fun j => match j with
    | none => none
    | some i => some (p.blockAt i)
  let frame' : (i : (l.add a).Slot) → Frame (kind' (loc i)).Ty ((l.add a).factor i).Ty :=
    fun j => match j with
    | none => idFrame a
    | some i => p.frame i
  let param' : Hom ((b : Option p.Block) → (kind' b).Ty) (l.add a).Tuple := {
    map := fun v => (p.param.map (fun b => v (some b)),v none)
    mapMul := fun _ _ => Prod.ext (p.param.mapMul _ _) rfl
    mapInv := fun _ => Prod.ext (p.param.mapInv _) rfl }
  refine {
    Block := Option p.Block, decBlock := inferInstance, blocks := none::p.blocks.map some,
    covers := ?_, kind := kind', blockAt := loc, used := ?_, frame := frame',
    param := param', onAxis := ?_, exactImage := ?_ }
  · intro b
    cases b with
    | none => exact .head _
    | some e => exact .tail _ (List.mem_map_of_mem (p.covers e))
  · intro b
    cases b with
    | none => exact ⟨none,rfl⟩
    | some e => obtain ⟨i,hi⟩ := p.used e; exact ⟨some i, congrArg some hi⟩
  · intro w i
    cases i with
    | none => rfl
    | some i => exact p.onAxis _ i
  · rintro ⟨x,s⟩
    constructor
    · intro hx
      obtain ⟨w,hw⟩ := (p.exactImage x).mp ⟨s,hx⟩
      let v : (b : Option p.Block) → (kind' b).Ty := fun b => match b with
        | none => s
        | some b => w b
      exact ⟨v, Prod.ext hw rfl⟩
    · rintro ⟨w,hw⟩
      rw [← hw]
      exact free (fun b => w (some b)) (w none)

/-- Attach a coordinate via an isomorphism to one existing independent block. -/
def addLinked (b : p.Block) (f : Frame (p.kind b).Ty a.Ty)
    (linked : ∀ w s, H (p.param.map w,s) ↔ f.map (w b) = s) :
    Presentation (l.add a) H := by
  let loc : (l.add a).Slot → p.Block := fun j => match j with
    | none => b
    | some i => p.blockAt i
  let frame' : (i : (l.add a).Slot) → Frame (p.kind (loc i)).Ty ((l.add a).factor i).Ty :=
    fun j => match j with
    | none => f
    | some i => p.frame i
  let param' : Hom ((b : p.Block) → (p.kind b).Ty) (l.add a).Tuple := {
    map := fun v => (p.param.map v,f.map (v b))
    mapMul := fun _ _ => Prod.ext (p.param.mapMul _ _) (f.mapMul _ _)
    mapInv := fun _ => Prod.ext (p.param.mapInv _) (f.mapInv _) }
  refine {
    Block := p.Block, decBlock := p.decBlock, blocks := p.blocks, covers := p.covers,
    kind := p.kind, blockAt := loc, used := ?_, frame := frame', param := param',
    onAxis := ?_, exactImage := ?_ }
  · intro e
    obtain ⟨i,hi⟩ := p.used e
    exact ⟨some i,hi⟩
  · intro w i
    cases i with
    | none => rfl
    | some i => exact p.onAxis w i
  · rintro ⟨x,s⟩
    constructor
    · intro hx
      obtain ⟨w,hw⟩ := (p.exactImage x).mp ⟨s,hx⟩
      exact ⟨w,Prod.ext hw ((linked w s).mp (by rw [hw]; exact hx))⟩
    · rintro ⟨w,hw⟩
      rw [← hw]
      exact (linked w _).mpr rfl
end Presentation


/-- Scott's finite subdirect-product lemma. A subgroup projecting onto every
    coordinate admits a presentation by independent block parameters, with
    each coordinate isomorphic to its block and no unused blocks. -/
theorem scott (l : Shape) (H : l.Tuple → Prop) [DecidablePred H]
    (sub : IsSub H)
    (subdirect : ∀ i (s : (l.factor i).Ty), ∃ x, H x ∧ l.read x i = s) :
    Nonempty (Presentation l H) := by
  induction l with
  | empty => exact ⟨Presentation.empty H sub⟩
  | add l a ih =>
    let oldH : l.Tuple → Prop := fun x => ∃ s : a.Ty, H (x,s)
    let _ : DecidablePred oldH := fun x =>
      letI : DecidablePred (fun s : a.Ty => H (x, s)) := fun s => ‹DecidablePred H› (x, s)
      finiteExistsDec (fun s : a.Ty => H (x,s)) a.elems a.covers
    have subOld : IsSub oldH := ProjectionSub sub
    have ontoOld (i : l.Slot) (s : (l.factor i).Ty) : ∃ x, oldH x ∧ l.read x i = s := by
      obtain ⟨⟨x,t⟩,hx,e⟩ := subdirect (some i) s
      exact ⟨x,⟨t,hx⟩,e⟩
    obtain ⟨p⟩ := ih oldH subOld ontoOld
    let _ : DecidableEq p.Block := p.decBlock
    let R := fun (w : (b : p.Block) → (p.kind b).Ty) (s : a.Ty) => H (p.param.map w,s)
    letI : ∀ w s, Decidable (R w s) := fun w s => ‹DecidablePred H› (p.param.map w, s)
    have rel : RelSub R := {
      idMem := by change H (p.param.map unit,unit); rw [map_id]; exact sub.idMem
      mulMem := by
        intro x y s t hx hy
        change H (p.param.map (x ⋆ y),s ⋆ t)
        rw [p.param.mapMul]
        exact sub.mulMem hx hy
      invMem := by
        intro x s hx
        change H (p.param.map (⁻x),⁻s)
        rw [p.param.mapInv]
        exact sub.invMem hx }
    have ontoLeft (w) : ∃ s, R w s := (p.exactImage _).mpr ⟨w,rfl⟩
    have ontoRight (s : a.Ty) : ∃ w, R w s := by
      obtain ⟨⟨x,t⟩,hx,e⟩ := subdirect none s
      change t = s at e
      subst t
      obtain ⟨w,ew⟩ := (p.exactImage _).mp ⟨s,hx⟩
      exact ⟨w, show H (p.param.map w,s) by rw [ew]; exact hx⟩
    cases full_or_link (fun i => (p.kind i).simple) a.simple a.nonabelian
        p.blocks p.covers (fun i => (p.kind i).elems) (fun i => (p.kind i).covers)
        a.elems a.covers R rel ontoLeft ontoRight with
    | inl all => exact ⟨p.addFree all⟩
    | inr linked =>
      obtain ⟨b,t,eqn,_⟩ := linked
      exact ⟨p.addLinked b t eqn⟩

/-- The independent parameters actually identify the entire subgroup with
    their direct product, because every block occurs in some coordinate. -/
theorem Presentation.param_injective {l : Shape} {H : l.Tuple → Prop} (p : Presentation l H) :
    OneToOne p.param.map := by
  intro v w eqn
  funext b
  obtain ⟨i,hi⟩ := p.used b
  subst b
  have e := congrArg (fun x => l.read x i) eqn
  change l.read (p.param.map v) i = l.read (p.param.map w) i at e
  rw [p.onAxis, p.onAxis] at e
  have h := congrArg (p.frame i).unmap e
  simpa only [(p.frame i).unmapMap] using h

#print axioms scott
#print axioms Presentation.param_injective

namespace Shape
def slots : (l : Shape) → List l.Slot
  | .empty => []
  | .add t _ => none :: (slots t).map some

theorem slots_cover (l : Shape) (i : l.Slot) : i ∈ l.slots := by
  induction l with
  | empty => exact nomatch i
  | add t a ih =>
    cases i with
    | none => exact .head _
    | some j => exact .tail _ (List.mem_map_of_mem (ih j))

theorem read_ext (l : Shape) (x y : l.Tuple) (h : ∀ i, l.read x i = l.read y i) : x = y := by
  induction l with
  | empty => cases x; cases y; rfl
  | add t a ih => exact Prod.ext (ih x.1 y.1 (fun j => h (some j))) (h none)
end Shape

def move {B : Type} (V : B → Type) {b c : B} (e : b = c) (v : V b) : V c := e ▸ v
theorem move_value {B : Type} (V : B → Type) (w : (b : B) → V b) {b c : B} (e : b = c) :
    move V e (w b) = w c := by cases e; rfl

namespace Presentation
variable {l : Shape} {H : l.Tuple → Prop} (p : Presentation l H)

/-- Read a coordinate in its block's parameter group, using the inverse frame. -/
def unpack (x : l.Tuple) (i : l.Slot) := (p.frame i).unmap (l.read x i)
theorem unpack_param (w) (i : l.Slot) : p.unpack (p.param.map w) i = w (p.blockAt i) := by
  simp only [unpack, p.onAxis, (p.frame i).unmapMap]

/-- Equalities only within linked blocks. Transport changes the dependent
    type along equality of two block labels. -/
def Consistent (x : l.Tuple) := ∀ i j (e : p.blockAt i = p.blockAt j),
  move (fun b => (p.kind b).Ty) e (p.unpack x i) = p.unpack x j

/-- Eliminate all auxiliary parameters: the original subgroup is exactly the
    conjunction of its framed pairwise diagonal equations. -/
theorem membership_iff_pairwise (x : l.Tuple) : H x ↔ p.Consistent x := by
  constructor
  · intro hx
    obtain ⟨w,rfl⟩ := (p.exactImage _).mp hx
    intro i j eqn
    rw [p.unpack_param, p.unpack_param]
    exact move_value _ w eqn
  · intro consistent
    let _ := p.decBlock
    let pick := fun b => firstWitness (fun i => p.blockAt i = b) l.slots (by
      obtain ⟨i,h⟩ := p.used b
      exact ⟨i,l.slots_cover i,h⟩)
    let w := fun b => move (fun k => (p.kind k).Ty) (pick b).property (p.unpack x (pick b).val)
    apply (p.exactImage _).mpr
    refine ⟨w,l.read_ext _ _ ?_⟩
    intro i
    rw [p.onAxis]
    have eqn : w (p.blockAt i) = p.unpack x i := consistent _ i (pick _).property
    rw [eqn]
    exact (p.frame i).mapUnmap _

def PairOccurs (i j : l.Slot) (a : (l.factor i).Ty) (b : (l.factor j).Ty) :=
  ∃ x, H x ∧ l.read x i = a ∧ l.read x j = b

/-- A pair of different blocks has full two-factor projection. -/
theorem different_blocks_full {i j : l.Slot} (ne : p.blockAt i ≠ p.blockAt j)
    (a : (l.factor i).Ty) (b : (l.factor j).Ty) : PairOccurs (H := H) i j a b := by
  let _ := p.decBlock
  let u : (c : p.Block) → (p.kind c).Ty := spike (p.blockAt i) ((p.frame i).unmap a)
  let v : (c : p.Block) → (p.kind c).Ty := spike (p.blockAt j) ((p.frame j).unmap b)
  refine ⟨p.param.map (u ⋆ v), (p.exactImage _).mpr ⟨_,rfl⟩,?_,?_⟩
  · rw [p.onAxis]
    change (p.frame i).map (u (p.blockAt i) ⋆ v (p.blockAt i)) = a
    simp only [u,v,spike_self,spike_other (Ne.symm ne),GroupOps.mul_one,(p.frame i).mapUnmap]
  · rw [p.onAxis]
    change (p.frame j).map (u (p.blockAt j) ⋆ v (p.blockAt j)) = b
    simp only [u,v,spike_self,spike_other ne,GroupOps.one_mul,(p.frame j).mapUnmap]

/-- In the same block the pair projection is the graph of transporting the
    earlier coordinate through its inverse frame and the later direct frame. -/
theorem same_block_graph {i j : l.Slot} (e : p.blockAt i = p.blockAt j)
    (a : (l.factor i).Ty) (b : (l.factor j).Ty) :
    PairOccurs (H := H) i j a b ↔
    (p.frame j).map (move (fun c => (p.kind c).Ty) e ((p.frame i).unmap a)) = b := by
  constructor
  · rintro ⟨x,hx,rfl,rfl⟩
    have h := (p.membership_iff_pairwise x).mp hx i j e
    change (p.frame j).map (move (fun c => (p.kind c).Ty) e (p.unpack x i)) = l.read x j
    rw [h]
    exact (p.frame j).mapUnmap _
  · intro hb
    let _ := p.decBlock
    let w : (c : p.Block) → (p.kind c).Ty := spike (p.blockAt i) ((p.frame i).unmap a)
    have ha : w (p.blockAt i) = (p.frame i).unmap a := spike_self _ _
    have h := (move_value _ w e).symm
    rw [ha] at h
    refine ⟨p.param.map w,(p.exactImage _).mpr ⟨w,rfl⟩,?_,?_⟩
    · rw [p.onAxis,ha,(p.frame i).mapUnmap]
    · rw [p.onAxis,h]; exact hb
end Presentation

#print axioms Presentation.membership_iff_pairwise
#print axioms Presentation.different_blocks_full
#print axioms Presentation.same_block_graph

def inverseFrame {a b : Factor} (f : Frame a.Ty b.Ty) : Frame b.Ty a.Ty where
  map := f.unmap
  mapMul x y := by
    have e := f.mapMul (f.unmap x) (f.unmap y)
    rw [f.mapUnmap,f.mapUnmap] at e
    have h := congrArg f.unmap e
    rw [f.unmapMap] at h
    exact h.symm
  mapInv x := by
    have e := f.mapInv (f.unmap x)
    rw [f.mapUnmap] at e
    have h := congrArg f.unmap e
    rw [f.unmapMap] at h
    exact h.symm
  unmap := f.map
  unmapMap := f.mapUnmap
  mapUnmap := f.unmapMap

def composeFrames {a b c : Factor} (f : Frame a.Ty b.Ty) (g : Frame b.Ty c.Ty) :
    Frame a.Ty c.Ty where
  map x := g.map (f.map x)
  mapMul x y := (congrArg g.map (f.mapMul x y)).trans (g.mapMul _ _)
  mapInv x := (congrArg g.map (f.mapInv x)).trans (g.mapInv _)
  unmap z := f.unmap (g.unmap z)
  unmapMap x := (congrArg f.unmap (g.unmapMap (f.map x))).trans (f.unmapMap x)
  mapUnmap z := (congrArg g.map (f.mapUnmap (g.unmap z))).trans (g.mapUnmap z)

def transportFrame {B : Type} (V : B → Factor) {b c : B} (e : b = c) :
    Frame (V b).Ty (V c).Ty := e ▸ idFrame (V b)

theorem transportFrame_map {B : Type} (V : B → Factor) {b c : B} (e : b = c) (x : (V b).Ty) :
    (transportFrame V e).map x = move (fun k => (V k).Ty) e x := by cases e; rfl

namespace Presentation
variable {l : Shape} {H : l.Tuple → Prop} (p : Presentation l H)

def between {i j : l.Slot} (e : p.blockAt i = p.blockAt j) :
    Frame (l.factor i).Ty (l.factor j).Ty :=
  composeFrames (composeFrames (inverseFrame (p.frame i)) (transportFrame p.kind e)) (p.frame j)

theorem between_map {i j : l.Slot} (e : p.blockAt i = p.blockAt j) (a : (l.factor i).Ty) :
    (p.between e).map a =
      (p.frame j).map (move (fun b => (p.kind b).Ty) e ((p.frame i).unmap a)) :=
  congrArg (p.frame j).map (transportFrame_map p.kind e _)

/-- Linkage is intrinsic: in ANY block presentation, the block equivalence is
    exactly the assertion that the two-coordinate projection is an isomorphism
    graph. In particular two presentations give the same equivalence relation. -/
theorem linked_iff_graph (i j : l.Slot) :
    p.blockAt i = p.blockAt j ↔
     ∃ f : Frame (l.factor i).Ty (l.factor j).Ty,
       ∀ a b, PairOccurs (H := H) i j a b ↔ f.map a = b := by
  constructor
  · intro e
    refine ⟨p.between e,fun a b => ?_⟩
    rw [p.between_map]
    exact p.same_block_graph e a b
  · rintro ⟨f,h⟩
    let _ := p.decBlock
    by_cases e : p.blockAt i = p.blockAt j
    · exact e
    · obtain ⟨s,t,ne⟩ := (l.factor j).nonabelian
      have hs := (h unit (s ⋆ t)).mp (p.different_blocks_full e unit _)
      have ht := (h unit (t ⋆ s)).mp (p.different_blocks_full e unit _)
      exact False.elim (ne (hs.symm.trans ht))
end Presentation

#print axioms Presentation.linked_iff_graph

theorem move_trans {B : Type} (V : B → Type) {i j k : B}
    (ij : i = j) (jk : j = k) (x : V i) :
    move V jk (move V ij x) = move V (ij.trans jk) x := by
  cases ij; cases jk; rfl

theorem Presentation.between_self {l : Shape} {H : l.Tuple → Prop} (p : Presentation l H)
    (i : l.Slot) (x : (l.factor i).Ty) : (p.between (i := i) (j := i) rfl).map x = x := by
  rw [p.between_map]
  exact (p.frame i).mapUnmap x

theorem Presentation.between_comp {l : Shape} {H : l.Tuple → Prop} (p : Presentation l H)
    {i j k : l.Slot} (ij : p.blockAt i = p.blockAt j) (jk : p.blockAt j = p.blockAt k)
    (x : (l.factor i).Ty) :
    (p.between jk).map ((p.between ij).map x) = (p.between (ij.trans jk)).map x := by
  simp only [p.between_map, (p.frame j).unmapMap, move_trans]

#print axioms Presentation.between_self
#print axioms Presentation.between_comp

/-- As one proposition: from an unclassified subgroup obtain a block
    presentation, the pairwise membership criterion, the intrinsic block
    relation, and uniqueness of the independent parameters. -/
theorem scott_with_pair_data (l : Shape) (H : l.Tuple → Prop) [DecidablePred H]
    (sub : IsSub H)
    (subdirect : ∀ i (s : (l.factor i).Ty), ∃ x, H x ∧ l.read x i = s) :
    ∃ p : Presentation l H,
      (∀ x, H x ↔ p.Consistent x) ∧
      (∀ i j, p.blockAt i = p.blockAt j ↔
        ∃ f : Frame (l.factor i).Ty (l.factor j).Ty,
          ∀ a b, Presentation.PairOccurs (H := H) i j a b ↔ f.map a = b) ∧
      OneToOne p.param.map := by
  obtain ⟨p⟩ := scott l H sub subdirect
  exact ⟨p,p.membership_iff_pairwise,p.linked_iff_graph,p.param_injective⟩

#print axioms scott_with_pair_data
end Scott
