module

public import XXZ.Tiles

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real

def Inherited (x : Tile) (cs : List Tile) : Prop :=
  ∀ i, timesAt cs i = 1 → ∀ y ∈ cs, i ∈ y.seg.points → x.bits i = y.bits i

theorem Inherited.unique {x y : Tile} {cs : List Tile} (hx : Inherited x cs)
    (hy : Inherited y cs) (he : x.seg = y.seg)
    (hf : ∀ i ∈ extras x.seg cs, x.bits i = y.bits i) : x = y := by
  refine Tile.ext he (funext fun i => ?_)
  by_cases hi : i ∈ x.seg.points
  · by_cases hc : timesAt cs i = 1
    · obtain ⟨z,hz,hzi⟩ := timesAt_pos.mp (show 0 < timesAt cs i by omega)
      exact (hx i hc z hz hzi).trans (hy i hc z hz hzi).symm
    exact hf i (mem_filter.mpr ⟨hi,hc⟩)
  exact (x.clear i hi).trans (y.clear i (he ▸ hi)).symm

namespace Packet

def bitsAt (S : Finset ℕ) (b : ℕ → SpinPair) := (fun i : S => b i)

def spinCode (S : Finset ℕ) (budget : ℕ) (h : #S ≤ budget) (b : ℕ → SpinPair) : Packet :=
  let f := Fintype.equivFin (S → SpinPair)
  ⟨4^budget,(f (bitsAt S b)).val,by
    apply lt_of_lt_of_le (f (bitsAt S b)).isLt
    rw [Fintype.card_fun,Fintype.card_coe]
    have e : Fintype.card SpinPair = 4 := by simp [SpinPair]
    rw [e]
    exact Nat.pow_le_pow_right (by omega) h⟩

theorem spin_price (S : Finset ℕ) (r : ℕ) (h : #S ≤ r) (b : ℕ → SpinPair) :
    (spinCode S r h b).price = 2*r*log 2 := by
  change log (((4^r:ℕ):ℝ)) = _
  push_cast
  rw [log_pow,show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  ring

theorem spin_read {S : Finset ℕ} {r : ℕ} {hr : #S ≤ r} {a b : ℕ → SpinPair}
    (h : meets (spinCode S r hr a) (spinCode S r hr b)) : ∀ i ∈ S, a i = b i := by
  let f := Fintype.equivFin (S → SpinPair)
  have he : f (bitsAt S a) = f (bitsAt S b) := Fin.ext (congrArg idx (h.equal rfl))
  exact fun i hi => congrFun (f.injective he) ⟨i,hi⟩

/-- Unary marked nodes with no tag are used at most once, at the root. -/
def stageCode (q : ℕ) (tag : Option ℕ) :=
  if q = 1 then unary (tag.elim 0 (·+1)) else 1

theorem stage_read {q : ℕ} {i j : Option ℕ}
    (h : meets (stageCode q i) (stageCode q j))
    (hi : q ≠ 1 → i = none) (hj : q ≠ 1 → j = none) : i = j := by
  by_cases e : q = 1
  · simp only [e,stageCode,ite_true] at h
    have he := unary_read h
    cases i <;> cases j <;> simp_all
  exact (hi e).trans (hj e).symm

end Packet

def lefts (cs : List Tile) := cs.map fun x => x.seg.left
def widths (cs : List Tile) := cs.map fun x => x.seg.width
def relStart (I : Span) (xs : List Tile) := (lefts xs).map (· - I.left)

def SortedIn (I : Span) (xs : List Tile) :=
  InsideSpan I xs ∧ (lefts xs).Pairwise (· ≤ ·)

theorem SortedIn.encode {I : Span} {xs : List Tile} (h : SortedIn I xs) :
    relStart I xs ∈ offsets 0 I.width xs.length := by
  have hp : (relStart I xs).Pairwise (· ≤ ·) :=
    h.2.map _ (fun _ _ he => Nat.sub_le_sub_right he _)
  have hm : ∀ i ∈ relStart I xs, 0 ≤ i ∧ i ≤ I.width := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hj
    exact ⟨Nat.zero_le _,Nat.sub_le_sub_right (y.seg.proper.le.trans (h.1 _ hy).2) _⟩
  simpa only [relStart,lefts,List.length_map] using offsets_mem hp hm

theorem SortedIn.shift {I : Span} {xs : List Tile} (h : SortedIn I xs) :
    (relStart I xs).map (I.left + ·) = lefts xs := by
  simp only [relStart,lefts,List.map_map]
  refine List.map_congr_left fun x hx => ?_
  exact Nat.add_sub_of_le (h.1 _ hx).1

abbrev Key := ℕ × Tile

/-- Absolute intervals are needed to evaluate the marks. A packet itself
describes only relative positions. -/
structure Drawing where
  root : Tile
  packet : Packet
  keys : List Key

namespace Drawing

def roots (cs : List Drawing) := cs.map root
def contents (cs : List Drawing) := cs.flatMap keys
def bundle (cs : List Drawing) := (cs.map packet).prod
def writeTag (t : Option ℕ) (x : Tile) := t.toList.map fun k => (k,x)

def leaf (x : Tile) : Drawing :=
  ⟨x, Packet.unary 0 * (Packet.unary (x.seg.width-1) *
    Packet.spinCode x.seg.points (x.seg.width+1) x.seg.card_points.le x.bits),[]⟩

def padBytes (I : Span) (cs : List Tile) := #(gaps I cs) + excessWidth I cs + cs.length - 1

theorem slot_bound {I : Span} {cs : List Tile} (hc : InsideSpan I cs) (hne : cs ≠ []) :
    #(extras I cs) ≤ padBytes I cs := by
  unfold padBytes
  have := hc.free_pairs hne
  omega

def join (x : Tile) (cs : List Drawing) (tag : Option ℕ)
    (h : SortedIn x.seg (roots cs)) (hne : roots cs ≠ []) : Drawing :=
  let ys := roots cs
  let pos := Packet.pick (offsets 0 x.seg.width ys.length) (relStart x.seg ys) h.encode
  let spins := Packet.spinCode (extras x.seg ys) (padBytes x.seg ys) (slot_bound h.1 hne) x.bits
  ⟨x, Packet.unary ys.length * (bundle cs * (Packet.unary #(gaps x.seg ys) *
    (Packet.unary (excessWidth x.seg ys) * (pos * (spins * Packet.stageCode ys.length tag))))),
    writeTag tag x ++ contents cs⟩

inductive Valid : Drawing → Prop where
  | leaf (x : Tile) : Valid (leaf x)
  | join (x : Tile) (cs : List Drawing) (tag : Option ℕ)
    (hs : SortedIn x.seg (roots cs)) (hne : roots cs ≠ []) (hi : Inherited x (roots cs))
    (ht : (roots cs).length ≠ 1 → tag = none) (hc : ∀ c ∈ cs, Valid c) :
    Valid (join x cs tag hs hne)

def Agrees (x y : Drawing) :=
  x.packet = y.packet ∧ x.root.seg.width = y.root.seg.width ∧
    (x.root.seg.left = y.root.seg.left → x.root = y.root ∧ x.keys = y.keys)

def Reads (x y : Drawing) := x.packet.meets y.packet → Agrees x y

def SameList (cs ds : List Drawing) :=
  bundle cs = bundle ds ∧ widths (roots cs) = widths (roots ds) ∧
    (lefts (roots cs) = lefts (roots ds) → roots cs = roots ds ∧ contents cs = contents ds)

theorem list_read {cs ds : List Drawing}
    (h : ∀ c ∈ cs, ∀ d, Valid d → Reads c d)
    (hd : ∀ d ∈ ds, Valid d) (hn : (roots cs).length = (roots ds).length)
    (hp : (bundle cs).meets (bundle ds)) : SameList cs ds := by
  induction cs generalizing ds with
  | nil =>
    have e : ds = [] := by simpa [roots] using hn.symm
    subst ds
    exact ⟨rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
  | cons x xs ih =>
    cases ds with
    | nil => simp [roots] at hn
    | cons y ys =>
      change (x.packet * bundle xs).meets (y.packet * bundle ys) at hp
      obtain ⟨he,hf,hg⟩ := h x (by simp) y (hd _ (by simp)) hp.firsts
      obtain ⟨ha,hb,hc⟩ := ih (fun z hz => h z (by simp [hz]))
        (fun z hz => hd z (by simp [hz])) (by simpa [roots] using hn) (hp.rest he)
      refine ⟨congrArg₂ (· * ·) he ha,congrArg₂ List.cons hf hb,?_⟩
      change x.root.seg.left :: lefts (roots xs) = y.root.seg.left :: lefts (roots ys) → _
      intro hl
      obtain ⟨h₁,h₂⟩ := List.cons.inj hl
      exact ⟨congrArg₂ List.cons (hg h₁).1 (hc h₂).1,congrArg₂ (· ++ ·) (hg h₁).2 (hc h₂).2⟩

theorem span_eq {I J : Span} (hw : I.width = J.width) (hl : I.left = J.left) : I = J := by
  exact Span.ext hl (by rw [I.end_eq,J.end_eq,hw,hl])

theorem spin_recover {S T : Finset ℕ} {r q : ℕ} {h : #S ≤ r} {h' : #T ≤ q}
    {x y : ℕ → SpinPair} (hs : S = T) (hr : r = q)
    (he : (Packet.spinCode S r h x).meets (Packet.spinCode T q h' y)) :
    ∀ i ∈ S, x i = y i := by
  subst T q
  exact Packet.spin_read he

theorem leaf_read (x y : Tile) : Reads (leaf x) (leaf y) := by
  intro hp
  simp only [leaf] at hp
  have hu := hp.rest rfl
  have hd := Packet.unary_read hu.firsts
  have hw : x.seg.width = y.seg.width := by
    have := x.seg.width_pos
    have := y.seg.width_pos
    omega
  have hs := hu.rest (congrArg Packet.unary hd)
  refine ⟨hp.equal ?_,hw,?_⟩
  · simp only [Packet.count_mul,Packet.spinCode,hw]
  intro he
  change x.seg.left = y.seg.left at he
  have hm := span_eq hw he
  have hf := spin_recover (congrArg Span.points hm) (congrArg (·+1) hw) hs
  refine ⟨Tile.ext hm (funext fun i => ?_), rfl⟩
  by_cases hi : i ∈ x.seg.points
  · exact hf i hi
  exact (x.clear i hi).trans (y.clear i (hm ▸ hi)).symm

theorem leaf_join {x y : Tile} {ds : List Drawing} {tag : Option ℕ}
    {hs : SortedIn y.seg (roots ds)} {hn : roots ds ≠ []} :
    ¬ (leaf x).packet.meets (join y ds tag hs hn).packet := by
  intro hp
  simp only [leaf,join] at hp
  exact hn (List.length_eq_zero_iff.mp (Packet.unary_read hp.firsts).symm)

theorem join_read {x y : Tile} {cs ds : List Drawing} {u v : Option ℕ}
    {hs : SortedIn x.seg (roots cs)} {hn : roots cs ≠ []}
    {hs' : SortedIn y.seg (roots ds)} {hn' : roots ds ≠ []}
    (hi : Inherited x (roots cs)) (hi' : Inherited y (roots ds))
    (ht : (roots cs).length ≠ 1 → u = none) (ht' : (roots ds).length ≠ 1 → v = none)
    (hc : ∀ c ∈ cs, ∀ d, Valid d → Reads c d) (hd : ∀ d ∈ ds, Valid d) :
    Reads (join x cs u hs hn) (join y ds v hs' hn') := by
  intro hp
  simp only [join] at hp
  have hq := Packet.unary_read hp.firsts
  have ha := hp.rest (congrArg Packet.unary hq)
  obtain ⟨hpack,hwidth,hrec⟩ := list_read hc hd hq ha.firsts
  have hb := ha.rest hpack
  have hh := Packet.unary_read hb.firsts
  have hcf := hb.rest (congrArg Packet.unary hh)
  have he := Packet.unary_read hcf.firsts
  have hg := hcf.rest (congrArg Packet.unary he)
  have hw : x.seg.width = y.seg.width := by
    have h₁ := hs.1.covered
    have h₂ := hs'.1.covered
    have h₃ : widthSum (roots cs) = widthSum (roots ds) := congrArg List.sum hwidth
    unfold excessWidth at he
    omega
  have hoff := Packet.pick_read hg.firsts (by rw [hq,hw])
  have hpos := hg.firsts.equal (by change #(offsets _ _ _) = #(offsets _ _ _); rw [hq,hw])
  have hj := hg.rest hpos
  have hbudget : padBytes x.seg (roots cs) = padBytes y.seg (roots ds) := by
    rw [padBytes,padBytes,hh,he,hq]
  have hbts := hj.firsts.equal (by
    simp only [Packet.spinCode,hbudget])
  have hst := hj.rest hbts
  rw [← hq] at ht' hst
  have hu := Packet.stage_read hst ht ht'
  refine ⟨hp.equal ?_,hw,?_⟩
  · have ep {α : Type} (s : Finset α) (a : α) (h : a ∈ s) : (Packet.pick s a h).count = #s := rfl
    simp only [Packet.count_mul,hpack,hh,he,ep,hw,hbts,hq,hu]
  intro hl
  change x.seg.left = y.seg.left at hl
  have hseg := span_eq hw hl
  have hleft : lefts (roots cs) = lefts (roots ds) := by
    rw [← hs.shift,← hs'.shift,hoff,hl]
  obtain ⟨hr,hm⟩ := hrec hleft
  have hbits := spin_recover (show extras x.seg (roots cs) = extras y.seg (roots ds) by
    rw [hseg,hr]) hbudget hj.firsts
  rw [← hr] at hi'
  have hx := hi.unique hi' hseg hbits
  refine ⟨hx,?_⟩
  change writeTag u x ++ contents cs = writeTag v y ++ contents ds
  rw [hu,hx,hm]

theorem Valid.read {x : Drawing} (hx : Valid x) : ∀ y, Valid y → Reads x y := by
  induction hx with
  | leaf x =>
    rintro _ (⟨y⟩|⟨y,ds,tag,hs,hn,hi,ht,hc⟩)
    · exact leaf_read x y
    · exact fun h => (leaf_join h).elim
  | join x cs tag hs hn hi ht _ ih =>
    rintro _ (⟨y⟩|⟨y,ds,v,hs',hn',hi',ht',hd⟩)
    · exact fun h => (leaf_join h.symm).elim
    · exact join_read hi hi' ht ht' ih hd

end Drawing

end XXZ
