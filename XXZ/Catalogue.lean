module

public import XXZ.Postage

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real
open scoped Classical

/-- An oracle assigns one local diagonal difference to each box, ordered
spin pair, and stage, and can be fixed before any fields are drawn. -/
structure Oracle (m : ℕ) where
  mark : Key → Mark m
  weight : ∀ u, (mark u).weight = wave u.1
  support : ∀ u, u.2.fits m → (mark u).support ⊆ sites m u.2.seg.left (u.2.seg.right+1)

def keyWeight (u : Key) := wave u.1
def totalWeight (us : List Key) := (us.map keyWeight).sum
def Packet.serial (p : Packet) := Nat.pair p.count p.idx

theorem Packet.serial_inj : Function.Injective Packet.serial := by
  intro x y h
  have he := congrArg Nat.unpair h
  simp only [Packet.serial,Nat.unpair_pair, Prod.mk.injEq] at he
  exact Packet.ext he.1 he.2

def makeTile (I : Span) (p : I.points → SpinPair) : Tile :=
  ⟨I,fun i => if hi : i ∈ I.points then p ⟨i,hi⟩ else (false,false),
    fun _ hi => dite_eq_right hi⟩

def alphabet (a b : ℕ) : Finset Tile :=
  if h : a+1 < b then
    let I : Span := ⟨a,b-1,by omega⟩
    univ.image (makeTile I)
  else ∅

theorem alphabet_card (a b : ℕ) : #(alphabet a b) ≤ 4^(b-a) := by
  rw [alphabet]
  split
  · apply card_image_le.trans
    rw [card_univ,Fintype.card_fun,Fintype.card_coe,Span.card_points]
    have e : Fintype.card SpinPair = 4 := by simp [SpinPair]
    rw [e]
    unfold Span.width
    simp only
    exact Nat.pow_le_pow_right (by omega) (by omega)
  simp

theorem mem_alphabet {x : Tile} {a b : ℕ} :
    x ∈ alphabet a b ↔ x.seg.left = a ∧ x.seg.right+1 = b := by
  rw [alphabet]
  have hp := x.seg.proper
  split
  · rename_i h
    let I : Span := ⟨a,b-1,by omega⟩
    rw [mem_image]
    constructor
    · rintro ⟨p,_,rfl⟩
      change a = a ∧ b-1+1 = b
      omega
    · rintro ⟨hl,hr⟩
      have he : x.seg = I := Span.ext hl (by change x.seg.right = b-1; omega)
      refine ⟨Packet.bitsAt I.points x.bits,mem_univ _, Tile.ext he.symm (funext fun i => ?_)⟩
      by_cases hi : i ∈ I.points
      · simp only [makeTile,Packet.bitsAt,show i ∈ (⟨a,b-1,by omega⟩:Span).points from hi,
          dite_eq_left]
      · exact (makeTile I _).clear i hi |>.trans (x.clear i (he ▸ hi)).symm
  exact ⟨fun h => (Finset.notMem_empty _ h).elim,fun h => by omega⟩

namespace Oracle
variable {m a b : ℕ} {lam : ℝ} (O : Oracle m)

def fired (lam : ℝ) (x : Fin m → ℝ) (u : Key) := x ∈ (O.mark u).event lam

theorem total (us : List Key) :
    ((us.map O.mark).map Mark.weight).sum = totalWeight us := by
  simp only [List.map_map,totalWeight]
  exact congrArg List.sum (List.map_congr_left (fun u _ => O.weight u))

def small (a b k : ℕ) : Finset (Mark m) :=
  if b ≤ m ∧ ((b-a:ℕ):ℝ)-1 < 15*wave k then
    (alphabet a b).image (fun x => O.mark (k,x))
  else ∅

theorem small_card (a b k : ℕ) : #(O.small a b k) ≤ 4^(b-a) := by
  rw [small]
  split
  · exact card_image_le.trans (alphabet_card _ _)
  simp

theorem small_mem {k : ℕ} {z : Mark m} (hz : z ∈ O.small a b k) :
    (z.weight = wave k ∧ ((b-a:ℕ):ℝ)-1 < 15*wave k) ∧ z.support ⊆ sites m a b := by
  rw [small] at hz
  split at hz
  · rename_i h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨rfl,rfl⟩ := mem_alphabet.mp hx
    exact ⟨⟨O.weight _,h.2⟩, O.support _ h.1⟩
  simp at hz

/-- Distinct orderings or cost decompositions of the same tests need
only one use of the probability bound. -/
structure Report (a b : ℕ) where
  data : Drawing
  valid : data.Valid
  origin : data.root.seg.left = a
  info : LongRecord m (b-a)
  same : info.marks.Perm (data.keys.map O.mark)
  confined : Mark.supportAll info.marks ⊆ sites m a b
  price : info.reference ≤ exp (-data.packet.price)

namespace Report

variable {O : Oracle m}

def number (r : Report O a b) := r.data.packet.serial

theorem equivalent {r s : Report O a b} (h : r.data.packet.meets s.data.packet) :
    r.number = s.number ∧ r.info.marks.Perm s.info.marks := by
  obtain ⟨hp,_,he⟩ := r.valid.read _ s.valid h
  have hk := (he (r.origin.trans s.origin.symm)).2
  exact ⟨congrArg Packet.serial hp,
    r.same.trans (by rw [hk]; exact s.same.symm)⟩

theorem tests {r s : Report O a b} (hn : r.number = s.number) (lam : ℝ) :
    Mark.simultaneous lam r.info.marks = Mark.simultaneous lam s.info.marks := by
  have hp : r.data.packet = s.data.packet := Packet.serial_inj hn
  have he := (equivalent (r := r) (s := s) (by rw [hp]; exact Packet.meets.refl _)).2
  ext x
  simp only [Mark.simultaneous, Set.mem_ofPred_eq,he.mem_iff]

end Report

def indexes (a b : ℕ) := Set.range (Report.number (O := O) (a := a) (b := b))

def select (i : O.indexes a b) : O.Report a b := Classical.choose i.property

theorem select_number (i : O.indexes a b) : (O.select i).number = i.val :=
  Classical.choose_spec i.property

theorem Kraft {s : Finset (O.indexes a b)} :
    ∑ i ∈ s, (O.select i).info.reference ≤ 1 := by
  refine (sum_le_sum (fun i _ => (O.select i).price)).trans (Packet.kraft
    (fun i : O.indexes a b => (O.select i).data.packet) ?_ s)
  intro i j h
  exact Subtype.ext ((O.select_number i).symm.trans
    ((Report.equivalent h).1.trans (O.select_number j)))

def catalogue (lam : ℝ) (a b : ℕ) : Catalogue lam m a b where
  short := O.small a b
  count := O.small_card a b
  frequencies := fun _ _ h => (O.small_mem h).1
  inside := fun _ _ h => (O.small_mem h).2
  keys := O.indexes a b
  long := fun i => (O.select i).info
  confined := fun i => (O.select i).confined
  mass := fun _ => O.Kraft

def good (lam : ℝ) := avoid (fun a b => (O.catalogue lam a b).bad) m

theorem good_measurable : MeasurableSet (O.good lam) :=
  avoid_measurable fun _ _ _ _ => Catalogue.measurable _

theorem good_cost (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ht : ∀ i, Thin (μ i) 2) (hl : 64 ≤ lam) :
    exp (-exp (-lam/8)*m) ≤ (Measure.pi μ).real (O.good lam) :=
  catalogue_success ht hl (O.catalogue lam)

variable {O : Oracle m} {x : Fin m → ℝ}

theorem large_span (hx : x ∈ O.good lam) {u : Key}
    (hb : u.2.fits m) (he : O.fired lam x u) :
    15*keyWeight u ≤ (u.2.seg.width:ℝ) := by
  let I := u.2.seg
  have hp := I.proper
  have e : ((I.right+1-I.left : ℕ):ℝ) - 1 = (I.width:ℝ) := by
    rw [show I.right+1-I.left=I.width+1 by unfold Span.width; omega,Nat.cast_succ]
    ring
  by_contra! h
  apply hx I.left (I.right+1) (by omega) hb
  refine Or.inl (Set.mem_iUnion.mpr ⟨u.1,Set.mem_iUnion₂.mpr ⟨O.mark u,?_,he⟩⟩)
  change O.mark u ∈ O.small I.left (I.right+1) u.1
  rw [small,ite_eq_left ⟨hb,by rw [e]; exact h⟩]
  exact mem_image.mpr ⟨u.2,mem_alphabet.mpr ⟨rfl,rfl⟩,rfl⟩

theorem no_report (hx : x ∈ O.good lam) (ha : a < b) (hb : b ≤ m) (r : O.Report a b) :
    x ∉ Mark.simultaneous lam r.info.marks := by
  intro he
  let i : O.indexes a b := ⟨r.number,⟨r,rfl⟩⟩
  have hn : (O.select i).number = r.number := O.select_number i
  rw [← Report.tests hn] at he
  exact hx a b ha hb (Or.inr (Set.mem_iUnion.mpr ⟨i,he⟩))

theorem weight_one {us : List Key} (hu : us ≠ []) : 1 ≤ totalWeight us := by
  have hp (ys : List Key) : 0 ≤ totalWeight ys :=
    List.sum_nonneg fun t ht => by
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
      exact zero_le_one.trans (wave_one _)
  cases us with
  | nil => contradiction
  | cons u us =>
    change 1 ≤ keyWeight u + totalWeight us
    exact (wave_one _).trans (le_add_of_nonneg_right (hp _))

theorem test_limit (hx : x ∈ O.good lam) {d : Drawing} {us : List Key} {P T : ℝ}
    (hd : d.Valid) (hm : d.root.fits m) (hs : ∀ u ∈ us, d.root.seg.covers u.2.seg)
    (hf : ∀ u ∈ us, O.fired lam x u) (ho : (us.map O.mark).Pairwise Mark.ordered)
    (hk : us.Perm d.keys) (hp : 0 ≤ P) (ht : 0 ≤ T)
    (hw : (d.root.seg.width:ℝ) ≤ room P T)
    (hb : d.packet.price ≤ recordCost P T (totalWeight us) (d.root.seg.width+1)) :
    totalWeight us ≤ P/3 + T/100 := by
  by_contra! he
  have hu : us ≠ [] := by rintro rfl; simp [totalWeight] at he; linarith
  obtain ⟨u,hz⟩ := List.exists_mem_of_ne_nil _ hu
  let I := d.root.seg
  have e : I.right+1-I.left=I.width+1 := by
    have := I.proper
    unfold Span.width
    omega
  have heq : ((I.right+1-I.left:ℕ):ℝ)-1 = (I.width:ℝ) := by rw [e,Nat.cast_succ]; ring
  have hfit (z) (hz : z ∈ us) : z.2.fits m := lt_of_le_of_lt (hs z hz).2 hm
  have hbase : 16 ≤ I.right+1-I.left := by
    have ha := large_span hx (hfit u hz) (hf u hz)
    have h₁ : 1 ≤ keyWeight u := wave_one _
    have h₂ : (u.2.seg.width:ℝ) ≤ I.width := Nat.cast_le.mpr (hs u hz).narrow
    have h₃ : 15 ≤ (I.width:ℝ) := by linarith
    have h₄ : 15 ≤ I.width := by exact_mod_cast h₃
    omega
  have hconf : Mark.supportAll (us.map O.mark) ⊆ sites m I.left (I.right+1) := by
    intro i hi
    obtain ⟨z,hz,hi⟩ := (Mark.mem_supportAll i _).mp hi
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hl₁,hr₁⟩ := mem_sites.mp (O.support w (hfit w hw) hi)
    exact mem_sites.mpr ⟨(hs w hw).1.trans hl₁,hr₁.trans_le (Nat.succ_le_succ (hs w hw).2)⟩
  let r : LongRecord m (I.right+1-I.left) :=
    ⟨us.map O.mark,ho,P,T,hp,ht,hbase,by rw [heq]; exact hw,by rw [total]; exact weight_one hu,
      by rw [total]; exact he⟩
  have hr : r.reference ≤ exp (-d.packet.price) := by
    unfold LongRecord.reference r
    simp only [total,e]
    exact exp_le_exp.mpr (neg_le_neg hb)
  let R : O.Report I.left (I.right+1) := ⟨d,hd,rfl,r,hk.map _,hconf,hr⟩
  apply no_report hx (a := I.left) (b := I.right+1) (by omega) hm R
  change ∀ z ∈ us.map O.mark, x ∈ z.event lam
  intro z hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  exact hf w hw

end Oracle

end XXZ
