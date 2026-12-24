module

public import XXZ.Compression

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real

/-- Tracks a matrix tile together with its stage rank and linear weight fund
`60 N - 3 U - (2 / 5) T`. -/
structure Stamp where
  tile : Tile
  rank : ℕ
  fund : ℝ

namespace Stamp

def weight (z : Stamp) := wave z.rank
def funds (zs : List Stamp) := (zs.map fund).sum
def weights (zs : List Stamp) := (zs.map weight).sum
def tiles (zs : List Stamp) := zs.map tile

def Sane (z : Stamp) := 28*z.tile.seg.width + 12*z.weight ≤ z.fund
def bond (x : Tile) : Stamp := ⟨x,0,60⟩
def output (x : Tile) (k t : ℕ) (zs : List Stamp) : Stamp :=
  ⟨x,k+1,funds zs - (3*((t:ℝ)-1) + 2/5*t)*wave k⟩

theorem bond_sane {x : Tile} (hx : x.seg.width = 1) : (bond x).Sane := by
  norm_num [Sane,bond,weight,wave,hx]

end Stamp

/-- Accounting record for a prefix-encoded subtree: `P` sums the widths of all
terminal pieces (including cut-off branches), `T` counts operations above cuts,
and `hits` lists the surviving resonance marks. -/
structure Ticket where
  P : ℝ
  T : ℝ
  hits : List Hit

namespace Ticket

def merge (p q : Ticket) := Ticket.mk (p.P + q.P) (p.T + q.T) (p.hits ++ q.hits)
def tip (x : Tile) := Ticket.mk x.seg.width 0 []
def empty := Ticket.mk 0 0 []

end Ticket

variable {m k : ℕ} {lam : ℝ} {O : Oracle m} {x : Fin m → ℝ}
  {I C : Span} {z : Stamp} {a : Slot} {p q : Ticket}

def ValidHits (O : Oracle m) (lam : ℝ) (x : Fin m → ℝ) (k : ℕ) (I : Span)
    (hs : List Hit) :=
  ∀ b ∈ hs, b.key.1 < k ∧ I.covers b.key.2.seg ∧ O.fired lam x b.key

/-- A subtree with its parent's allotment. The weighted inequality
combines the geometric spill estimate and the cost telescoping. -/
structure Ledger (O : Oracle m) (lam : ℝ) (x : Fin m → ℝ) (z : Stamp) (a : Slot)
    (p : Ticket) : Prop where
  tile : a.tile = z.tile
  p0 : 0 ≤ p.P
  t0 : 0 ≤ p.T
  width : (z.tile.seg.width:ℝ) ≤ room p.P p.T
  order : p.hits.Pairwise Hit.sep
  inside : ∀ b ∈ p.hits, ∃ J ∈ a.share, J.covers b.part
  valid : ValidHits O lam x z.rank z.tile.seg p.hits
  cost : 20*p.P + 20*a.assigned + 3/5*p.T + 8*z.tile.seg.width + 12*z.weight ≤
    z.fund + 6*weightHits p.hits + 8*a.loss (3*z.weight)
  code : Reconcile z.tile z.rank p.P p.T p.hits

def Certified (O : Oracle m) (lam : ℝ) (x : Fin m → ℝ) (z : Stamp) :=
  ∀ a : Slot, a.tile = z.tile → ∃ p, Ledger O lam x z a p

theorem Stamp.weight_one (z : Stamp) : 1 ≤ z.weight := wave_one _
theorem Stamp.weight_pos (z : Stamp) : 0 < z.weight := zero_lt_one.trans_le z.weight_one

theorem Slot.loss_mono (a : Slot) {c d : ℝ} (h : c ≤ d) : a.loss c ≤ a.loss d := by
  unfold Slot.loss
  cases a.share with
  | none => exact le_rfl
  | some J => exact spill_mono h _ _

theorem weightHits_append (hs gs : List Hit) :
    weightHits (hs ++ gs) = weightHits hs + weightHits gs := by
  simp [weightHits]

theorem Ledger.bound (h : Ledger O lam x z a p) (hx : x ∈ O.good lam)
    (hm : z.tile.fits m) : weightHits p.hits ≤ 10*(p.P/3+p.T/100) := by
  have hf (b : Hit) (hb : b ∈ p.hits) : b.key.2.fits m :=
    lt_of_le_of_lt (h.valid b hb).2.1.2 hm
  obtain ⟨us,⟨ls,hperm,hsub⟩,ho,hw⟩ := O.greedy p.hits h.order hf
  obtain ⟨d,hd,hdx,hk,hb⟩ := (h.code ls hsub).2
  have hh : us.Perm d.keys := hperm.symm.trans hk.symm
  have he : totalWeight ls = totalWeight us := (hperm.map _).sum_eq
  rw [he] at hb
  have hv (u : Key) (hu : u ∈ us) : d.root.seg.covers u.2.seg ∧ O.fired lam x u := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (hsub.subset (hperm.mem_iff.mpr hu))
    rw [hdx]
    exact (h.valid b hb).2
  have hp : d.packet.price ≤ recordCost p.P p.T (totalWeight us) (d.root.seg.width+1) := by
    rw [hdx]
    apply le_trans _ (budget_final z.rank h.p0 h.t0 (totalWeight_nonneg us) _ (Nat.le_add_left _ _))
    rw [Nat.cast_succ]
    linarith only [hb]
  have ht := Oracle.test_limit hx hd (hdx.symm ▸ hm) (fun u hu => (hv u hu).1)
    (fun u hu => (hv u hu).2) ho hh h.p0 h.t0 (by rw [hdx]; exact h.width) hp
  exact hw.trans (by gcongr)

def fullSlot (y : Tile) : Slot := ⟨y,some y.seg,by simp [Span.covers.refl]⟩

theorem Ledger.full (h : Ledger O lam x z (fullSlot z.tile) p) (hx : x ∈ O.good lam)
    (hm : z.tile.fits m) : z.Sane := by
  have hw := h.bound hx hm
  have hc := h.cost
  simp only [fullSlot,Slot.assigned,Slot.loss,Option.elim_some,
    spill_self (show 0 ≤ 3*z.weight by linarith [z.weight_pos])] at hc
  unfold Stamp.Sane
  linarith only [hc,hw]

theorem Certified.sane (h : Certified O lam x z) (hx : x ∈ O.good lam)
    (hm : z.tile.fits m) : z.Sane := by
  obtain ⟨_,hp⟩ := h (fullSlot z.tile) rfl
  exact hp.full hx hm

theorem Ledger.cut (he : a.tile = z.tile) (hn : a.share = none) (hs : z.Sane) :
    Ledger O lam x z a (.tip z.tile) := by
  refine ⟨he,Nat.cast_nonneg _,le_rfl,by simp [Ticket.tip,room],.nil,by simp [Ticket.tip],
    by simp [ValidHits,Ticket.tip],?_,.leaf _ _⟩
  simp only [Ticket.tip,weightHits,List.map_nil,List.sum_nil,Slot.assigned,Slot.loss,hn,Option.elim_none,
    Nat.cast_zero]
  unfold Stamp.Sane at hs
  linarith only [hs]

theorem Certified.bond {y : Tile} (hy : y.seg.width = 1) :
    Certified O lam x (.bond y) := by
  intro a he
  change a.tile = y at he
  refine ⟨.tip y,he,Nat.cast_nonneg _,le_rfl,by simp [Ticket.tip,Stamp.bond,room],.nil,
    by simp [Ticket.tip],by simp [Ticket.tip,ValidHits],?_,.leaf _ _⟩
  have hw : a.assigned ≤ y.seg.width := by
    unfold Slot.assigned
    cases ha : a.share with
    | none => exact Nat.zero_le _
    | some J => exact (he ▸ a.inside J ha : y.seg.covers J).narrow
  have hl : 0 ≤ a.loss 3 := by
    unfold Slot.loss
    cases ha : a.share with
    | none => exact le_rfl
    | some J =>
      obtain ⟨hl,hr⟩ := a.inside J ha
      exact add_nonneg (le_min (by norm_num) (sub_nonneg.mpr (Nat.cast_le.mpr hl)))
        (le_min (by norm_num) (sub_nonneg.mpr (Nat.cast_le.mpr hr)))
  have ha : (a.assigned:ℝ) ≤ 1 := by exact_mod_cast hw.trans hy.le
  simp only [Ticket.tip,Stamp.bond,Stamp.weight,wave,pow_zero,mul_one,weightHits,List.map_nil,
    List.sum_nil,hy,Nat.cast_one]
  linarith only [ha,hl]

end XXZ
