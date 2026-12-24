module

public import XXZ.Aggregate

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Stamp Drawing

variable {m k t : ℕ} {O : Oracle m} {lam : ℝ} {x : Fin m → ℝ}
    {C : Span} {y : Tile} {zs : List Stamp} {ys : List Slot} {p : Ticket}
    {hs gs : List Hit}

def unaryFee (k t : ℕ) := if t = 1 then 6 * wave k else 0

/-- A unary root is either recorded as a candidate or charged to spill.
Unrecorded roots may still need an explicit top vertex in a drawing. -/
structure Promotion (k t : ℕ) (y : Tile) (C : Span) (hs gs : List Hit) : Prop where
  choice : gs = hs ∨ ∃ b : Hit, t = 1 ∧ b.key = (k,y) ∧ b.part = C ∧ gs = b::hs
  cost : 6*weightHits hs + 8*spill (3*wave k) y.seg C + unaryFee k t ≤
    6*weightHits gs + 8*spill (3*wave (k+1)) y.seg C

theorem promote (hi : y.seg.covers C) (hs : List Hit) (ht : t = 1 → 15*wave k ≤ y.seg.width) :
    ∃ gs, Promotion k t y C hs gs := by
  have hw := wave_one k
  have he : 3*wave (k+1) = 15/4*wave k := by rw [wave_step]; ring
  have hc : 3*wave k ≤ 3*wave (k+1) := by linarith
  have hm := spill_mono hc y.seg C
  by_cases hu : t = 1
  · by_cases hl : (C.left:ℝ)-y.seg.left < 15/4*wave k
    · by_cases hr : (y.seg.right:ℝ)-C.right < 15/4*wave k
      · let b : Hit := ⟨(k,y),C,hi,ht hu,hl,hr⟩
        refine ⟨b::hs,.inr ⟨b,hu,rfl,rfl,rfl⟩,?_⟩
        rw [unaryFee,ite_eq_left hu]
        change _ ≤ 6*(wave k + weightHits hs) + _
        linarith only [hm]
      have hr' : 3*wave (k+1) ≤ (y.seg.right:ℝ)-C.right := he.trans_le (le_of_not_gt hr)
      refine ⟨hs,.inl rfl,?_⟩
      rw [unaryFee,ite_eq_left hu,spill,spill,min_eq_left hr',min_eq_left (hc.trans hr')]
      linarith only [he,min_le_min_right ((C.left:ℝ)-y.seg.left) hc]
    have hl' : 3*wave (k+1) ≤ (C.left:ℝ)-y.seg.left := he.trans_le (le_of_not_gt hl)
    refine ⟨hs,.inl rfl,?_⟩
    rw [unaryFee,ite_eq_left hu,spill,spill,min_eq_left hl',min_eq_left (hc.trans hl')]
    linarith only [he,min_le_min_right ((y.seg.right:ℝ)-C.right) hc]
  refine ⟨hs,.inl rfl,?_⟩
  rw [unaryFee,ite_eq_right hu]
  linarith only [hm]

theorem Promotion.order (h : Promotion k t y C hs gs) (ho : hs.Pairwise Hit.sep)
    (hv : ValidHits O lam x k y.seg hs) : gs.Pairwise Hit.sep := by
  rcases h.choice with rfl|⟨b,_,hk,_,rfl⟩
  · exact ho
  refine List.pairwise_cons.mpr ⟨?_,ho⟩
  intro a ha he
  exact ((hv a ha).1.ne (he.symm.trans (congrArg Prod.fst hk))).elim

theorem Promotion.valid (h : Promotion k t y C hs gs) (hv : ValidHits O lam x k y.seg hs)
    (hf : t = 1 → O.fired lam x (k,y)) : ValidHits O lam x (k+1) y.seg gs := by
  have hh : ValidHits O lam x (k+1) y.seg hs :=
    fun a ha => ⟨Nat.lt_succ_of_lt (hv a ha).1,(hv a ha).2⟩
  rcases h.choice with rfl|⟨b,ht,hk,_,rfl⟩
  · exact hh
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · rw [hk]
    exact ⟨Nat.lt_succ_self _,.refl _,hf ht⟩
  exact hh a ha

theorem Promotion.inside (h : Promotion k t y C hs gs) (hi : ∀ a ∈ hs, C.covers a.part) :
    ∀ a ∈ gs, C.covers a.part := by
  rcases h.choice with rfl|⟨b,_,_,hb,rfl⟩
  · exact hi
  intro a ha
  rcases List.mem_cons.mp ha with rfl|ha
  · rw [hb]
    exact .refl _
  exact hi a ha

theorem Promotion.unpack (h : Promotion k t y C hs gs) {us : List Key}
    (hu : us.Sublist (gs.map Hit.key)) :
    ∃ tag : Option ℕ, ∃ vs : List Key, us = writeTag tag y ++ vs ∧
      vs.Sublist (hs.map Hit.key) ∧ (t ≠ 1 → tag = none) := by
  rcases h.choice with rfl|⟨b,ht,hk,_,rfl⟩
  · exact ⟨none,us,rfl,hu,fun _ => rfl⟩
  rw [List.map_cons,hk,List.sublist_cons_iff] at hu
  rcases hu with hu|⟨vs,rfl,hv⟩
  · exact ⟨none,us,rfl,hu,fun _ => rfl⟩
  exact ⟨some k,vs,rfl,hv,fun h => (h ht).elim⟩

/-- Conditions at a single operation, in the order used to encode its
children. There can be up to two diagonal inputs per generator. -/
structure Junction (k t : ℕ) (y : Tile) (zs : List Stamp) : Prop where
  pos : 1 ≤ t
  count : t ≤ (tiles zs).length
  max_count : (tiles zs).length ≤ 3*t
  unary : t = 1 → (tiles zs).length = 1
  single : ∀ v, tiles zs = [v] → v.Beneath y
  stages : ∀ z ∈ zs, z.rank ≤ k
  heavy : t*wave k ≤ weights zs
  sorted : SortedIn y.seg (tiles zs)
  holes : (#(gaps y.seg (tiles zs)):ℝ) ≤ t*wave k/14
  copy : Heredity y (tiles zs)

theorem Junction.expense (h : Junction k t y zs) :
    (13/5)*(t*wave k) + 12*wave (k+1) + (3*((t:ℝ)-1)+2/5*t)*wave k ≤
      12*weights zs + unaryFee k t := by
  rw [wave_step,unaryFee]
  have hw := h.heavy
  split
  · rename_i ht
    rw [ht,Nat.cast_one] at hw ⊢
    linarith
  rename_i hn
  have ht : (2:ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by have := h.pos; omega)
  have hb := mul_le_mul_of_nonneg_right ht (zero_le_one.trans (wave_one k))
  linarith only [hb,hw]

theorem Junction.reconcile (h : Junction k t y zs)
    (ha : Aggregate O lam x k y.seg zs ys p)
    (hg : Promotion k t y C p.hits gs) :
    Reconcile y (k+1) p.P (p.T+t*wave k) gs := by
  intro us hu
  obtain ⟨tag,vs,rfl,hv,ht⟩ := hg.unpack hu
  have hn : 0 ≤ t*wave k := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (wave_one _))
  have hw := mul_le_mul_of_nonneg_right
    (show ((tiles zs).length:ℝ) ≤ 3*t by exact_mod_cast h.max_count)
    (zero_le_one.trans (wave_one k))
  exact (ha.code vs hv).attach h.sorted.1 h.copy (h.pos.trans h.count) hn
    (by linarith only [hw]) h.holes (ha.covered h.sorted.1 h.holes)
    (fun he => ht (fun e => he (h.unary e))) h.single

theorem Junction.active (h : Junction k t y zs) (hx : x ∈ O.good lam) (hm : y.fits m)
    (hf : t = 1 → O.fired lam x (k,y)) (hc : ∀ z ∈ zs, Certified O lam x z)
    {a : Slot} (he : a.tile = y) (hC : C ∈ a.share) :
    ∃ q, Ledger O lam x (output y k t zs) a q := by
  have hi := a.inside C hC
  rw [he] at hi
  obtain ⟨ys,hys,hy⟩ := allocate C h.sorted.2
  obtain ⟨p,hp⟩ := aggregate hys hy.order h.stages h.sorted.1 hc
  obtain ⟨gs,hg⟩ := promote (t := t) (k := k) hi p.hits
    (fun ht => Oracle.large_span hx hm (hf ht))
  have hn : 0 ≤ t*wave k := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (wave_one k))
  refine ⟨⟨p.P,p.T+t*wave k,gs⟩,he,hp.p0,add_nonneg hp.t0 hn,
    hp.covered h.sorted.1 h.holes,hg.order hp.order hp.valid,?_,hg.valid hp.valid hf,?_,
    h.reconcile hp hg⟩
  · intro b hb
    refine ⟨C,hC,hg.inside ?_ b hb⟩
    intro c hc
    obtain ⟨d,hd,J,hJ,hj⟩ := hp.inside c hc
    exact (hy.inside d hd J hJ).trans hj
  · have hs := hp.cost_step h.sorted.1 hy hi h.holes
    simp only [output,Stamp.weight,Slot.assigned,Slot.loss,show a.share = some C from hC,
      Option.elim_some,he]
    linarith only [hs,h.expense,hg.cost]

/-- The two bad-event families suffice for every finite history, including
all subtrees cut off when constructing a drawing. -/
theorem Junction.certified (h : Junction k t y zs) (hx : x ∈ O.good lam) (hm : y.fits m)
    (hf : t = 1 → O.fired lam x (k,y)) (hc : ∀ z ∈ zs, Certified O lam x z) :
    Certified O lam x (output y k t zs) := by
  intro a he
  cases ha : a.share with
  | some C => exact h.active hx hm hf hc he ha
  | none =>
    obtain ⟨p,hp⟩ := h.active hx hm hf hc (a := fullSlot y) rfl (C := y.seg) rfl
    exact ⟨_,Ledger.cut he ha (hp.full hx hm)⟩

theorem Junction.safe (h : Junction k t y zs) (hx : x ∈ O.good lam) (hm : y.fits m)
    (hf : t = 1 → O.fired lam x (k,y)) (hc : ∀ z ∈ zs, Certified O lam x z) :
    (output y k t zs).Sane :=
  (h.certified hx hm hf hc).sane hx hm

/-- A history has no pruning inequality among its constructors. The
only tests on the fields are the single-input resonance conditions. -/
inductive History (f : Key → Prop) : Stamp → Prop where
  | bond (y : Tile) (h : y.seg.width = 1) : History f (.bond y)
  | node {k t : ℕ} {y : Tile} {zs : List Stamp}
      (h : Junction k t y zs) (hf : t = 1 → f (k,y)) (hc : ∀ z ∈ zs, History f z) :
      History f (output y k t zs)

theorem History.transfer {f g : Key → Prop} {z : Stamp} (h : History f z)
    (hg : ∀ u, u.1 < z.rank → f u → g u) : History g z := by
  induction h with
  | bond y h => exact .bond y h
  | @node k t y zs h hf hc ih =>
    exact .node h (fun ht => hg _ (Nat.lt_succ_self k) (hf ht))
      (fun z hz => ih _ hz fun u hu => hg u (Nat.lt_succ_of_le (hu.le.trans (h.stages _ hz))))

theorem History.certified {z : Stamp} (hh : History (O.fired lam x) z)
    (hx : x ∈ O.good lam) (hm : z.tile.fits m) : Certified O lam x z := by
  induction hh with
  | bond y h => exact .bond h
  | @node k t y zs h hf hc ih =>
    refine h.certified hx hm hf fun z hz => ih z hz ?_
    have hs := h.sorted.1 z.tile (List.mem_map.mpr ⟨z,hz,rfl⟩)
    exact lt_of_le_of_lt hs.2 hm

theorem History.sane {z : Stamp} (hh : History (O.fired lam x) z)
    (hx : x ∈ O.good lam) (hm : z.tile.fits m) : z.Sane :=
  (hh.certified hx hm).sane hx hm

/-- Shows that a single measurable finite-box good-field event excludes all
pruning failures across all histories and all stages simultaneously. -/
theorem no_pruning (O : Oracle m) (μ : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (ht : ∀ i, Thin (μ i) 2) (hl : 64 ≤ lam) :
    ∃ E : Set (Fin m → ℝ), MeasurableSet E ∧
      Real.exp (-Real.exp (-lam/8)*m) ≤ (Measure.pi μ).real E ∧
      ∀ x ∈ E, ∀ z : Stamp, z.tile.fits m → History (O.fired lam x) z → z.Sane := by
  exact ⟨O.good lam,O.good_measurable,O.good_cost μ ht hl,fun _ hx _ hm h => h.sane hx hm⟩

end XXZ
