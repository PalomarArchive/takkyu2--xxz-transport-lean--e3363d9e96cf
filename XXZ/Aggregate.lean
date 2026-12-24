module

public import XXZ.Ledger

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Stamp Allocation

/-- Sums the ledgers in a forest before adding the next operation. -/
structure Aggregate {m : ℕ} (O : Oracle m) (lam : ℝ) (x : Fin m → ℝ) (k : ℕ) (I : Span)
    (zs : List Stamp) (ys : List Slot) (p : Ticket) : Prop where
  tile : ys.map Slot.tile = tiles zs
  p0 : 0 ≤ p.P
  t0 : 0 ≤ p.T
  width : (widthSum (tiles zs):ℝ) ≤ room p.P p.T
  order : p.hits.Pairwise Hit.sep
  inside : ∀ b ∈ p.hits, ∃ a ∈ ys, ∃ J ∈ a.share, J.covers b.part
  valid : ValidHits O lam x k I p.hits
  cost : 20*p.P + 20*lengthSum ys + 3/5*p.T + 8*widthSum (tiles zs) + 12*weights zs ≤
    funds zs + 6*weightHits p.hits + 8*losses ys (3*wave k)
  code : ∀ us : List Key, us.Sublist (p.hits.map Hit.key) → Forest (tiles zs) k p.P p.T us

variable {m k : ℕ} {lam : ℝ} {O : Oracle m} {x : Fin m → ℝ}
  {I C : Span} {z : Stamp} {a : Slot} {p q : Ticket} {zs : List Stamp} {ys : List Slot}

theorem Aggregate.empty : Aggregate O lam x k I [] [] .empty := by
  refine ⟨rfl,le_rfl,le_rfl,by simp [Ticket.empty,widthSum,tiles,room],.nil,
    by simp [Ticket.empty],by simp [Ticket.empty,ValidHits],?_,?_⟩
  · simp [Ticket.empty,lengthSum,widthSum,tiles,weights,funds,weightHits,losses]
  · intro us hu
    obtain rfl := List.sublist_nil.mp hu
    exact .nil k

theorem Aggregate.cons (h : Ledger O lam x z a p) (ht : Aggregate O lam x k I zs ys q)
    (hk : z.rank ≤ k) (hi : I.covers z.tile.seg) (ho : ∀ b ∈ ys, a.before b) :
    Aggregate O lam x k I (z::zs) (a::ys) (p.merge q) := by
  refine ⟨congrArg₂ List.cons h.tile ht.tile,add_nonneg h.p0 ht.p0,add_nonneg h.t0 ht.t0,?_,
    List.pairwise_append.mpr ⟨h.order,ht.order,?_⟩,?_,?_,?_,?_⟩
  · change ((z.tile.seg.width+widthSum (tiles zs):ℕ):ℝ) ≤ room (p.P+q.P) (p.T+q.T)
    rw [Nat.cast_add]
    have hb := ht.width
    have hw := h.width
    unfold room at hb hw ⊢
    linarith
  · intro b hb c hc _
    obtain ⟨J,hJ,hb⟩ := h.inside b hb
    obtain ⟨d,hd,K,hK,hc⟩ := ht.inside c hc
    exact hb.2.trans ((ho d hd J hJ K hK).trans hc.1)
  · intro b hb
    rcases List.mem_append.mp hb with hb|hb
    · exact ⟨a,by simp,h.inside b hb⟩
    obtain ⟨d,hd,he⟩ := ht.inside b hb
    exact ⟨d,List.mem_cons_of_mem _ hd,he⟩
  · intro b hb
    rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨hr,hs,hf⟩ := h.valid b hb
      exact ⟨hr.trans_le hk,hi.trans hs,hf⟩
    exact ht.valid b hb
  · have hl := a.loss_mono (show 3*z.weight ≤ 3*wave k from
      mul_le_mul_of_nonneg_left (wave_mono hk) (by norm_num))
    change 20*(p.P+q.P) + 20*((a.assigned:ℝ)+lengthSum ys) +
      3/5*(p.T+q.T) + 8*((z.tile.seg.width+widthSum (tiles zs):ℕ):ℝ) +
      12*(z.weight+weights zs) ≤
      z.fund + funds zs + 6*weightHits (p.hits++q.hits) + 8*(a.loss (3*wave k)+losses ys (3*wave k))
    rw [Nat.cast_add,weightHits_append]
    linarith only [hl,h.cost,ht.cost]
  · intro us hu
    change us.Sublist ((p.hits++q.hits).map Hit.key) at hu
    rw [List.map_append] at hu
    obtain ⟨as,bs,rfl,ha,hb⟩ := List.sublist_append_iff.mp hu
    exact Forest.cons (h.code _ ha).1 hk h.p0 h.t0 (ht.code _ hb)

theorem aggregate (he : ys.map Slot.tile = tiles zs) (ho : ys.Pairwise Slot.before)
    (hk : ∀ z ∈ zs, z.rank ≤ k) (hi : InsideSpan I (tiles zs))
    (hc : ∀ z ∈ zs, Certified O lam x z) :
    ∃ p, Aggregate O lam x k I zs ys p := by
  induction zs generalizing ys with
  | nil =>
    have he' : ys = [] := by simpa [tiles] using he
    subst ys
    exact ⟨_,.empty⟩
  | cons z zs ih =>
    cases ys with
    | nil => simp [tiles] at he
    | cons a ys =>
      obtain ⟨hat,he'⟩ := List.cons.inj he
      obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp ho
      obtain ⟨q,hq⟩ := ih he' h₂ (fun w hw => hk w (by simp [hw]))
        (fun y hy => hi y (List.mem_cons_of_mem _ hy)) (fun w hw => hc w (by simp [hw]))
      obtain ⟨p,hp⟩ := hc z (by simp) a hat
      exact ⟨_,Aggregate.cons hp hq (hk _ (by simp)) (hi _ List.mem_cons_self) h₁⟩

theorem Aggregate.covered (h : Aggregate O lam x k I zs ys p)
    (hi : InsideSpan I (tiles zs))
    {N : ℝ} (hg : (#(gaps I (tiles zs)):ℝ) ≤ N/14) : (I.width:ℝ) ≤ room p.P (p.T+N) := by
  have hw : (I.width:ℝ) ≤ widthSum (tiles zs) + (#(gaps I (tiles zs)):ℝ) := by
    exact_mod_cast hi.covered
  have hp := h.width
  unfold room at hp ⊢
  linarith

theorem Aggregate.cost_step (h : Aggregate O lam x k I zs ys p)
    (hi : InsideSpan I (tiles zs)) (ha : Allocation C ys) (hc : I.covers C)
    {N : ℝ} (hg : (#(gaps I (tiles zs)):ℝ) ≤ N/14) :
    20*p.P + 20*C.width + 3/5*(p.T+N) + 8*I.width + 12*weights zs ≤
      funds zs + 6*weightHits p.hits + 8*spill (3*wave k) I C + (13/5)*N := by
  have hl := ha.length_bound hc
  have hs := ha.spill_bound hc (by rw [h.tile]; exact hi) (show 0 ≤ 3*wave k by linarith [wave_one k])
  rw [h.tile] at hl hs
  linarith only [hl,hs,hg,h.cost]

end XXZ
