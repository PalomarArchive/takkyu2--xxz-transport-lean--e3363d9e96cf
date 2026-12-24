module

public import XXZ.Catalogue

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Classical

theorem Mark.pivot_mem {m : ℕ} (z : Mark m) : z.pivot ∈ z.support := by
  by_contra h
  have hs := z.slope 0 0 1
  have he := z.uses (Function.update 0 z.pivot 0) (Function.update 0 z.pivot 1)
    (fun i hi => by
      have hn : i ≠ z.pivot := by rintro rfl; contradiction
      rw [Function.update_of_ne hn,Function.update_of_ne hn])
  rw [he] at hs
  norm_num at hs

/-- A surviving unary resonance with its allotted subinterval. -/
structure Hit where
  key : Key
  part : Span
  inside : key.2.seg.covers part
  big : 15*keyWeight key ≤ key.2.seg.width
  left : (part.left:ℝ)-key.2.seg.left < 15/4*keyWeight key
  right : (key.2.seg.right:ℝ)-part.right < 15/4*keyWeight key

def weightHits (hs : List Hit) := (hs.map fun a => keyWeight a.key).sum

namespace Hit

def sep (a b : Hit) := a.key.1 = b.key.1 → a.part.right ≤ b.part.left

variable {hs : List Hit} {i k : ℕ}

theorem two (ho : hs.Pairwise sep) (hi : ∀ a ∈ hs, i ∈ a.key.2.seg.points)
    (hk : ∀ a ∈ hs, a.key.1 = k) : hs.length ≤ 2 := by
  match hs with
  | [] | [_] | [_,_] => simp
  | a::b::c::ys =>
    have ha := hk a (by simp)
    have hb := hk b (by simp)
    have hc := hk c (by simp)
    have hab : (a.part.right:ℝ) ≤ b.part.left :=
      Nat.cast_le.mpr ((List.pairwise_cons.mp ho).1 b (by simp) (ha.trans hb.symm))
    have hbc : (b.part.right:ℝ) ≤ c.part.left :=
      Nat.cast_le.mpr ((List.pairwise_cons.mp (List.pairwise_cons.mp ho).2).1 c
        (by simp) (hb.trans hc.symm))
    have hai : (i:ℝ) ≤ a.key.2.seg.right :=
      Nat.cast_le.mpr (Span.mem_points.mp (hi a (by simp))).2
    have hci : (c.key.2.seg.left:ℝ) ≤ i :=
      Nat.cast_le.mpr (Span.mem_points.mp (hi c (by simp))).1
    have e₁ := a.right
    have e₂ := b.left
    have e₃ := b.right
    have e₄ := c.left
    have hl := b.big
    simp only [keyWeight,ha,hb,hc,Span.width,Nat.cast_sub b.key.2.seg.proper.le]
      at e₁ e₂ e₃ e₄ hl
    exfalso
    linarith

theorem weight_two (ho : hs.Pairwise sep) (hi : ∀ a ∈ hs, i ∈ a.key.2.seg.points)
    (hk : ∀ a ∈ hs, a.key.1 = k) : weightHits hs ≤ 2*wave k := by
  have he : hs.map (fun a => keyWeight a.key) = hs.map (fun _ => wave k) :=
    List.map_congr_left fun a ha => congrArg wave (hk a ha)
  rw [weightHits,he,List.map_const',List.sum_replicate,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast two ho hi hk) (zero_le_one.trans (wave_one k))

theorem at_site (ho : hs.Pairwise sep) (hi : ∀ a ∈ hs, i ∈ a.key.2.seg.points)
    (hk : ∀ a ∈ hs, a.key.1 ≤ k) : weightHits hs ≤ 10*wave k := by
  induction k generalizing hs with
  | zero =>
    have he := weight_two (k := 0) ho hi (fun a ha => Nat.eq_zero_of_le_zero (hk a ha))
    linarith [wave_one 0]
  | succ k ih =>
    let p (a : Hit) := decide (a.key.1 = k+1)
    let q (a : Hit) := !p a
    have he : weightHits (hs.filter p) + weightHits (hs.filter q) = weightHits hs := by
      have ht := ((List.filter_append_perm p hs).map (fun a => keyWeight a.key)).sum_eq
      rwa [List.map_append,List.sum_append] at ht
    have h₁ := weight_two (k := k+1) (ho.filter p)
      (fun a ha => hi a (List.mem_filter.mp ha).1)
      (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2)
    have h₂ := ih (ho.filter q) (fun a ha => hi a (List.mem_filter.mp ha).1)
      (fun a ha => by
        obtain ⟨hm,hn⟩ := List.mem_filter.mp ha
        simp only [q,p,Bool.not_eq_true',decide_eq_false_iff_not] at hn
        exact Nat.le_of_lt_succ (lt_of_le_of_ne (hk a hm) hn))
    linarith [wave_step k]

end Hit

namespace Oracle

variable {m : ℕ} (O : Oracle m)

theorem support_points {u : Key} (hu : u.2.fits m) {i : Fin m}
    (hi : i ∈ (O.mark u).support) : i.val ∈ u.2.seg.points := by
  obtain ⟨hl,hr⟩ := mem_sites.mp (O.support u hu hi)
  exact Span.mem_points.mpr ⟨hl,Nat.le_of_lt_succ hr⟩

/-- Taking a largest remaining stage first yields the order of integration.
All discarded tests at that step are charged to a single site. -/
theorem greedy (hs : List Hit) (ho : hs.Pairwise Hit.sep) (hm : ∀ a ∈ hs, a.key.2.fits m) :
    ∃ us : List Key, us.Subperm (hs.map Hit.key) ∧ (us.map O.mark).Pairwise Mark.ordered ∧
      weightHits hs ≤ 10*totalWeight us := by
  by_cases hn : hs = []
  · subst hs
    exact ⟨[],(List.Sublist.refl []).subperm,by simp,by simp [weightHits,totalWeight]⟩
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image hs.toFinset (fun x => x.key.1)
    ⟨v,List.mem_toFinset.mpr hv⟩
  have hma := List.mem_toFinset.mp ha
  let i := (O.mark a.key).pivot
  let p (b : Hit) := decide (i.val ∈ b.key.2.seg.points)
  let q (b : Hit) := !p b
  have hp : p a = true := decide_eq_true (O.support_points (hm a hma) (Mark.pivot_mem _))
  have hlt : (hs.filter q).length < hs.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨a,hma,by simp [q,hp]⟩
  obtain ⟨us,hsu,hu,hw⟩ := greedy (hs.filter q) (ho.filter q)
    (fun b hb => hm b (List.mem_filter.mp hb).1)
  have hd := Hit.at_site (i := i.val) (k := a.key.1) (ho.filter p)
    (fun b hb => of_decide_eq_true (List.mem_filter.mp hb).2)
    (fun b hb => hmax b (List.mem_toFinset.mpr (List.mem_filter.mp hb).1))
  have hperm := List.filter_append_perm p hs
  refine ⟨a.key::us,?_,?_,?_⟩
  · have hsub : [a.key].Sublist ((hs.filter p).map Hit.key) :=
      List.singleton_sublist.mpr (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨hma,hp⟩,rfl⟩)
    have he := hperm.map Hit.key
    rw [List.map_append] at he
    exact (hsub.subperm.append hsu).trans he.subperm
  · refine List.pairwise_cons.mpr ⟨?_,hu⟩
    intro z hz
    obtain ⟨u,hmu,rfl⟩ := List.mem_map.mp hz
    obtain ⟨ys,he,hy⟩ := hsu
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (hy.subset (he.mem_iff.mpr hmu))
    obtain ⟨hb,hn⟩ := List.mem_filter.mp hb
    simp only [q,p,Bool.not_eq_true',decide_eq_false_iff_not] at hn
    exact fun h => hn (O.support_points (hm b hb) h)
  · have ht := (hperm.map (fun a => keyWeight a.key)).sum_eq
    rw [List.map_append,List.sum_append] at ht
    change weightHits (hs.filter p) + weightHits (hs.filter q) = weightHits hs at ht
    change weightHits hs ≤ 10*(wave a.key.1 + totalWeight us)
    linarith
termination_by hs.length
decreasing_by exact hlt

end Oracle

end XXZ
