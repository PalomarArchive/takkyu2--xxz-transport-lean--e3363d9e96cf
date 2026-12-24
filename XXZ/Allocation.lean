module

public import XXZ.Edges

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

def Slot.take (x : Tile) (C : Span) (n : ℕ) : Slot :=
  let a := max (max C.left n) x.seg.left
  let b := min C.right x.seg.right
  if he : a < b then
    ⟨x,some ⟨a,b,he⟩,by
      intro J h
      obtain rfl : (⟨a,b,he⟩:Span) = J := by simpa using h
      exact ⟨le_max_right _ _,min_le_right _ _⟩⟩
  else ⟨x,none,by simp⟩

theorem Slot.take_tile (x : Tile) (C : Span) (n : ℕ) : (take x C n).tile = x := by
  simp only [take]
  split <;> rfl

theorem Slot.take_inside {x : Tile} {C D : Span} {n : ℕ} (h : D ∈ (take x C n).share) :
    C.covers D ∧ n ≤ D.left := by
  simp only [take] at h
  split at h
  · simp only [Option.mem_some_iff] at h
    subst D
    unfold Span.covers
    simp
  simp at h

theorem Slot.take_edge {x : Tile} {C : Span} {n i : ℕ}
    (hi : i ∈ C.bonds) (hn : n ≤ i) (hx : i ∈ x.seg.bonds) :
    ∃ D ∈ (take x C n).share, i ∈ D.bonds := by
  rw [Span.mem_bonds] at hi hx
  have he : max (max C.left n) x.seg.left < min C.right x.seg.right := by omega
  simp only [take,dite_eq_left he]
  refine ⟨_,rfl,Span.mem_bonds.mpr ?_⟩
  exact ⟨max_le (max_le hi.1 hn) hx.1,lt_min hi.2 hx.2⟩

/-- Distributes the parent allotment from left to right; the scanning position
may pass its end, cutting off any branch with an empty share. -/
def distribute (C : Span) (n : ℕ) (xs : List Tile) : List Slot :=
  List.rec (motive := fun _ : List Tile => ℕ → List Slot) (fun _ => [])
    (fun x _ prev k => Slot.take x C k :: prev (max k x.seg.right)) xs n

theorem distribute_cons (C : Span) (n : ℕ) (x : Tile) (xs : List Tile) :
    distribute C n (x :: xs) = Slot.take x C n :: distribute C (max n x.seg.right) xs := rfl

variable {I C : Span} {n i : ℕ} {xs : List Tile} {ys : List Slot} {c : ℝ}

theorem distribute_tiles (C : Span) (n : ℕ) (xs : List Tile) :
    (distribute C n xs).map Slot.tile = xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => rw [distribute_cons,List.map_cons,Slot.take_tile,ih]

theorem distribute_inside {a : Slot} (ha : a ∈ distribute C n xs)
    {D : Span} (hd : D ∈ a.share) : C.covers D ∧ n ≤ D.left := by
  induction xs generalizing n with
  | nil => cases ha
  | cons x xs ih =>
    rw [distribute_cons,List.mem_cons] at ha
    rcases ha with rfl|ha
    · exact Slot.take_inside hd
    obtain ⟨h₁,h₂⟩ := ih ha
    exact ⟨h₁,(le_max_left _ _).trans h₂⟩

theorem distribute_order (C : Span) (n : ℕ) (xs : List Tile) :
    (distribute C n xs).Pairwise Slot.before := by
  induction xs generalizing n with
  | nil => exact .nil
  | cons x xs ih =>
    rw [distribute_cons,List.pairwise_cons]
    refine ⟨?_,ih _⟩
    intro a ha J hj D hd
    have he := (Slot.take x C n).inside J hj
    rw [Slot.take_tile] at he
    exact he.2.trans ((le_max_right _ _).trans (distribute_inside ha hd).2)

theorem distribute_covers (hs : (lefts xs).Pairwise (· ≤ ·))
    (hi : i ∈ C.bonds) (hn : n ≤ i) (hx : 0 < timesOn xs i) :
    ∃ a ∈ distribute C n xs, ∃ D ∈ a.share, i ∈ D.bonds := by
  induction xs generalizing n with
  | nil => simp [timesOn] at hx
  | cons x xs ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp hs
    rw [distribute_cons]
    by_cases he : i ∈ x.seg.bonds
    · exact ⟨_,List.mem_cons_self,Slot.take_edge hi hn he⟩
    obtain ⟨y,hy,hb⟩ := timesOn_pos.mp hx
    rcases List.mem_cons.mp hy with rfl|hy
    · contradiction
    have hl' : x.seg.left ≤ y.seg.left := hl _ (List.mem_map.mpr ⟨y,hy,rfl⟩)
    have hp : x.seg.right ≤ i := by
      rw [Span.mem_bonds] at he hb
      omega
    obtain ⟨a,ha,h⟩ := ih ht (max_le hn hp) (timesOn_pos.mpr ⟨y,hy,hb⟩)
    exact ⟨a,List.mem_cons_of_mem _ ha,h⟩

structure Allocation (C : Span) (ys : List Slot) : Prop where
  order : ys.Pairwise Slot.before
  inside : ∀ a ∈ ys, ∀ D ∈ a.share, C.covers D
  covers : ∀ i ∈ C.bonds, 0 < timesOn (ys.map Slot.tile) i →
    ∃ a ∈ ys, ∃ D ∈ a.share, i ∈ D.bonds

theorem allocate (C : Span) (hs : (lefts xs).Pairwise (· ≤ ·)) :
    ∃ ys : List Slot, ys.map Slot.tile = xs ∧ Allocation C ys := by
  refine ⟨distribute C 0 xs,distribute_tiles _ _ _,distribute_order _ _ _,
    fun a ha D hd => (distribute_inside ha hd).1,?_⟩
  rw [distribute_tiles]
  exact fun i hi => distribute_covers hs hi (Nat.zero_le _)

theorem map_single {α : Type*} {f : α → ℝ} {l : List α} {a : α}
    (hp : ∀ z, 0 ≤ f z) (ha : a ∈ l) : f a ≤ (l.map f).sum := by
  refine List.single_le_sum (fun t ht => ?_) _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
  exact hp _

namespace Allocation

theorem earned (h : Allocation C ys) (c : ℝ) (i : ℕ) :
    C.credit c i ≤ (ys.map (fun a => a.earned c i)).sum +
      if timesOn (ys.map Slot.tile) i = 0 then 1 else 0 := by
  have hp (a : Slot) := a.earned_nonneg c i
  split
  · refine (C.credit_bounds c i).2.trans (le_add_of_nonneg_left ?_)
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact hp a
  rename_i he
  rw [add_zero]
  have ht := Nat.pos_of_ne_zero he
  by_cases hi : i ∈ C.bonds
  · obtain ⟨a,ha,D,hd,hb⟩ := h.covers i hi ht
    rw [Span.credit_full hi,← Slot.earned_full hd hb c]
    exact map_single (f := fun a => a.earned c i) hp ha
  obtain ⟨x,hx,hb⟩ := timesOn_pos.mp ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact (Slot.earned_outside (h.inside a ha) hi hb c).trans
    (map_single (f := fun a => a.earned c i) hp ha)

theorem used (h : Allocation C ys) (hi : i ∈ C.bonds) :
    (1:ℝ) ≤ (ys.map (fun a => a.used i)).sum +
      if timesOn (ys.map Slot.tile) i = 0 then 1 else 0 := by
  split
  · refine le_add_of_nonneg_left (List.sum_nonneg fun x hx => ?_)
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    exact Slot.used_nonneg _ _
  rename_i he
  obtain ⟨a,ha,D,hd,hb⟩ := h.covers i hi (Nat.pos_of_ne_zero he)
  rw [add_zero,← Slot.used_full hd hb]
  exact map_single (f := fun a => a.used i) (fun a => a.used_nonneg _) ha

def losses (ys : List Slot) (c : ℝ) := (ys.map fun a => a.loss c).sum
def lengthSum (ys : List Slot) := (ys.map fun a => (a.assigned:ℝ)).sum

theorem earned_sum (h : InsideSpan I (ys.map Slot.tile)) (hc : 0 ≤ c) :
    ∑ i ∈ I.bonds, (ys.map (fun a => a.earned c i)).sum =
      (widthSum (ys.map Slot.tile):ℝ) - losses ys c := by
  induction ys with
  | nil => simp [widthSum,losses]
  | cons a ys ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,
      Slot.sum_earned (h a.tile (by simp)) hc,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp only [widthSum,losses,List.map_cons,List.sum_cons,Nat.cast_add]
    ring

theorem used_sum (h : ∀ a ∈ ys, ∀ D ∈ a.share, C.covers D) :
    ∑ i ∈ C.bonds, (ys.map (fun a => a.used i)).sum = lengthSum ys := by
  induction ys with
  | nil => simp [lengthSum]
  | cons a ys ih =>
    have he : ∑ i ∈ C.bonds, a.used i = (a.assigned:ℝ) := by
      unfold Slot.used Slot.assigned
      cases hd : a.share with
      | none => simp
      | some J =>
        have hs := (h a (by simp) J hd).bonds
        simp only [Option.elim_some,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs,
          Span.card_bonds]
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,he,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    rfl

theorem spill_bound (h : Allocation C ys) (hi : I.covers C)
    (hs : InsideSpan I (ys.map Slot.tile)) (hc : 0 ≤ c) :
    losses ys c ≤ (widthSum (ys.map Slot.tile):ℝ) + #(gaps I (ys.map Slot.tile)) -
      I.width + spill c I C := by
  have ht := sum_le_sum (s := I.bonds) fun i _ => h.earned c i
  rw [Span.sum_credit hi hc,sum_add_distrib,earned_sum hs hc,sum_boole] at ht
  unfold gaps
  linarith

theorem length_bound (h : Allocation C ys) (hi : I.covers C) :
    (C.width:ℝ) ≤ lengthSum ys + #(gaps I (ys.map Slot.tile)) := by
  have ht := sum_le_sum (s := C.bonds) fun i hh => h.used hh
  rw [sum_const,nsmul_eq_mul,mul_one,Span.card_bonds,sum_add_distrib,used_sum h.inside,
    sum_boole] at ht
  exact ht.trans (by unfold gaps; gcongr; exact hi.bonds)

end Allocation

end XXZ
