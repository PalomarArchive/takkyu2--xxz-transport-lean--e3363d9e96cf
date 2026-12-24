module

public import XXZ.Offsets

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

/-- Both endpoints are sites, and intervals in a history have at least one edge. -/
@[ext] structure Span where
  left : ℕ
  right : ℕ
  proper : left < right
  deriving DecidableEq

namespace Span

def width (I : Span) := I.right - I.left
def points (I : Span) := Icc I.left I.right
def bonds (I : Span) := Ico I.left I.right
def covers (I J : Span) := I.left ≤ J.left ∧ J.right ≤ I.right

variable {I J K : Span} {x : ℕ}

theorem width_pos (I : Span) : 0 < I.width := Nat.sub_pos_of_lt I.proper
theorem end_eq (I : Span) : I.right = I.left+I.width := by
  rw [width,Nat.add_sub_of_le I.proper.le]

@[simp] theorem mem_points : x ∈ I.points ↔ I.left ≤ x ∧ x ≤ I.right := mem_Icc
@[simp] theorem mem_bonds : x ∈ I.bonds ↔ I.left ≤ x ∧ x < I.right := mem_Ico

@[simp] theorem card_points (I : Span) : #I.points = I.width+1 := by
  rw [points,Nat.card_Icc,width]
  have := I.proper
  omega

@[simp] theorem card_bonds (I : Span) : #I.bonds = I.width := Nat.card_Ico _ _

theorem covers.refl (I : Span) : I.covers I := ⟨le_rfl,le_rfl⟩
theorem covers.trans (h : I.covers J) (g : J.covers K) : I.covers K :=
  ⟨h.1.trans g.1,g.2.trans h.2⟩
theorem covers.narrow (h : I.covers J) : J.width ≤ I.width := by unfold width; unfold covers at h; omega

theorem covers.points (h : I.covers J) : J.points ⊆ I.points :=
  Finset.Icc_subset_Icc h.1 h.2
theorem covers.bonds (h : I.covers J) : J.bonds ⊆ I.bonds :=
  Finset.Ico_subset_Ico h.1 h.2

theorem left_mem (I : Span) : I.left ∈ I.points := mem_points.mpr ⟨le_rfl,I.proper.le⟩
theorem right_mem (I : Span) : I.right ∈ I.points := mem_points.mpr ⟨I.proper.le,le_rfl⟩
theorem bond_pts (hx : x ∈ I.bonds) : x ∈ I.points ∧ x+1 ∈ I.points := by
  simp only [mem_points,mem_bonds] at *
  omega

end Span

abbrev SpinPair := Bool × Bool

/-- The matrix unit has no spin data outside its support. -/
@[ext] structure Tile where
  seg : Span
  bits : ℕ → SpinPair
  clear : ∀ i, i ∉ seg.points → bits i = (false,false)

namespace Tile

def flip (x : Tile) (i : ℕ) : Prop := (x.bits i).1 ≠ (x.bits i).2
def fits (x : Tile) (m : ℕ) := x.seg.right < m
def diagonal (x : Tile) := ∀ i, ¬ x.flip i
def rev (x : Tile) : Tile :=
  ⟨x.seg,fun i => (x.bits i).swap,fun i hi => by simp [x.clear i hi]⟩

@[simp] theorem rev_seg (x : Tile) : x.rev.seg = x.seg := rfl
@[simp] theorem rev_rev (x : Tile) : x.rev.rev = x := by ext <;> rfl

theorem flip_mem {x : Tile} {i : ℕ} (h : x.flip i) : i ∈ x.seg.points := by
  by_contra he
  exact h (by simp [x.clear i he])

def Beneath (x y : Tile) :=
  y.seg.covers x.seg ∧ (∀ i ∈ x.seg.points, y.bits i = x.bits i) ∧
    ∀ i, y.flip i → x.flip i

theorem Beneath.refl (x : Tile) : Beneath x x :=
  ⟨.refl _,fun _ _ => rfl,fun _ he => he⟩

theorem Beneath.trans {x y z : Tile} (h : Beneath x y) (g : Beneath y z) : Beneath x z :=
  ⟨g.1.trans h.1,fun i hi => (g.2.1 i (h.1.points hi)).trans (h.2.1 i hi),
    fun i h' => h.2.2 i (g.2.2 i h')⟩

end Tile

def usesPoint (x : Tile) (i : ℕ) : ℕ := if i ∈ x.seg.points then 1 else 0
def usesBond (x : Tile) (i : ℕ) : ℕ := if i ∈ x.seg.bonds then 1 else 0

def timesAt (xs : List Tile) (i : ℕ) := (xs.map fun x => usesPoint x i).sum
def timesOn (xs : List Tile) (i : ℕ) := (xs.map fun x => usesBond x i).sum

def widthSum (xs : List Tile) := (xs.map fun x => x.seg.width).sum

def InsideSpan (I : Span) (xs : List Tile) := ∀ x ∈ xs, I.covers x.seg

def gaps (I : Span) (xs : List Tile) := I.bonds.filter (fun i => timesOn xs i = 0)
def holes (I : Span) (xs : List Tile) := I.points.filter (fun i => timesAt xs i = 0)
def extras (I : Span) (xs : List Tile) := I.points.filter (fun i => timesAt xs i ≠ 1)
def excessWidth (I : Span) (xs : List Tile) := widthSum xs + #(gaps I xs) - I.width

variable {I : Span} {xs : List Tile} {i : ℕ}

theorem timesAt_pos :
    0 < timesAt xs i ↔ ∃ x ∈ xs, i ∈ x.seg.points := by
  induction xs with
  | nil => simp [timesAt]
  | cons x xs ih =>
    change 0 < usesPoint x i + timesAt xs i ↔ _
    simp [usesPoint,ih]; split <;> simp_all

theorem timesOn_pos :
    0 < timesOn xs i ↔ ∃ x ∈ xs, i ∈ x.seg.bonds := by
  induction xs with
  | nil => simp [timesOn]
  | cons x xs ih =>
    change 0 < usesBond x i + timesOn xs i ↔ _
    simp [usesBond,ih]; split <;> simp_all

theorem InsideSpan.site_sum (h : InsideSpan I xs) :
    ∑ i ∈ I.points, timesAt xs i = widthSum xs + xs.length := by
  induction xs with
  | nil => simp [timesAt,widthSum]
  | cons x xs ih =>
    have hs : I.points.filter (fun i => i ∈ x.seg.points) = x.seg.points :=
      filter_mem_eq_inter |>.trans (inter_eq_right.mpr (h x (by simp)).points)
    have he (i) : timesAt (x::xs) i = usesPoint x i + timesAt xs i := rfl
    simp only [he,Finset.sum_add_distrib,ih (fun y hy => h y (by simp [hy])),
      usesPoint,Finset.sum_boole,hs,Nat.cast_id,Span.card_points,widthSum,List.map_cons,
      List.sum_cons,List.length_cons]
    omega

theorem InsideSpan.bond_sum (h : InsideSpan I xs) :
    ∑ i ∈ I.bonds, timesOn xs i = widthSum xs := by
  induction xs with
  | nil => simp [timesOn,widthSum]
  | cons x xs ih =>
    have hs : I.bonds.filter (fun i => i ∈ x.seg.bonds) = x.seg.bonds :=
      filter_mem_eq_inter |>.trans (inter_eq_right.mpr (h x (by simp)).bonds)
    have he (i) : timesOn (x::xs) i = usesBond x i + timesOn xs i := rfl
    simp only [he,Finset.sum_add_distrib,ih (fun y hy => h y (by simp [hy])),
      usesBond,Finset.sum_boole,hs,Nat.cast_id,Span.card_bonds,widthSum,List.map_cons,
      List.sum_cons]

theorem InsideSpan.covered (h : InsideSpan I xs) : I.width ≤ widthSum xs + #(gaps I xs) := by
  have he : ∀ i, 1 ≤ timesOn xs i + if timesOn xs i = 0 then 1 else 0 := by
    intro i; split <;> omega
  have hb := sum_le_sum (s := I.bonds) fun i _ => he i
  simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,Span.card_bonds,sum_add_distrib,
    h.bond_sum,sum_boole,gaps] using hb

theorem InsideSpan.hole_count (h : InsideSpan I xs) (hne : xs ≠ []) :
    #(holes I xs) ≤ #(gaps I xs) := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hne
  let z := x.seg.left
  have hz := Span.mem_points.mp ((h x hx).points x.seg.left_mem)
  have hi (i : ℕ) (hh : i ∈ holes I xs) : i ∈ I.points ∧ ∀ y ∈ xs, i ∉ y.seg.points := by
    rw [holes,mem_filter] at hh
    exact ⟨hh.1,fun y hy hi => (Nat.ne_of_gt (timesAt_pos.mpr ⟨y,hy,hi⟩)) hh.2⟩
  have he (i : ℕ) (hh : i ∈ holes I xs) : i ≠ z := by
    rintro rfl
    exact (hi _ hh).2 x hx x.seg.left_mem
  apply card_le_card_of_injOn (fun i => if i < z then i else i-1)
  · intro i h₁
    obtain ⟨h₂,h₃⟩ := hi i h₁
    have h₄ := he i h₁
    rw [Span.mem_points] at h₂
    change (if i < z then i else i-1) ∈ gaps I xs
    rw [gaps,mem_filter]
    constructor
    · rw [Span.mem_bonds]
      unfold z at *
      split <;> omega
    · by_contra hn
      obtain ⟨y,hy,hb⟩ := timesOn_pos.mp (Nat.pos_of_ne_zero hn)
      apply h₃ y hy
      rw [Span.mem_bonds] at hb
      rw [Span.mem_points]
      split at hb <;> omega
  · intro i hi' j hj' hij
    have := he i hi'
    have := he j hj'
    dsimp only at hij
    split_ifs at hij <;> omega

theorem InsideSpan.free_pairs (h : InsideSpan I xs) (hne : xs ≠ []) :
    #(extras I xs) + 1 ≤ #(gaps I xs) + excessWidth I xs + xs.length := by
  have he (i : ℕ) : (if timesAt xs i ≠ 1 then 1 else 0) + 1 ≤
      timesAt xs i + (if timesAt xs i = 0 then 1 else 0) + (if timesAt xs i = 0 then 1 else 0) := by
    split_ifs <;> omega
  have hb := sum_le_sum (s := I.points) fun i _ => he i
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,Nat.cast_id,Span.card_points,
    h.site_sum] at hb
  have hc := h.hole_count hne
  unfold holes at hc
  unfold excessWidth extras
  omega

end XXZ
