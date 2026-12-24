module

public import XXZ.Selection

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

/-- Boundary spill into the two sides of an allotment, capped separately at
each endpoint. -/
def spill (c : ℝ) (I C : Span) :=
  min c ((C.left:ℝ)-I.left) + min c ((I.right:ℝ)-C.right)

theorem spill_self {c : ℝ} (hc : 0 ≤ c) (I : Span) : spill c I I = 0 := by
  simp [spill,min_eq_right hc]

theorem spill_mono {c d : ℝ} (h : c ≤ d) (I C : Span) : spill c I C ≤ spill d I C :=
  add_le_add (min_le_min_right _ h) (min_le_min_right _ h)

def capStep (c : ℝ) (n : ℕ) := min c ((n:ℝ)+1) - min c (n:ℝ)

theorem capStep_eq (c : ℝ) (n : ℕ) : capStep c n = max 0 (min 1 (c-n)) := by
  unfold capStep
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem capStep_anti (c : ℝ) : Antitone (capStep c) := by
  intro a b h
  rw [capStep_eq,capStep_eq]
  exact max_le_max_left _ (min_le_min_left _ (sub_le_sub_left (show (a:ℝ) ≤ b from Nat.cast_le.mpr h) c))

theorem capStep_bounds (c : ℝ) (n : ℕ) : 0 ≤ capStep c n ∧ capStep c n ≤ 1 := by
  rw [capStep_eq]
  exact ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

namespace Span

/-- An edge earns one unit, reduced by the marginal spill at that edge. -/
def credit (C : Span) (c : ℝ) (i : ℕ) : ℝ :=
  if i < C.left then 1-capStep c (C.left-(i+1))
  else if C.right ≤ i then 1-capStep c (i-C.right) else 1

variable {I J C D : Span} {c : ℝ} {i : ℕ}

theorem credit_bounds (C : Span) (c : ℝ) (i : ℕ) :
    0 ≤ C.credit c i ∧ C.credit c i ≤ 1 := by
  unfold credit
  split_ifs <;> constructor <;>
    linarith [(capStep_bounds c (C.left-(i+1))).1,(capStep_bounds c (C.left-(i+1))).2,
      (capStep_bounds c (i-C.right)).1,(capStep_bounds c (i-C.right)).2]

theorem credit_full (hi : i ∈ C.bonds) (c : ℝ) : C.credit c i = 1 := by
  obtain ⟨hl,hr⟩ := mem_bonds.mp hi
  rw [credit,ite_eq_right (not_lt.mpr hl),ite_eq_right (not_le.mpr hr)]

theorem credit_inherit (h : C.covers D) (hi : i ∉ C.bonds) (c : ℝ) :
    C.credit c i ≤ D.credit c i := by
  have hp := D.proper
  rw [mem_bonds] at hi
  obtain ⟨hl,hr⟩ := h
  by_cases he : i < C.left
  · rw [credit,credit,ite_eq_left he,ite_eq_left (he.trans_le hl)]
    exact sub_le_sub_left (capStep_anti c (Nat.sub_le_sub_right hl _)) _
  rw [credit,credit,ite_eq_right he,ite_eq_left (show C.right ≤ i by omega),
    ite_eq_right (show ¬ i < D.left by omega),ite_eq_left (show D.right ≤ i by omega)]
  exact sub_le_sub_left (capStep_anti c (Nat.sub_le_sub_left hr _)) _

def level (C : Span) (c : ℝ) (i : ℕ) :=
  min c ((i-C.right:ℕ):ℝ) - min c ((C.left-i:ℕ):ℝ)

theorem credit_eq (C : Span) (c : ℝ) (i : ℕ) :
    C.credit c i = 1 - (C.level c (i+1) - C.level c i) := by
  have hp := C.proper
  unfold credit level capStep
  split_ifs
  · rw [Nat.sub_eq_zero_of_le (show i+1 ≤ C.right by omega),
        Nat.sub_eq_zero_of_le (show i ≤ C.right by omega),
        show C.left-i=C.left-(i+1)+1 by omega,Nat.cast_succ]
    ring
  · rw [Nat.sub_eq_zero_of_le (show C.left ≤ i+1 by omega),
        Nat.sub_eq_zero_of_le (show C.left ≤ i by omega),
        show i+1-C.right=i-C.right+1 by omega,Nat.cast_succ]
    ring
  · rw [Nat.sub_eq_zero_of_le (show i+1 ≤ C.right by omega),
        Nat.sub_eq_zero_of_le (show i ≤ C.right by omega),
        Nat.sub_eq_zero_of_le (show C.left ≤ i+1 by omega),
        Nat.sub_eq_zero_of_le (show C.left ≤ i by omega)]
    ring

theorem sum_credit (h : I.covers C) (hc : 0 ≤ c) :
    ∑ i ∈ I.bonds, C.credit c i = (I.width:ℝ) - spill c I C := by
  have hp := C.proper
  obtain ⟨hl,hr⟩ := h
  simp only [credit_eq,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_bonds]
  rw [← sum_sub_distrib,bonds,Finset.sum_Ico_sub (C.level c) I.proper.le]
  unfold level spill
  rw [Nat.sub_eq_zero_of_le (show I.left ≤ C.right by omega),
      Nat.sub_eq_zero_of_le (show C.left ≤ I.right by omega),Nat.cast_sub hl,Nat.cast_sub hr,
      Nat.cast_zero,min_eq_right hc]
  ring

end Span

/-- A cut-off child receives an empty allotment. -/
structure Slot where
  tile : Tile
  share : Option Span
  inside : ∀ C ∈ share, tile.seg.covers C

namespace Slot

def before (a b : Slot) := ∀ C ∈ a.share, ∀ D ∈ b.share, C.right ≤ D.left

def earned (a : Slot) (c : ℝ) (i : ℕ) : ℝ :=
  if i ∈ a.tile.seg.bonds then a.share.elim 1 (fun C => C.credit c i) else 0

def used (a : Slot) (i : ℕ) : ℝ := a.share.elim 0 fun C => if i ∈ C.bonds then 1 else 0

def assigned (a : Slot) : ℕ := a.share.elim 0 Span.width
def loss (a : Slot) (c : ℝ) := a.share.elim 0 (spill c a.tile.seg)

variable {a : Slot} {c : ℝ} {i : ℕ} {I C : Span}

theorem earned_nonneg (a : Slot) (c : ℝ) (i : ℕ) : 0 ≤ a.earned c i := by
  unfold earned
  split
  · cases a.share with
    | none => exact zero_le_one
    | some J => exact (J.credit_bounds c i).1
  exact le_rfl

theorem used_nonneg (a : Slot) (i : ℕ) : 0 ≤ a.used i := by
  unfold used
  cases a.share with
  | none => exact le_rfl
  | some C => simp only [Option.elim_some]; split <;> norm_num

theorem earned_full (h : C ∈ a.share) (hi : i ∈ C.bonds) (c : ℝ) : a.earned c i = 1 := by
  rw [earned,ite_eq_left ((a.inside C h).bonds hi),show a.share = some C from h]
  exact Span.credit_full hi c

theorem used_full (h : C ∈ a.share) (hi : i ∈ C.bonds) : a.used i = 1 := by
  rw [used,show a.share = some C from h,Option.elim_some,ite_eq_left hi]

theorem earned_outside (h : ∀ D ∈ a.share, C.covers D)
    (hi : i ∉ C.bonds) (hb : i ∈ a.tile.seg.bonds) (c : ℝ) :
    C.credit c i ≤ a.earned c i := by
  rw [earned,ite_eq_left hb]
  cases he : a.share with
  | none => exact (C.credit_bounds c i).2
  | some D => exact Span.credit_inherit (h D he) hi _

theorem sum_earned (h : I.covers a.tile.seg) (hc : 0 ≤ c) :
    ∑ i ∈ I.bonds, a.earned c i = (a.tile.seg.width:ℝ)-a.loss c := by
  rw [← sum_subset h.bonds (fun i _ hi => by rw [earned,ite_eq_right hi])]
  unfold loss
  simp only [earned]
  rw [sum_congr rfl (g := fun i => a.share.elim 1 (fun C => C.credit c i))
    (fun i hi => ite_eq_left hi)]
  cases he : a.share with
  | none => simp
  | some J => exact Span.sum_credit (a.inside J he) hc

theorem sum_used (h : I.covers a.tile.seg) :
    ∑ i ∈ I.bonds, a.used i = (a.assigned:ℝ) := by
  unfold used assigned
  cases he : a.share with
  | none => simp
  | some J =>
    have hs := (h.trans (a.inside J he)).bonds
    simp only [Option.elim_some,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hs,Span.card_bonds]

end Slot

end XXZ
