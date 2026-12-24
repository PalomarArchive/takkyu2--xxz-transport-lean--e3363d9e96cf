module

public import XXZ.Local
public import XXZ.Continuity

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


section Algebra
variable {ι : Type} [Fintype ι] (A B C : Matrix ι ι ℝ)

theorem add_liouv : liouv (A + B) C = liouv A C + liouv B C := by
  rw [liouv_flip, liouv_add, neg_add, liouv_flip C A, liouv_flip C B, neg_neg, neg_neg]

theorem sub_liouv : liouv (A - B) C = liouv A C - liouv B C := by
  rw [liouv_flip, liouv_sub, liouv_flip C A, liouv_flip C B]
  abel

theorem smul_liouv (c : ℝ) : liouv (c • A) B = c • liouv A B := by
  rw [liouv_flip, liouv_smul, liouv_flip B A]
  simp

theorem sum_liouv {α : Type} (s : Finset α) (f : α → Matrix ι ι ℝ) :
    liouv (∑ i ∈ s, f i) A = ∑ i ∈ s, liouv (f i) A := by
  simp only [liouv, Finset.mul_sum, Finset.sum_mul, sum_sub_distrib]

@[simp] theorem liouv_self : liouv A A = 0 := by simp [liouv]
@[simp] theorem liouv_zero : liouv A 0 = 0 := by simp [liouv]
@[simp] theorem zero_liouv : liouv 0 A = 0 := by simp [liouv]

end Algebra

/-- Magnetization on sites `[a, b)`, embedded in the ambient chain of length `L`. -/
def segM (L a b : ℕ) := ∑ x ∈ Ico a b, spin L x

/-- On-site field term plus the bond immediately to its left, assigned to site `x`. -/
def cell (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (x : ℕ) :=
  h x • spin L x + link L J Δ x

/-- Open-boundary Hamiltonian on a nonempty interval `[a, b)`. -/
def segH (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (a b : ℕ) :=
  ∑ x ∈ Ico a b, cell L J Δ h x - link L J Δ a

def charge (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (u v : ℝ) (a b : ℕ) :=
  u • segM L a b + v • segH L J Δ h a b

variable {L a b k : ℕ} (J Δ : ℝ) (h : ℕ → ℝ) (u v : ℝ)

theorem segM_split (ha : a ≤ k) (hb : k ≤ b) :
    segM L a b = segM L a k + segM L k b :=
  (sum_Ico_consecutive _ ha hb).symm

theorem segH_split (ha : a ≤ k) (hb : k ≤ b) :
    segH L J Δ h a b =
      segH L J Δ h a k + link L J Δ k + segH L J Δ h k b := by
  unfold segH
  rw [← sum_Ico_consecutive _ ha hb]
  abel

theorem segH_first (ha : a < b) :
    segH L J Δ h a b = h a • spin L a + ∑ x ∈ Ico (a+1) b, cell L J Δ h x := by
  rw [segH, sum_eq_sum_Ico_succ_bot ha, cell]
  abel

theorem segH_last (ha : a ≤ k) :
    segH L J Δ h a (k+1) = (∑ x ∈ Ico a k, cell L J Δ h x) - link L J Δ a +
      cell L J Δ h k := by
  rw [segH, sum_Ico_succ_top ha]
  abel

@[simp] theorem segM_all : segM L 0 L = mag L := by simp [segM, mag, Nat.Ico_zero_eq_range]
@[simp] theorem segH_all : segH L J Δ h 0 L = H L J Δ h := by
  simp [segH, H, cell, Nat.Ico_zero_eq_range]

theorem prefix_density :
    ∑ x ∈ range k, density L J Δ h u v x = charge L J Δ h u v 0 k +
      v • ((1/2 : ℝ) • link L J Δ k) := by
  have ht := sum_range_sub (link L J Δ) k
  rw [sum_sub_distrib, link_zero, sub_zero, sub_eq_iff_eq_add] at ht
  simp only [density, charge, segM, segH, cell, Nat.Ico_zero_eq_range, sum_add_distrib,
    ← smul_sum, ht, link_zero, sub_zero]
  module

theorem segM_local : Local (Set.Ico a b) (segM L a b) :=
  local_sum fun _ hx => spin_local (Finset.mem_Ico.mp hx)

theorem cell_local {S : Set ℕ} {x : ℕ} (hl : x-1 ∈ S) (hr : x ∈ S) :
    Local S (cell L J Δ h x) :=
  ((spin_local hr).smul _).add (link_local hl hr)

theorem segH_local (hab : a < b) : Local (Set.Ico a b) (segH L J Δ h a b) := by
  rw [segH_first J Δ h hab]
  refine ((spin_local (Set.left_mem_Ico.mpr hab)).smul _).add (local_sum ?_)
  intro i hi
  rw [mem_Ico] at hi
  apply cell_local <;> rw [Set.mem_Ico] <;> omega

theorem charge_local (hab : a < b) : Local (Set.Ico a b) (charge L J Δ h u v a b) :=
  (segM_local.smul _).add ((segH_local J Δ h hab).smul _)

theorem segH_mag : Commute (segH L J Δ h a b) (mag L) := by
  refine (Commute.sum_left _ _ _ ?_).sub_left (link_mag J Δ _)
  intro i _
  exact ((diagonal_mag _).smul_left _).add_left (link_mag J Δ i)

theorem Local.comm_segM {A : Op L} (hA : Local (Set.Ico a b) A)
    (hc : Commute A (mag L)) (hab : a ≤ b) (hb : b ≤ L) :
    Commute A (segM L a b) := by
  have he : segM L a b = mag L - segM L b L - segM L 0 a := by
    rw [← segM_all, segM_split (Nat.zero_le a) (hab.trans hb), segM_split hab hb]
    abel
  rw [he]
  apply Commute.sub_right
  · apply hc.sub_right
    exact hA.commute segM_local (by apply Set.disjoint_left.mpr; simp only [Set.mem_Ico]; omega)
  · exact hA.commute segM_local (by apply Set.disjoint_left.mpr; simp only [Set.mem_Ico]; omega)

theorem segH_M (hab : a < b) (hb : b ≤ L) :
    Commute (segH L J Δ h a b) (segM L a b) :=
  (segH_local J Δ h hab).comm_segM (segH_mag J Δ h) hab.le hb

theorem segH_charge (hab : a < b) (hb : b ≤ L) :
    Commute (segH L J Δ h a b) (charge L J Δ h u v a b) :=
  ((segH_M J Δ h hab hb).smul_right _).add_right ((Commute.refl _).smul_right _)

def leftPart (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (u v : ℝ) (a k : ℕ) :=
  charge L J Δ h u v a k + v • ((1/2 : ℝ) • link L J Δ k)
def rightPart (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (u v : ℝ) (k b : ℕ) :=
  charge L J Δ h u v k b + v • ((1/2 : ℝ) • link L J Δ k)

theorem add_parts (ha : a ≤ k) (hb : k ≤ b) :
    leftPart L J Δ h u v a k + rightPart L J Δ h u v k b = charge L J Δ h u v a b := by
  unfold leftPart rightPart charge
  rw [segH_split J Δ h ha hb, segM_split ha hb]
  module

theorem segH_single (x : ℕ) :
    segH L J Δ h x (x+1) = h x • spin L x := by
  simp [segH_first J Δ h (Nat.lt_succ_self x)]

/-- Only the crossing bond is shared by the two half chains. -/
theorem part_current (ha : a < k) (hb : k < b) (hl : b ≤ L) :
    liouv (segH L J Δ h a b) (leftPart L J Δ h u v a k) =
      u • liouv (link L J Δ k) (segM L a k) +
      v • ((1/2 : ℝ) • (liouv (link L J Δ k) (segH L J Δ h a k) +
        liouv (segH L J Δ h k b) (link L J Δ k))) := by
  have z₁ : liouv (segH L J Δ h a k) (charge L J Δ h u v a k) = 0 :=
    sub_eq_zero.mpr (segH_charge J Δ h u v ha (hb.le.trans hl)).eq
  have z₂ : liouv (segH L J Δ h k b) (charge L J Δ h u v a k) = 0 :=
    (segH_local J Δ h hb).liouv_zero (charge_local J Δ h u v ha)
      (by apply Set.disjoint_left.mpr; simp only [Set.mem_Ico]; omega)
  rw [segH_split J Δ h ha.le hb.le, leftPart, liouv_add, add_liouv, add_liouv, z₁, z₂,
    charge, liouv_add, liouv_smul, liouv_smul, liouv_smul, liouv_smul, add_liouv, add_liouv,
    liouv_self, liouv_flip (segH L J Δ h a k)]
  module

/-- Local commutator formula for a cut current, including the first and last
internal bonds. -/
def cutCurrent (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (u v : ℝ) (k : ℕ) : Op L :=
  u • liouv (link L J Δ k) (spin L (k-1)) +
  v • ((1/2 : ℝ) • (liouv (link L J Δ k) (cell L J Δ h (k-1)) +
    liouv (h k • spin L k + link L J Δ (k+1)) (link L J Δ k)))

theorem isolated_current (ha : a < k) (hb : k < b) (hl : b ≤ L)
    (hlft : a = 0 ∨ a+1 < k) (hrgt : b = L ∨ k+1 < b) :
    liouv (segH L J Δ h a b) (leftPart L J Δ h u v a k) =
      cutCurrent L J Δ h u v k := by
  have hk : k-1+1 = k := by omega
  have hlk : Local (Set.Icc (k-1) k) (link L J Δ k) :=
    link_local (by simp) (by simp)
  have dz : Disjoint (Set.Icc (k-1) k) (Set.Ico a (k-1)) := by
    apply Set.disjoint_left.mpr; simp only [Set.mem_Icc, Set.mem_Ico]; omega
  have dz' : Disjoint (Set.Ico (k+1) b) (Set.Icc (k-1) k) := by
    apply Set.disjoint_left.mpr; simp only [Set.mem_Icc, Set.mem_Ico]; omega
  have m₀ : segM L a k = segM L a (k-1) + spin L (k-1) :=
    by simpa only [hk, segM] using sum_Ico_succ_top (show a ≤ k-1 by omega) (spin L)
  have e₀ : segH L J Δ h a k = segH L J Δ h a (k-1) + cell L J Δ h (k-1) :=
    by simpa only [hk, segH] using segH_last (L := L) J Δ h (show a ≤ k-1 by omega)
  have e₁ : segH L J Δ h k b = h k • spin L k + link L J Δ (k+1) +
      segH L J Δ h (k+1) b := by
    rw [segH_split J Δ h (Nat.le_succ k) hb, segH_single]
  have al : Local (Set.Ico a (k-1)) (segH L J Δ h a (k-1)) := by
    rcases lt_or_eq_of_le (show a ≤ k-1 by omega) with lt|eq
    · exact segH_local J Δ h lt
    have : a = 0 := by omega
    rw [← eq, this]
    simpa [segH] using (local_zero (S := Set.Ico 0 0) (L := L))
  have ar : Local (Set.Ico (k+1) b) (segH L J Δ h (k+1) b) := by
    rcases lt_or_eq_of_le (show k+1 ≤ b by omega) with lt|eq
    · exact segH_local J Δ h lt
    have : b = L := by omega
    rw [eq, this]
    simpa [segH] using (local_zero (S := Set.Ico L L) (L := L))
  rw [part_current J Δ h u v ha hb hl, m₀, e₀, e₁, liouv_add, hlk.liouv_zero segM_local dz,
    liouv_add, hlk.liouv_zero al dz, add_liouv, ar.liouv_zero hlk dz', zero_add, zero_add,
    add_zero]
  rfl

theorem current_eq (hk : 0 < k) (hl : k < L) :
    current (H L J Δ h) (density L J Δ h u v) k = cutCurrent L J Δ h u v k := by
  rw [current, prefix_density, ← segH_all]
  exact isolated_current J Δ h u v hk hl le_rfl (.inl rfl) (.inl rfl)

def strip (k : ℕ) := {x : ℕ | k ≤ x+2 ∧ x ≤ k+1}

theorem cutCurrent_local :
    Local (strip k) (cutCurrent L J Δ h u v k) := by
  have lk : Local (strip k) (link L J Δ k) :=
    link_local (by simp [strip]; omega) (by simp [strip])
  unfold cutCurrent
  refine ((lk.comm (spin_local (by simp [strip]; omega))).smul _).add
    (Local.smul (Local.smul (Local.add (lk.comm (cell_local J Δ h ?_ ?_))
      (Local.comm (Local.add ((spin_local ?_).smul _) (link_local ?_ ?_)) lk)) _) _) <;>
    simp [strip] <;> omega

theorem current_local (hk : k ≤ L) :
    Local (strip k) (current (H L J Δ h) (density L J Δ h u v) k) := by
  by_cases e : k = 0
  · rw [e, current_zero]
    exact local_zero
  rcases hk.eq_or_lt with he|he
  · rw [he, current_end]
    exact local_zero
  rw [current_eq J Δ h u v (by omega) he]
  exact cutCurrent_local J Δ h u v

end XXZ
