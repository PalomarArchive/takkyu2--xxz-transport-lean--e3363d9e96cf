module

public import XXZ.Spread

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator

def inside (L : ℕ) (J Δ : ℝ) (a b x : ℕ) : Op L :=
  if a < x ∧ x < b then link L J Δ x else 0

/-- Local charge density on the open interval, excluding the two exterior boundary bonds. -/
def internal (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (u v : ℝ) (a b x : ℕ) : Op L :=
  u • spin L x + v • (h x • spin L x +
    (1/2 : ℝ) • (inside L J Δ a b x + inside L J Δ a b (x+1)))

variable {L a b k x : ℕ} (J Δ : ℝ) (h : ℕ → ℝ) (u v : ℝ)

theorem internal_local (hx : x ∈ Ico a b) :
    Local (grow a b (x-1) (x+1) 0) (internal L J Δ h u v a b x) := by
  rw [mem_Ico] at hx
  have sp : Local (grow a b (x-1) (x+1) 0) (spin L x) :=
    spin_local (by simp [grow]; omega)
  unfold internal inside
  refine (sp.smul _).add (((sp.smul _).add ((Local.add ?_ ?_).smul _)).smul _)
  all_goals
    split
    · apply link_local <;> simp [grow] <;> omega
    · exact local_zero

theorem norm_inside (L a b x : ℕ) :
    ‖inside L J Δ a b x‖ ≤ coupling J Δ := by
  unfold inside
  split
  · exact norm_link J Δ _ _
  · rw [norm_zero]
    exact coupling_nonneg J Δ

theorem norm_internal {W : ℝ} (hh : |h x| ≤ W) :
    ‖internal L J Δ h u v a b x‖ ≤ magnitude J Δ W u v := by
  have e := smul_le (le_refl |(1:ℝ)/2|) (sum_le_pair (norm_inside J Δ L a b x)
    (norm_inside J Δ L a b (x+1)))
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      show 1/2 * (coupling J Δ + coupling J Δ) = coupling J Δ by ring] at e
  unfold magnitude strength
  rw [div_eq_mul_one_div W]
  exact sum_le_pair (smul_le le_rfl (norm_spin _ _))
    (smul_le le_rfl (sum_le_pair (smul_le hh (norm_spin _ _)) e))

theorem internal_start (ha : a < k) (hb : k ≤ b) :
    ∑ i ∈ Ico a k, internal L J Δ h u v a b i =
    charge L J Δ h u v a k + v • ((1/2 : ℝ) • inside L J Δ a b k) := by
  have hw := sum_Ico_sub (inside L J Δ a b) ha.le
  have h₀ : inside L J Δ a b a = 0 := by simp [inside]
  rw [sum_sub_distrib, h₀, sub_zero, sub_eq_iff_eq_add] at hw
  have hg : ∑ i ∈ Ico a k, inside L J Δ a b i =
      ∑ i ∈ Ico a k, link L J Δ i - link L J Δ a := by
    rw [sum_eq_sum_Ico_succ_bot ha, h₀, zero_add, sum_eq_sum_Ico_succ_bot ha (link L J Δ),
      add_sub_cancel_left]
    exact sum_congr rfl fun i hi => by
      rw [mem_Ico] at hi
      simp [inside, show a < i by omega, show i < b by omega]
  simp only [internal, charge, segM, segH, cell, sum_add_distrib, ← smul_sum, hw, hg]
  module

theorem internal_left (ha : a < k) (hb : k < b) :
    leftPart L J Δ h u v a k = ∑ i ∈ Ico a k, internal L J Δ h u v a b i := by
  rw [internal_start J Δ h u v ha hb.le, inside, ite_eq_left ⟨ha,hb⟩]
  rfl

theorem internal_right (ha : a < k) (hb : k < b) :
    rightPart L J Δ h u v k b = ∑ i ∈ Ico k b, internal L J Δ h u v a b i := by
  apply add_left_cancel (a := leftPart L J Δ h u v a k)
  rw [add_parts J Δ h u v ha.le hb.le, internal_left J Δ h u v ha hb,
    sum_Ico_consecutive _ ha.le hb.le, internal_start J Δ h u v (ha.trans hb) le_rfl]
  simp [inside]

def pad (a b : ℕ) := {x : ℕ | a ≤ x+1 ∧ x ≤ b}

theorem internal_in {w : Finset ℕ} (hw : w ⊆ Ico a b) :
    Local (Set.Ico a b) (∑ i ∈ w, internal L J Δ h u v a b i) :=
  local_sum fun _ hi => (internal_local J Δ h u v (hw hi)).mono Set.inter_subset_left

theorem left_local (ha : a < k) (hb : k < b) :
    Local (Set.Ico a b) (leftPart L J Δ h u v a k) := by
  rw [internal_left J Δ h u v ha hb]
  exact internal_in J Δ h u v (by intro i; simp [mem_Ico]; omega)

theorem right_local (ha : a < k) (hb : k < b) :
    Local (Set.Ico a b) (rightPart L J Δ h u v k b) := by
  rw [internal_right J Δ h u v ha hb]
  exact internal_in J Δ h u v (by intro i; simp [mem_Ico]; omega)

theorem outer_split (hab : a < b) (hl : b ≤ L) :
    H L J Δ h = segH L J Δ h a b + (link L J Δ a + link L J Δ b) +
      (segH L J Δ h 0 a + segH L J Δ h b L) := by
  rw [← segH_all, segH_split J Δ h (Nat.zero_le a) (hab.le.trans hl),
    segH_split J Δ h hab.le hl]
  abel

theorem outer_disjoint {A : Op L} (hl : b ≤ L) (hs : Local (Set.Ico a b) A) :
    liouv (segH L J Δ h 0 a + segH L J Δ h b L) A = 0 := by
  have h₁ : Local (Set.Ico 0 a) (segH L J Δ h 0 a) := by
    rcases a.eq_zero_or_pos with e|e
    · rw [e]; simpa [segH] using (local_zero (S := Set.Ico 0 0) (L := L))
    · exact segH_local J Δ h e
  have h₂ : Local (Set.Ico b L) (segH L J Δ h b L) := by
    rcases hl.eq_or_lt with e|e
    · rw [e]; simpa [segH] using (local_zero (S := Set.Ico L L) (L := L))
    · exact segH_local J Δ h e
  rw [add_liouv, h₁.liouv_zero hs, h₂.liouv_zero hs, add_zero] <;>
    apply Set.disjoint_left.mpr <;> simp only [Set.mem_Ico] <;> omega

end XXZ
