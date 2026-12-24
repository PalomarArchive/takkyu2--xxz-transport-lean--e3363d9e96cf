module

public import XXZ.Emission

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L a m i j k : ℕ} {J Δ β W u v ω τ ε : ℝ} {h : ℕ → ℝ} {X Y : Op L}

theorem edge_bound (J Δ : ℝ) (hh : ∀ x, |h x| ≤ W) (hβ : 0 ≤ β) (hij : i ≤ j) (hj : j ≤ L)
    (hx : Local (Set.Iio (i+2)) X) (hy : Local (Set.Ici (j-1)) Y) :
    |cov J Δ h β X Y| ≤ envelope (maxFactor J Δ W β) (Nat.dist i j) * ‖X‖ * ‖Y‖ := by
  have hM := maxFactor_one J Δ ((abs_nonneg _).trans (hh 0)) hβ
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (envelope_ge hM _) (norm_nonneg X)) (norm_nonneg Y))
  by_cases hd : Nat.sqrt (Nat.dist i j) ≤ 3
  · rw [Nat.sub_eq_zero_of_le hd,pow_zero,mul_one]
    apply (covariance_le _ _ _ X Y (basis_left J Δ h)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) (amplitude_one hM)) (norm_nonneg _)) (norm_nonneg _)
  have hg := zone_gap (m := 1) (by omega) hij (not_le.mp hd)
  simp only [mul_one] at hg
  exact thermal_cov J Δ h β hh ⟨hβ,le_rfl⟩ hx hy hg (by omega) (by omega)

def gap (a m k : ℕ) := Nat.dist (if k < a then a else a+m-1) k

def inset (a m : ℕ) := Set.Ico (a+1) (a+m-1)

theorem gap_cov (J Δ : ℝ) (hh : ∀ x, |h x| ≤ W) (hβ : 0 ≤ β)
    (hl : a+m ≤ L) (hx : Local (Set.Ico a (a+m)) X)
    (hk : k ∉ Ico a (a+m)) (hk' : k < L) (hy : Local (neighborhood k) Y) :
    |cov J Δ h β X Y| ≤ envelope (maxFactor J Δ W β) (gap a m k) * ‖X‖ * ‖Y‖ := by
  rw [mem_Ico] at hk
  rw [gap]
  split
  · rename_i h₀
    have h₁ : Local (Set.Iio (k+2)) Y := hy.mono (by intro z; simp [neighborhood]; omega)
    have h₂ : Local (Set.Ici (a-1)) X := hx.mono (by intro z; simp; omega)
    rw [cov,covariance_sym,Nat.dist_comm,mul_right_comm _ ‖X‖]
    exact edge_bound J Δ hh hβ h₀.le (by omega) h₁ h₂
  exact edge_bound J Δ hh hβ (by omega) hk'.le
    (hx.mono (by intro z; simp; omega)) (hy.mono (by intro z; simp [neighborhood]; omega))

theorem inset_disjoint (hk : k ∉ Ico a (a+m)) :
    Disjoint (inset a m) (neighborhood k) := by
  rw [mem_Ico] at hk
  apply Set.disjoint_left.mpr
  simp only [inset,Set.mem_Ico,neighborhood,Set.mem_ofPred_eq]
  omega

theorem gap_weight (hm : 0 < m) (k : ℕ) :
    |posWeight a k| ≤ (gap a m k + 1:ℝ)*m := by
  have ht : a ≤ k + (gap a m k+1)*m ∧ k ≤ a + (gap a m k+1)*m := by
    have hg := Nat.le_mul_of_pos_right (gap a m k) hm
    rw [Nat.succ_mul]
    unfold gap at *
    split_ifs at * with h₁
    · rw [Nat.dist_eq_sub_of_le_right h₁.le] at *
      omega
    rcases le_total (a+m-1) k with he|he
    · rw [Nat.dist_eq_sub_of_le he] at *
      omega
    omega
  have hr : (a:ℝ) ≤ k + (gap a m k+1:ℝ)*m ∧ (k:ℝ) ≤ a + (gap a m k+1:ℝ)*m :=
    by exact_mod_cast ht
  rw [posWeight,abs_le]
  constructor <;> linarith only [hr.1,hr.2]

theorem gap_sum {M : ℝ} (hM : 1 ≤ M) (a m L : ℕ) :
    ∑ k ∈ range L, weight M (gap a m k) ≤ 2*loss M := by
  have hh (i : ℕ) : (∑ k ∈ range L, weight M (Nat.dist i k)) ≤ loss M :=
    dist_row (weight_pos hM)
      (fun n => (weight_sum hM).sum_le_tsum (range n) (fun _ _ => weight_pos hM _)) _ _
  rw [two_mul]
  apply le_trans _ (add_le_add (hh a) (hh (a+m-1)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro k _
  unfold gap
  split
  · exact le_add_of_nonneg_right (weight_pos hM _)
  exact le_add_of_nonneg_left (weight_pos hM _)

end Band

end XXZ
