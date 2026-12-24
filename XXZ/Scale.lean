module

public import XXZ.Optics

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real

def expense (a b : ℝ) (m : ℕ) (y : ℝ) :=
  y^2 * (m:ℝ)^2 * exp (2*a*m) + (m:ℝ)^3 * exp (-(b-a)*m)

theorem strong_parameters {J Δ W : ℝ} (hj : J * Δ ≠ 0)
    (hw : coupling J Δ * exp 4096 ≤ W) :
    0 < coupling J Δ ∧ 0 < W ∧ 0 < cost J Δ W ∧
    cost J Δ W ≤ exp (-8) ∧ 1792 ≤ decay J Δ W := by
  have hj' := left_ne_zero_of_mul hj
  have hg : 0 < coupling J Δ := by unfold coupling; positivity
  have hw' := lt_of_lt_of_le (mul_pos hg (exp_pos _)) hw
  have he : 4096 ≤ log (W / coupling J Δ) := by
    rw [le_log_iff_exp_le (div_pos hw' hg), le_div_iff₀ hg, mul_comm]
    exact hw
  refine ⟨hg, hw', exp_pos _, ?_, ?_⟩
  · rw [cost, exp_le_exp]
    linarith
  · unfold decay
    linarith

theorem exponent_gt_one {a b : ℝ} (ha : 0 ≤ a) (hab : 3*a < b) :
    1 < exponent a b := by
  have hd : 0 < a+b := by linarith
  unfold exponent kappa
  field_simp
  linarith

theorem strong_exponent {J Δ W : ℝ} (hj : J * Δ ≠ 0)
    (hw : coupling J Δ * exp 4096 ≤ W) :
    199 / 100 < exponent (cost J Δ W) (decay J Δ W) := by
  obtain ⟨_, _, ha, hc, hb⟩ := strong_parameters hj hw
  have hc' := hc.trans (exp_le_one_iff.mpr (by norm_num : (-8:ℝ) ≤ 0))
  have hd : 0 < cost J Δ W + decay J Δ W := by linarith
  unfold exponent kappa
  field_simp
  linarith

theorem rate_asymptotic {a b d : ℝ} (hd : d < exponent a b) :
    Tendsto (fun y : ℝ => rate a b y / y ^ d) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun y : ℝ => 1 - log y) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (1-x))]
      with y hy
    change log y ≤ 1 - x at hy
    linarith
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 + kappa a b)
    (exponent a b - d) (by linarith)).comp ht).mul_const (exp (exponent a b - d))
  rw [zero_mul] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  dsimp [rate, Function.comp]
  rw [rpow_def_of_pos hy, rpow_def_of_pos hy, mul_assoc, ← exp_add,
    mul_comm (exp (log y * _)), mul_div_assoc, ← exp_sub]
  congr 2
  ring

theorem rate_dc {a b : ℝ} (hs : 1 < exponent a b) :
    Tendsto (fun y : ℝ => rate a b y / y) (𝓝[>] 0) (𝓝 0) := by
  simpa only [rpow_one] using rate_asymptotic hs

def overhead (a b : ℝ) := 14^2 * exp (2*kappa a b + 22*a) +
  14^3 * exp (-exponent a b)

/-- Selects the optimal block length `m` as a function of `y` alone, balancing
polarization growth against exponential leakage independently of system volume. -/
theorem optimize {a b y : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hab : 1 ≤ a+b)
    (hy : 0 < y) (hy' : y ≤ 1) :
    ∃ m : ℕ, 10 ≤ m ∧ expense a b m y ≤ overhead a b * rate a b y := by
  let X := 1 - log y
  let r := (2*X + log X) / (a+b)
  let m := ⌈r⌉₊ + 10
  have hX : 1 ≤ X := by unfold X; linarith [log_nonpos hy.le hy']
  have hX' : 0 < X := by linarith
  have hp : 0 < a+b := by linarith
  have hr : 0 ≤ r := div_nonneg (by linarith [log_nonneg hX]) hp.le
  have hr' : r ≤ 3*X := by
    unfold r
    rw [div_le_iff₀ hp]
    nlinarith [log_le_sub_one_of_pos hX']
  have huv : r ≤ m ∧ (m:ℝ) ≤ r + 11 := by
    unfold m
    push_cast
    constructor <;> linarith [Nat.le_ceil r, Nat.ceil_lt_add_one hr]
  have hlen : (m:ℝ) ≤ 14*X := by linarith [huv.2]
  have hk : kappa a b * (a+b) = 2*a := div_mul_cancel₀ _ hp.ne'
  have hr1 : 2*a * r = kappa a b * (2*X + log X) := by
    rw [← hk, mul_assoc, show r = (2*X + log X)/(a+b) from rfl, mul_div_cancel₀ _ hp.ne']
  have hr2 : (b-a) * r = (1 - kappa a b) * (2*X + log X) := by
    have hh : (1 - kappa a b) * (a+b) = b-a := by rw [sub_mul, one_mul,hk]; ring
    rw [← hh, mul_assoc, show r = (2*X + log X)/(a+b) from rfl, mul_div_cancel₀ _ hp.ne']
  have hm1 : 2*a*m ≤ kappa a b * (2*X + log X) + 22*a := by
    rw [← hr1]
    nlinarith [huv.2]
  have hm2 : -(b-a)*m ≤ -(1-kappa a b) * (2*X + log X) := by
    rw [neg_mul, neg_mul, ← hr2]
    exact neg_le_neg (mul_le_mul_of_nonneg_left huv.1 (sub_nonneg.mpr hb))
  refine ⟨m, by unfold m; omega, ?_⟩
  unfold expense overhead
  rw [add_mul]
  apply add_le_add
  · calc
      _ ≤ y^2 * (14*X)^2 * exp (kappa a b * (2*X + log X) + 22*a) := by
        gcongr
      _ = _ := by
        change _ = _ * (y ^ exponent a b * X ^ (2 + kappa a b))
        rw [mul_pow, ← rpow_two y, ← rpow_two X, rpow_def_of_pos hy,
          rpow_def_of_pos hX', rpow_def_of_pos hy, rpow_def_of_pos hX']
        calc
          _ = (14:ℝ)^2 * exp (log y * 2 + log X * 2 +
              (kappa a b * (2*X + log X) + 22*a)) := by simp only [exp_add]; ring
          _ = _ := by
            rw [mul_assoc _ (exp _), ← exp_add, ← exp_add]
            congr 2
            unfold X exponent
            ring
  · calc
      _ ≤ (14*X)^3 * exp (-(1-kappa a b) * (2*X + log X)) := by gcongr
      _ = _ := by
        change _ = _ * (y ^ exponent a b * X ^ (2 + kappa a b))
        rw [mul_pow, ← rpow_natCast X 3, rpow_def_of_pos hX', rpow_def_of_pos hy,
          rpow_def_of_pos hX']
        rw [mul_assoc, ← exp_add, mul_assoc _ (exp _), ← exp_add, ← exp_add]
        push_cast
        congr 2
        unfold X exponent
        ring

theorem dc_from_blocks {a b C : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (ha : 0 ≤ a) (hab : 1 ≤ a+b) (hs : 3*a < b) (hC : 0 ≤ C)
    (h : ∀ m : ℕ, 10 ≤ m → ∀ y : ℝ, 0 < y → y ≤ 1 → F μ y ≤ C * expense a b m y)
    (β : ℝ) :
    (∀ y : ℝ, 0 < y → y ≤ 1 → F μ y ≤ C * overhead a b * rate a b y) ∧
    Insulating μ ∧ Insulating (optical β μ) := by
  have upper (y : ℝ) (hy : 0 < y) (hy' : y ≤ 1) :
      F μ y ≤ C * overhead a b * rate a b y := by
    obtain ⟨m, hm, he⟩ := optimize ha (by linarith : a ≤ b) hab hy hy'
    rw [mul_assoc]
    exact (h m hm y hy hy').trans (mul_le_mul_of_nonneg_left he hC)
  have ht : Tendsto (fun y => F μ y / y) (𝓝[>] 0) (𝓝 0) := by
    have hc := (rate_dc (exponent_gt_one ha hs)).const_mul (C * overhead a b)
    rw [mul_zero] at hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      exact div_nonneg (F_nonneg μ y) hy.le
    · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with y (hy : 0 < y) hy'
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (upper y hy hy') hy.le
  exact ⟨upper, dc_of_transform ht, optical_dc β ht⟩

end XXZ
