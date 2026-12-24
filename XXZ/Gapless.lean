module

public import XXZ.SymmetricBands

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band

variable {J Δ W β z c a u v x w : ℝ} {N : Family} {μ : Measure ℝ}

theorem reflected_window (he : μ.map (fun e => -e) = μ) (x w : ℝ) :
    μ.real (Set.Ioo (|x|-w) (|x|+w)) = μ.real (Set.Ioo (x-w) (x+w)) := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  rw [abs_of_nonpos hx,Measure.real_def,Measure.real_def]
  conv_lhs => rw [← he,Measure.map_apply (by fun_prop) measurableSet_Ioo]
  have hs : (fun e : ℝ => -e) ⁻¹' Set.Ioo (-x-w) (-x+w) = Set.Ioo (x-w) (x+w) := by
    ext e
    change (-x-w < -e ∧ -e < -x+w) ↔ (x-w < e ∧ e < x+w)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [hs]

/-- Extends a positive-frequency lower bound to arbitrary two-sided intervals
(including windows centered at or crossing zero) via reflection symmetry and a
shifted positive subwindow. -/
theorem widen [IsFiniteMeasure μ] (hz : 0 < z) (hc : 0 < c)
    (he : μ.map (fun e => -e) = μ)
    (h : ∀ x ∈ Set.Ioo (0:ℝ) z, ∀ w ∈ Set.Ioc (0:ℝ) (x/4),
      c * w ^ a * x^2 ≤ μ.real (Set.Ioo (x-w) (x+w)))
    (hx : x ∈ Set.Icc (-(z/2)) (z/2)) (hw : w ∈ Set.Ioc (0:ℝ) (z/2)) :
    c / (4 * (8:ℝ)^a) * w^a * (x^2+w^2) ≤ μ.real (Set.Ioo (x-w) (x+w)) := by
  have h₀ := abs_nonneg x
  have h₁ := abs_le.mpr hx
  have hw' := hw.1
  have hsmall := h (|x|+w/2) ⟨by positivity,by linarith only [hz,h₁,hw.2]⟩
    (w/8) ⟨by positivity,by linarith only [h₀]⟩
  rw [← reflected_window he x w]
  apply le_trans _ (hsmall.trans (measureReal_mono
    (Set.Ioo_subset_Ioo (by linarith only [hw']) (by linarith only [hw']))))
  rw [Real.div_rpow hw'.le (by norm_num : (0:ℝ) ≤ 8)]
  have hsq : x^2+w^2 ≤ 4*(|x|+w/2)^2 := by
    nlinarith only [sq_abs x,sq_nonneg x,mul_nonneg h₀ hw'.le]
  exact (mul_le_mul_of_nonneg_left hsq (by positivity :
    0 ≤ c / (4 * (8:ℝ)^a) * w^a)).trans_eq (by ring)

theorem support_interval (hz : 0 < z) (hc : 0 < c)
    (h : ∀ x ∈ Set.Icc (-z) z, ∀ w ∈ Set.Ioc (0:ℝ) z,
      c * w ^ a * (x^2+w^2) ≤ μ.real (Set.Ioo (x-w) (x+w))) :
    Set.Icc (-z) z ⊆ μ.support := by
  intro x hx
  apply (Measure.mem_support_iff_forall x).mpr
  intro U hU
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hU
  rw [Real.ball_eq_Ioo] at he
  let w := min ε z
  have hw : 0 < w := lt_min hε hz
  have hm : 0 < μ.real (Set.Ioo (x-w) (x+w)) := lt_of_lt_of_le (by positivity)
    (h x hx w ⟨hw,min_le_right ..⟩)
  have hl : w ≤ ε := min_le_left ..
  apply (ENNReal.toReal_pos_iff.mp hm).1.trans_le
  exact measure_mono ((Set.Ioo_subset_Ioo (by linarith) (by linarith)).trans he)

theorem scaled_F (hw : 0 < W) (hb : Bulk J Δ W N) (hβ : 0 ≤ β) (u v : ℝ) (hx : 0 < x) :
    F (scaled N W β u v) x ≤ F (N β (u/W) (v/W^2)) (W*x) := by
  let _ := disorder_probability hw
  obtain ⟨h,hh⟩ := hb.exists
  let _ := (hh β hβ (u/W) (v/W^2)).1.1
  refine le_trans ?_ (F_mono (optical_le β (N β (u/W) (v/W^2))) (mul_pos hw hx))
  refine le_of_eq ?_
  have ht : Continuous (fun e : ℝ => e/W) := by fun_prop
  rw [scaled,F,F,integral_map ht.measurable.aemeasurable
    (lorentz_continuous hx).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with e
  unfold lorentz
  field_simp

theorem scaled_dc (hj : J*Δ ≠ 0) (hw : coupling J Δ * exp 4096 ≤ W)
    (hb : Bulk J Δ W N) (hβ : 0 ≤ β) (huv : u^2+v^2=1) :
    Insulating (scaled N W β u v) := by
  have hp := (scales hj hw).positive
  let _ := disorder_probability hp
  obtain ⟨h,hh⟩ := (scaled_limit hb).exists
  let _ := (hh β hβ u v).1
  obtain ⟨z,hz,hf⟩ := uniform_F hj hw hb
    (upper_of_diagonalization hj hw (strong_diagonalization hj hw) hb)
  obtain ⟨C,hC,hb'⟩ := hf β hβ
  have hd : 0 < damping-1 := by unfold damping; norm_num
  have ht : Tendsto (fun y : ℝ => C*y^(damping-1)) (𝓝[>] 0) (𝓝 0) := by
    have hq := ((continuous_rpow_const hd.le).continuousWithinAt
      (s := Set.Ioi (0:ℝ)) (x := 0)).tendsto.const_mul C
    simpa only [Real.zero_rpow hd.ne',mul_zero] using hq
  apply dc_of_transform
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact div_nonneg (F_nonneg _ _) hy.le
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hz)] with y (hy : 0 < y) hy'
  rw [Real.rpow_sub_one hy.ne',← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    ((scaled_F hp hb hβ u v hy).trans (hb' u v huv y ⟨hy,hy'⟩).le) hy.le

/-- Proves the temperature-uniform two-sided interval absorption lower bound and
full support on `[-z, z]` for independently varying centers and half-widths. -/
theorem interval_absorption (hj : J*Δ ≠ 0) (hw : coupling J Δ * exp 4096 ≤ W)
    (hb : Bulk J Δ W N) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ ∀ B : ℝ, 0 ≤ B → ∃ c : ℝ, 0 < c ∧
      ∀ β ∈ Set.Icc (0:ℝ) B, ∀ u v : ℝ, u^2+v^2 = 1 →
        Insulating (scaled N W β u v) ∧ Set.Icc (-z) z ⊆ (scaled N W β u v).support ∧
        ∀ x ∈ Set.Icc (-z) z, ∀ w ∈ Set.Ioc (0:ℝ) z,
          c * w ^ (1 + (65/2)/disorderLog J Δ W) * (x^2+w^2) ≤
            (scaled N W β u v).real (Set.Ioo (x-w) (x+w)) := by
  obtain ⟨z,hz,hz',h⟩ := compact_absorption hj hw hb
  have hp := (scales hj hw).positive
  let _ := disorder_probability hp
  obtain ⟨h₀,hh⟩ := (scaled_limit hb).exists
  refine ⟨z/2,by positivity,by linarith,fun B hB => ?_⟩
  obtain ⟨c,hc,hf⟩ := h B hB
  let a := 1+(65/2)/disorderLog J Δ W
  have hc' : 0 < c / (4 * (8:ℝ)^a) := by positivity
  refine ⟨_,hc',fun β hβ u v huv => ?_⟩
  let _ := (hh β hβ.1 u v).1
  have ha (x : ℝ) (hx : x ∈ Set.Icc (-(z/2)) (z/2)) (w : ℝ) (ht : w ∈ Set.Ioc (0:ℝ) (z/2)) :=
    widen hz hc (scaled_even hp hb hβ.1 u v) (hf β hβ u v huv) hx ht
  exact ⟨scaled_dc hj hw hb hβ.1 huv,support_interval (by positivity) hc' ha,ha⟩

end Band

end XXZ
