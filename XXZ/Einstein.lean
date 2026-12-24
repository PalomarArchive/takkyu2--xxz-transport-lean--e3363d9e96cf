module

public import XXZ.TimeWindow

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band

variable {T : ℝ} {μ : Measure ℝ}

theorem time_envelope (ht : 0 < T) (e : ℝ) :
    timeKernel T e ≤ 5*T^2 * lorentz T⁻¹ e := by
  have h : timeKernel T e * e^2 ≤ 4 := by
    by_cases he : e = 0
    · simp [he]
    rw [timeKernel,Real.sinc_of_ne_zero (by positivity)]
    have hl : Real.sin (T*e/2)^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_one (T*e/2)) 2
    calc
      _ = 4 * Real.sin (T*e/2)^2 := by field_simp; ring
      _ ≤ 4 := by linarith
  have h' := mul_le_mul_of_nonneg_right (time_bounded T e).2 (sq_nonneg T⁻¹)
  have he : T^2 * (T⁻¹)^2 = 1 := by field_simp
  rw [lorentz,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < e^2+(T⁻¹)^2),mul_add,
    mul_assoc (5:ℝ),he]
  linarith only [h,h',he]

theorem time_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (T : ℝ) :
    Integrable (timeKernel T) μ := by
  have hc : Continuous (timeKernel T) :=
    (continuous_const.mul (Real.continuous_sinc.comp (by fun_prop))).pow 2
  exact integrable_of_le_of_le hc.aestronglyMeasurable
    (Eventually.of_forall fun e => (time_bounded T e).1)
    (Eventually.of_forall fun e => (time_bounded T e).2)
    (integrable_const 0) (integrable_const (T^2))

theorem spread_nonneg (μ : Measure ℝ) (T : ℝ) : 0 ≤ spread μ T :=
  integral_nonneg fun _ => sq_nonneg _

theorem spread_bound (μ : Measure ℝ) [IsFiniteMeasure μ] (ht : 0 < T) :
    spread μ T ≤ 5*T^2 * F μ T⁻¹ := by
  rw [F,← integral_const_mul]
  exact integral_mono (time_integrable μ T)
    ((lorentz_integrable (inv_pos.mpr ht) μ).const_mul _) (time_envelope ht)

theorem optical_spread (μ : Measure ℝ) [IsFiniteMeasure μ] (β T : ℝ) :
    spread (optical β μ) T ≤ spread μ T :=
  integral_mono_measure (optical_le _ _) (Eventually.of_forall fun e => (time_bounded T e).1)
    (time_integrable μ T)

/-- Shows that the thermodynamic time-integrated current fluctuation divided by
the observation time tends to zero. -/
theorem einstein [IsFiniteMeasure μ] (hi : Insulating μ) :
    Tendsto (fun T => spread μ T / T) atTop (𝓝 0) := by
  have hh := (hi.2.2.comp tendsto_inv_atTop_nhdsGT_zero).const_mul 5
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with T hT
    exact div_nonneg (spread_nonneg μ T) hT.le
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp only [Function.comp_apply,abel_eq μ (inv_pos.mpr hT)]
  apply (div_le_div_of_nonneg_right (spread_bound μ hT) hT.le).trans_eq
  field_simp

theorem integrated_upper (μ : Measure ℝ) [IsFiniteMeasure μ] (β : ℝ)
    (hi : Insulating μ) (ho : Insulating (optical β μ)) :
    (∀ T : ℝ, 0 < T →
      spread (optical β μ) T ≤ spread μ T ∧ spread μ T ≤ 5*T^2 * F μ T⁻¹) ∧
    Tendsto (fun T => spread μ T / T) atTop (𝓝 0) ∧
    Tendsto (fun T => spread (optical β μ) T / T) atTop (𝓝 0) := by
  let _ := optical_finite β μ
  exact ⟨fun T ht => ⟨optical_spread μ β T,spread_bound μ ht⟩,einstein hi,einstein ho⟩

end Band

end XXZ
