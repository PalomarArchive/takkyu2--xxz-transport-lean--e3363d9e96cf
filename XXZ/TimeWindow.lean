module

public import XXZ.Gapless

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real

namespace Band

open Complex in
theorem phase_integral (T e : ℝ) :
    (∫ t in (0:ℝ)..T, Complex.exp ((e:ℂ)*I*t)) =
      Complex.exp ((↑(T*e/2) : ℂ)*I) * ↑(T * Real.sinc (T*e/2)) := by
  by_cases ht : T = 0
  · simp [ht]
  by_cases he : e = 0
  · simp [he]
  let z : ℂ := ↑(T*e/2)
  have ha : (e:ℂ)*I*T = z*I+z*I := by unfold z; push_cast; ring
  have hm : Complex.exp (z*I) - Complex.exp (-(z*I)) = 2 * Complex.sin z * I := by
    rw [← neg_mul,Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
    ring
  have hn : Complex.exp (z*I+z*I) - 1 = Complex.exp (z*I) * (2 * Complex.sin z * I) := by
    rw [← hm,mul_sub,← Complex.exp_add,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  rw [integral_exp_mul_complex (mul_ne_zero (ofReal_ne_zero.mpr he) I_ne_zero),
    ha,ofReal_zero,mul_zero,Complex.exp_zero,hn,Real.sinc_of_ne_zero (by positivity)]
  unfold z
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ht,Complex.ofReal_ne_zero.mpr he]

open Complex in
theorem pulse_square (T e a : ℝ) :
    ‖∫ t in (0:ℝ)..T, Complex.exp ((e:ℂ)*I*t) * (I*(a:ℂ))‖^2 =
      a^2 * timeKernel T e := by
  rw [intervalIntegral.integral_mul_const,phase_integral,norm_mul,norm_mul,norm_mul,
    norm_exp_ofReal_mul_I,norm_I,one_mul,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,sq_abs,sq_abs,mul_comm]
  rfl

theorem time_even (T e : ℝ) : timeKernel T (-e) = timeKernel T e := by
  rw [timeKernel,timeKernel,mul_neg,neg_div,Real.sinc_neg]

theorem time_bounded (T e : ℝ) : 0 ≤ timeKernel T e ∧ timeKernel T e ≤ T^2 := by
  refine ⟨sq_nonneg _,sq_le_sq.mpr ?_⟩
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sinc_le_one _)

theorem fixed_time_limit {μ : Measure ℝ} {seq : ℕ → Measure ℝ} (hw : WeakLimit seq μ) (T : ℝ) :
    Tendsto (fun L => spread (seq L) T) atTop (𝓝 (spread μ T)) := by
  have hc : Continuous (timeKernel T) := by
    unfold timeKernel
    exact (continuous_const.mul (Real.continuous_sinc.comp (by fun_prop))).pow 2
  let f := BoundedContinuousFunction.mkOfBound ⟨timeKernel T,hc⟩ (T^2) (by
    intro x y
    change dist (timeKernel T x) (timeKernel T y) ≤ T^2
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [(time_bounded T x).1,(time_bounded T x).2,
      (time_bounded T y).1,(time_bounded T y).2])
  exact hw.2 f

/-- Identifies the finite-chain integrated current fluctuation with the
spectral integral of `timeKernel`; because the real current matrix is
skew-symmetric, its eigenbasis diagonal vanishes and no mean subtraction is
needed. -/
theorem integrated_spectrum (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (β u v T : ℝ) :
    accumulated L J Δ h β u v T = spread (spectrum J Δ h β u v L) T := by
  let E := energies L J Δ h
  let U := basis L J Δ h
  let A := total (H L J Δ h) (density L J Δ h u v)
  let R := rotate U A
  have ht : Rᵀ = -R := by
    unfold R
    rw [← rotate_tpose,show Aᵀ = -A from total_skew L J Δ h u v]
    simp [rotate]
  let f (i j : Config L) := R i j ^ 2 * timeKernel T (E i-E j)
  have hsymm (i j : Config L) : f j i = f i j := by
    have he : R j i = -R i j := congrArg (fun M => M i j) ht
    unfold f
    rw [he,neg_sq,← neg_sub (E i),time_even]
  have hs : ∑ i, ∑ j, gibbs E β i * f i j = ∑ i, ∑ j, gibbs E β j * f i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsymm j i]
  have hsum : ∑ i, ∑ j, gibbs E β i * f i j =
      ∑ i, ∑ j, (gibbs E β i + gibbs E β j) / 2 * f i j := by
    simp only [div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,← hs]
    ring
  unfold accumulated spread spectrum
  simp only [pulse_square,Finset.mul_sum,lines_integral]
  exact congrArg (fun a : ℝ => a/L) hsum

end Band

end XXZ
