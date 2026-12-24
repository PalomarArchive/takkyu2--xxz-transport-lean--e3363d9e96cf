module

public import XXZ.Order

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator
open NormedSpace

variable {L : ℕ}

def heat (X : Op L) (t : ℝ) := exp (t • X)
def changeG (X Y : Op L) (t : ℝ) := heat X t * heat (-Y) t

variable (X Y : Op L) (t : ℝ)

theorem factorial_series (z : ℝ) :
    HasSum (fun n : ℕ => z^n / n.factorial) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact expSeries_div_hasSum_exp z

theorem norm_exponential : ‖exp X‖ ≤ Real.exp ‖X‖ := by
  apply (expSeries_hasSum_exp (𝕂 := ℝ) X).norm_le_of_bounded (factorial_series ‖X‖)
  intro n
  rw [expSeries_apply_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (norm_pow_le _ _) (by positivity)

theorem heat_bound (ht : 0 ≤ t) : ‖heat X t‖ ≤ Real.exp (t*‖X‖) := by
  refine (norm_exponential _).trans_eq ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]

@[simp] theorem heat_zero : heat X 0 = 1 := by simp [heat,exp_zero]
@[simp] theorem changeG_zero : changeG X Y 0 = 1 := by simp [changeG]

theorem heat_add (h : Commute X Y) : heat (X+Y) t = heat X t * heat Y t := by
  simp only [heat, smul_add]
  exact Matrix.exp_add_of_commute _ _ ((h.smul_left _).smul_right _)

theorem heat_time (s : ℝ) : heat X (s+t) = heat X s * heat X t := by
  simp only [heat, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left _).smul_right _)

theorem heat_inverse : heat X t * heat (-X) t = 1 := by
  rw [← heat_add _ _ _ (Commute.refl X).neg_right, add_neg_cancel]
  simp [heat, exp_zero]

theorem heat_ne : heat X t ≠ 0 := by
  intro e
  have h := heat_inverse X t
  rw [e,zero_mul] at h
  exact zero_ne_one h

theorem changeG_inv : changeG X Y t * changeG Y X t = 1 := by
  have e : heat (-Y) t * heat Y t = 1 := by simpa using heat_inverse (-Y) t
  unfold changeG
  rw [mul_assoc, ← mul_assoc (heat (-Y) t), e, one_mul, heat_inverse]

theorem heat_deriv (u : ℝ) : HasDerivAt (heat X) (X * heat X u) u :=
  hasDerivAt_exp_smul_const' X u

theorem heat_deriv' (u : ℝ) : HasDerivAt (heat X) (heat X u * X) u :=
  hasDerivAt_exp_smul_const X u

theorem heat_cont : Continuous (heat X) :=
  continuous_iff_continuousAt.mpr fun t => (heat_deriv X t).continuousAt

theorem changeG_cont : Continuous (changeG X Y) := (heat_cont X).mul (heat_cont (-Y))

theorem changeG_deriv (u : ℝ) :
    HasDerivAt (changeG X Y) (X * changeG X Y u - changeG X Y u * Y) u := by
  change HasDerivAt (fun s => heat X s * heat (-Y) s) _ _
  simpa only [changeG, Pi.mul_def, mul_neg, mul_assoc, sub_eq_add_neg] using
    (heat_deriv X u).mul (heat_deriv' (-Y) u)

theorem reflect_deriv (s : ℝ) :
    HasDerivAt (fun u => heat X (t-u)) (-(heat X (t-s) * X)) s := by
  simpa only [Function.comp_def,neg_smul,one_smul] using
    (heat_deriv' X (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)

theorem reflect_deriv' (s : ℝ) :
    HasDerivAt (fun u => heat (-X) (t-u)) (X * heat (-X) (t-s)) s := by
  simpa only [Function.comp_def,neg_smul,one_smul,neg_mul,neg_neg] using
    (heat_deriv (-X) (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)

def interpolation (X Y V : Op L) (t s : ℝ) :=
  heat X (t-s) * changeG (X+V) (Y+V) s * heat (-Y) (t-s)

variable (V : Op L)

theorem interpolation_deriv (s : ℝ) :
    HasDerivAt (interpolation X Y V t)
      (heat X (t-s) * liouv V (changeG (X+V) (Y+V) s) * heat (-Y) (t-s)) s := by
  convert ((reflect_deriv X t s).mul (changeG_deriv (X+V) (Y+V) s)).mul
    (reflect_deriv' Y t s) using 1
  all_goals first | rfl | (simp only [liouv, Pi.mul_apply]; noncomm_ring)

theorem duhamel :
    changeG (X+V) (Y+V) t - changeG X Y t =
      ∫ s in (0:ℝ)..t, heat X (t-s) * liouv V (changeG (X+V) (Y+V) s) * heat (-Y) (t-s) := by
  have h : Continuous (fun s : ℝ => heat X (t-s) *
      liouv V (changeG (X+V) (Y+V) s) * heat (-Y) (t-s)) := by
    have hx := (heat_cont X).comp ((continuous_const (y := t)).sub continuous_id')
    have hy := (heat_cont (-Y)).comp ((continuous_const (y := t)).sub continuous_id')
    have hz := changeG_cont (X+V) (Y+V)
    exact (hx.mul ((continuous_const.mul hz).sub (hz.mul continuous_const))).mul hy
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => interpolation_deriv X Y t V u) (h.intervalIntegrable _ _)]
  simp [interpolation, show heat X t * heat (-Y) t = changeG X Y t from rfl]

def layerCost (a d : ℝ) (n : ℕ) (t : ℝ) :=
  Real.exp (a*(n+1:ℝ)*t) * (d*t)^n / n.factorial

theorem changeG_le {a : ℝ} (ht : 0 ≤ t) (h : ‖X‖ + ‖Y‖ ≤ a) :
    ‖changeG X Y t‖ ≤ Real.exp (a*t) := by
  apply (norm_mul_le _ _).trans
  refine (mul_le_mul (heat_bound X t ht) (heat_bound (-Y) t ht)
    (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, norm_neg, Real.exp_le_exp, ← mul_add, mul_comm a]
  exact mul_le_mul_of_nonneg_left h ht

theorem sandwich_change {a : ℝ} (ht : 0 ≤ t) (h : ‖X‖ + ‖Y‖ ≤ a) (B : Op L) :
    ‖heat X t * B * heat (-Y) t‖ ≤ Real.exp (a*t) * ‖B‖ := by
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (mul_le_mul (heat_bound X t ht) (heat_bound (-Y) t ht)
    (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, norm_neg, Real.exp_le_exp, ← mul_add, mul_comm a]
  exact mul_le_mul_of_nonneg_left h ht

theorem step_majorant {a d s : ℝ} {n : ℕ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hs : 0 ≤ s) :
    Real.exp (a*(↑(n+1:ℕ)+1)*(t-s)) * (d * layerCost a d n s) ≤
      (Real.exp (a*(↑(n+1:ℕ)+1)*t) * d^(n+1) / n.factorial) * s^n := by
  unfold layerCost
  calc
    _ = Real.exp (a*(↑(n+1:ℕ)+1)*(t-s)+a*(n+1:ℝ)*s) * (d^(n+1) / n.factorial * s^n) := by
      rw [Real.exp_add, mul_pow, pow_succ]
      ring
    _ ≤ Real.exp (a*(↑(n+1:ℕ)+1)*t) * (d^(n+1) / n.factorial * s^n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [Real.exp_le_exp]
      push_cast
      nlinarith
    _ = _ := by ring

theorem duhamel_le {a d : ℝ} {n : ℕ} (ha : 0 ≤ a) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (hx : ‖X‖ + ‖Y‖ ≤ a*(↑(n+1:ℕ)+1))
    (hc : ∀ s : ℝ, 0 ≤ s → ‖liouv V (changeG (X+V) (Y+V) s)‖ ≤ d * layerCost a d n s) :
    ‖changeG (X+V) (Y+V) t - changeG X Y t‖ ≤ layerCost a d (n+1) t := by
  let K := Real.exp (a*(↑(n+1:ℕ)+1)*t) * d^(n+1) / n.factorial
  rw [duhamel]
  apply le_trans (b := ∫ s in (0:ℝ)..t, K * s^n)
  · apply intervalIntegral.norm_integral_le_of_norm_le ht _
      ((continuous_const.mul (continuous_id'.pow n)).intervalIntegrable _ _)
    filter_upwards with s hs
    refine (sandwich_change X Y (t-s) (sub_nonneg.mpr hs.2) hx _).trans ?_
    exact (mul_le_mul_of_nonneg_left (hc s hs.1.le) (Real.exp_pos _).le).trans
      (step_majorant t ha hd hs.1.le)
  · rw [intervalIntegral.integral_const_mul,integral_pow]
    unfold K layerCost
    rw [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, mul_pow]
    push_cast
    exact le_of_eq (by simp only [div_eq_mul_inv,_root_.mul_inv_rev]; ring)

end XXZ
