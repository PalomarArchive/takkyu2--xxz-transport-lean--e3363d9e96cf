module

public import XXZ.NoiseBound

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


def leakFactor (J Δ W C D : ℝ) := 5120*C*D*(28*coupling J Δ)^2/W^2

theorem damped_power {x a : ℝ} (hx : 0 < x) (ha : exp (-a) ≤ x) :
    x^damping ≤ x^2 * exp (a/10) := by
  have hh := log_le_log (exp_pos _) ha
  rw [log_exp] at hh
  rw [rpow_def_of_pos hx]
  conv_rhs => lhs; rw [← exp_log hx,← exp_nat_mul]
  rw [← exp_add,exp_le_exp,damping]
  push_cast
  linarith only [hh]

theorem scaled_return (x w : ℝ) (k : ℕ) :
    signalScale x k ^ 2 * massScale k ^ 2 * freqScale w k =
      x^2 * exp (-(95/2)*(k:ℝ)) * w := by
  rw [signalScale,massScale,freqScale,mul_pow,← exp_nat_mul,← exp_nat_mul]
  rw [show -(95/2)*(k:ℝ) = (↑(2:ℕ):ℝ)*(-(3/4)*(k:ℝ)) + (↑(2:ℕ):ℝ)*(-15*(k:ℝ))
    + -16*(k:ℝ) by push_cast; ring,exp_add,exp_add]
  ring

namespace Layout

variable (G : Layout) {J Δ W t η u v x w c : ℝ}


variable {C D : ℝ}

theorem leakage (hw : 0 < W) (hw' : 0 < w) (J Δ C D x : ℝ) :
    16 * (C*x^damping) * (20/(W*w/2)^2 * (D * (2*G.error J Δ W)^2)) =
      leakFactor J Δ W C D * x^damping * (w⁻¹)^2 *
        exp (-(7/2)*disorderLog J Δ W*G.k) := by
  rw [leakFactor,error,G.error_exact,mul_pow (2:ℝ) _,mul_pow (28*coupling J Δ) _,
    ← exp_nat_mul]
  rw [show (↑(2:ℕ):ℝ)*(-(7/4)*disorderLog J Δ W*G.k) =
    -(7/2)*disorderLog J Δ W*G.k by push_cast; ring]
  field_simp
  ring

theorem leakage_fit (hs : Scales J Δ W) (hC : 0 < C) (hD : 0 < D)
    (hx : 0 < x) (hw : 0 < w) (hw' : w ≤ x/4)
    (hk : exp (-disorderLog J Δ W * G.k) ≤ w/64)
    (hK : leakFactor J Δ W C D ≤ exp (G.k/100)) :
    16 * (C*x^damping) * (20/(W*w/2)^2 * (D * (2*G.error J Δ W)^2)) ≤
      signalScale x G.k ^ 2 * massScale G.k ^ 2 * freqScale w G.k := by
  let a := disorderLog J Δ W * G.k
  have ha : exp (-a) ≤ w := by
    unfold a; rw [← neg_mul]; linarith only [hk,hw]
  have hb := damped_power hx (ha.trans (by linarith only [hw',hw]))
  have hc : w⁻¹ ≤ exp a := by
    simpa only [exp_neg,inv_inv] using (inv_le_inv₀ hw (exp_pos _)).mpr ha
  have hl := hs.positive
  have h₀ : 0 ≤ leakFactor J Δ W C D := by unfold leakFactor; positivity
  rw [G.leakage hl hw,scaled_return]
  have hd := mul_le_mul (mul_le_mul hK hb (by positivity) (exp_pos _).le)
    (pow_le_pow_left₀ (by positivity) hc 2) (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_right hd (exp_pos _).le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ha
    (by positivity : 0 ≤ x^2 * exp (-(95/2)*(G.k:ℝ))))
  rw [mul_left_comm _ (x^2),mul_assoc (x^2),mul_assoc (x^2),mul_assoc (x^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
  unfold a
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hs.log_lower
    (Nat.cast_nonneg (α := ℝ) G.k),Nat.cast_nonneg (α := ℝ) G.k]

end Layout

end Band

end XXZ
