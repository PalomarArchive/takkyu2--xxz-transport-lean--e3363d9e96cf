module

public import XXZ.Absorption

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band

variable {J Δ W l x w c : ℝ} {N : Family}

/-- Absorbs the logarithmic factor in the positive-frequency lower bound
uniformly over all window centers in `(0, 1]`. -/
theorem centre_loss (hl : 0 < l) (hx : 0 < x) (hx' : x ≤ 1) :
    x ^ (2 + 2/l) * (log (1/x))^2 ≤ x^2 * l^2 := by
  let z := -log x / l
  have hz : 0 ≤ z := div_nonneg (neg_nonneg.mpr (log_nonpos hx.le hx')) hl.le
  have he : z ≤ exp z := by linarith only [add_one_le_exp z]
  have he₂ : z^2 ≤ exp (2*z) := by simpa [two_mul,Real.exp_add,sq] using pow_le_pow_left₀ hz he 2
  have hlog : log (1/x) = z*l := by rw [one_div,log_inv]; exact (div_mul_cancel₀ _ hl.ne').symm
  have hpow : x ^ (2/l) = (exp (2*z))⁻¹ := by
    rw [rpow_def_of_pos hx,← Real.exp_neg]
    congr 1
    unfold z
    ring
  rw [rpow_add hx,rpow_two,hpow,hlog,mul_pow,mul_assoc,← mul_assoc (exp (2*z))⁻¹]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ (exp_pos _)).mpr
      (by simpa using he₂ : z^2 ≤ exp (2*z)*1)) (sq_nonneg l)).trans_eq (one_mul _)) (sq_nonneg _)

theorem matched_floor (hl : 0 < l) (hc : 0 < c)
    (hx : 0 < x) (hx' : x ≤ 1) (hw : 0 < w) (hw' : w ≤ x/4) :
    c / l^2 * w ^ (1 + 33/l) * x ^ (2 + 2/l) * (log (1/x))^2 ≤
      c * w ^ (1 + (65/2)/l) * x^2 := by
  have hwidth : w ^ (1 + 33/l) ≤ w ^ (1 + (65/2)/l) :=
    rpow_le_rpow_of_exponent_ge hw (by linarith only [hw',hx'])
      (add_le_add_right (div_le_div_of_nonneg_right (by norm_num) hl.le) _)
  rw [mul_assoc _ (x ^ (2 + 2/l))]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hwidth (by positivity : 0 ≤ c/l^2))
    (centre_loss hl hx hx') (by positivity) (by positivity)).trans
  exact le_of_eq (by field_simp)

/-- Proves the open-interval positive-frequency lower bound `Lower` for any
thermodynamic limiting family of the disordered XXZ chain. -/
theorem matched_pair (hj : J*Δ ≠ 0) (hw : coupling J Δ * exp 4096 ≤ W)
    (hn : Bulk J Δ W N) : Lower J Δ W N := by
  have hl : 0 < disorderLog J Δ W := lt_of_lt_of_le (by norm_num) (scales hj hw).log_lower
  obtain ⟨z,hz,hz',ha⟩ := absorption hj hw hn
  refine ⟨z,hz,fun β hβ => ?_⟩
  obtain ⟨c,hc,hb⟩ := ha β hβ
  refine ⟨c / disorderLog J Δ W ^ 2,by positivity,?_⟩
  intro u v huv x hx w hwt
  exact (matched_floor hl hc hx.1 (hx.2.le.trans hz') hwt.1 hwt.2).trans (hb u v huv x hx w hwt)

theorem full_transport : Transport := by
  intro J Δ W hj hw
  obtain ⟨N,hn,hu⟩ := transport_upper hj hw
  exact ⟨N,hn,hu,matched_pair hj hw hn⟩

end Band

end XXZ
