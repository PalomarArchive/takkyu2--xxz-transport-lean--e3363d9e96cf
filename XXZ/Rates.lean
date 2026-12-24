module

public import XXZ.DepthEstimates

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


namespace Layout

variable (G : Layout) {J Δ W t η u v x w c : ℝ}


theorem chance_fit (hs : Scales J Δ W) (hw : 0 < w) (hd : G.d ≤ G.k)
    (hK : (32000*32*exp 9) * (G.k:ℝ)^2 ≤ exp (G.k/100)) :
    2*freqScale w G.k*G.m ≤ G.chance J Δ W w := by
  have hk : (1:ℝ) ≤ G.k := by exact_mod_cast G.depth
  have hm : (G.m:ℝ) ≤ 32*(G.k:ℝ)^2 := (G.size_simple hd).trans
    (mul_le_mul_of_nonneg_left (by nlinarith only [hk]) (by norm_num))
  have h₁ : 32000*G.m*exp 9 ≤ exp (G.k/100) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 32000))
      (exp_pos 9).le).trans (by linarith only [hK])
  have he : exp ((G.k:ℝ)/100 + (-16*G.k-9)) ≤
      exp (-(3/4)*G.m + 2*(-cost J Δ W*G.len)) := by
    have h₂ := mul_le_mul_of_nonneg_right hs.cost_bound (Nat.cast_nonneg (α := ℝ) G.len)
    rw [exp_le_exp]
    linarith only [G.count hd,G.length_count,h₂,hk]
  calc
    _ = w/16000 * (32000*G.m*exp 9 * exp (-16*G.k-9)) := by
        rw [freqScale, mul_assoc (32000*(G.m:ℝ)),← exp_add,add_sub_cancel]
        ring
    _ ≤ w/16000 * (exp (G.k/100) * exp (-16*G.k-9)) := by gcongr
    _ ≤ w/16000 * exp (-(3/4)*G.m + 2*(-cost J Δ W*G.len)) := by
      rw [← exp_add]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := by
      rw [exp_add,two_mul (-cost J Δ W*G.len),exp_add,← sq,← mul_assoc,chance]
      have hh := powers_high G.m
      rw [neg_div] at hh
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)

theorem signal_fit (hs : Scales J Δ W) (hx : 0 < x) (hd : G.d ≤ G.k) {β : ℝ}
    (hK : 1200000000*fee W β / hopping J W ≤ exp (G.k/100)) :
    6*fee W β*signalScale x G.k ≤ hopping J W*x*(1/2:ℝ)^G.d/200000000 := by
  have ht := hs.hop_pos
  have h₁ : exp (G.k/100)*exp (-(3/4)*(G.k:ℝ)) ≤ (1/2:ℝ)^G.d := by
    rw [← exp_add,one_div,inv_pow]
    apply le_trans _ ((inv_le_inv₀ (exp_pos _) (by positivity : 0 < (2:ℝ)^G.d)).mpr (powers_two G.d))
    rw [← exp_neg,exp_le_exp]
    have hd' : (G.d:ℝ) ≤ G.k := by exact_mod_cast hd
    linarith only [hd',Nat.cast_nonneg (α := ℝ) G.k]
  have h₂ := mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hK)
    (mul_nonneg hx.le (exp_pos (-(3/4)*(G.k:ℝ))).le)
  unfold signalScale
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (mul_nonneg ht.le hx.le)]

theorem quiet_fit (hs : Scales J Δ W) :
    scaleRoot J Δ W G.k ≤ massScale G.k := by
  rw [scaleRoot,massScale,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hs.log_lower
    (Nat.cast_nonneg (α := ℝ) G.k),Nat.cast_nonneg (α := ℝ) G.k]

theorem tiny_fit (hs : Scales J Δ W) {β : ℝ}
    (hK : 4*fee W β*(28*coupling J Δ) ≤ exp (G.k/100)) :
    4*fee W β*G.error J Δ W ≤ scaleRoot J Δ W G.k ^ 2 := by
  rw [error,depthError,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hK (escape_pos _ _).le).trans
  rw [← depthError,G.error_exact,← exp_add,scaleRoot,← exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hs.log_lower
    (Nat.cast_nonneg (α := ℝ) G.k),Nat.cast_nonneg (α := ℝ) G.k]

theorem error_fit (hs : Scales J Δ W)
    (hK : 28*coupling J Δ ≤ exp (G.k/100)) :
    G.error J Δ W ≤ massScale G.k := by
  rw [error,G.error_exact]
  apply (mul_le_mul_of_nonneg_right hK (exp_pos _).le).trans
  rw [← exp_add,massScale,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hs.log_lower
    (Nat.cast_nonneg (α := ℝ) G.k),Nat.cast_nonneg (α := ℝ) G.k]

theorem scaled_error (hw : exp (-disorderLog J Δ W * G.k) ≤ w/64)
    (hw' : w ≤ x/4) (hx : 0 < x) :
    G.error J Δ W ≤ 28*coupling J Δ * (x * scaleRoot J Δ W G.k) := by
  rw [error,G.error_exact,scaleRoot,
    show -(7/4)*disorderLog J Δ W*G.k = -disorderLog J Δ W*G.k +
      -(3/4)*disorderLog J Δ W*G.k by ring,exp_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hw.trans (by linarith only [hw',hx])) (exp_pos _).le)
      (mul_nonneg (by norm_num) (coupling_nonneg J Δ))

end Layout

end Band

end XXZ
