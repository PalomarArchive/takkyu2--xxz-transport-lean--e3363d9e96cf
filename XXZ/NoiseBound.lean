module

public import XXZ.Rates

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


def noiseConst (J Δ W β : ℝ) :=
  let E := 28*coupling J Δ
  let M := maxFactor J Δ W β
  ((2*W + 2*E)*(2*loss M) + 4*E + 2*W*(3*fee W β*E)) * maxDensity J Δ W

theorem noiseConst_nonneg {J Δ W β : ℝ} (hw : 0 < W) (hβ : 0 ≤ β) :
    0 ≤ noiseConst J Δ W β := by
  have := maxDensity_pos J Δ hw
  have := coupling_nonneg J Δ
  have := (zero_le_one.trans (fee_one W hβ))
  have := loss_nonneg (maxFactor_one J Δ hw.le hβ)
  unfold noiseConst
  dsimp only
  positivity

namespace Layout

variable (G : Layout) {J Δ W t η u v x w c : ℝ}


variable {β : ℝ}

theorem noise_bound (hs : Scales J Δ W) (hβ : 0 ≤ β) (hx : 0 < x) (hx' : x ≤ 1)
    (hw : exp (-disorderLog J Δ W * G.k) ≤ w/64) (hw' : w ≤ x/4) :
    noise (fee W β) (maxFactor J Δ W β) (scaleRoot J Δ W G.k) (G.error J Δ W)
        (2*W*x) (maxDensity J Δ W) G.m ≤
      noiseConst J Δ W β * (G.m:ℝ)^2 * (x * scaleRoot J Δ W G.k) := by
  let E := 28*coupling J Δ
  let B := x * scaleRoot J Δ W G.k
  let M := maxFactor J Δ W β
  have he : G.error J Δ W ≤ E*B := G.scaled_error hw hw' hx
  have hW := hs.positive
  have hD := maxDensity_pos J Δ hW
  have hM : 0 ≤ loss M := loss_nonneg (maxFactor_one J Δ hW.le hβ)
  have hR := zero_le_one.trans (fee_one W hβ)
  have hE : 0 ≤ G.error J Δ W := mul_nonneg
    (mul_nonneg (by norm_num) (coupling_nonneg J Δ)) (escape_pos _ _).le
  have h₁ : 2*W*x ≤ 2*W := mul_le_of_le_one_right (by positivity) hx'
  have h₂ := mul_le_mul h₁ (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ 3*fee W β)) (by positivity) (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right
    (show 2*W*x*scaleRoot J Δ W G.k + 2*G.error J Δ W ≤
      2*W*x*scaleRoot J Δ W G.k + 2*(E*B) by linarith only [he])
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hM)
  unfold noise
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add h₃ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))) h₂)
    (sq_nonneg (G.m:ℝ))) hD.le).trans_eq
  unfold noiseConst B E M
  ring

theorem noise_fit (hs : Scales J Δ W) (hβ : 0 ≤ β) (hx : 0 < x) (hx' : x ≤ 1)
    (hw : exp (-disorderLog J Δ W * G.k) ≤ w/64) (hw' : w ≤ x/4) (hd : G.d ≤ G.k)
    (hK : (noiseConst J Δ W β * 32^2) * (G.k:ℝ)^2 ≤ exp (G.k/100)) :
    noise (fee W β) (maxFactor J Δ W β) (scaleRoot J Δ W G.k) (G.error J Δ W)
        (2*W*x) (maxDensity J Δ W) G.m ≤
      3 * fee W β * signalScale x G.k * massScale G.k := by
  have hm : noiseConst J Δ W β * (G.m:ℝ)^2 ≤ exp (G.k/100) := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (G.size_simple hd) 2) (noiseConst_nonneg hs.positive hβ)).trans
    rw [mul_pow,← mul_assoc]
    exact hK
  apply (G.noise_bound hs hβ hx hx' hw hw').trans
  apply (mul_le_mul_of_nonneg_right hm (show 0 ≤ x * scaleRoot J Δ W G.k by
    unfold scaleRoot; positivity)).trans
  rw [mul_left_comm,mul_assoc (3*fee W β)]
  apply le_trans _ (le_mul_of_one_le_left (by unfold signalScale massScale; positivity)
    (show 1 ≤ 3*fee W β by linarith only [fee_one W hβ]))
  rw [scaleRoot,signalScale,massScale,mul_assoc x,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hx.le
  rw [exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hs.log_lower
    (Nat.cast_nonneg (α := ℝ) G.k),Nat.cast_nonneg (α := ℝ) G.k]

end Layout

end Band

end XXZ
