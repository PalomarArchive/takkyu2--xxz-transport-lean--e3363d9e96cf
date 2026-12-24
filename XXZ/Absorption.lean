module

public import XXZ.UniformSlot

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band

variable {J Δ W x w r l : ℝ} {N : Family} {k K : ℕ}

theorem measured_return (x w : ℝ) (k : ℕ) :
    signalScale x k ^ 2 * massScale k * freqScale w k =
      x^2 * (w * exp (-(65/2)*(k:ℝ))) := by
  rw [signalScale,massScale,freqScale,mul_pow,← exp_nat_mul]
  rw [show -(65/2)*(k:ℝ) = (↑(2:ℕ):ℝ)*(-(3/4)*(k:ℝ)) + -15*(k:ℝ)
    + -16*(k:ℝ) by push_cast; ring,exp_add,exp_add]
  ring

theorem width_return (hw : 0 < w) (hk : (k:ℝ) ≤ -log w / l + (K+1:ℝ)) :
    w ^ (1 + (65/2)/l) * exp (-(65/2)*(K+1:ℝ)) ≤ w * exp (-(65/2)*(k:ℝ)) := by
  rw [rpow_add hw,rpow_one,mul_assoc,rpow_def_of_pos hw,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hw.le
  rw [exp_le_exp,← mul_div_assoc, mul_comm (log w),mul_div_assoc]
  rw [neg_div] at hk
  linarith only [hk]

theorem payout (hr : 0 < r) (M x : ℝ) (hw : 0 < w)
    (hk : (k:ℝ) ≤ -log w / l + (K+1:ℝ)) :
    (r * exp (-(65/2)*(K+1:ℝ)) / (2*expense M)) * w ^ (1+(65/2)/l) * x^2 ≤
      r*(signalScale x k ^ 2 * massScale k * freqScale w k / (2*expense M)) := by
  have hm := expense_pos M
  rw [measured_return]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (width_return hw hk)
      (sq_nonneg x)) (by positivity)) hr.le)
  exact le_of_eq (by ring)

/-- Proves a temperature-uniform positive-frequency absorption lower bound whose
frequency threshold is independent of `β` and loses no power of the window center. -/
theorem compact_absorption (hj : J*Δ ≠ 0) (hW : coupling J Δ * exp 4096 ≤ W)
    (hn : Bulk J Δ W N) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ ≤ 1 ∧ ∀ B : ℝ, 0 ≤ B → ∃ c : ℝ, 0 < c ∧
      ∀ β ∈ Set.Icc (0:ℝ) B,
      ∀ u v : ℝ, u^2+v^2 = 1 → ∀ x ∈ Set.Ioo (0:ℝ) x₀, ∀ w ∈ Set.Ioc (0:ℝ) (x/4),
        c * w ^ (1 + (65/2)/disorderLog J Δ W) * x^2 ≤
          (scaled N W β u v).real (Set.Ioo (x-w) (x+w)) := by
  have hs := scales hj hW
  have hu := upper_of_diagonalization hj hW (strong_diagonalization hj hW) hn
  obtain ⟨z,hz,hF₀⟩ := uniform_F_on hj hW hn hu
  have ht := hs.hop_pos
  refine ⟨min z (min (1/10000) (hopping J W ^ 7)),by positivity,
    (min_le_right ..).trans ((min_le_left ..).trans (by norm_num)),?_⟩
  intro B hB
  obtain ⟨C,hC,hF⟩ := hF₀ B hB
  obtain ⟨D,hD,hV⟩ := thermal_control J Δ hs.positive.le B hB
  obtain ⟨r,hr,hr'⟩ := uniform_km hs.positive hB
  obtain ⟨K,hK,hLarge⟩ := uniform_large hs hB C D
  have hM := expense_pos (maxFactor J Δ W B)
  refine ⟨r * exp (-(65/2)*(K+1:ℝ)) / (2*(8 * expense (maxFactor J Δ W B))),by positivity,?_⟩
  rintro β hb u v huv x ⟨hx,hx'⟩ w ⟨hw,hw'⟩
  have hβ := hb.1
  obtain ⟨hxz,hxt⟩ := lt_min_iff.mp hx'
  obtain ⟨hxs,hx₇⟩ := lt_min_iff.mp hxt
  have hx₁ : x < 1 := by linarith only [hxs]
  obtain ⟨G,hg⟩ := choose_slot hs hβ hC hD hK (hLarge β hb) hx hx₁.le hx₇ hw hw'
  have ho := G.often hs hβ huv hx hxs.le hw hw' hg.price hg.prob
  have hp := hs.positive
  have hc := expense_compare (maxFactor_one J Δ hp.le hβ) (maxFactor_mono J Δ hp.le hb)
  have hex := expense_pos (maxFactor J Δ W β)
  refine le_trans ?_ ((payout hr (maxFactor J Δ W β) x hw hg.short).trans ?_)
  · gcongr
  exact paid_reception hp hβ hn (by have := G.size_min; omega : 0 < G.m)
    (fun h hh => hV h hh β hb) hD
    (by unfold freqScale; positivity) (by unfold signalScale; positivity)
    (exp_pos _) (by positivity) hg.leakage (by positivity)
    (hF β hb u v huv x ⟨hx,hxz⟩) ho ⟨hx,hx₁⟩ ⟨hw,hw'⟩ (by linarith) hr (hr' β hb)

theorem absorption (hj : J*Δ ≠ 0) (hW : coupling J Δ * exp 4096 ≤ W)
    (hn : Bulk J Δ W N) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ x₀ ≤ 1 ∧ ∀ β : ℝ, 0 ≤ β → ∃ c : ℝ, 0 < c ∧
      ∀ u v : ℝ, u^2+v^2 = 1 → ∀ x ∈ Set.Ioo (0:ℝ) x₀, ∀ w ∈ Set.Ioc (0:ℝ) (x/4),
        c * w ^ (1 + (65/2)/disorderLog J Δ W) * x^2 ≤
          (scaled N W β u v).real (Set.Ioo (x-w) (x+w)) := by
  obtain ⟨z,hz,hz',h⟩ := compact_absorption hj hW hn
  refine ⟨z,hz,hz',fun β hβ => ?_⟩
  obtain ⟨c,hc,ha⟩ := h β hβ
  exact ⟨c,hc,ha β ⟨hβ,le_rfl⟩⟩

end Band

end XXZ
