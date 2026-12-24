module

import Solution

/-! # Downstream physical-corollary checks

Consumes only `Solution` without importing any internal proof module, verifying
that downstream proofs can derive the origin-centered power-law absorption
bound, the arbitrary exponent `3 + δ` bound at sufficiently strong disorder,
and pure spin and pure energy insulating/Einstein limits directly from the
public theorem `XXZ.transport_bounds`.
-/

noncomputable section

open XXZ Filter MeasureTheory
open scoped Topology

namespace DownstreamCheck

/-- Setting `x = 0` in `XXZ.transport_bounds` yields an origin-centered
power-law lower bound with exponent `3 + 32.5 / log(W / g)`. -/
private theorem origin_window_lower (J Δ W : ℝ) (hj : J * Δ ≠ 0)
    (hw : coupling J Δ * Real.exp 4096 ≤ W) :
    ∃ N : Family, Bulk J Δ W N ∧ Upper J Δ W N ∧
      ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ ∀ B : ℝ, 0 ≤ B → ∃ c : ℝ, 0 < c ∧
        ∀ β ∈ Set.Icc (0 : ℝ) B, ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 →
          Insulating (scaled N W β u v) ∧
          ∀ w ∈ Set.Ioc (0 : ℝ) z,
            c * w ^ (3 + (65 / 2) / Real.log (W / coupling J Δ)) ≤
              (scaled N W β u v).real (Set.Ioo (-w) w) := by
  obtain ⟨_, _, _, N, hB, hU, _, _, _, z, hz, hz1, hlow⟩ := transport_bounds J Δ W hj hw
  refine ⟨N, hB, hU, z, hz, hz1, fun B hB0 => ?_⟩
  obtain ⟨c, hc, hβ⟩ := hlow B hB0
  refine ⟨c, hc, fun β hβI u v huv => ?_⟩
  obtain ⟨hins, _, hwin⟩ := hβ β hβI u v huv
  refine ⟨hins, fun w hwI => ?_⟩
  have h0 := hwin 0 ⟨by linarith, hz.le⟩ w hwI
  rw [zero_sub, zero_add, zero_pow two_ne_zero, zero_add] at h0
  refine le_trans ?_ h0
  have hpow : w ^ (3 + (65 / 2) / Real.log (W / coupling J Δ)) =
      w ^ (1 + (65 / 2) / Real.log (W / coupling J Δ)) * w ^ 2 := by
    rw [show (3 + (65 / 2) / Real.log (W / coupling J Δ) : ℝ) =
        (1 + (65 / 2) / Real.log (W / coupling J Δ)) + 2 by ring,
      Real.rpow_add hwI.1, Real.rpow_two]
  rw [hpow, mul_assoc]

/-- For every fixed `δ > 0`, choosing `log(W / g) ≥ max(4096, 32.5 / δ)` gives
the origin-centered lower bound with exponent `3 + δ`. -/
private theorem arbitrary_exponent_lower (J Δ W δ : ℝ) (hj : J * Δ ≠ 0)
    (hδ : 0 < δ) (hw : coupling J Δ * Real.exp (max 4096 ((65 / 2) / δ)) ≤ W) :
    ∃ N : Family, Bulk J Δ W N ∧ Upper J Δ W N ∧
      ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ ∀ B : ℝ, 0 ≤ B → ∃ c : ℝ, 0 < c ∧
        ∀ β ∈ Set.Icc (0 : ℝ) B, ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 →
          ∀ w ∈ Set.Ioc (0 : ℝ) z,
            c * w ^ (3 + δ) ≤ (scaled N W β u v).real (Set.Ioo (-w) w) := by
  have hg : 0 < coupling J Δ := by
    unfold coupling
    have : J ≠ 0 := left_ne_zero_of_mul hj
    positivity
  have hw4096 : coupling J Δ * Real.exp 4096 ≤ W :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_max_left _ _)) hg.le).trans hw
  have hWpos : 0 < W := (mul_pos hg (Real.exp_pos 4096)).trans_le hw4096
  have hlog : max 4096 ((65 / 2) / δ) ≤ Real.log (W / coupling J Δ) := by
    rw [Real.le_log_iff_exp_le (div_pos hWpos hg), le_div_iff₀ hg, mul_comm]
    exact hw
  have hlog_pos : 0 < Real.log (W / coupling J Δ) :=
    lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hlog)
  have hexp : (65 / 2) / Real.log (W / coupling J Δ) ≤ δ := by
    rw [div_le_iff₀ hlog_pos]
    have h1 : (65 / 2) / δ ≤ Real.log (W / coupling J Δ) := (le_max_right _ _).trans hlog
    have h2 := (div_le_iff₀ hδ).mp h1
    linarith
  obtain ⟨N, hB, hU, z, hz, hz1, hlow⟩ := origin_window_lower J Δ W hj hw4096
  refine ⟨N, hB, hU, z, hz, hz1, fun B hB0 => ?_⟩
  obtain ⟨c, hc, hβ⟩ := hlow B hB0
  refine ⟨c, hc, fun β hβI u v huv w hwI => ?_⟩
  have hw1 : w ≤ 1 := hwI.2.trans hz1
  have hmono : w ^ (3 + δ) ≤ w ^ (3 + (65 / 2) / Real.log (W / coupling J Δ)) :=
    Real.rpow_le_rpow_of_exponent_ge hwI.1 hw1 (by linarith)
  exact (mul_le_mul_of_nonneg_left hmono hc.le).trans ((hβ β hβI u v huv).2 w hwI)

/-- Pure spin current `(1, 0)` and pure energy current `(0, 1)` simultaneously
satisfy `Insulating` and vanishing Einstein ratios at every finite `β ≥ 0`. -/
private theorem pure_spin_and_energy_insulating (J Δ W : ℝ) (hj : J * Δ ≠ 0)
    (hw : coupling J Δ * Real.exp 4096 ≤ W) :
    ∃ N : Family, Bulk J Δ W N ∧
      ∀ β : ℝ, 0 ≤ β →
        Insulating (N β 1 0) ∧ Insulating (optical β (N β 1 0)) ∧
        Insulating (N β 0 1) ∧ Insulating (optical β (N β 0 1)) ∧
        Tendsto (fun T => spread (N β 1 0) T / T) atTop (𝓝 0) ∧
        Tendsto (fun T => spread (N β 0 1) T / T) atTop (𝓝 0) := by
  obtain ⟨_, _, _, N, hB, hU, _, _, hE, _⟩ := transport_bounds J Δ W hj hw
  refine ⟨N, hB, fun β hβ => ?_⟩
  obtain ⟨_, _, hUβ⟩ := hU β hβ
  have h10 : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num
  have h01 : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 1 := by norm_num
  have hs := hUβ β ⟨hβ, le_rfl⟩ 1 0 h10
  have he := hUβ β ⟨hβ, le_rfl⟩ 0 1 h01
  have hEs := hE β hβ 1 0 h10
  have hEe := hE β hβ 0 1 h01
  exact ⟨hs.2.1, hs.2.2, he.2.1, he.2.2, hEs.2.1, hEe.2.1⟩

end DownstreamCheck

#print axioms DownstreamCheck.origin_window_lower
#print axioms DownstreamCheck.arbitrary_exponent_lower
#print axioms DownstreamCheck.pure_spin_and_energy_insulating
