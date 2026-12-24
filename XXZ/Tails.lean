module

public import XXZ.Moments

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator
variable {L k l n : ℕ} (J Δ : ℝ) {W B β : ℝ} {h : ℕ → ℝ} (u v t : ℝ)

def pairCost (J Δ W u v t : ℝ) :=
  motion J Δ W t * (2 * coupling J Δ * magnitude J Δ W u v)^2

theorem pairCost_nonneg (W : ℝ) : 0 ≤ pairCost J Δ W u v t :=
  mul_nonneg (motion_nonneg _ _ _ _) (sq_nonneg _)

def trimmed (J Δ : ℝ) (h : ℕ → ℝ) (u v t : ℝ) (L k l n : ℕ) :=
  samplePair (evolve (core L J Δ h k n) (cutCurrent L J Δ h u v k) t)
    (cutCurrent L J Δ h u v l)

theorem pair_product (hh : ∀ i, |h i| ≤ W) (hk : 0 < k) (hL : k < L) (l n : ℕ) :
    ‖evolve (core L J Δ h k n) (cutCurrent L J Δ h u v k) t‖ *
      ‖cutCurrent L J Δ h u v l‖ ≤ pairCost J Δ W u v t := by
  have he := evolve_bound J Δ hh hk hL (cutCurrent_local J Δ h u v) n t
  have hm := motion_nonneg J Δ W t
  have hv := (he.trans (mul_le_mul_of_nonneg_left (norm_cut J Δ _ _ hh) hm))
  exact (mul_le_mul hv (norm_cut J Δ _ _ hh) (norm_nonneg _) ((norm_nonneg _).trans hv)).trans_eq
    (by rw [pairCost, sq, mul_assoc])

theorem trimmed_bound (hh : ∀ i, |h i| ≤ W) (hk : 0 < k) (hL : k < L) (l n : ℕ) :
    ‖trimmed J Δ h u v t L k l n‖ ≤ pairCost J Δ W u v t :=
  (samplePair_le _ _).trans (pair_product J Δ u v t hh hk hL l n)

theorem trimmed_local (h : ℕ → ℝ) (hk : 0 < k) (hL : k < L)
    {a b : ℕ} (h₁ : a+n+3 ≤ k) (h₂ : k+n+3 ≤ b) (h₃ : a+2 ≤ l) (h₄ : l+2 ≤ b) :
    Local (Set.Ico a b) (trimmed J Δ h u v t L k l n) := by
  have hA := evolve_local J Δ h hk hL (cutCurrent_local J Δ h u v) n t
  exact (hA.mono (by intro i; simp only [Set.mem_Ico]; omega)).samplePair
    ((cutCurrent_local J Δ h u v).mono (by
      intro i; simp only [strip,Set.mem_ofPred_eq,Set.mem_Ico]; omega))

theorem covariance_sub {E : Config L → ℝ} (U A B C : Op L) :
    covariance E β U (A-B) C = covariance E β U A C - covariance E β U B C := by
  simp only [covariance,transpose_sub,sub_mul,mean_sub]
  ring

theorem trim_error (hh : ∀ i, |h i| ≤ W) (hk : 0 < k) (hL : k < L) (l n : ℕ) :
    |kernel J Δ h β u v t L k l -
      covariance (energies L J Δ h) β (basis L J Δ h)
        (evolve (core L J Δ h k n) (cutCurrent L J Δ h u v k) t)
        (cutCurrent L J Δ h u v l)| ≤ 4 * pairCost J Δ W u v t * (1/2)^n := by
  rw [kernel, ← covariance_sub]
  have he := (evolve_full J Δ hh hk hL (cutCurrent_local J Δ h u v) n t).2
  have hm := motion_nonneg J Δ W t
  have hk' := norm_cut (u := u) (v := v) J Δ L k hh
  have he' := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hk' (by positivity : 0 ≤ 2*motion J Δ W t))
    (by positivity : (0:ℝ) ≤ (1/2)^n))
  apply (covariance_le _ _ _ _ _ (basis_left J Δ h)).trans
  have hf := mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 2)
  exact (mul_le_mul hf (norm_cut J Δ _ _ hh) (norm_nonneg _)
    ((by positivity : 0 ≤ 2*‖_‖).trans hf)).trans_eq (by unfold pairCost; ring)

theorem root_gap (d : ℕ) (hd : 3 < Nat.sqrt d) :
    reach (Nat.sqrt d - 3) + (Nat.sqrt d - 3) + 6 ≤ d := by
  let n := Nat.sqrt d - 3
  have he : Nat.sqrt d = n + 3 := by unfold n; omega
  apply le_trans _ (Nat.sqrt_le d)
  change reach n + n + 6 ≤ Nat.sqrt d * Nat.sqrt d
  rw [he,reach]
  nlinarith

theorem core_cov {X Y : Op L}
    (hh : ∀ x, |h x| ≤ W) (hβ : β ∈ Set.Icc (0:ℝ) B)
    (hL : k < L) (hl : l ≤ L) (hn : n = Nat.sqrt (Nat.dist k l) - 3)
    (hx : Local (Set.Ico (k-(n+3)) (k+(n+3))) X) (hy : Local (strip l) Y) :
    |covariance (energies L J Δ h) β (basis L J Δ h) X Y| ≤
      envelope (maxFactor J Δ W B) (Nat.dist k l) * ‖X‖ * ‖Y‖ := by
  have hM := maxFactor_one J Δ ((abs_nonneg _).trans (hh 0)) (hβ.1.trans hβ.2)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (envelope_ge hM _) (norm_nonneg X)) (norm_nonneg Y))
  rw [← hn]
  by_cases hd : Nat.sqrt (Nat.dist k l) ≤ 3
  · rw [hn, Nat.sub_eq_zero_of_le hd,pow_zero,mul_one]
    apply (covariance_le _ _ _ X Y (basis_left J Δ h)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) (amplitude_one hM)) (norm_nonneg _)) (norm_nonneg _)
  have hg := root_gap _ (not_le.mp hd)
  rw [← hn] at hg
  rcases le_total k l with hkl|hkl
  · rw [Nat.dist_eq_sub_of_le hkl] at hg
    have hy' : Local (Set.Ici (l-2)) Y := hy.mono (by intro i; simp [strip]; omega)
    exact thermal_cov J Δ h β hh hβ (hx.mono Set.Ico_subset_Iio_self)
      hy' (by omega) (by omega) (by omega)
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hkl] at hg
    rw [covariance_sym, mul_right_comm _ ‖X‖]
    have hy' : Local (Set.Iio (l+2)) Y := hy.mono (by intro i; simp [strip]; omega)
    exact thermal_cov J Δ h β hh hβ hy' (hx.mono Set.Ico_subset_Ici_self)
      (by omega) (by omega) (by omega)

theorem envelope_half {M : ℝ} (hm : 1 ≤ M) (d : ℕ) :
    2 * (1/2:ℝ)^(Nat.sqrt d - 3) ≤ envelope M d := by
  apply le_trans _ (envelope_ge hm d)
  exact mul_le_mul (le_mul_of_one_le_right (by norm_num) (amplitude_one hm))
    (pow_le_pow_left₀ (by norm_num) (ratio_range hm).1 _) (by positivity)
    (by have := amplitude_one hm; positivity)

theorem kernel_decay (hh : ∀ x, |h x| ≤ W) (hβ : β ∈ Set.Icc (0:ℝ) B)
    (hk : 0 < k) (hL : k ≤ L) (hl : l ≤ L) :
    |kernel J Δ h β u v t L k l| ≤
      3 * pairCost J Δ W u v t * envelope (maxFactor J Δ W B) (Nat.dist k l) := by
  have hM := maxFactor_one J Δ ((abs_nonneg _).trans (hh 0)) (hβ.1.trans hβ.2)
  have hp := pairCost_nonneg J Δ u v t W
  have he := envelope_nonneg hM (Nat.dist k l)
  rcases hL.eq_or_lt with hL|hL
  · subst k
    simp [kernel,cutCurrent,evolve,covariance,mean,rotate]
    positivity
  let n := Nat.sqrt (Nat.dist k l) - 3
  have hc := core_cov J Δ hh hβ hL hl rfl
    (evolve_local J Δ h hk hL (cutCurrent_local J Δ h u v) n t)
    (cutCurrent_local J Δ h u v)
  rw [mul_assoc] at hc
  have hf := hc.trans (mul_le_mul_of_nonneg_left (pair_product J Δ u v t hh hk hL l n) he)
  have hq := mul_le_mul_of_nonneg_left (envelope_half hM (Nat.dist k l)) hp
  have tri (a b : ℝ) : |a| ≤ |a-b| + |b| := by simpa using abs_sub_le a b 0
  apply le_trans (tri _ _)
  apply (add_le_add (trim_error (β := β) J Δ u v t hh hk hL l n) hf).trans
  unfold n
  linarith

def pairError (M P : ℝ) (n : ℕ) :=
  4 * P * (1/2)^n + 2 * impact M * ratio M^n * P

theorem pairError_zero {M P : ℝ} (hm : 1 ≤ M) :
    Tendsto (pairError M P) atTop (𝓝 0) := by
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by linarith [(ratio_range hm).1] : 0 ≤ ratio M) (ratio_range hm).2
  unfold pairError
  simpa only [mul_zero,zero_mul,add_zero] using
    (h₁.const_mul (4*P)).add ((h₂.const_mul (2*impact M)).mul_const P)

/-- Bounds the truncation error relative to a local kernel evaluated entirely inside `[a, b)`. -/
theorem kernel_window {a b : ℕ} (hh : ∀ x, |h x| ≤ W) (hβ : β ∈ Set.Icc (0:ℝ) B)
    (hb : b ≤ L)
    (h₁ : a+buffer n+n+3 ≤ k) (h₂ : k+n+3+buffer n ≤ b)
    (h₃ : a+buffer n+2 ≤ l) (h₄ : l+2+buffer n ≤ b) :
    |kernel J Δ h β u v t L k l - state L J Δ h β a b (trimmed J Δ h u v t L k l n)| ≤
      pairError (maxFactor J Δ W B) (pairCost J Δ W u v t) n := by
  have hk : 0 < k := by omega
  have hL : k < L := by omega
  have ht := trim_error (β := β) J Δ u v t hh hk hL l n
  have hl : mean (energies L J Δ h) β (basis L J Δ h) (cutCurrent L J Δ h u v l) = 0 := by
    rw [← cut_eq J Δ h u v (by omega) (by omega),current,mean_liouv]
  have he (A : Op L) :
      covariance (energies L J Δ h) β (basis L J Δ h) A (cutCurrent L J Δ h u v l) =
      mean (energies L J Δ h) β (basis L J Δ h) (samplePair A (cutCurrent L J Δ h u v l)) := by
    rw [covariance,hl,samplePair,mean_smul,mean_add]
    ring
  rw [he] at ht
  have hs := state_window (J := J) (Δ := Δ) hh hβ (a := a) (by omega) hb
    (trimmed_local (n := n) (l := l) J Δ u v t h hk hL h₁ (by omega) h₃ (by omega))
  have hM := maxFactor_one J Δ ((abs_nonneg _).trans (hh 0)) (hβ.1.trans hβ.2)
  have hi := impact_nonneg hM
  have hr := (ratio_range hM).1
  exact (abs_sub_le _ _ _).trans (add_le_add ht (hs.trans
    (mul_le_mul_of_nonneg_left (trimmed_bound J Δ u v t hh hk hL l n) (by positivity))))

end XXZ
