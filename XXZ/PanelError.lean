module

public import XXZ.Margin

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L a m i j k : ℕ} {J Δ β W u v ω τ ε : ℝ} {h : ℕ → ℝ} {X Y : Op L}

theorem inset_sub : inset a m ⊆ Set.Ico a (a+m) :=
  Set.Ico_subset_Ico (by omega) (by omega)

theorem away_site (hh : ∀ k, |h k| ≤ W) (hβ : 0 ≤ β) (hm : 3 ≤ m)
    (hl : a+m ≤ L) (hx : Local (inset a m) X) (hn : ‖X‖ ≤ 1)
    (hτ : 0 ≤ τ)
    (hf : Quiet (energies L J Δ h) β (basis L J Δ h) (inset a m) τ X)
    (hd : ‖defect (H L J Δ h) ω X‖ ≤ ε)
    (he : j ∉ Ico a (a+m)) (hj : j < L) (u v : ℝ) :
    |cov J Δ h β (liouv (H L J Δ h) X) (posWeight a j • density L J Δ h u v j)| ≤
      (|ω| *τ + ε) * m^2 * magnitude J Δ W u v *
      weight (maxFactor J Δ W β) (gap a m j) := by
  let M := maxFactor J Δ W β
  let Y := posWeight a j • density L J Δ h u v j
  let D := defect (H L J Δ h) ω X
  let k := gap a m j
  have h₀ := (abs_nonneg _).trans (hh 0)
  have hM : 1 ≤ M := maxFactor_one _ _ h₀ hβ
  have hy : Local (neighborhood j) Y := (density_local _ _ _ _ _ _ _).smul _
  have hg := hx.mono inset_sub
  have hz : Local (Set.Ico a (a+m)) D :=
    (local_residual J Δ h (show a+1 < a+m-1 by omega) (by omega) hx ω).mono
      (by intro z; simp [pad]; omega)
  have h₁ : |cov J Δ h β X Y| ≤ τ * row M k * ‖Y‖ := by
    have ha := hf _ (inset_disjoint he) Y hy
    have hb : |cov J Δ h β X Y| ≤ envelope M k * ‖Y‖ :=
      (gap_cov J Δ hh hβ hl hg he hj hy).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (envelope_nonneg hM _) hn)
          (norm_nonneg _))
    apply le_of_sq_le_sq _ (by have := row_nonneg M k; positivity)
    rw [sq]
    refine (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_pow,mul_pow,row,Real.sq_sqrt (envelope_nonneg hM k)]
    ring
  have h₂ := gap_cov J Δ hh hβ hl hz he hj hy
  have h₂' : |cov J Δ h β D Y| ≤ envelope M k * ε * ‖Y‖ := h₂.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (envelope_nonneg hM _))
      (norm_nonneg _))
  have hε := (norm_nonneg _).trans hd
  have hw := row_nonneg M k
  have hg' := envelope_nonneg hM k
  rw [cov_defect J Δ h β ω]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)) h₂').trans
  have hy' : ‖Y‖ ≤ (k+1:ℝ)*m^2*magnitude J Δ W u v := by
    refine (smul_le (gap_weight (by omega : 0 < m) j) (norm_density J Δ _ _ (hh j))).trans ?_
    have := magnitude_nonneg (u := u) (v := v) J Δ h₀
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by exact_mod_cast (show 1 ≤ m by omega) : (1:ℝ) ≤ m) (by norm_num : 2 ≠ 0))
      (by positivity)) this
  refine le_trans (b := (|ω| *τ+ε)*(row M k + envelope M k)*‖Y‖) ?_
    ((mul_le_mul_of_nonneg_left hy' (by positivity)).trans_eq ?_)
  · linarith only [mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg ω) hτ) hg') (norm_nonneg Y),
      mul_nonneg (mul_nonneg hε hw) (norm_nonneg Y)]
  unfold weight M k
  ring

theorem panel_bound (J Δ : ℝ) (hh : ∀ k, |h k| ≤ W) (L a m : ℕ) (u v : ℝ) :
    ‖panel L J Δ h u v a a (a+m)‖ ≤ (m:ℝ)^2 * magnitude J Δ W u v := by
  have hx (k : ℕ) (hk : k ∈ Ico a (a+m)) : |posWeight a k| ≤ m := by
    rw [mem_Ico] at hk
    have ha : (a:ℝ) ≤ k := by exact_mod_cast hk.1
    have hb : (k:ℝ) < a + m := by exact_mod_cast hk.2
    rw [posWeight,abs_le]; constructor <;> linarith
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun k hk => smul_le (hx k hk)
    (norm_density J Δ _ _ (hh k)))).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left,sq,mul_assoc]

theorem total_split (J Δ u v : ℝ) (h : ℕ → ℝ) (hl : a+m ≤ L) :
    total (H L J Δ h) (density L J Δ h u v) = liouv (H L J Δ h)
      (panel L J Δ h u v a a (a+m) +
        ∑ j ∈ (range L) \ (Ico a (a+m)), posWeight a j • density L J Δ h u v j) := by
  have hs : Ico a (a+m) ⊆ range L := fun _ hk => mem_range.mpr ((mem_Ico.mp hk).2.trans_le hl)
  rw [panel,add_comm,Finset.sum_sdiff hs]
  simp only [posWeight,sub_smul,sum_sub_distrib,← Finset.smul_sum,liouv_sub,liouv_smul]
  have he := current_end (L := L) J Δ h u v
  rw [polarization _ _ he]
  rw [current] at he
  rw [he,smul_zero,zero_sub]

theorem split_cov (J Δ : ℝ) (h : ℕ → ℝ) (β : ℝ) (X A : Op L) (F : ℕ → Op L) (s : Finset ℕ) :
    cov J Δ h β X (A + ∑ j ∈ s, F j) =
      cov J Δ h β X A + ∑ j ∈ s, cov J Δ h β X (F j) := by
  have he : cov J Δ h β X (∑ j ∈ s, F j) = ∑ j ∈ s, cov J Δ h β X (F j) := by
    simpa only [sum_singleton,cov] using
      covariance_sum (energies L J Δ h) β (basis L J Δ h) ({()} : Finset Unit) s
        (fun _ => X) F
  rw [← he]
  simp only [cov,covariance,transpose_add,mul_add,mean_add]
  ring

/-- Bounds the current-polarization discrepancy uniformly in the slot position,
including an arbitrary starting offset. -/
theorem panel_error (hh : ∀ k, |h k| ≤ W) (hβ : 0 ≤ β) (hm : 3 ≤ m)
    (hl : a+m ≤ L) (hx : Local (inset a m) X) (hn : ‖X‖ ≤ 1)
    (hτ : 0 ≤ τ)
    (hf : Quiet (energies L J Δ h) β (basis L J Δ h) (inset a m) τ X)
    (hd : ‖defect (H L J Δ h) ω X‖ ≤ ε)
    (u v : ℝ) :
    |cov J Δ h β X (total (H L J Δ h) (density L J Δ h u v)) -
      ω * cov J Δ h β X (panel L J Δ h u v a a (a+m))| ≤
      ((|ω| *τ + ε)*(2*loss (maxFactor J Δ W β)) + 2*ε) * m^2 * magnitude J Δ W u v := by
  let M := maxFactor J Δ W β
  let Y := panel L J Δ h u v a a (a+m)
  let D := defect (H L J Δ h) ω X
  have h₀ := (abs_nonneg _).trans (hh 0)
  have hM : 1 ≤ M := maxFactor_one _ _ h₀ hβ
  have hε := (norm_nonneg _).trans hd
  have hv := magnitude_nonneg (u := u) (v := v) J Δ h₀
  rw [total_split J Δ u v h hl,cov_pair,split_cov,cov_defect J Δ h β ω,add_assoc,add_sub_cancel_left]
  apply (abs_add_le _ _).trans
  have h₁ := (covariance_le (energies L J Δ h) β _ D Y (basis_left J Δ h)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num))
      (panel_bound J Δ hh L a m u v) (norm_nonneg _) (by positivity : 0 ≤ 2*ε))
  apply le_trans (add_le_add h₁ ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun j hj => away_site hh hβ hm hl hx hn hτ hf hd
      (mem_sdiff.mp hj).2 (mem_range.mp (mem_sdiff.mp hj).1) u v))))
  rw [← Finset.mul_sum]
  have h₂ : ∑ j ∈ (range L) \ (Ico a (a+m)), weight M (gap a m j) ≤ 2*loss M :=
    (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => weight_pos hM _)).trans
      (gap_sum hM a m L)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by positivity :
    0 ≤ (|ω| * τ+ε) * (m:ℝ)^2 * magnitude J Δ W u v))).trans_eq ?_
  unfold M
  ring

end Band

end XXZ
