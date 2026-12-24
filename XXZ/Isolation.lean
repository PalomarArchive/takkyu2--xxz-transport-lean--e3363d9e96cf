module

public import XXZ.PolarBlocks

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band

variable {L m i j : ℕ} {J Δ β W u v ω τ ε R μ y q x w r s d σ : ℝ}
  {h : ℕ → ℝ} {X Y A B : Op L}

def loss (M : ℝ) := 2*∑' i, weight M i

theorem loss_nonneg {M : ℝ} (hm : 1 ≤ M) : 0 ≤ loss M :=
  mul_nonneg (by norm_num) (tsum_nonneg (weight_pos hm))

theorem off_estimate (hh : ∀ k, |h k| ≤ W) (hβ : 0 ≤ β) (hm : 0 < m)
    (hl : i*m+m ≤ L) (hx : Local (interiorSlot m i) X) (hn : ‖X‖ ≤ 1)
    (hτ : 0 ≤ τ)
    (hf : Quiet (energies L J Δ h) β (basis L J Δ h) (interiorSlot m i) τ X)
    (hd : ‖defect (H L J Δ h) ω X‖ ≤ ε)
    (he : j ≠ i) (u v : ℝ) :
    |cov J Δ h β (liouv (H L J Δ h) X) (polar L J Δ h u v m i j)| ≤
      (|ω| *τ + ε) * m^2 * magnitude J Δ W u v *
      weight (maxFactor J Δ W β) (Nat.dist i j) := by
  let M := maxFactor J Δ W β
  let Y := polar L J Δ h u v m i j
  let D := defect (H L J Δ h) ω X
  let k := Nat.dist i j
  have h₀ := (abs_nonneg _).trans (hh 0)
  have hM : 1 ≤ M := maxFactor_one _ _ h₀ hβ
  have hC := thermal_clusters (L := L) J Δ h β hh (show β ∈ Set.Icc (0:ℝ) β from ⟨hβ,le_rfl⟩)
  have hy : Local (zone m j) Y := polar_local
  have hg : Local (segment m i) X := hx.mono slot_sub
  have hz : Local (zone m i) D := local_residual _ _ _ (by omega) hl hg _
  have h₁ : |cov J Δ h β X Y| ≤ τ * row M k * ‖Y‖ := by
    have ha := hf _ (slot_disjoint he).symm Y hy
    have hb : |cov J Δ h β X Y| ≤ envelope M k * ‖Y‖ :=
      (hC m hm i j _ _ (hg.mono padded) hy).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (envelope_nonneg hM _) hn)
          (norm_nonneg _))
    apply le_of_sq_le_sq _ (by have := row_nonneg M k; positivity)
    rw [sq]
    refine (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [mul_pow,mul_pow,row,Real.sq_sqrt (envelope_nonneg hM k)]
    ring
  have h₂ := hC m hm i j _ _ hz hy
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
  have hy' : ‖Y‖ ≤ (k+1:ℝ)*m^2*magnitude J Δ W u v := polar_le _ _ hh _ _ _ _
  refine le_trans (b := (|ω| *τ+ε)*(row M k + envelope M k)*‖Y‖) ?_
    ((mul_le_mul_of_nonneg_left hy' (by positivity)).trans_eq ?_)
  · linarith only [mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg ω) hτ) hg') (norm_nonneg Y),
      mul_nonneg (mul_nonneg hε hw) (norm_nonneg Y)]
  unfold weight M k
  ring

theorem polar_error (hh : ∀ k, |h k| ≤ W) (hβ : 0 ≤ β) (hm : 0 < m)
    (hl : i*m+m ≤ L) (hx : Local (interiorSlot m i) X) (hn : ‖X‖ ≤ 1)
    (hτ : 0 ≤ τ)
    (hf : Quiet (energies L J Δ h) β (basis L J Δ h) (interiorSlot m i) τ X)
    (hd : ‖defect (H L J Δ h) ω X‖ ≤ ε)
    (u v : ℝ) :
    |cov J Δ h β X (total (H L J Δ h) (density L J Δ h u v)) -
      ω * cov J Δ h β X (polar L J Δ h u v m i i)| ≤
      ((|ω| *τ + ε)*loss (maxFactor J Δ W β) + 2*ε) * m^2 * magnitude J Δ W u v := by
  let M := maxFactor J Δ W β
  let Y := polar L J Δ h u v m i
  let D := defect (H L J Δ h) ω X
  have h₀ := (abs_nonneg _).trans (hh 0)
  have hM : 1 ≤ M := maxFactor_one _ _ h₀ hβ
  have hε := (norm_nonneg _).trans hd
  have hv := magnitude_nonneg (u := u) (v := v) J Δ h₀
  have hi : i ∈ range L := mem_range.mpr (by have := Nat.le_mul_of_pos_right i hm; omega)
  rw [polar_total J Δ u v h hm i,cov_pair,cov_right_sum,
    ← add_sum_erase _ _ hi,cov_defect J Δ h β ω,add_assoc,add_sub_cancel_left]
  apply (abs_add_le _ _).trans
  have hy : ‖Y i‖ ≤ (m:ℝ)^2 * magnitude J Δ W u v := by
    simpa [Y] using (polar_le (u := u) (v := v) J Δ hh L m i i)
  have h₁ := (covariance_le (energies L J Δ h) β _ D (Y i) (basis_left J Δ h)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hd (by norm_num)) hy (norm_nonneg _)
      (by positivity : 0 ≤ 2*ε))
  apply le_trans (add_le_add h₁ ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (fun j hj => off_estimate hh hβ hm hl hx hn hτ hf hd
      (mem_erase.mp hj).1 u v))))
  rw [← Finset.mul_sum]
  have h₂ : (∑ j ∈ (range L).erase i, weight M (Nat.dist i j)) ≤ loss M :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => weight_pos hM _)).trans
      (dist_row (weight_pos hM)
        (fun n => (weight_sum hM).sum_le_tsum (range n) (fun _ _ => weight_pos hM _)) _ _)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (by positivity :
    0 ≤ (|ω| * τ+ε) * (m:ℝ)^2 * magnitude J Δ W u v))).trans_eq ?_
  unfold M
  ring

end Band

end XXZ
