module

public import XXZ.Feasible

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band

variable {J Δ W β B C D m M : ℝ} {k : ℕ}

theorem maxFactor_mono (J Δ : ℝ) (hw : 0 ≤ W) (hb : β ∈ Set.Icc (0:ℝ) B) :
    maxFactor J Δ W β ≤ maxFactor J Δ W B := by
  have hp := strength_nonneg J Δ hw
  have hβ := hb.1
  have hB := hb.2
  unfold maxFactor restoration
  gcongr

theorem fraction_anti (hm : 1 ≤ m) (he : m ≤ M) : fraction M ≤ fraction m := by
  have hm' := zero_lt_one.trans_le hm
  have hM := hm'.trans_le he
  unfold fraction floorWeight
  gcongr

theorem envelope_compare (hm : 1 ≤ m) (he : m ≤ M) (n : ℕ) :
    envelope m n ≤ 8 * envelope M n := by
  have hM := hm.trans he
  have hf := fraction_anti hm he
  have hm' := zero_lt_one.trans_le hm
  have hM' := hm'.trans_le he
  have hf' := fraction_pos hM'
  have h₁ : amplitude m ≤ amplitude M := by unfold amplitude; gcongr
  have h₂ : ratio m ≤ ratio M := by unfold ratio; linarith only [hf]
  have h₃ := (ratio_range hm).1
  have h₄ := (ratio_range hM).2
  have h₅ := amplitude_one hM
  have ha : 0 < ratio m := by linarith only [h₃]
  have hb := ha.trans_le h₂
  have h₆ : ratio M ^ 3 ≤ 8 * ratio m ^ 3 := by
    have h : ratio M ≤ 2 * ratio m := by linarith only [h₃,h₄]
    simpa [mul_pow,show (2:ℝ)^3=8 by norm_num] using pow_le_pow_left₀ hb.le h 3
  rw [envelope,envelope,← mul_assoc,← mul_div_assoc]
  apply mul_le_mul _ (pow_le_pow_left₀ ha.le h₂ _) (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2))
    (by positivity : 0 ≤ ratio M^3)).trans
      ((mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ 2 * amplitude M)).trans_eq (by ring))

theorem row_compare (hm : 1 ≤ m) (he : m ≤ M) (n : ℕ) :
    row m n ≤ 8 * row M n := by
  have h₁ := envelope_nonneg (hm.trans he) n
  unfold row
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (envelope_nonneg hm n),Real.sq_sqrt h₁]
  linarith only [h₁,envelope_compare hm he n]

theorem expense_compare (hm : 1 ≤ m) (he : m ≤ M) :
    expense m ≤ 8 * expense M := by
  have ht := (row_summable hm).tsum_le_tsum (row_compare hm he)
    ((row_summable (hm.trans he)).mul_left 8)
  rw [tsum_mul_left] at ht
  unfold expense
  linarith only [ht]

theorem loss_compare (hm : 1 ≤ m) (he : m ≤ M) : loss m ≤ 8 * loss M := by
  have hw (n : ℕ) : weight m n ≤ 8 * weight M n := by
    rw [weight,weight,mul_left_comm (8:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_add]
    exact add_le_add (row_compare hm he n) (envelope_compare hm he n)
  have ht := (weight_sum hm).tsum_le_tsum hw ((weight_sum (hm.trans he)).mul_left 8)
  rw [tsum_mul_left] at ht
  unfold loss
  linarith only [ht]

theorem fee_mono (hw : 0 ≤ W) (hb : β ∈ Set.Icc (0:ℝ) B) :
    fee W β ≤ fee W B := by
  have hβ := hb.1
  have hB := hb.2
  have h := hβ.trans hB
  unfold fee
  gcongr

theorem coldFactor_anti (J Δ : ℝ) (hw : 0 ≤ W) (hb : β ∈ Set.Icc (0:ℝ) B) :
    coldFactor J Δ W B ≤ coldFactor J Δ W β := by
  have hm := maxFactor_one J Δ hw hb.1
  have hM := maxFactor_mono J Δ hw hb
  have hf := fraction_pos (zero_lt_one.trans_le (hm.trans hM))
  have hB := hb.2
  unfold coldFactor
  exact mul_le_mul (pow_le_pow_left₀ hf.le (fraction_anti hm hM) _)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hB) (by positivity)))
    (exp_pos _).le (sq_nonneg _)

end Band

end XXZ
