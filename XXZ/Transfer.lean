module

public import XXZ.Green

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {F : Wells} {t e e' : ℝ} {V : ℕ → ℝ} {i j : ℕ}
variable (hm : Medium F t V) (he : e ∈ windowE) (hj : F.well j)

def transfer (F : Wells) (t : ℝ) (V : ℕ → ℝ) (j i : ℕ) (e : ℝ) :=
  t*(green F t V j e (i-1) + green F t V j e (i+1))

include hm he hj in
theorem Medium.transfer_pos (i : ℕ) : 0 ≤ transfer F t V j i e :=
  mul_nonneg hm.pos.le (add_nonneg (hm.green_pos he hj _) (hm.green_pos he hj _))

include hm he hj in
theorem Medium.transfer_change (he' : e' ∈ windowE) (i : ℕ) :
    |transfer F t V j i e - transfer F t V j i e'| ≤ 4*t*|e-e'| := by
  rw [transfer,transfer,← mul_sub,abs_mul,abs_of_pos hm.pos,
    add_sub_add_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) hm.pos.le)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (hm.green_lipschitz he hj he' _) (hm.green_lipschitz he hj he' _))
    hm.pos.le).trans_eq (by ring)

include hm he hj in
theorem Medium.diagonal_bound : transfer F t V j j e ≤ 2*t^2 := by
  have hpos := F.first.trans_le (mem_Ico.mp (Wells.well_mem hj)).1
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (hm.green_upper he hj (j-1)) (hm.green_upper he hj (j+1))) hm.pos.le)
  rw [show Nat.dist (j-1) j = 1 by simp [Nat.dist]; omega,
    show Nat.dist (j+1) j = 1 by simp [Nat.dist],pow_one]
  exact le_of_eq (by ring)

include hm he hj in
theorem Medium.transfer_upper (hi : F.well i) (hij : i ≠ j) :
    transfer F t V j i e ≤ 2*t^F.sep := by
  have hpos := F.first.trans_le (mem_Ico.mp (Wells.well_mem hi)).1
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (hm.green_upper he hj (i-1)) (hm.green_upper he hj (i+1))) hm.pos.le)
  have hdist : Nat.dist i j = F.sep := by
    have := F.order
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [Nat.dist,Wells.sep] <;> omega
  rw [radial t hpos hij,hdist]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hm.tiny,hm.pos])
    (pow_nonneg hm.pos.le _)

include hm he in
theorem Medium.middle_lower (n : ℕ) (hn : F.l+n < F.r) :
    (t/2)^n ≤ green F t V F.l e (F.l+n) := by
  have h₀ : F.well F.l := Or.inl rfl
  induction n with
  | zero => simp [hm.green_one he h₀]
  | succ n ih =>
    have hfree : F.free (F.l+(n+1)) := by
      have := F.left
      have := F.right
      unfold Wells.free
      omega
    have h₁ := hm.green_free he h₀ hfree
    rw [show F.l+(n+1)-1 = F.l+n by omega] at h₁
    have h₂ := mul_le_mul_of_nonneg_right (hm.bounds he hfree).2
      (hm.green_pos he h₀ (F.l+(n+1)))
    have h₃ := mul_le_mul_of_nonneg_left ((ih (by omega)).trans
      (le_add_of_nonneg_right (hm.green_pos he h₀ (F.l+(n+1)+1)))) hm.pos.le
    rw [pow_succ]
    linarith only [h₁,h₂,h₃]

include hm he in
theorem Medium.transfer_lower :
    (t/2)^F.sep ≤ transfer F t V F.l F.r e := by
  have := F.order
  have h₁ := hm.middle_lower he (F.sep-1) (by unfold Wells.sep; omega)
  rw [show F.l+(F.sep-1) = F.r-1 by unfold Wells.sep; omega] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (le_add_of_nonneg_right
    (hm.green_pos he (show F.well F.l from Or.inl rfl) (F.r+1)))) hm.pos.le
  apply le_trans _ h₂
  conv_lhs => rw [show F.sep = F.sep-1+1 by unfold Wells.sep; omega,pow_succ]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [hm.pos]) (pow_nonneg (half_pos hm.pos).le _)

end Band

end XXZ
