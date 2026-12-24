module

public import XXZ.Radial

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


theorem pair_tail {l r L R a b : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hL : l ≤ L) (hR : r ≤ R) (hl' : l ≤ 1) (hr' : r ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a*b ≤ 1)
    (hc : l*r ≤ a*L) : (b*l+r)*(l+a*r) ≤ 3*(a+b)*(L+R) := by
  have h₁ : b*l*l ≤ b*L := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hl hl').trans hL) hb
  have h₂ : a*r*r ≤ a*R := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hr hr').trans hR) ha
  have h₃ := mul_le_of_le_one_left (mul_nonneg hl hr) hab
  have h₄ := mul_nonneg hb (hl.trans hL)
  have h₅ := mul_nonneg ha (hr.trans hR)
  have h₆ := mul_nonneg hb (hr.trans hR)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hc,mul_nonneg ha (hl.trans hL)]


namespace Doublet

variable (D : Doublet) {e e' z z' : ℝ}


theorem combination_bound (he : e ∈ windowE) {a b : ℝ} (i : ℕ) :
    |D.combination e a b i| ≤ |a| * D.t^Nat.dist i D.F.l + |b| * D.t^Nat.dist i D.F.r := by
  rw [combination]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (D.med.green_pos he D.left_site i),
    abs_of_nonneg (D.med.green_pos he D.right_site i)]
  exact add_le_add (mul_le_mul_of_nonneg_left (D.med.green_upper he D.left_site i) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (D.med.green_upper he D.right_site i) (abs_nonneg _))

theorem combination_decay (he : e ∈ windowE) {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (i : ℕ) :
    |D.combination e a b i| ≤ D.t^Nat.dist i D.F.l + D.t^Nat.dist i D.F.r := by
  have ht := D.med.pos
  exact (D.combination_bound he i).trans (add_le_add
    (mul_le_of_le_one_left (by positivity) ha) (mul_le_of_le_one_left (by positivity) hb))

theorem combination_sum (he : e ∈ windowE) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ∑ i ∈ Ico D.F.p D.F.q, |D.combination e a b i| ≤ 8 := by
  have hs : Ico D.F.p D.F.q ⊆ range D.F.q := fun _ hi => mem_range.mpr (mem_Ico.mp hi).2
  have ht : D.t ≤ 1/2 := by linarith only [D.med.tiny]
  apply le_trans (b := ∑ i ∈ Ico D.F.p D.F.q, (halfRow D.F.l i + halfRow D.F.r i))
  · exact sum_le_sum fun i _ => (D.combination_decay he ha hb i).trans
      (add_le_add (pow_le_pow_left₀ D.med.pos.le ht _) (pow_le_pow_left₀ D.med.pos.le ht _))
  rw [sum_add_distrib]
  exact (add_le_add (half_sum hs _) (half_sum hs _)).trans_eq (by norm_num)

theorem product_decay (hz : z ∈ D.scan) (hs : 8 ≤ D.F.sep)
    (hd : D.t*D.x/256 ≤ D.t^D.F.sep) (i : ℕ) :
    |D.upperVec z i| * |D.lowerVec z i| ≤
      3*(D.alpha z + D.gamma z)*((1/1000:ℝ)^Nat.dist i D.F.l + (1/1000:ℝ)^Nat.dist i D.F.r) := by
  let m := Nat.dist i D.F.l
  let n := Nat.dist i D.F.r
  have hmn : D.F.sep ≤ m+n := by simp [m,n,Nat.dist,Wells.sep]; omega
  have ht := D.med.pos
  have ht' : D.t ≤ 1/1000 := by linarith only [D.med.tiny]
  have ht'' : D.t ≤ 1 := by linarith only [ht']
  have ha := D.alpha_range hz
  have hb := D.gamma_range hz
  have h₁ : |D.upperVec z i| ≤ D.gamma z * D.t^m + D.t^n := by
    simpa only [upperVec,m,n,abs_neg,abs_of_nonneg hb.1,abs_one,one_mul] using
      D.combination_bound (D.high_mem hz) (a := -D.gamma z) (b := 1) i
  have h₂ : |D.lowerVec z i| ≤ D.t^m + D.alpha z * D.t^n := by
    simpa only [lowerVec,m,n,abs_of_nonneg ha.1,abs_one,one_mul] using
      D.combination_bound (D.low_mem hz) (a := 1) (b := D.alpha z) i
  apply (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)).trans
  exact pair_tail (pow_nonneg ht.le _) (pow_nonneg ht.le _)
    (pow_le_pow_left₀ ht.le ht' _) (pow_le_pow_left₀ ht.le ht' _)
    (pow_le_one₀ ht.le ht'') (pow_le_one₀ ht.le ht'') ha.1 hb.1
    ((mul_le_mul ha.2 hb.2 hb.1 (by norm_num)).trans (by norm_num))
    ((power_cross ht D.med.tiny _ m n hs hmn).trans
      (mul_le_mul_of_nonneg_right (D.alpha_floor hz hd) (by positivity)))

end Doublet

end Band

end XXZ
