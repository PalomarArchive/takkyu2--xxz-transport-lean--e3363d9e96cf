module

public import XXZ.Spacing

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


namespace Doublet

variable (D : Doublet) {e e' z z' : ℝ}


def rightValue (z : ℝ) := D.o + transfer D.F D.t D.V D.F.r D.F.r D.o + z

def potential (z : ℝ) (i : ℕ) := if i = D.F.r then D.rightValue z else D.V i

def combination (e a b : ℝ) (i : ℕ) :=
  a * green D.F D.t D.V D.F.l e i + b * green D.F D.t D.V D.F.r e i

theorem combination_left (he : e ∈ windowE) (a b : ℝ) :
    D.combination e a b D.F.l = a := by
  rw [combination,D.med.green_one he D.left_site,
    D.med.green_fixed he D.right_site (Wells.well_fixed D.left_site),
    ite_eq_right D.F.order.ne,mul_one,mul_zero,add_zero]

theorem combination_right (he : e ∈ windowE) (a b : ℝ) :
    D.combination e a b D.F.r = b := by
  rw [combination,D.med.green_one he D.right_site,
    D.med.green_fixed he D.left_site (Wells.well_fixed D.right_site),
    ite_eq_right D.F.order.ne',mul_one,mul_zero,zero_add]

theorem combination_step (e a b : ℝ) (i : ℕ) :
    D.t*(D.combination e a b (i-1) + D.combination e a b (i+1)) =
    a*transfer D.F D.t D.V D.F.l i e + b*transfer D.F D.t D.V D.F.r i e := by
  unfold transfer combination
  ring

theorem combination_wave (he : e ∈ windowE) {a b : ℝ}
    (h₁ : D.A e * a = D.backward e * b) (h₂ : D.B z e * b = D.forward e * a) :
    Wave (-2*D.t) 0 (D.potential z) D.F.p D.F.q e (D.combination e a b) := by
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · rw [combination,D.med.green_zero he D.left_site i hi,
      D.med.green_zero he D.right_site i hi,mul_zero,mul_zero,add_zero]
  rw [hop,sub_zero,show -2*D.t/2 = -D.t by ring,neg_mul,combination_step]
  by_cases hL : i = D.F.l
  · rw [hL,D.combination_left he,potential,ite_eq_right D.F.order.ne,D.chosen]
    unfold A backward at h₁
    linarith only [h₁]
  by_cases hR : i = D.F.r
  · rw [hR,D.combination_right he,potential,ite_eq_left rfl,rightValue]
    unfold B forward at h₂
    linarith only [h₂]
  have hh : D.F.free i := ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2,hL,hR⟩
  rw [potential,ite_eq_right hR,combination,transfer,transfer,
    ← D.med.green_free he D.left_site hh,← D.med.green_free he D.right_site hh]
  ring

def alpha (z : ℝ) := D.forward (D.low z) / D.B z (D.low z)
def gamma (z : ℝ) := D.backward (D.high z) / (-D.A (D.high z))

theorem b_pos (hz : z ∈ D.scan) : 0 < D.B z (D.low z) := by
  linarith only [(D.bound_B hz (D.low_spec hz).1).1,D.pos]

theorem a_neg (hz : z ∈ D.scan) : 0 < -D.A (D.high z) := by
  linarith only [(D.bound_A (D.high_spec hz).1).1,D.pos]

theorem alpha_range (hz : z ∈ D.scan) : 0 ≤ D.alpha z ∧ D.alpha z ≤ 1/16 := by
  refine ⟨div_nonneg (D.med.transfer_pos (D.low_mem hz) D.left_site _) (D.b_pos hz).le,?_⟩
  rw [alpha,div_le_iff₀ (D.b_pos hz)]
  linarith only [(D.forward_range (D.low_mem hz)).2,(D.bound_B hz (D.low_spec hz).1).1,D.pos]

theorem gamma_range (hz : z ∈ D.scan) : 0 ≤ D.gamma z ∧ D.gamma z ≤ 1/16 := by
  refine ⟨div_nonneg (D.backward_range (D.high_mem hz)).1 (D.a_neg hz).le,?_⟩
  rw [gamma,div_le_iff₀ (D.a_neg hz)]
  linarith only [(D.backward_range (D.high_mem hz)).2,(D.bound_A (D.high_spec hz).1).1]

theorem alpha_floor (hz : z ∈ D.scan) (hd : D.t*D.x/256 ≤ D.t^D.F.sep) :
    D.t*(1/2:ℝ)^D.F.sep/768 ≤ D.alpha z := by
  rw [alpha,le_div_iff₀ (D.b_pos hz)]
  apply le_trans _ (D.forward_range (D.low_mem hz)).1
  have ht := D.med.pos
  apply le_trans (mul_le_mul_of_nonneg_left (D.bound_B hz (D.low_spec hz).1).2
    (by positivity : 0 ≤ D.t*(1/2:ℝ)^D.F.sep/768))
  rw [show (D.t/2)^D.F.sep = D.t^D.F.sep * (1/2:ℝ)^D.F.sep by rw [← mul_pow]; ring_nf]
  linarith only [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (1/2:ℝ)^D.F.sep)]

def lowerVec (z : ℝ) := D.combination (D.low z) 1 (D.alpha z)
def upperVec (z : ℝ) := D.combination (D.high z) (-D.gamma z) 1

theorem lower_wave (hz : z ∈ D.scan) :
    Wave (-2*D.t) 0 (D.potential z) D.F.p D.F.q (D.low z) (D.lowerVec z) := by
  apply D.combination_wave (D.low_mem hz)
  · rw [alpha,mul_one,← mul_div_assoc,eq_div_iff (D.b_pos hz).ne',(D.low_spec hz).2,
      prod,mul_comm]
  rw [alpha,mul_div_cancel₀ _ (D.b_pos hz).ne',mul_one]

theorem upper_wave (hz : z ∈ D.scan) :
    Wave (-2*D.t) 0 (D.potential z) D.F.p D.F.q (D.high z) (D.upperVec z) := by
  apply D.combination_wave (D.high_mem hz)
  · rw [gamma,mul_neg,← neg_mul,mul_div_cancel₀ _ (D.a_neg hz).ne',mul_one]
  rw [gamma,mul_one,div_neg,neg_neg,← mul_div_assoc,
    eq_div_iff (neg_ne_zero.mp (D.a_neg hz).ne'),mul_comm (D.B z _),(D.high_spec hz).2,prod]

end Doublet

end Band

end XXZ
