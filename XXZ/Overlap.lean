module

public import XXZ.Shapes

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


namespace Doublet

variable (D : Doublet) {e e' z z' : ℝ}


def term (z : ℝ) (i : ℕ) := posWeight D.F.midpt i * D.upperVec z i * D.lowerVec z i

theorem site_tail (hz : z ∈ D.scan) (hs : 8 ≤ D.F.sep)
    (hd : D.t*D.x/256 ≤ D.t^D.F.sep) {i : ℕ} (hl : i ≠ D.F.l) (hr : i ≠ D.F.r) :
    D.term z i ≤ 3*(D.alpha z + D.gamma z)*((D.F.sep:ℝ)/250)*
      (halfRow D.F.l i + halfRow D.F.r i) := by
  have ha := (D.alpha_range hz).1
  have hb := (D.gamma_range hz).1
  apply (le_abs_self _).trans
  rw [term,mul_assoc,abs_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_left (D.product_decay hz hs hd i) (abs_nonneg _)).trans
  rw [mul_left_comm]
  have hn := add_le_add (Wells.tail_weight D.left_site hl) (Wells.tail_weight D.right_site hr)
  rw [← mul_add,← mul_add] at hn
  rw [mul_assoc (3*(D.alpha z+D.gamma z))]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem principal (hz : z ∈ D.scan) :
    D.term z D.F.l + D.term z D.F.r =
      -((D.F.sep:ℝ)/2)*(D.alpha z + D.gamma z) := by
  unfold term lowerVec upperVec
  rw [D.combination_left (D.high_mem hz),D.combination_left (D.low_mem hz),
    D.combination_right (D.high_mem hz),D.combination_right (D.low_mem hz)]
  unfold posWeight Wells.midpt Wells.sep
  rw [Nat.cast_sub D.F.order.le]
  ring

theorem moment_bound (hz : z ∈ D.scan) (hs : 8 ≤ D.F.sep)
    (hd : D.t*D.x/256 ≤ D.t^D.F.sep) :
    moment D.F.p D.F.q D.F.midpt (D.upperVec z) (D.lowerVec z) ≤
      -((D.F.sep:ℝ)/4)*(D.alpha z + D.gamma z) := by
  let s := ((Ico D.F.p D.F.q).erase D.F.l).erase D.F.r
  have hmem := mem_erase.mpr ⟨D.F.order.ne',D.F.r_mem⟩
  change (∑ i ∈ Ico D.F.p D.F.q, D.term z i) ≤ _
  rw [← add_sum_erase _ _ D.F.l_mem,← add_sum_erase _ _ hmem,← add_assoc,D.principal hz]
  have hq : s ⊆ range D.F.q := fun _ hi =>
    mem_range.mpr (mem_Ico.mp (mem_erase.mp (mem_erase.mp hi).2).2).2
  let c := 3*(D.alpha z + D.gamma z)*((D.F.sep:ℝ)/250)
  have ha := (D.alpha_range hz).1
  have hb := (D.gamma_range hz).1
  have hh : ∑ i ∈ s, D.term z i ≤ c*8 := by
    apply le_trans (b := ∑ i ∈ s, c*(halfRow D.F.l i + halfRow D.F.r i))
    · exact sum_le_sum fun i hi => D.site_tail hz hs hd
        (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
    rw [← Finset.mul_sum,sum_add_distrib]
    exact mul_le_mul_of_nonneg_left ((add_le_add (half_sum hq _) (half_sum hq _)).trans_eq
      (by norm_num)) (by unfold c; positivity)
  change -((D.F.sep:ℝ)/2)*(D.alpha z+D.gamma z) + (∑ i ∈ s, D.term z i) ≤ _
  unfold c at hh
  linarith only [hh,mul_nonneg D.F.sep_pos.le (add_nonneg ha hb)]

theorem nondegenerate (hz : z ∈ D.scan) : D.low z < D.high z := by
  linarith only [(D.low_spec hz).1.2,(D.high_spec hz).1.1,D.pos]

theorem dipole_floor (hz : z ∈ D.scan) (hs : 8 ≤ D.F.sep)
    (hd : D.t*D.x/256 ≤ D.t^D.F.sep) (c : ℝ) :
    D.t*(1/2:ℝ)^D.F.sep/3072 ≤
      |moment D.F.p D.F.q c (D.upperVec z) (D.lowerVec z)| := by
  have ho := Wave.orthogonal D.F.first (D.F.left.trans (D.F.order.trans D.F.right))
    (D.upper_wave hz) (D.lower_wave hz) (D.nondegenerate hz).ne'
  rw [moment_shift ho c D.F.midpt]
  apply le_trans _ (neg_le_abs _)
  have h₁ := le_mul_of_one_le_left (add_nonneg (D.alpha_range hz).1 (D.gamma_range hz).1)
    D.F.sep_one
  linarith only [D.moment_bound hz hs hd,h₁,D.alpha_floor hz hd,(D.gamma_range hz).1]

end Doublet

end Band

end XXZ
