module

public import XXZ.Doublet

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


namespace Doublet

variable (D : Doublet) {e e' z z' : ℝ}


theorem bound_B (hz : z ∈ D.scan) (he : e ∈ D.below) :
    D.x/4 ≤ D.B z e ∧ D.B z e ≤ 3*D.x := by
  have hh := abs_le.mp (D.near (D.below_sub he) z).2
  constructor <;> linarith only [hh.1,hh.2,hz.1,hz.2,D.pos,he.1,he.2]

theorem bound_A (he : e ∈ D.above) :
    D.x/8 ≤ -D.A e ∧ -D.A e ≤ 3*D.x := by
  have hh := abs_le.mp (D.near (D.above_sub he) 0).1
  constructor <;> linarith only [hh.1,hh.2,D.pos,he.1,he.2]

theorem low_exists (hz : z ∈ D.scan) :
    ∃ e ∈ D.below, D.A e * D.B z e = D.prod e := by
  have hab : D.o-D.x/8 ≤ D.o := by linarith only [D.pos]
  have hlo : D.o-D.x/8 ∈ D.below := ⟨le_rfl,hab⟩
  have hl : 0 ≤ D.determinant z (D.o-D.x/8) := by
    have h₁ : D.x/10 ≤ D.A (D.o-D.x/8) := by
      linarith only [(abs_le.mp (D.near (D.below_sub hlo) z).1).1,D.pos]
    have h₂ := (D.bound_B hz hlo).1
    have hx := D.pos
    have h₃ := (D.prod_range (D.band_sub (D.below_sub hlo))).2
    rw [determinant]
    linarith only [h₃,mul_le_mul h₁ h₂ (by positivity) (by linarith only [h₁,hx]),sq_nonneg D.x]
  have hr : D.determinant z D.o ≤ 0 := by
    rw [determinant,show D.A D.o = 0 by simp [A],zero_mul,zero_sub]
    exact neg_nonpos.mpr (D.prod_range D.center_mem).1
  obtain ⟨e,he,h₁⟩ := intermediate_value_Icc' hab
    ((D.continuous_det z).mono (D.below_sub.trans D.band_sub))
    (show (0:ℝ) ∈ _ from ⟨hr,hl⟩)
  exact ⟨e,he,sub_eq_zero.mp h₁⟩

theorem high_exists (hz : z ∈ D.scan) :
    ∃ e ∈ D.above, D.A e * D.B z e = D.prod e := by
  have hab : D.o+D.x/4 ≤ D.o+2*D.x := by linarith only [D.pos]
  have hlo : D.o+D.x/4 ∈ D.above := ⟨le_rfl,hab⟩
  have hhi : D.o+2*D.x ∈ D.above := ⟨hab,le_rfl⟩
  have hl : D.determinant z (D.o+D.x/4) ≤ 0 := by
    have h₁ : D.A (D.o+D.x/4) ≤ 0 := by linarith only [(D.bound_A hlo).1,D.pos]
    have h₂ : 0 ≤ D.B z (D.o+D.x/4) := by
      linarith only [(abs_le.mp (D.near (D.above_sub hlo) z).2).1,hz.1,D.pos]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg h₁ h₂).trans
      (D.prod_range (D.band_sub (D.above_sub hlo))).1)
  have hr : 0 ≤ D.determinant z (D.o+2*D.x) := by
    have h₁ := (D.bound_A hhi).1
    have h₂ : D.x/4 ≤ -D.B z (D.o+2*D.x) := by
      linarith only [(abs_le.mp (D.near (D.above_sub hhi) z).2).2,hz.2,D.pos]
    have hx := D.pos
    have h₃ := (D.prod_range (D.band_sub (D.above_sub hhi))).2
    rw [determinant]
    linarith only [h₃,mul_le_mul h₁ h₂ (by positivity) (by linarith only [h₁,hx]),sq_nonneg D.x]
  obtain ⟨e,he,h₁⟩ := intermediate_value_Icc hab
    ((D.continuous_det z).mono (D.above_sub.trans D.band_sub))
    (show (0:ℝ) ∈ _ from ⟨hl,hr⟩)
  exact ⟨e,he,sub_eq_zero.mp h₁⟩

open Classical in
def low (z : ℝ) := if hz : z ∈ D.scan then Classical.choose (D.low_exists hz) else D.o
open Classical in
def high (z : ℝ) := if hz : z ∈ D.scan then Classical.choose (D.high_exists hz) else D.o

theorem low_spec (hz : z ∈ D.scan) :
    D.low z ∈ D.below ∧ D.A (D.low z) * D.B z (D.low z) = D.prod (D.low z) := by
  rw [low,dite_eq_left hz]
  exact Classical.choose_spec (D.low_exists hz)

theorem high_spec (hz : z ∈ D.scan) :
    D.high z ∈ D.above ∧ D.A (D.high z) * D.B z (D.high z) = D.prod (D.high z) := by
  rw [high,dite_eq_left hz]
  exact Classical.choose_spec (D.high_exists hz)

theorem low_mem (hz : z ∈ D.scan) : D.low z ∈ windowE :=
  D.band_sub (D.below_sub (D.low_spec hz).1)

theorem high_mem (hz : z ∈ D.scan) : D.high z ∈ windowE :=
  D.band_sub (D.above_sub (D.high_spec hz).1)

theorem low_small (hz : z ∈ D.scan) : |D.A (D.low z)| ≤ D.x/1000 := by
  have h₁ := (D.bound_B hz (D.low_spec hz).1).1
  apply le_of_mul_le_mul_left _ (by linarith only [D.pos] : (0:ℝ) < D.x/4)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg (D.A (D.low z)))
  apply h₂.trans
  rw [mul_comm,← abs_of_nonneg (by linarith only [D.pos,h₁] : 0 ≤ D.B z (D.low z)),← abs_mul,
    (D.low_spec hz).2,abs_of_nonneg (D.prod_range (D.low_mem hz)).1]
  linarith only [(D.prod_range (D.low_mem hz)).2,sq_nonneg D.x]

theorem high_small (hz : z ∈ D.scan) : |D.B z (D.high z)| ≤ D.x/1000 := by
  have h₁ := (D.bound_A (D.high_spec hz).1).1
  apply le_of_mul_le_mul_left _ (by linarith only [D.pos] : (0:ℝ) < D.x/8)
  apply (mul_le_mul_of_nonneg_right (h₁.trans (neg_le_abs _)) (abs_nonneg _)).trans
  rw [← abs_mul,(D.high_spec hz).2,abs_of_nonneg (D.prod_range (D.high_mem hz)).1]
  linarith only [(D.prod_range (D.high_mem hz)).2,sq_nonneg D.x]

def spacing (z : ℝ) := D.high z - D.low z

theorem spacing_near (hz : z ∈ D.scan) : |D.spacing z-z| ≤ D.x/20 := by
  have h₁ := abs_le.mp (D.near (D.below_sub (D.low_spec hz).1) z).1
  have h₂ := abs_le.mp (D.near (D.above_sub (D.high_spec hz).1) z).2
  have h₃ := abs_le.mp (D.low_small hz)
  have h₄ := abs_le.mp (D.high_small hz)
  rw [spacing,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,D.pos]

end Doublet

end Band

end XXZ
