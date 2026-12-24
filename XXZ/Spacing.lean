module

public import XXZ.Branches

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


theorem paired_change {x d z A A' B B' : ℝ} (hx : 0 < x) (hz : 0 ≤ z)
    (ha : |A'| ≤ x/1000) (hb : x/8 ≤ |B|)
    (h₁ : d ≤ |A-A'| + z + d/1000)
    (h₂ : |B-B'| ≤ 2*d + z)
    (h₃ : |A*B - A'*B'| ≤ x/1000*d) : d ≤ 2*z := by
  have h₄ : |A-A'| * (x/8) ≤ x/1000*d + x/1000*(2*d+z) := by
    apply (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
    rw [← abs_mul,show (A-A')*B = A*B - A'*B' - A'*(B-B') by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add h₃ (mul_le_mul ha h₂ (abs_nonneg _) (by positivity))
  apply le_of_mul_le_mul_left _ hx
  linarith only [h₄,mul_le_mul_of_nonneg_left h₁ hx.le,mul_nonneg hx.le hz]

theorem offset_control (o z z' e e' a b : ℝ) (h : |a-b| ≤ 1/1000 * |e-e'|) :
    let A := z + (o-e+a)
    let B := z' + (o-e'+b)
    |e-e'| ≤ |A-B| + |z-z'| + |e-e'|/1000 ∧ |A-B| ≤ 2*|e-e'| + |z-z'| := by
  intro A B
  have ha := abs_le.mp h
  have he := abs_le.mp (le_refl |e-e'|)
  have hz := abs_le.mp (le_refl |z-z'|)
  have hu := abs_le.mp (le_refl |A-B|)
  unfold A B at *
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith only [ha.1,ha.2,he.1,he.2,hz.1,hz.2,hu.1,hu.2]

namespace Doublet

variable (D : Doublet) {e e' z z' : ℝ}


theorem A_change (he : e ∈ windowE) (he' : e' ∈ windowE) :
    |e-e'| ≤ |D.A e - D.A e'| + |e-e'|/1000 ∧ |D.A e - D.A e'| ≤ 2*|e-e'| := by
  have h := D.med.transfer_lip (i := D.F.l) D.left_site he he'
  let c := transfer D.F D.t D.V D.F.l D.F.l D.o
  have h' := offset_control D.o 0 0 e e' (c - transfer D.F D.t D.V D.F.l D.F.l e)
    (c - transfer D.F D.t D.V D.F.l D.F.l e') (by
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact h)
  simpa only [zero_add,sub_self,abs_zero,add_zero,A,c] using h'

theorem B_change (he : e ∈ windowE) (he' : e' ∈ windowE) (z z' : ℝ) :
    |e-e'| ≤ |D.B z e - D.B z' e'| + |z-z'| + |e-e'|/1000 ∧
      |D.B z e - D.B z' e'| ≤ 2*|e-e'| + |z-z'| := by
  apply offset_control
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact D.med.transfer_lip D.right_site he he'

theorem product_change (he : e ∈ windowE) (he' : e' ∈ windowE) :
    |D.prod e - D.prod e'| ≤ D.x/1000*|e-e'| := by
  have h₁ : |D.forward e| ≤ D.x/128 := by
    unfold forward
    rw [abs_of_nonneg (D.med.transfer_pos he D.left_site D.F.r)]
    exact (D.forward_range he).2
  have h₂ : |D.backward e'| ≤ D.x/128 := by
    rw [abs_of_nonneg (D.backward_range he').1]
    exact (D.backward_range he').2
  rw [show D.prod e - D.prod e' =
    D.forward e * (D.backward e - D.backward e') +
      D.backward e' * (D.forward e - D.forward e') by unfold prod; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hx := D.pos
  apply (add_le_add (mul_le_mul h₁ (D.med.transfer_lip D.right_site he he') (abs_nonneg _)
    (by positivity)) (mul_le_mul h₂ (D.med.transfer_lip D.left_site he he') (abs_nonneg _)
      (by positivity))).trans
  linarith only [mul_nonneg hx.le (abs_nonneg (e-e'))]

theorem low_change (hz : z ∈ D.scan) (hz' : z' ∈ D.scan) :
    |D.low z - D.low z'| ≤ 2*|z-z'| := by
  have he := D.low_mem hz
  have he' := D.low_mem hz'
  have hb : D.x/8 ≤ |D.B z (D.low z)| := by
    linarith only [(D.bound_B hz (D.low_spec hz).1).1,D.pos,le_abs_self (D.B z (D.low z))]
  refine paired_change (A := D.A (D.low z)) D.pos (abs_nonneg _) (D.low_small hz') hb
    ?_ (D.B_change he he' z z').2 ?_
  · linarith only [(D.A_change he he').1,abs_nonneg (z-z')]
  rw [(D.low_spec hz).2,(D.low_spec hz').2]
  exact D.product_change he he'

theorem high_change (hz : z ∈ D.scan) (hz' : z' ∈ D.scan) :
    |D.high z - D.high z'| ≤ 2*|z-z'| := by
  have he := D.high_mem hz
  have he' := D.high_mem hz'
  have hb := (D.bound_A (D.high_spec hz).1).1.trans (neg_le_abs _)
  refine paired_change D.pos (abs_nonneg _) (D.high_small hz') hb
    (D.B_change he he' z z').1 ((D.A_change he he').2.trans
      (le_add_of_nonneg_right (abs_nonneg _))) ?_
  rw [mul_comm (D.B z _),mul_comm (D.B z' _),(D.high_spec hz).2,(D.high_spec hz').2]
  exact D.product_change he he'

theorem spacing_change (hz : z ∈ D.scan) (hz' : z' ∈ D.scan) :
    |D.spacing z - D.spacing z'| ≤ 4*|z-z'| := by
  rw [spacing,spacing,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (D.high_change hz hz') (D.low_change hz hz')).trans_eq
    (by ring))

theorem tuned {w : ℝ} (hw' : w ≤ D.x/4) :
    ∃ z₀ : ℝ, ∀ z : ℝ, |z-z₀| ≤ w/16 → z ∈ D.scan ∧ |D.spacing z - D.x| ≤ w/4 := by
  have hc : ContinuousOn D.spacing D.scan :=
    lip_continuous (by norm_num : (0:ℝ) ≤ 4) (fun _ hz _ hz' => D.spacing_change hz hz')
  have hx := D.pos
  have ha : D.x/2 ≤ 3*D.x/2 := by linarith
  have h₁ := D.spacing_near (z := D.x/2) ⟨le_rfl,ha⟩
  have h₂ := D.spacing_near (z := 3*D.x/2) ⟨ha,le_rfl⟩
  have hi : D.x ∈ Set.Icc (D.spacing (D.x/2)) (D.spacing (3*D.x/2)) :=
    ⟨by linarith only [(abs_le.mp h₁).2,hx],by linarith only [(abs_le.mp h₂).1,hx]⟩
  obtain ⟨z₀,h₀,hz₀⟩ := intermediate_value_Icc ha hc hi
  refine ⟨z₀,fun z hz => ?_⟩
  have hn := D.spacing_near h₀
  rw [hz₀] at hn
  have hs : z ∈ D.scan := by
    constructor <;> linarith only [hx,hw',(abs_le.mp hn).1,(abs_le.mp hn).2,
      (abs_le.mp hz).1,(abs_le.mp hz).2]
  have hu := D.spacing_change hs h₀
  rw [hz₀] at hu
  exact ⟨hs,hu.trans (by linarith only [hz])⟩

end Doublet

end Band

end XXZ
