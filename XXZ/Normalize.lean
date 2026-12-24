module

public import XXZ.LimitBox

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real ProbabilityTheory
open scoped Matrix.Norms.L2Operator

variable {m L a : ℕ} {J Δ W : ℝ}

def dividedLaw (W : ℝ) := (fieldLaw W).map (fun t => t/W)
def divided (W : ℝ) (x : Fields m) : Fields m := fun i => x i/W

theorem divided_measurable (W : ℝ) : Measurable (divided W : Fields m → Fields m) :=
  by unfold divided; fun_prop

theorem divided_prob (hw : 0 < W) : IsProbabilityMeasure (dividedLaw W) := by
  let _ := field_probability hw
  constructor
  rw [dividedLaw,Measure.map_apply (measurable_id'.div_const W) MeasurableSet.univ,
    Set.preimage_univ,measure_univ]

theorem divided_pi (hw : 0 < W) (m : ℕ) :
    (boxLaw W m).map (divided W) = Measure.pi (fun _ : Fin m => dividedLaw W) := by
  let _ := field_probability hw
  exact Measure.pi_map_pi (μ := fun _ : Fin m => fieldLaw W) (f := fun _ t => t/W)
    (fun _ => (measurable_id'.div_const _).aemeasurable)

theorem divided_thin (hw : 0 < W) : Thin (dividedLaw W) 2 := by
  have ht : Thin (fieldLaw W) (2/W) := by
    apply uniform_thin (by linarith)
    field_simp
    linarith
  intro l r hl
  have he : (fun t : ℝ => t/W) ⁻¹' Set.Icc l r = Set.Icc (l*W) (r*W) := by
    ext t
    simp only [Set.mem_preimage,Set.mem_Icc,le_div_iff₀ hw,div_le_iff₀ hw]
  rw [dividedLaw,Measure.real_def,Measure.map_apply (measurable_id'.div_const W)
    measurableSet_Icc,he]
  apply (ht _ _ (mul_le_mul_of_nonneg_right hl hw.le)).trans
  field_simp
  exact le_of_eq (by ring)

theorem coupling_divided (hw : 0 < W) (J Δ : ℝ) :
    coupling (J/W) (Δ/W) = coupling J Δ/W := by
  simp only [coupling,abs_div,abs_of_pos hw]
  ring

theorem link_divided (hw : W ≠ 0) (J Δ : ℝ) (m i : ℕ) :
    W • link m (J/W) (Δ/W) i = link m J Δ i := by
  unfold link
  split
  · rw [smul_add,smul_smul,show W*(J/W/2)=J/2 by field_simp]
    congr 1
    ext s t
    rw [Matrix.smul_apply,smul_eq_mul,diagonal_apply,diagonal_apply]
    split
    · field_simp
    rw [mul_zero]
  rw [smul_zero]

theorem box_divided (hw : W ≠ 0) (J Δ : ℝ) (x : Fields m) :
    W • boxH (J/W) (Δ/W) (divided W x) = boxH J Δ x := by
  rw [boxH,boxH,H,H,Finset.smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [smul_add,link_divided hw,smul_smul]
  simp only [fromWord,dite_eq_left (mem_range.mp hi),divided,mul_div_cancel₀ _ hw]

theorem normal_small (hg : 0 < coupling J Δ) (hw : 0 < W) :
    coupling (J/W) (Δ/W) ≤ exp (-64*(log (W/coupling J Δ)/64)) := by
  rw [coupling_divided hw,show -64*(log (W/coupling J Δ)/64) = -log (W/coupling J Δ) by ring,
    exp_neg,exp_log (div_pos hw hg),inv_div]

end XXZ
