module

public import XXZ.Observed

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


open ProbabilityTheory
variable {m n : ℕ} {W l r : ℝ}

def highFields := Set.Icc (1/20:ℝ) 1
def conditioned (W : ℝ) := cond (dividedLaw W) highFields
def allHigh (m : ℕ) : Set (Fields m) := Set.univ.pi (fun _ => highFields)

theorem divided_Icc (hw : 0 < W) (hl : -1 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) :
    (dividedLaw W).real (Set.Icc l r) = (r-l)/2 := by
  have he : (fun t : ℝ => t/W) ⁻¹' Set.Icc l r = Set.Icc (l*W) (r*W) := by
    ext t
    simp only [Set.mem_preimage,Set.mem_Icc,le_div_iff₀ hw,div_le_iff₀ hw]
  have hs : Set.Icc (l*W) (r*W) ⊆ Set.Icc (-W) W := Set.Icc_subset_Icc
    (by nlinarith only [mul_le_mul_of_nonneg_right hl hw.le])
    (mul_le_of_le_one_left hw.le hr)
  rw [dividedLaw,Measure.real_def,Measure.map_apply (measurable_id'.div_const _) measurableSet_Icc,
    he,fieldLaw,cond_apply measurableSet_Icc,Set.inter_eq_right.mpr hs,ENNReal.toReal_mul,
    ENNReal.toReal_inv,Real.volume_Icc,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (mul_le_mul_of_nonneg_right hlr hw.le))]
  field_simp
  ring

theorem divided_half (hw : 0 < W) : Thin (dividedLaw W) (1/2) := by
  have ht : Thin (fieldLaw W) (1/(2*W)) := by
    apply uniform_thin (by linarith)
    field_simp
    linarith
  intro l r hl
  have he : (fun t : ℝ => t/W) ⁻¹' Set.Icc l r = Set.Icc (l*W) (r*W) := by
    ext t
    simp only [Set.mem_preimage,Set.mem_Icc,le_div_iff₀ hw,div_le_iff₀ hw]
  rw [dividedLaw,Measure.real_def,Measure.map_apply (measurable_id'.div_const _) measurableSet_Icc,he]
  apply (ht _ _ (mul_le_mul_of_nonneg_right hl hw.le)).trans
  exact le_of_eq (by field_simp)

theorem high_mass (hw : 0 < W) : (dividedLaw W).real highFields = 19/40 := by
  rw [highFields,divided_Icc hw] <;> norm_num

theorem conditioned_prob (hw : 0 < W) : IsProbabilityMeasure (conditioned W) := by
  let _ := divided_prob hw
  apply cond_isProbabilityMeasure_of_finite _ (measure_ne_top _ _)
  intro hz
  have h := high_mass hw
  rw [Measure.real_def,hz] at h
  norm_num at h

theorem conditioned_thin (hw : 0 < W) : Thin (conditioned W) 2 := by
  let _ := divided_prob hw
  intro l r hl
  have he := high_mass hw
  rw [Measure.real_def] at he
  rw [Measure.real_def,conditioned,cond_apply (show MeasurableSet highFields from measurableSet_Icc),
    ENNReal.toReal_mul,ENNReal.toReal_inv,he]
  apply le_trans (mul_le_mul_of_nonneg_left ((measureReal_mono
    (μ := dividedLaw W) Set.inter_subset_right).trans (divided_half hw l r hl))
    (by norm_num : 0 ≤ ((19:ℝ)/40)⁻¹))
  linarith only [hl]

theorem high_measurable (m : ℕ) : MeasurableSet (allHigh m) :=
  (isCompact_univ_pi (s := fun _ : Fin m => highFields)
    (fun _ => isCompact_Icc)).measurableSet

theorem condition_all (hw : 0 < W) (m : ℕ) :
    Measure.pi (fun _ : Fin m => conditioned W) =
      cond (Measure.pi (fun _ : Fin m => dividedLaw W)) (allHigh m) := by
  let _ := divided_prob hw
  let _ := conditioned_prob hw
  apply Measure.pi_eq
  intro s _
  rw [cond_apply (high_measurable m),allHigh,Measure.pi_pi,← Set.pi_inter_distrib,
    Measure.pi_pi]
  simp only [conditioned,cond_apply (show MeasurableSet highFields from measurableSet_Icc),
    prod_mul_distrib,prod_const,ENNReal.inv_pow]

theorem high_probability (hw : 0 < W) (A : Set (Fields m)) :
    (Measure.pi (fun _ : Fin m => dividedLaw W)).real (allHigh m ∩ A) =
      (19/40:ℝ)^m * (Measure.pi (fun _ : Fin m => conditioned W)).real A := by
  let _ := divided_prob hw
  have h₁ : (Measure.pi (fun _ : Fin m => dividedLaw W)).real (allHigh m) = (19/40:ℝ)^m := by
    rw [Measure.real_def,allHigh,Measure.pi_pi,prod_const,card_univ,Fintype.card_fin,
      ENNReal.toReal_pow,← Measure.real_def,high_mass hw]
  rw [Measure.real_def] at h₁
  rw [condition_all hw,Measure.real_def,Measure.real_def,cond_apply (high_measurable m),
    ENNReal.toReal_mul,ENNReal.toReal_inv,h₁,← mul_assoc,
    mul_inv_cancel₀ (by positivity : (19/40:ℝ)^m ≠ 0),one_mul]

end Band

end XXZ
