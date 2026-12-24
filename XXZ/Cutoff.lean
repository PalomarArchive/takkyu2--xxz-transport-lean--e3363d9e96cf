module

public import XXZ.Sensitivities

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real

def reciprocal (u : ℝ) := if |u| ≤ 1 then u else u⁻¹

theorem inv_cross_right {u v : ℝ} (hu : |u| ≤ 1) (hv : 1 ≤ v) :
    |u - v⁻¹| ≤ |u - v| := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  have h₃ : 0 < v := by linarith
  have h₄ : 2-v ≤ v⁻¹ := by
    rw [← one_div,le_div_iff₀ h₃]; nlinarith
  have h₅ : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv
  rw [abs_of_nonpos (show u-v ≤ 0 by linarith),abs_le]
  constructor <;> linarith

theorem inv_cross {u v : ℝ} (hu : |u| ≤ 1) (hv : 1 ≤ |v|) :
    |u - v⁻¹| ≤ |u - v| := by
  rcases le_total 0 v with h|h
  · exact inv_cross_right hu (by rwa [abs_of_nonneg h] at hv)
  have he := inv_cross_right (u := -u) (v := -v) (by rwa [abs_neg])
    (by rwa [abs_of_nonpos h] at hv)
  simpa only [inv_neg,neg_sub_neg,abs_sub_comm v u,abs_sub_comm v⁻¹ u] using he

theorem reciprocal_lip (u v : ℝ) : |reciprocal u-reciprocal v| ≤ |u-v| := by
  unfold reciprocal
  split_ifs with hu hv hv
  · exact le_rfl
  · exact inv_cross hu (le_of_not_ge hv)
  · rw [abs_sub_comm,abs_sub_comm u v]
    exact inv_cross hv (le_of_not_ge hu)
  have hu' : 1 < |u| := lt_of_not_ge hu
  have hv' : 1 < |v| := lt_of_not_ge hv
  have h₁ : u ≠ 0 := abs_pos.mp (zero_lt_one.trans hu')
  have h₂ : v ≠ 0 := abs_pos.mp (zero_lt_one.trans hv')
  rw [inv_sub_inv h₁ h₂,abs_div,abs_mul,abs_sub_comm v u]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hu'.le hv'.le)

theorem reciprocal_size (u : ℝ) : |reciprocal u| ≤ 1 := by
  unfold reciprocal
  split
  · assumption
  rename_i h
  rw [abs_inv]
  exact inv_le_one_of_one_le₀ (le_of_not_ge h)

theorem reciprocal_measurable : Measurable reciprocal := by
  unfold reciprocal
  exact Measurable.ite (measurableSet_le measurable_id.abs measurable_const)
    measurable_id measurable_id.inv

/-- Globally defined Lipschitz extension of `u⁻¹` that agrees with `u⁻¹`
whenever `d > 0` and `d * |u| ≥ 1/2`. -/
def safeInv (d u : ℝ) := (2*d)*reciprocal (2*d*u)

def ramp (u : ℝ) := max 0 (min 1 (|u|-1))
def switch (d u : ℝ) := ramp (d*u)
def remain (d u : ℝ) := 1-switch d u

variable {u v d : ℝ} {m : ℕ} {I : Span} {f : Scalar m}

theorem safeInv_eq (hd : 0 < d) (hu : 1/2 ≤ d * |u|) : safeInv d u = u⁻¹ := by
  have he : 1 ≤ |2*d*u| := by rw [abs_mul,abs_of_pos (by positivity : 0 < 2*d)]; linarith
  have h₀ : 2*d ≠ 0 := by positivity
  have h₁ : u ≠ 0 := by rintro rfl; norm_num at hu
  have h : reciprocal (2*d*u) = (2*d*u)⁻¹ := by
    unfold reciprocal
    split
    · rename_i hl
      rcases eq_or_eq_neg_of_abs_eq (show |2*d*u| = |(1:ℝ)| by rw [abs_one]; exact hl.antisymm he)
        with h|h <;> simp [h]
    rfl
  rw [safeInv,h,mul_inv]
  field_simp

theorem safeInv_size (hd : 0 ≤ d) (u : ℝ) : |safeInv d u| ≤ 2*d := by
  have he : 0 ≤ 2*d := by positivity
  rw [safeInv,abs_mul,abs_of_nonneg he]
  exact mul_le_of_le_one_right he (reciprocal_size _)

theorem safeInv_lip (hd : 0 ≤ d) (u v : ℝ) : |safeInv d u - safeInv d v| ≤ 4*d^2 * |u-v| := by
  have he : 0 ≤ 2*d := by positivity
  rw [safeInv,safeInv,← mul_sub,abs_mul,abs_of_nonneg he]
  apply (mul_le_mul_of_nonneg_left (reciprocal_lip _ _) he).trans
  rw [← mul_sub,abs_mul,abs_of_nonneg he]
  exact le_of_eq (by ring)

theorem ramp_bounds (u : ℝ) : 0 ≤ ramp u ∧ ramp u ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_lip (u v : ℝ) : |ramp u - ramp v| ≤ |u-v| := by
  apply le_trans _ (abs_abs_sub_abs_le_abs_sub u v)
  unfold ramp
  rw [abs_le]
  have h₁ := le_abs_self (|u|-|v|)
  have h₂ := neg_le_abs (|u|-|v|)
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith

theorem switch_high (hd : 0 ≤ d) (h : switch d u ≠ 0) : 1 < d * |u| := by
  by_contra! he
  apply h
  rw [switch,ramp,abs_mul,abs_of_nonneg hd,max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

theorem remain_low (hd : 0 ≤ d) (h : remain d u ≠ 0) : d * |u| < 2 := by
  by_contra! he
  apply h
  rw [remain,switch,ramp,abs_mul,abs_of_nonneg hd,min_eq_left (by linarith),
      max_eq_right zero_le_one,sub_self]

theorem switch_lip (hd : 0 ≤ d) (u v : ℝ) : |switch d u - switch d v| ≤ d * |u-v| := by
  apply (ramp_lip _ _).trans
  rw [← mul_sub,abs_mul,abs_of_nonneg hd]

theorem Regular.switch (hf : Regular I 2 f) (hd : 0 ≤ d) :
    Sized I d 2 (fun x => XXZ.switch d (f x)) := by
  have hm : Measurable (XXZ.switch d) := by unfold XXZ.switch ramp; fun_prop
  refine ⟨hf.comp hm hd (switch_lip hd),fun x => ?_⟩
  obtain ⟨h₁,h₂⟩ := ramp_bounds (d*f x)
  rw [XXZ.switch,abs_of_nonneg h₁]
  linarith

theorem Regular.remain (hf : Regular I 2 f) (hd : 0 ≤ d) :
    Sized I d 2 (fun x => XXZ.remain d (f x)) := by
  have hm : Measurable (XXZ.remain d) := by unfold XXZ.remain XXZ.switch ramp; fun_prop
  refine ⟨hf.comp hm hd (fun u v => ?_),fun x => ?_⟩
  · rw [XXZ.remain,XXZ.remain,sub_sub_sub_cancel_left,abs_sub_comm]
    exact switch_lip hd u v
  obtain ⟨h₁,h₂⟩ := ramp_bounds (d*f x)
  rw [XXZ.remain,XXZ.switch,abs_le]
  constructor <;> linarith

theorem Regular.inv {b : ℝ} (hf : Regular I b f) (hd : 0 ≤ d) (hb : 1 ≤ b) :
    Sized I d (4*b*d) (fun x => safeInv d (f x)) := by
  have hm : Measurable (safeInv d) :=
    measurable_const.mul (reciprocal_measurable.comp (measurable_const.mul measurable_id))
  refine ⟨(hf.comp hm (by positivity) (safeInv_lip hd)).mono (by apply le_of_eq; ring),
    fun x => (safeInv_size hd _).trans ?_⟩
  nlinarith

end XXZ
