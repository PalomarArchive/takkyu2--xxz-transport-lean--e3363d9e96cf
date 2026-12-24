module

public import XXZ.Listener

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L : ℕ} {J Δ W u v β x : ℝ} {N : Family}

theorem rescale_finite (J Δ : ℝ) (h : ℕ → ℝ) (β u v t x : ℝ) (L : ℕ) :
    F (spectrum J Δ h β (t*u) (t*v) L) x = t^2 * F (spectrum J Δ h β u v L) x := by
  have he : total (H L J Δ h) (density L J Δ h (t*u) (t*v)) =
      t • total (H L J Δ h) (density L J Δ h u v) := by
    simp only [total,current,density,Finset.smul_sum,smul_add,smul_smul,← liouv_smul,mul_assoc]
  rw [F,F,spectrum,spectrum,he,lines_integral,lines_integral,← mul_div_assoc]
  simp only [Finset.mul_sum,rotate_smul,Matrix.smul_apply,smul_eq_mul]
  exact congrArg (fun z : ℝ => z / L) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

theorem rescale_F (hw : 0 < W) (hn : Bulk J Δ W N) (hβ : 0 ≤ β) (hx : 0 < x)
    (u v t : ℝ) :
    F (N β (t*u) (t*v)) x = t^2 * F (N β u v) x := by
  let _ := disorder_probability hw
  obtain ⟨h,he⟩ := hn.exists
  exact tendsto_nhds_unique_of_eventuallyEq ((he β hβ (t*u) (t*v)).1.lorentz hx)
    (((he β hβ u v).1.lorentz hx).const_mul _) (Eventually.of_forall (rescale_finite _ _ _ _ _ _ _ _))

theorem ball_F (hw : 0 < W) (hn : Bulk J Δ W N) (hβ : 0 ≤ β) (hx : 0 < x)
    {K : ℝ} (hb : ∀ a b : ℝ, a^2+b^2=1 → F (N β a b) x ≤ K) (u v : ℝ) :
    F (N β u v) x ≤ (u^2+v^2)*K := by
  by_cases h : u^2+v^2 = 0
  · have hu : u = 0 := by nlinarith [sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u]
    simpa [hu,hv] using (rescale_F hw hn hβ hx 0 0 0).le
  let t := Real.sqrt (u^2+v^2)
  have hp : 0 < t := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h))
  have he : t^2 = u^2+v^2 := Real.sq_sqrt (by positivity)
  have hu : (u/t)^2+(v/t)^2 = 1 := by rw [div_pow,div_pow,← add_div,he,div_self h]
  have hs := rescale_F hw hn hβ hx (u/t) (v/t) t
  rw [mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne',he] at hs
  exact hs.trans_le (mul_le_mul_of_nonneg_left (hb _ _ hu) (by positivity))

def damping : ℝ := 19/10

/-- Derives a temperature-uniform Lorentz upper bound whose frequency threshold
is chosen before the inverse temperature. -/
theorem uniform_F_on (hj : J*Δ ≠ 0) (hw : coupling J Δ * exp 4096 ≤ W)
    (hn : Bulk J Δ W N) (hu : Upper J Δ W N) :
    ∃ z : ℝ, 0 < z ∧ ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ β ∈ Set.Icc (0:ℝ) B,
      ∀ u v : ℝ, u^2+v^2=1 → ∀ x ∈ Set.Ioo (0:ℝ) z,
        F (N β (u/W) (v/W^2)) (W*x) < C*x^damping := by
  have hp := (strong_parameters hj hw).2.1
  have hd : damping < exponent (cost J Δ W) (decay J Δ W) := by
    unfold damping
    linarith [strong_exponent hj hw]
  have ht := (rate_asymptotic hd).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  obtain ⟨s,hs,hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  refine ⟨min s (1/2)/W,div_pos (lt_min hs (by norm_num)) hp,?_⟩
  intro B hB
  obtain ⟨K,hK,hb⟩ := hu B hB
  let M := (1/W)^2 + (1/W^2)^2
  have hm : 0 < M := by unfold M; positivity
  refine ⟨M*K*W^damping,by positivity,?_⟩
  intro β hβ u v huv x hx
  have hxp := mul_pos hp hx.1
  have hxl := lt_min_iff.mp (show W*x < min s (1/2) by
    rw [mul_comm]; exact (lt_div_iff₀ hp).mp hx.2)
  have hlt : rate (cost J Δ W) (decay J Δ W) (W*x) / (W*x)^damping < 1 :=
    hr ⟨hxp,hxl.1⟩
  have he : (u/W)^2 + (v/W^2)^2 ≤ M := by
    obtain ⟨ha,hb'⟩ := unit_abs huv
    unfold M
    apply add_le_add <;> apply sq_le_sq.mpr <;> rw [abs_div,abs_div,abs_one] <;> gcongr
  rw [mul_assoc _ (W^damping), ← mul_rpow hp.le hx.1.le,mul_assoc]
  apply (ball_F hp hn hβ.1 hxp
    (fun a b ha => (hb β hβ a b ha).1 _ ⟨hxp,hxl.2.le⟩) _ _).trans_lt
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ K*(W*x)^damping))
  have hp' : 0 < (u/W)^2 + (v/W^2)^2 := by
    by_cases h : u = 0
    · have hv : v ≠ 0 := by intro e; simp [e,h] at huv
      positivity
    positivity
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mp hlt) hK) hp'

theorem uniform_F (hj : J*Δ ≠ 0) (hw : coupling J Δ * exp 4096 ≤ W)
    (hn : Bulk J Δ W N) (hu : Upper J Δ W N) :
    ∃ z : ℝ, 0 < z ∧ ∀ β : ℝ, 0 ≤ β → ∃ C : ℝ, 0 < C ∧
      ∀ u v : ℝ, u^2+v^2=1 → ∀ x ∈ Set.Ioo (0:ℝ) z,
        F (N β (u/W) (v/W^2)) (W*x) < C*x^damping := by
  obtain ⟨z,hz,h⟩ := uniform_F_on hj hw hn hu
  refine ⟨z,hz,fun β hβ => ?_⟩
  obtain ⟨C,hC,hf⟩ := h β hβ
  exact ⟨C,hC,hf β ⟨hβ,le_rfl⟩⟩

end Band

end XXZ
