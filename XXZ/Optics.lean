module

public import XXZ.Model

public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real

private theorem tanh_le {x : ℝ} (hx : 0 < x) : 0 < tanh x ∧ tanh x ≤ x := by
  let f : ℝ → ℝ := fun t => t * cosh t - sinh t
  have hd (t : ℝ) : HasDerivAt f (t * sinh t) t := by
    simpa [f] using (((hasDerivAt_id' t).fun_mul (hasDerivAt_cosh t)).fun_sub (hasDerivAt_sinh t))
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact (show Continuous f from continuous_iff_continuousAt.mpr
        fun t => (hd t).continuousAt).continuousOn
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      rw [(hd t).deriv]
      exact mul_nonneg ht' (sinh_nonneg_iff.mpr ht')
  rw [tanh_eq_sinh_div_cosh]
  refine ⟨div_pos (sinh_pos_iff.mpr hx) (cosh_pos _), (div_le_iff₀ (cosh_pos _)).mpr ?_⟩
  simpa [f] using hm (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx.le) hx.le

theorem km_bounds (β e : ℝ) : 0 < km β e ∧ km β e ≤ 1 := by
  have pos (t : ℝ) (h : 0 < t) : 0 < tanh t / t ∧ tanh t / t ≤ 1 :=
    ⟨div_pos (tanh_le h).1 h, (div_le_one h).mpr (tanh_le h).2⟩
  unfold km
  split
  · norm_num
  next hn =>
    rcases lt_or_gt_of_ne hn with h | h
    · simpa [Real.tanh_neg] using pos _ (neg_pos.mpr h)
    · exact pos _ h

@[simp] theorem km_zero (β : ℝ) : km β 0 = 1 := by simp [km]
@[simp] theorem km_hot (e : ℝ) : km 0 e = 1 := by simp [km]
@[simp] theorem km_even (β e : ℝ) : km β (-e) = km β e := by
  simp only [km, mul_neg, neg_div, Real.tanh_neg, neg_eq_zero, div_neg, neg_neg]

theorem km_continuous (β : ℝ) : Continuous (km β) := by
  have ds : Continuous (dslope sinh 0) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = 0
    · subst t
      exact continuousAt_dslope_same.mpr (hasDerivAt_sinh _).differentiableAt
    · exact (continuousAt_dslope_of_ne ht).mpr continuous_sinh.continuousAt
  have eq : km β = fun e => dslope sinh 0 (β * e / 2) / cosh (β * e / 2) := by
    funext e
    unfold km
    split
    next he => simp [he, dslope_same]
    next he =>
      rw [dslope_of_ne _ he, slope_def_field, sinh_zero, sub_zero, sub_zero,
        tanh_eq_sinh_div_cosh]
      ring
  rw [eq]
  exact (ds.comp (by fun_prop : Continuous (fun e => β * e / 2))).div
    (by fun_prop) fun t => (cosh_pos _).ne'

theorem optical_le (β : ℝ) (μ : Measure ℝ) : optical β μ ≤ μ := by
  calc
    _ ≤ μ.withDensity 1 := withDensity_mono (Eventually.of_forall fun e =>
      (ENNReal.ofReal_le_ofReal (km_bounds β e).2).trans_eq ENNReal.ofReal_one)
    _ = _ := withDensity_one

theorem optical_finite (β : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (optical β μ) := isFiniteMeasure_of_le μ (optical_le _ _)

theorem optical_atom (β : ℝ) (μ : Measure ℝ) :
    optical β μ {0} = μ {0} := by
  rw [optical, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]
  simp

theorem optical_integral (β : ℝ) (μ : Measure ℝ) (f : ℝ → ℝ) :
    (∫ e, f e ∂optical β μ) = ∫ e, km β e * f e ∂μ := by
  rw [optical, integral_withDensity_eq_integral_toReal_smul
    (km_continuous β).measurable.ennreal_ofReal (Eventually.of_forall fun _ =>
      ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (km_bounds _ _).1.le]

private def bcf01 (f : ℝ → ℝ) (hf : Continuous f) (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ 1 (by
    intro x y
    change dist (f x) (f y) ≤ 1
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(h x).1,(h x).2,(h y).1,(h y).2])

theorem WeakLimit.optical {seq : ℕ → Measure ℝ} {μ : Measure ℝ}
    (h : WeakLimit seq μ) (β : ℝ) :
    WeakLimit (fun L => XXZ.optical β (seq L)) (XXZ.optical β μ) := by
  let _ := h.1
  refine ⟨optical_finite _ _, fun f => ?_⟩
  simp only [optical_integral]
  exact h.2 (bcf01 _ (km_continuous β) (fun e => ⟨(km_bounds β e).1.le, (km_bounds β e).2⟩) * f)

theorem lorentz_bounds (y e : ℝ) : 0 ≤ lorentz y e ∧ lorentz y e ≤ 1 := by
  unfold lorentz
  refine ⟨by positivity, ?_⟩
  by_cases h : y = 0
  · simp [h]
  · exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (sq_nonneg e))

theorem lorentz_continuous {y : ℝ} (hy : 0 < y) : Continuous (lorentz y) := by
  unfold lorentz
  exact continuous_const.div (by fun_prop) fun e => ne_of_gt (by positivity)

theorem WeakLimit.lorentz {seq : ℕ → Measure ℝ} {μ : Measure ℝ} (h : WeakLimit seq μ)
    {y : ℝ} (hy : 0 < y) : Tendsto (fun L => F (seq L) y) atTop (𝓝 (F μ y)) :=
  h.2 (bcf01 _ (lorentz_continuous hy) (lorentz_bounds _))

theorem lorentz_integrable {y : ℝ} (hy : 0 < y) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (lorentz y) μ :=
  integrable_of_le_of_le (lorentz_continuous hy).aestronglyMeasurable
    (Eventually.of_forall fun e => (lorentz_bounds y e).1)
    (Eventually.of_forall fun e => (lorentz_bounds y e).2)
    (integrable_const 0) (integrable_const 1)

theorem F_nonneg (μ : Measure ℝ) (y : ℝ) : 0 ≤ F μ y :=
  integral_nonneg fun e => (lorentz_bounds y e).1

theorem F_mono {μ ν : Measure ℝ} [IsFiniteMeasure ν] (h : μ ≤ ν)
    {y : ℝ} (hy : 0 < y) : F μ y ≤ F ν y :=
  integral_mono_measure h (Eventually.of_forall fun e => (lorentz_bounds y e).1)
    (lorentz_integrable hy _)

theorem band_bound (μ : Measure ℝ) [IsFiniteMeasure μ] {y : ℝ} (hy : 0 < y) :
    μ.real (Set.Icc (-y) y) ≤ 2 * F μ y := by
  let s := Set.Icc (-y) y
  have hs : MeasurableSet s := measurableSet_Icc
  have ha : ∀ e, s.indicator (fun _ => (1/2:ℝ)) e ≤ lorentz y e := by
    intro e
    by_cases he : e ∈ s
    · rw [Set.indicator_of_mem he, lorentz, le_div_iff₀ (by positivity : 0 < e^2 + y^2)]
      nlinarith [he.1, he.2]
    · rw [Set.indicator_of_notMem he]
      exact (lorentz_bounds _ _).1
  have hb := integral_mono ((integrable_const _).indicator hs) (lorentz_integrable hy μ) ha
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul] at hb
  change μ.real s ≤ 2 * (∫ e, lorentz y e ∂μ)
  linarith

theorem abel_eq (μ : Measure ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ e, y / (e^2 + y^2) ∂μ) = F μ y / y := by
  rw [F, ← integral_div]
  apply integral_congr_ae
  filter_upwards with e
  unfold lorentz
  field_simp

/-- Deduces `Insulating μ` from `F μ y / y → 0` as `y ↓ 0` (with the
thermodynamic limit already taken), without assuming a density or absence of
nonzero atoms. -/
theorem dc_of_transform {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : Tendsto (fun y => F μ y / y) (𝓝[>] 0) (𝓝 0)) : Insulating μ := by
  have hb : Tendsto (fun y => μ.real (Set.Icc (-y) y) / y) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using h.const_mul 2 : Tendsto (fun y => 2 * (F μ y / y)) _ _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      exact div_nonneg measureReal_nonneg hy.le
    · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (band_bound μ hy) hy.le
  refine ⟨?_, hb, h.congr' ?_⟩
  · have ht : Tendsto (fun y => μ.real (Set.Icc (-y) y)) (𝓝[>] 0) (𝓝 0) := by
      have hm := hb.mul (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0) :
        Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0))
      rw [zero_mul] at hm
      apply hm.congr'
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      exact div_mul_cancel₀ _ hy.ne'
    apply (measureReal_eq_zero_iff).mp
    apply le_antisymm _ measureReal_nonneg
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact measureReal_mono (Set.singleton_subset_iff.mpr ⟨by linarith,hy.le⟩)
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact (abel_eq μ hy).symm

theorem optical_dc {μ : Measure ℝ} [IsFiniteMeasure μ] (β : ℝ)
    (h : Tendsto (fun y => F μ y / y) (𝓝[>] 0) (𝓝 0)) :
    Insulating (optical β μ) := by
  let _ := optical_finite β μ
  apply dc_of_transform
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact div_nonneg (F_nonneg _ _) hy.le
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact div_le_div_of_nonneg_right (F_mono (optical_le β μ) hy) hy.le

end XXZ
