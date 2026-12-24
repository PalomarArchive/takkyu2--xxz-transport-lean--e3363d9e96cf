module

public import XXZ.Model

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open ProbabilityTheory

def boxLaw (W : ℝ) (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m => fieldLaw W)
def window (m x : ℕ) (h : ℕ → ℝ) : Fin m → ℝ := fun i => h (x+i)

variable {W : ℝ}

theorem field_probability (hw : 0 < W) : IsProbabilityMeasure (fieldLaw W) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

theorem disorder_probability (hw : 0 < W) : IsProbabilityMeasure (disorder W) := by
  let _ := field_probability hw
  unfold disorder
  infer_instance

theorem box_probability (hw : 0 < W) (m : ℕ) : IsProbabilityMeasure (boxLaw W m) := by
  let _ := field_probability hw
  unfold boxLaw
  infer_instance

theorem all_sites (hw : 0 < W) : ∀ᵐ h ∂disorder W, ∀ i, |h i| ≤ W := by
  let _ := field_probability hw
  rw [ae_all_iff]
  intro i
  refine ae_of_ae_map (f := fun h : ℕ → ℝ => h i) (measurable_pi_apply i).aemeasurable (p := fun x : ℝ => |x| ≤ W) ?_
  rw [disorder, Measure.infinitePi_map_eval]
  simpa [fieldLaw, abs_le] using
    (ae_cond_mem (μ := (volume : Measure ℝ)) (measurableSet_Icc (a := -W) (b := W)))

theorem window_map (hw : 0 < W) (m x : ℕ) :
    (disorder W).map (window m x) = boxLaw W m := by
  let _ := field_probability hw
  unfold disorder window boxLaw
  have hi : Function.Injective (fun i : Fin m => x + i.val) := fun i j e =>
    Fin.ext (Nat.add_left_cancel e)
  rw [Measure.map_infinitePi_infinitePi_of_inj hi, Measure.infinitePi_eq_pi]

/-- Blocking an i.i.d. disorder sequence into disjoint length-`m` windows is a
measure-preserving reindexing, including from a nonzero starting offset. -/
theorem disjoint_windows (hw : 0 < W) (m x : ℕ) :
    (disorder W).map (fun h n => window m (x + n*m) h) =
      Measure.infinitePi (fun _ : ℕ => boxLaw W m) := by
  let _ := field_probability hw
  let index : ℕ × Fin m → ℕ := fun p => x + p.1 * m + p.2
  have hi : Function.Injective index := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    change x+i*m+a.val = x+j*m+b.val at he
    have hij : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · have := Nat.mul_le_mul_right m h
        rw [Nat.succ_mul] at this
        omega
      · exact h
      · have := Nat.mul_le_mul_right m h
        rw [Nat.succ_mul] at this
        omega
    subst j
    have : a = b := Fin.ext (Nat.add_left_cancel he)
    simp [this]
  change (disorder W).map ((MeasurableEquiv.curry ℕ (Fin m) ℝ) ∘
    (fun h p => h (index p))) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), disorder,
    Measure.map_infinitePi_infinitePi_of_inj hi,
    Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin m) => fieldLaw W)]
  simp only [Measure.infinitePi_eq_pi, boxLaw]

section Banach

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]

theorem iid_strong {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → E) (hf : Measurable f) (hfi : Integrable f μ) :
    ∀ᵐ h ∂Measure.infinitePi (fun _ : ℕ => μ),
      Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • ∑ i ∈ range n, f (h i))
        atTop (𝓝 (∫ x, f x ∂μ)) := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  have hm (i : ℕ) : P.map (fun h => h i) = μ := Measure.infinitePi_map_eval _ _
  have hi : Integrable (fun h : ℕ → X => f (h 0)) P := by
    exact (show Integrable f (P.map (fun h => h 0)) by rwa [hm]).comp_measurable
      (measurable_pi_apply _)
  have hd : iIndepFun (fun (i : ℕ) (h : ℕ → X) => f (h i)) P :=
    iIndepFun_infinitePi (X := fun _ => f) (fun _ => hf)
  have hident (i : ℕ) : IdentDistrib (fun h : ℕ → X => h i) (fun h => h 0) P P :=
    ⟨(measurable_pi_apply _).aemeasurable, (measurable_pi_apply _).aemeasurable,
      by rw [hm, hm]⟩
  have e : (∫ x, f x ∂μ) = ∫ h, f (h 0) ∂P := by
    conv_lhs => rw [← hm 0]
    exact integral_map (measurable_pi_apply _).aemeasurable (by rw [hm]; exact hfi.1)
  rw [e]
  exact strong_law_ae _ hi (fun _ _ hij => hd.indepFun hij) (fun i => (hident i).comp hf)

theorem box_strong (hw : 0 < W) (m x : ℕ) (f : (Fin m → ℝ) → E)
    (hf : Measurable f) (hi : Integrable f (boxLaw W m)) :
    ∀ᵐ h ∂disorder W,
      Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • ∑ i ∈ range n, f (window m (x+i*m) h))
        atTop (𝓝 (∫ z, f z ∂boxLaw W m)) := by
  let _ := box_probability hw m
  have H := iid_strong (boxLaw W m) f hf hi
  rw [← disjoint_windows hw m x] at H
  exact ae_of_ae_map (Measurable.aemeasurable (Measurable.of_eval fun _ =>
    Measurable.of_eval fun _ => measurable_pi_apply _)) H

omit [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem box_integrable (hw : 0 < W) (m : ℕ) (f : (Fin m → ℝ) → E)
    (hf : Continuous f) : Integrable f (boxLaw W m) := by
  let _ := box_probability hw m
  let s := Set.univ.pi (fun _ : Fin m => Set.Icc (-W) W)
  have hc : IsCompact s := isCompact_univ_pi fun _ => isCompact_Icc
  have ha : ∀ᵐ z ∂boxLaw W m, z ∈ s := by
    have hwin : Measurable (window m 0) := Measurable.of_eval fun _ => measurable_pi_apply _
    rw [← window_map hw m 0]
    apply (ae_map_iff hwin.aemeasurable (p := fun z => z ∈ s) hc.measurableSet).mpr
    filter_upwards [all_sites hw] with h hh
    intro i _
    exact abs_le.mp (hh _)
  have hu : (boxLaw W m).restrict s = boxLaw W m := Measure.restrict_eq_self_of_ae_mem ha
  exact hu ▸ (show Integrable f ((boxLaw W m).restrict s) from
    hf.continuousOn.integrableOn_compact hc)

end Banach

/-- Uniform strong law of large numbers in `C(K, ℝ)` over a compact parameter
space `K`, producing a single disorder null set across all parameters in `K`. -/
theorem uniform_windows (hw : 0 < W) (m x : ℕ)
    {K : Type} [TopologicalSpace K] [CompactSpace K]
    (f : C((Fin m → ℝ) × K, ℝ)) :
    ∀ᵐ h ∂disorder W,
      TendstoUniformly
        (fun n : ℕ => fun b : K => (∑ i ∈ range n, f (window m (x+i*m) h, b)) / n)
        (fun b => ∫ z, f (z,b) ∂boxLaw W m) atTop := by
  let _ := borel (C(K,ℝ))
  have hi := box_integrable hw m f.curry f.curry.continuous
  filter_upwards [box_strong hw m x f.curry f.curry.continuous.measurable hi] with h hh
  rw [ContinuousMap.tendsto_iff_tendstoUniformly] at hh
  have he : (⇑(∫ z, f.curry z ∂boxLaw W m)) = fun b => ∫ z, f (z,b) ∂boxLaw W m := by
    funext b
    exact ContinuousMap.integral_apply hi b
  rw [he] at hh
  simpa only [ContinuousMap.smul_apply, ContinuousMap.sum_apply, ContinuousMap.curry_apply,
    smul_eq_mul, div_eq_mul_inv, mul_comm] using hh

theorem success_frequency (hw : 0 < W) {m : ℕ} (s : Set (Fin m → ℝ))
    (hs : MeasurableSet s) (x : ℕ) :
    ∀ᵐ h ∂disorder W,
      Tendsto (fun n : ℕ => (∑ i ∈ range n,
        s.indicator (fun _ => (1:ℝ)) (window m (x+i*m) h)) / n)
        atTop (𝓝 ((boxLaw W m).real s)) := by
  let _ := box_probability hw m
  have hi := box_strong hw m x (s.indicator (fun _ => (1:ℝ)))
    (measurable_const.indicator hs) ((integrable_const _).indicator hs)
  simpa only [smul_eq_mul, integral_indicator hs, setIntegral_const, mul_one, one_mul,
    div_eq_mul_inv, mul_comm] using hi

end XXZ
