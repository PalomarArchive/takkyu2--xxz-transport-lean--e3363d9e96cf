module

public import XXZ.Scale
public import XXZ.Disorder

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

theorem bulk_of_symmetric {J Δ W : ℝ} {N : Family}
    (hs : ∀ᵐ h ∂disorder W, ∀ β : ℝ, 0 ≤ β → ∀ u v : ℝ,
      WeakLimit (spectrum J Δ h β u v) (N β u v)) :
    Bulk J Δ W N := by
  filter_upwards [hs] with h hh β hβ u v
  exact ⟨hh β hβ u v, (hh β hβ u v).optical β⟩

theorem scaled_limit {J Δ W : ℝ} {N : Family} (h : Bulk J Δ W N) :
    ∀ᵐ ω ∂disorder W, ∀ β : ℝ, 0 ≤ β → ∀ u v : ℝ,
    WeakLimit (fun L => (optical β (spectrum J Δ ω β (u/W) (v/W^2) L)).map
      (fun e => e/W)) (scaled N W β u v) := by
  filter_upwards [h] with ω hh β hβ u v
  have hm := (hh β hβ (u/W) (v/W^2)).2
  let _ := hm.1
  refine ⟨by unfold scaled; infer_instance, fun f => ?_⟩
  have hc : Continuous (fun e : ℝ => e / W) := by fun_prop
  have he (μ : Measure ℝ) :
      (∫ e, f e ∂μ.map (fun e => e/W)) = ∫ e, f (e/W) ∂μ :=
    integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable
  simp only [scaled, he]
  exact hm.2 (f.compContinuous (⟨_, hc⟩ : C(ℝ,ℝ)))

/-- Transfers a lower bound from closed intervals to open intervals at the cost
of a fixed factor. -/
theorem open_window {M : Measure ℝ} [IsFiniteMeasure M] {x w p q c : ℝ} (hw : 0 < w)
    (hc : c * (w/2) ^ p * x ^ q * (Real.log (1/x))^2 ≤
      M.real (Set.Icc (x-w/2) (x+w/2))) :
    (c / (2:ℝ)^p) * w ^ p * x ^ q * (Real.log (1/x))^2 ≤
      M.real (Set.Ioo (x-w) (x+w)) := by
  rw [Real.div_rpow hw.le (by norm_num : (0:ℝ) ≤ 2), ← mul_div_assoc, mul_div_right_comm] at hc
  apply hc.trans
  refine measureReal_mono ?_
  intro t ht
  constructor <;> linarith [ht.1,ht.2]

end XXZ
