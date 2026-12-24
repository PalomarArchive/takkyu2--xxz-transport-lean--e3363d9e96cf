module

public import XXZ.MatchedPair

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band

variable {J Δ W β u v : ℝ} {N : Family}

theorem total_skew (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (u v : ℝ) :
    (total (H L J Δ h) (density L J Δ h u v))ᵀ =
      -total (H L J Δ h) (density L J Δ h u v) := by
  have hH : (H L J Δ h)ᵀ = H L J Δ h := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact H_hermitian L J Δ h
  rw [total_liouv,liouv]
  simp only [transpose_sub,transpose_mul,hH,transpose_sum,density_transpose,neg_sub]

theorem optical_reflection (J Δ : ℝ) (h : ℕ → ℝ) (β u v : ℝ) (L : ℕ) (f : ℝ → ℝ) :
    (∫ e, f (-e) ∂optical β (spectrum J Δ h β u v L)) =
      ∫ e, f e ∂optical β (spectrum J Δ h β u v L) := by
  let U := basis L J Δ h
  let A := total (H L J Δ h) (density L J Δ h u v)
  have hskew : (rotate U A)ᵀ = -rotate U A := by
    rw [← rotate_tpose,show Aᵀ = -A from total_skew L J Δ h u v]
    simp [rotate]
  rw [optical_integral,optical_integral,spectrum,lines_integral,lines_integral,sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hji : rotate U A j i = -rotate U A i j :=
    congrArg (fun M => M i j) hskew
  rw [hji,neg_sq,neg_sub,add_comm (gibbs _ _ j),← neg_sub (energies _ _ _ _ i),km_even]

theorem reflected_limit {μ : Measure ℝ} {seq : ℕ → Measure ℝ} (hw : WeakLimit seq μ)
    (he : ∀ L, ∀ f : BoundedContinuousFunction ℝ ℝ,
      (∫ e, f (-e) ∂seq L) = ∫ e, f e ∂seq L) :
    μ.map (fun e => -e) = μ := by
  let _ := hw.1
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hn : Continuous (fun e : ℝ => -e) := by fun_prop
  rw [integral_map hn.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  apply tendsto_nhds_unique (hw.2 (f.compContinuous (⟨_, hn⟩ : C(ℝ,ℝ))))
  exact (hw.2 f).congr (fun L => (he L f).symm)

theorem scaled_even (hw : 0 < W) (hb : Bulk J Δ W N) (hβ : 0 ≤ β) (u v : ℝ) :
    (scaled N W β u v).map (fun e => -e) = scaled N W β u v := by
  let _ := disorder_probability hw
  obtain ⟨h,hh⟩ := (scaled_limit hb).exists
  apply reflected_limit (hh β hβ u v)
  intro L f
  have ht : Continuous (fun e : ℝ => e/W) := by fun_prop
  rw [integral_map ht.measurable.aemeasurable
    (show Continuous (fun e => f (-e)) by fun_prop).aestronglyMeasurable,
    integral_map ht.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  simpa only [neg_div] using optical_reflection J Δ h β (u/W) (v/W^2) L (fun e => f (e/W))

end Band

end XXZ
