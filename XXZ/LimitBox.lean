module

public import XXZ.Frequent

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real
open scoped Matrix.Norms.L2Operator

variable {m L a : ℕ} {J Δ lam : ℝ} {U A : Op m}

theorem pinch_diagonal (d : Config m → ℝ) : pinch (diagonal d) = diagonal d := by
  simp [pinch]

theorem pinch_limit {V : ℕ → Op m} (hv : Tendsto V atTop (𝓝 U))
    {d : ℕ → Config m → ℝ} (hd : Tendsto (fun n => ‖V n-diagonal (d n)‖) atTop (𝓝 0)) :
    pinch U = U := by
  have hg : Tendsto (fun n => diagonal (d n)) atTop (𝓝 U) := by
    have ht := tendsto_zero_iff_norm_tendsto_zero.mpr hd
    simpa using hv.sub ht
  have hc : Continuous (pinch : Op m → Op m) := continuous_id'.matrix_diag.matrix_diagonal
  have he := (hc.tendsto U).comp hg
  simp only [Function.comp_def,pinch_diagonal] at he
  exact tendsto_nhds_unique he hg

theorem embed_limit (hb : a+m ≤ L) {V : ℕ → Op m} (hv : Tendsto V atTop (𝓝 U)) :
    Tendsto (fun n => embed hb (V n)) atTop (𝓝 (embed hb U)) :=
  (((embed hb).toLinearMap.toContinuousLinearMap).continuous.tendsto _).comp hv

/-- Exact magnetization-preserving orthogonal diagonalizer of an isolated box
Hamiltonian satisfying two-sided exponential quasi-locality after embedding
into any ambient chain. -/
structure BoxRotation (κ : ℝ) (A U : Op m) : Prop where
  orth : Uᵀ * U = 1
  inv : U * Uᵀ = 1
  mag : Commute U (XXZ.mag m)
  energy : pinch (rotate U A) = rotate U A
  locality : ∀ a L : ℕ, ∀ hb : a+m ≤ L,
    Local (Set.Ico a (a+m)) (embed hb U) ∧
    CloseLocal a (a+m) κ (embed hb U) ∧ CloseLocal a (a+m) κ (embed hb U)ᵀ

theorem travel_limit {κ : ℝ} (hk : 0 ≤ κ) {V : ℕ → Op m} {C : ℕ → ℝ}
    (hv : Tendsto V atTop (𝓝 U)) (h : ∀ n, Travel 0 m κ (C n) (V n) ∧ C n ≤ 1/8 ∧
      Commute (V n) (mag m)) {d : ℕ → Config m → ℝ}
    (hd : Tendsto (fun n => ‖rotate (V n) A-diagonal (d n)‖) atTop (𝓝 0)) :
    BoxRotation κ A U := by
  refine ⟨?_,?_,?_,pinch_limit (rotation_limit hv A) hd,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq ((tpose_limit hv).mul hv)
      tendsto_const_nhds (Eventually.of_forall fun n => (h n).1.orth)
  · exact tendsto_nhds_unique_of_eventuallyEq (hv.mul (tpose_limit hv))
      tendsto_const_nhds (Eventually.of_forall fun n => (h n).1.inv)
  · exact tendsto_nhds_unique_of_eventuallyEq (hv.mul_const _) (hv.const_mul _)
      (Eventually.of_forall fun n => (h n).2.2.eq)
  intro a L hb
  have he := embed_limit hb hv
  have hg (n) := (h n).1.lift hb
  exact ⟨local_limit he (fun n => (hg n).loc),
    CloseLocal.limit he (fun n => (hg n).close hk (h n).2.1),
    CloseLocal.limit (tpose_limit he) (fun n => (hg n).transpose.close hk (h n).2.1)⟩

theorem strong_box (hm : 0 < m) (hl : 64 ≤ lam) (hc : coupling J Δ ≤ exp (-64*lam))
    (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (ht : ∀ i, Thin (μ i) 2) :
    ∃ F : Set (Fields m), MeasurableSet F ∧ exp (-exp (-lam/8)*m) ≤ (Measure.pi μ).real F ∧
      ∀ x ∈ F, ∃ U : Op m, BoxRotation (28*lam) (boxH J Δ x) U := by
  obtain ⟨F,hF,hp,hx⟩ := frequent_stages hm hl hc μ ht
  refine ⟨F,hF,hp,fun x he => ?_⟩
  obtain ⟨V,C,d,hv,hd⟩ := hx x he
  obtain ⟨U,_,φ,hφ,hu⟩ := operator_subseq (fun n => (norm_orthogonal (hv n).1.orth).le)
  exact ⟨U,travel_limit (C := C ∘ φ) (d := d ∘ φ) (by linarith)
    hu (fun n => hv (φ n)) (hd.comp hφ.tendsto_atTop)⟩

end XXZ
