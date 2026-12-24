module

public import XXZ.Distances

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open ProbabilityTheory

variable (J Δ : ℝ) {W : ℝ}

theorem one_spectrum (hw : 0 < W) (β u v : ℝ) :
    ∃ μ : Measure ℝ, 0 ≤ β → ∀ h, Representative J Δ W h →
      WeakLimit (spectrum J Δ h β u v) μ ∧
      (∀ t : ℝ, Integrable (fun x => Real.exp (t*x)) μ) ∧
      ∀ t : ℝ, Tendsto (fun L => mgf id (spectrum J Δ h β u v L) t) atTop (𝓝 (mgf id μ t)) := by
  by_cases hβ : 0 ≤ β
  case neg => exact ⟨0,fun h => (hβ h).elim⟩
  choose f hf using fun t => mgf_common J Δ u v t hw hβ
  have hi (h : ℕ → ℝ) (hh : Representative J Δ W h) :
      LaplaceLimit (spectrum J Δ h β u v) f :=
    ⟨fun L => lines_finite _ _ _ _ L, fun L _ => spectrum_integrable J Δ h β u v L _,
      fun t => hf t h hh⟩
  let _ := disorder_probability hw
  obtain ⟨h₀,hh₀⟩ := (representative_ae J Δ hw).exists
  obtain ⟨μ,hμ,hm,he⟩ := (hi h₀ hh₀).weak
  let _ := hμ.1
  refine ⟨μ,fun _ h hh => ?_⟩
  obtain ⟨ν,hν,hn,he'⟩ := (hi h hh).weak
  let _ := hν.1
  have e : ν = μ := laplace_unique hn (he'.trans he.symm)
  refine ⟨e ▸ hν,hm,?_⟩
  rw [he]
  exact fun t => hf t h hh

def CommonData (J Δ W : ℝ) (N : Family) : Prop :=
  ∀ᵐ h ∂disorder W, ∀ β : ℝ, 0 ≤ β → ∀ u v : ℝ,
    WeakLimit (spectrum J Δ h β u v) (N β u v) ∧
    WeakLimit (fun L => optical β (spectrum J Δ h β u v L)) (optical β (N β u v)) ∧
    (∀ t : ℝ, Integrable (fun x => Real.exp (t*x)) (N β u v)) ∧
    ∀ t : ℝ, Tendsto (fun L => mgf id (spectrum J Δ h β u v L) t) atTop
      (𝓝 (mgf id (N β u v) t))

theorem common_data (hw : 0 < W) : ∃ N : Family, CommonData J Δ W N := by
  choose N hN using one_spectrum J Δ hw
  refine ⟨N,?_⟩
  filter_upwards [representative_ae J Δ hw] with h hh β hβ u v
  obtain ⟨he,ha⟩ := hN β u v hβ h hh
  exact ⟨he,he.optical β,ha⟩

theorem bulk_exists (hw : 0 < W) : ∃ N : Family, Bulk J Δ W N := by
  obtain ⟨N,hN⟩ := common_data J Δ hw
  refine ⟨N,?_⟩
  filter_upwards [hN] with h hh β hβ u v
  exact ⟨(hh β hβ u v).1,(hh β hβ u v).2.1⟩

theorem transport_upper_of_blocks (hj : J*Δ ≠ 0)
    (hw : coupling J Δ * Real.exp 4096 ≤ W)
    (hg : Diagonalization J Δ W (cost J Δ W) (decay J Δ W)) :
    ∃ N : Family, Bulk J Δ W N ∧ Upper J Δ W N := by
  obtain ⟨N,hN⟩ := bulk_exists J Δ (strong_parameters hj hw).2.1
  exact ⟨N,hN,upper_of_diagonalization hj hw hg hN⟩

end XXZ
