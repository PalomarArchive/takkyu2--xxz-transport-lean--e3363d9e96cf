module

public import XXZ.Einstein

public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

/-- Establishes the finite-volume boundary-current and polarization identities
together with the centered variational Lorentz upper bound for every real
spin-energy combination `(u, v)` and every trial polarization `P`. -/
theorem finite_response (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (β u v : ℝ)
    (P : Op L) (y : ℝ) (hy : 0 < y) :
    current (H L J Δ h) (density L J Δ h u v) L = 0 ∧
    total (H L J Δ h) (density L J Δ h u v) =
      -liouv (H L J Δ h) (∑ x ∈ range L, (x : ℝ) • density L J Δ h u v x) ∧
    F (spectrum J Δ h β u v L) y ≤
      (variance (energies L J Δ h) β (basis L J Δ h)
        (total (H L J Δ h) (density L J Δ h u v) - liouv (H L J Δ h) P) +
        y^2 * variance (energies L J Δ h) β (basis L J Δ h) P) / L := by
  have he := current_end (L := L) J Δ h u v
  exact ⟨he, polarization _ _ he, variational J Δ h β u v P hy⟩

open scoped Matrix.Norms.L2Operator in
/-- Proves a temperature- and volume-uniform thermal variance bound for any sum
of local block operators (each supported on its block plus at most one adjacent
site on each side). -/
theorem thermal_variance (J Δ W B : ℝ) (hw : 0 ≤ W) (hb : 0 ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ h : ℕ → ℝ, (∀ x, |h x| ≤ W) →
    ∀ β ∈ Set.Icc (0:ℝ) B, ∀ L m : ℕ, 0 < m → ∀ n : ℕ, ∀ A : ℕ → Op L,
    (∀ i ∈ range n,
      let S := {x : ℕ | i*m ≤ x+1 ∧ x ≤ i*m+m}
      (∀ s t, A i s t ≠ 0 → ∀ x : Fin L, x.val ∉ S → s x = t x) ∧
      (∀ z : Config L, (∀ x : Fin L, x.val ∈ S → z x = false) →
        ∀ s t : Config L, A i (fun x => z x ^^ s x) (fun x => z x ^^ t x) = A i s t)) →
    variance (energies L J Δ h) β (basis L J Δ h) (∑ i ∈ range n, A i) ≤
      D * ∑ i ∈ range n, ‖A i‖^2 := by
  obtain ⟨D,hD,he⟩ := thermal_control J Δ hw B hb
  refine ⟨D,hD,?_⟩
  intro h hh β hβ L m hm n A hA
  apply he h hh β hβ L m hm n A
  intro i hi
  exact ⟨(hA i hi).1,(hA i hi).2⟩

/-- Constructs one deterministic limiting family on a single probability-one
disorder event, simultaneously for all finite `β ≥ 0`, all `(u, v)`, and all
real bilateral exponential moments. -/
theorem thermodynamic_limit (J Δ W : ℝ) (hw : 0 < W) :
    ∃ N : ℝ → ℝ → ℝ → Measure ℝ,
      ∀ᵐ h ∂disorder W, ∀ β : ℝ, 0 ≤ β → ∀ u v : ℝ,
      WeakLimit (spectrum J Δ h β u v) (N β u v) ∧
      WeakLimit (fun L => optical β (spectrum J Δ h β u v L)) (optical β (N β u v)) ∧
      (∀ t : ℝ, Integrable (fun x => Real.exp (t*x)) (N β u v)) ∧
      ∀ t : ℝ, Tendsto (fun L => ProbabilityTheory.mgf id (spectrum J Δ h β u v L) t) atTop
        (𝓝 (ProbabilityTheory.mgf id (N β u v) t)) := by
  exact common_data J Δ hw

/-- Proves that with the thermodynamic limit taken first, both the symmetrized
and optical measures have zero Drude atom, vanishing central band average, and
zero Abel DC limit, with low-frequency constants uniform on each bounded
inverse-temperature interval `[0, B]` and over all unit directions `(u, v)`. -/
theorem transport_vanishes (J Δ W : ℝ) (hj : J*Δ ≠ 0)
    (hw : coupling J Δ * Real.exp 4096 ≤ W) :
    199/100 < exponent (cost J Δ W) (decay J Δ W) ∧
    ∃ N : Family, Bulk J Δ W N ∧
      ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ β ∈ Set.Icc (0:ℝ) B, ∀ u v : ℝ, u^2+v^2 = 1 →
        (∀ y ∈ Set.Ioc (0:ℝ) (1/2),
          let bound := C * rate (cost J Δ W) (decay J Δ W) y
          F (N β u v) y ≤ bound ∧ F (optical β (N β u v)) y ≤ bound ∧
          (optical β (N β u v)).real (Set.Icc (-y) y) ≤ 2*bound) ∧
        Insulating (N β u v) ∧ Insulating (optical β (N β u v)) := by
  obtain ⟨N,hN,hupper⟩ := transport_upper hj hw
  refine ⟨strong_exponent hj hw,N,hN,fun B hB => ?_⟩
  obtain ⟨C,hC,hb⟩ := hupper B hB
  let _ := disorder_probability (strong_parameters hj hw).2.1
  obtain ⟨ω,hω⟩ := hN.exists
  refine ⟨C,hC,fun β hβ u v huv => ?_⟩
  obtain ⟨hf,hi,ho⟩ := hb β hβ u v huv
  let _ := (hω β hβ.1 u v).1.1
  let _ := (hω β hβ.1 u v).2.1
  refine ⟨fun y hy => ?_,hi,ho⟩
  have hg := (F_mono (optical_le β (N β u v)) hy.1).trans (hf y hy)
  exact ⟨hf y hy,hg,(band_bound _ hy.1).trans (mul_le_mul_of_nonneg_left hg (by norm_num))⟩

/-- Establishes vanishing bulk transport together with positive-frequency
absorption on open intervals for the exact same limiting optical measure, with
frequencies in the lower bound measured in units of `W`. -/
theorem transport : Transport := by
  exact Band.full_transport

/-- Identifies the time-integrated Hermitian current fluctuation in every finite
chain with the spectral integral of `timeKernel T` against `spectrum`. -/
theorem integrated_response (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (β u v T : ℝ) :
    accumulated L J Δ h β u v T = spread (spectrum J Δ h β u v L) T := by
  exact Band.integrated_spectrum L J Δ h β u v T

/-- Unified strong-disorder theorem on a single probability-one disorder event:
establishes `0 < W`, `IsProbabilityMeasure (disorder W)`, `199 / 100 < exponent`,
simultaneous convergence of spectral, optical, rescaled, fixed-time integrated,
and exponential-moment observables, vanishing Drude, band, Abel, and Einstein
limits, and a temperature-uniform two-sided absorption lower bound and full
support on `[-z, z]` with independent window centers and half-widths. -/
theorem transport_bounds (J Δ W : ℝ) (hj : J*Δ ≠ 0)
    (hw : coupling J Δ * Real.exp 4096 ≤ W) :
    0 < W ∧ IsProbabilityMeasure (disorder W) ∧
    199/100 < exponent (cost J Δ W) (decay J Δ W) ∧
    ∃ N : Family, Bulk J Δ W N ∧ Upper J Δ W N ∧ Lower J Δ W N ∧
      (∀ᵐ h ∂disorder W, ∀ β : ℝ, 0 ≤ β → ∀ u v : ℝ,
        WeakLimit (spectrum J Δ h β u v) (N β u v) ∧
        WeakLimit (fun L => optical β (spectrum J Δ h β u v L)) (optical β (N β u v)) ∧
        WeakLimit (fun L => (optical β (spectrum J Δ h β (u/W) (v/W^2) L)).map
          (fun e => e/W)) (scaled N W β u v) ∧
        (∀ T : ℝ, Tendsto (fun L => accumulated L J Δ h β u v T) atTop
          (𝓝 (spread (N β u v) T)) ∧
          Tendsto (fun L => spread (optical β (spectrum J Δ h β u v L)) T) atTop
            (𝓝 (spread (optical β (N β u v)) T))) ∧
        (∀ t : ℝ, Integrable (fun x => Real.exp (t*x)) (N β u v)) ∧
        ∀ t : ℝ, Tendsto (fun L => ProbabilityTheory.mgf id (spectrum J Δ h β u v L) t) atTop
          (𝓝 (ProbabilityTheory.mgf id (N β u v) t))) ∧
      (∀ β : ℝ, 0 ≤ β → ∀ u v : ℝ, u^2+v^2 = 1 →
        let μ := N β u v
        (∀ T : ℝ, 0 < T →
          spread (optical β μ) T ≤ spread μ T ∧ spread μ T ≤ 5*T^2 * F μ T⁻¹) ∧
        Tendsto (fun T => spread μ T / T) atTop (𝓝 0) ∧
        Tendsto (fun T => spread (optical β μ) T / T) atTop (𝓝 0)) ∧
      ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ ∀ B : ℝ, 0 ≤ B → ∃ c : ℝ, 0 < c ∧
        ∀ β ∈ Set.Icc (0:ℝ) B, ∀ u v : ℝ, u^2+v^2 = 1 →
          Insulating (scaled N W β u v) ∧ Set.Icc (-z) z ⊆ (scaled N W β u v).support ∧
          ∀ x ∈ Set.Icc (-z) z, ∀ w ∈ Set.Ioc (0:ℝ) z,
            c * w ^ (1 + (65/2)/Real.log (W / coupling J Δ)) * (x^2+w^2) ≤
              (scaled N W β u v).real (Set.Ioo (x-w) (x+w)) := by
  have hp := (strong_parameters hj hw).2.1
  let _ := disorder_probability hp
  obtain ⟨N,hN⟩ := common_data J Δ hp
  have hb : Bulk J Δ W N := by
    filter_upwards [hN] with h hh β hβ u v
    exact ⟨(hh β hβ u v).1,(hh β hβ u v).2.1⟩
  have hu := upper_of_diagonalization hj hw (strong_diagonalization hj hw) hb
  refine ⟨hp,disorder_probability hp,strong_exponent hj hw,N,hb,hu,
    Band.matched_pair hj hw hb,?_,?_,Band.interval_absorption hj hw hb⟩
  · filter_upwards [hN,scaled_limit hb] with h hh hs β hβ u v
    obtain ⟨a,b,c,d⟩ := hh β hβ u v
    refine ⟨a,b,hs β hβ u v,fun T => ⟨?_,Band.fixed_time_limit b T⟩,c,d⟩
    exact (Band.fixed_time_limit a T).congr (fun L => (integrated_response L J Δ h β u v T).symm)
  intro β hβ u v huv
  obtain ⟨h,hh⟩ := hb.exists
  let _ := (hh β hβ u v).1.1
  obtain ⟨C,hC,hf⟩ := hu β hβ
  obtain ⟨_,hi,ho⟩ := hf β ⟨hβ,le_rfl⟩ u v huv
  exact Band.integrated_upper _ β hi ho

end XXZ
