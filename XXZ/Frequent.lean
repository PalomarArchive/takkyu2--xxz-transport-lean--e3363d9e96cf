module

public import XXZ.FiniteStages

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped ENNReal Matrix.Norms.L2Operator
open Real

/-- Selects a common good event from infinitely many successful approximations;
neither independence of the events nor monotonicity of the tests is required. -/
theorem frequent_events {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {c : ℝ} (E : ℕ → Set α) (hmeas : ∀ n, MeasurableSet (E n))
    (hp : ∀ n, c ≤ μ.real (E n)) :
    ∃ F : Set α, MeasurableSet F ∧ c ≤ μ.real F ∧
      ∀ x ∈ F, ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ n, x ∈ E (φ n) := by
  let S (n : ℕ) := ⋃ j ≥ n, E j
  have hs (n : ℕ) : MeasurableSet (S n) :=
    MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ => hmeas j))
  have ha : Antitone S := by
    intro n k h x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hj,he⟩ := Set.mem_iUnion.mp hj
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨h.trans hj,he⟩⟩
  refine ⟨⋂ n, S n,MeasurableSet.iInter hs,?_,?_⟩
  · have ht := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hs n).nullMeasurableSet)
      ha ⟨0,measure_ne_top _ _⟩
    apply ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht)
    refine Eventually.of_forall fun n => (hp n).trans (measureReal_mono ?_)
    exact Set.subset_iUnion_of_subset n (Set.subset_iUnion_of_subset (le_refl n) (Set.Subset.rfl))
  intro x hx
  have hj (n : ℕ) : ∃ j ≥ n, x ∈ E j := by
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx n)
    obtain ⟨h₁,h₂⟩ := Set.mem_iUnion.mp hj
    exact ⟨j,h₁,h₂⟩
  choose φ hφ hE using hj
  exact ⟨φ,tendsto_atTop_mono hφ tendsto_id,hE⟩

variable {m : ℕ} {J Δ lam : ℝ}

theorem frequent_stages (hm : 0 < m) (hl : 64 ≤ lam) (hc : coupling J Δ ≤ exp (-64*lam))
    (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (ht : ∀ i, Thin (μ i) 2) :
    ∃ F : Set (Fields m), MeasurableSet F ∧ exp (-exp (-lam/8)*m) ≤ (Measure.pi μ).real F ∧
      ∀ x ∈ F, ∃ U : ℕ → Op m, ∃ C : ℕ → ℝ, ∃ d : ℕ → Config m → ℝ,
        (∀ n, Travel 0 m (28*lam) (C n) (U n) ∧ C n ≤ 1/8 ∧ Commute (U n) (mag m)) ∧
        Tendsto (fun n => ‖rotate (U n) (boxH J Δ x) - diagonal (d n)‖) atTop (𝓝 0) := by
  choose O hO using fun i : ℕ => almost_diagonal hm hl hc (by positivity : (0:ℝ) < (1/2)^i)
  obtain ⟨F,hF,hp,hx⟩ := frequent_events (Measure.pi μ) (fun i => (O i).good lam)
    (fun n => (O n).good_measurable) (fun n => (O n).good_cost μ ht hl)
  refine ⟨F,hF,hp,fun x hx' => ?_⟩
  obtain ⟨φ,hφ,hE⟩ := hx x hx'
  choose U C hu hm hc hd using fun n => hO (φ n) x (hE n)
  choose d hd using hd
  refine ⟨U,C,d,fun n => ⟨hu n,hm n,hc n⟩,?_⟩
  exact squeeze_zero (fun _ => norm_nonneg _) hd
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).comp hφ)

end XXZ
