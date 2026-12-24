module

public import XXZ.TemperatureCosts

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band

variable {J Δ W β B C D m M : ℝ} {k : ℕ}

theorem noise_compare (J Δ : ℝ) (hw : 0 < W) (hb : β ∈ Set.Icc (0:ℝ) B) :
    noiseConst J Δ W β ≤ 8 * noiseConst J Δ W B := by
  have ht := loss_compare (maxFactor_one J Δ hw.le hb.1) (maxFactor_mono J Δ hw.le hb)
  have hg := coupling_nonneg J Δ
  have hd := maxDensity_pos J Δ hw
  have hf := (zero_le_one.trans (fee_one W hb.1))
  have hf' : fee W β ≤ 8 * fee W B := by linarith only [hf,fee_mono hw.le hb]
  unfold noiseConst
  dsimp only
  rw [← mul_assoc (8:ℝ)]
  apply mul_le_mul_of_nonneg_right _ hd.le
  linarith only [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*W + 2*(28*coupling J Δ)),
    mul_le_mul_of_nonneg_left hf' (by positivity : 0 ≤ W*coupling J Δ),hg]

theorem uniform_large (hs : Scales J Δ W) (hB : 0 ≤ B) (C D : ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ β ∈ Set.Icc (0:ℝ) B, ∀ k ≥ K, Large J Δ W β C D k := by
  obtain ⟨K,hK,hL⟩ := large_exists J Δ W B C D
  obtain ⟨k₀,h₀⟩ := eventually_atTop.1 (eventually_expense (8 * noiseConst J Δ W B * 32^2))
  refine ⟨max K k₀,hK.trans (le_max_left ..),?_⟩
  intro β hb k hk
  obtain ⟨ha,hb'⟩ := max_le_iff.mp hk
  have hl := hL k ha
  have hw := hs.positive.le
  have hf := fee_mono hw hb
  have ht := hs.hop_pos
  have hg := coupling_nonneg J Δ
  refine ⟨(div_le_div_of_nonneg_left (exp_pos _).le (coldFactor_pos J Δ hw hB)
      (coldFactor_anti J Δ hw hb)).trans hl.offset,hl.prob,?_,?_,hl.error,?_,hl.leakage⟩
  · apply le_trans _ hl.strength
    gcongr
  · apply le_trans _ hl.quiet
    gcongr
  apply le_trans _ (h₀ k hb')
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (noise_compare J Δ hs.positive hb)
    (by positivity)) (sq_nonneg _)

theorem uniform_km (hw : 0 < W) (hB : 0 ≤ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ β ∈ Set.Icc (0:ℝ) B,
      ∀ e ∈ Set.Icc (-2*W) (2*W), r ≤ km β e := by
  obtain ⟨r,hr,hk⟩ := km_floor (show 0 < 1+B*W by positivity) 1
  refine ⟨r,hr,fun β hb e he => ?_⟩
  have hl := mul_le_mul_of_nonneg_left he.1 hb.1
  have hu := mul_le_mul_of_nonneg_left he.2 hb.1
  have hx := mul_le_mul_of_nonneg_right hb.2 hw.le
  simpa only [km,one_mul] using hk (β*e) ⟨by linarith only [hl,hx],by linarith only [hu,hx]⟩

end Band

end XXZ
