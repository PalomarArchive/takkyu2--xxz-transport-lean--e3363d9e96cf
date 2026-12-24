module

public import XXZ.Evolution
public import XXZ.Laplace

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator
open ProbabilityTheory

variable {L : ℕ} (J Δ : ℝ) (h : ℕ → ℝ) (β u v t : ℝ)

theorem spectrum_integrable (L : ℕ) (f : ℝ → ℝ) : Integrable f (spectrum J Δ h β u v L) := by
  unfold spectrum lines
  exact integrable_finsetSum_measure.mpr fun i _ => integrable_finsetSum_measure.mpr fun j _ =>
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem heat_spectral :
    heat (H L J Δ h) t = basis L J Δ h *
      diagonal (fun i => Real.exp (t * energies L J Δ h i)) * (basis L J Δ h)ᵀ := by
  let U : (Op L)ˣ := ⟨basis L J Δ h,(basis L J Δ h)ᵀ,basis_right J Δ h,basis_left J Δ h⟩
  let E := energies L J Δ h
  have e : t • H L J Δ h = ↑U * diagonal (t • E) * ↑U⁻¹ := by
    rw [diagonal_smul, mul_smul_comm, smul_mul_assoc]
    exact congrArg (fun X : Op L => t • X) (spectral J Δ h)
  rw [heat, e, Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def]
  simp only [Pi.smul_apply, smul_eq_mul, Real.exp_eq_exp_ℝ]
  rfl

theorem rotate_heat :
    rotate (basis L J Δ h) (heat (H L J Δ h) t) =
      diagonal (fun i => Real.exp (t * energies L J Δ h i)) := by
  rw [heat_spectral,rotate,← mul_assoc,← mul_assoc,basis_left,one_mul,mul_assoc,
    basis_left,mul_one]

theorem rotate_evolve (A : Op L) (i j : Config L) :
    rotate (basis L J Δ h) (evolve (H L J Δ h) A t) i j =
      Real.exp (t * (energies L J Δ h i - energies L J Δ h j)) *
      rotate (basis L J Δ h) A i j := by
  have he : heat (-H L J Δ h) t = heat (H L J Δ h) (-t) := by
    rw [heat,heat,neg_smul,smul_neg]
  simp only [evolve,he,rotate_mul (basis_right _ _ _),rotate_heat,diagonal_mul,mul_diagonal]
  rw [mul_sub, sub_eq_add_neg,Real.exp_add,neg_mul]
  ring

theorem mixed_trace (E : Config L → ℝ) (U A B : Op L) (hu : U * Uᵀ = 1)
    (hz : mean E β U B = 0) :
    covariance E β U A B =
      ∑ i, ∑ j, (gibbs E β i + gibbs E β j)/2 * (rotate U A i j * rotate U B i j) := by
  rw [covariance,hz,mul_zero,sub_zero]
  simp only [mean, rotate_mul hu, rotate_tpose, Matrix.mul_apply, transpose_apply,
    Finset.mul_sum, add_div, Finset.sum_div, add_mul, sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring

theorem mgf_covariance :
    mgf id (spectrum J Δ h β u v L) t =
      covariance (energies L J Δ h) β (basis L J Δ h)
        (evolve (H L J Δ h) (total (H L J Δ h) (density L J Δ h u v)) t)
        (total (H L J Δ h) (density L J Δ h u v)) / L := by
  rw [mgf,spectrum,lines_integral,mixed_trace _ _ _ _ _ (basis_right _ _ _) (equilibrium _ _ _ _ _)]
  congr 1
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [rotate_evolve,id_eq]
  ring

theorem cut_eq {k : ℕ} (hk : 0 < k) (hl : k ≤ L) :
    current (H L J Δ h) (density L J Δ h u v) k = cutCurrent L J Δ h u v k := by
  rcases hl.eq_or_lt with he|he
  · subst k
    simp [current_end, cutCurrent]
  exact current_eq J Δ h u v hk he

/-- Symmetrized Gibbs covariance between the imaginary-time evolved current at
cut `k` and the current at cut `l`. -/
def kernel (J Δ : ℝ) (h : ℕ → ℝ) (β u v t : ℝ) (L k l : ℕ) :=
  covariance (energies L J Δ h) β (basis L J Δ h)
    (evolve (H L J Δ h) (cutCurrent L J Δ h u v k) t)
    (cutCurrent L J Δ h u v l)

theorem total_cut :
    total (H L J Δ h) (density L J Δ h u v) =
      ∑ x ∈ range L, cutCurrent L J Δ h u v (x+1) :=
  sum_congr rfl fun _ hx => cut_eq J Δ h u v (Nat.succ_pos _) (mem_range.mp hx)

theorem mgf_pairs :
    mgf id (spectrum J Δ h β u v L) t =
      (∑ x ∈ range L, ∑ y ∈ range L, kernel J Δ h β u v t L (x+1) (y+1)) / L := by
  rw [mgf_covariance,total_cut]
  simp only [evolve,Finset.mul_sum,Finset.sum_mul,covariance_sum,kernel]

def samplePair (A B : Op L) := (1/2:ℝ) • (A * Bᵀ + Aᵀ * B)

theorem samplePair_le (A B : Op L) : ‖samplePair A B‖ ≤ ‖A‖ * ‖B‖ := by
  have he := sum_le_pair (norm_mul_le A Bᵀ) (norm_mul_le Aᵀ B)
  rw [norm_tpose, norm_tpose] at he
  rw [samplePair,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith

theorem Local.samplePair {A B : Op L} {S : Set ℕ} (ha : Local S A) (hb : Local S B) :
    Local S (XXZ.samplePair A B) :=
  ((ha.mul hb.transpose).add (ha.transpose.mul hb)).smul _

theorem kernel_mean {l : ℕ} (hl : 0 < l) (hl' : l ≤ L) (k : ℕ) :
    kernel J Δ h β u v t L k l =
      mean (energies L J Δ h) β (basis L J Δ h)
        (samplePair (evolve (H L J Δ h) (cutCurrent L J Δ h u v k) t)
          (cutCurrent L J Δ h u v l)) := by
  rw [kernel,covariance,← cut_eq J Δ h u v hl hl',current,mean_liouv,samplePair,mean_smul,mean_add]
  ring

end XXZ
