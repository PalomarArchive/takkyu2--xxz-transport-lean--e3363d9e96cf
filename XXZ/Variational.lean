module

public import XXZ.Continuity

public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Thermal

variable (E : ι → ℝ) (β : ℝ)

omit [DecidableEq ι] in
theorem partition_pos [Nonempty ι] : 0 < ∑ j, Real.exp (-β * E j) :=
  sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

omit [DecidableEq ι] in
theorem gibbs_pos (i : ι) : 0 < gibbs E β i := by
  let : Nonempty ι := ⟨i⟩
  exact div_pos (Real.exp_pos _) (partition_pos E β)

omit [DecidableEq ι] in
theorem gibbs_sum [Nonempty ι] : ∑ i, gibbs E β i = 1 := by
  unfold gibbs
  rw [← Finset.sum_div, div_self (partition_pos E β).ne']

omit [DecidableEq ι] in
theorem gibbs_zero (i : ι) : gibbs E 0 i = (Fintype.card ι : ℝ)⁻¹ := by
  simp [gibbs]

variable (U A B : Matrix ι ι ℝ)

omit [DecidableEq ι] in
theorem lines_integral (L : ℕ) (f : ℝ → ℝ) :
    (∫ e, f e ∂lines L E β U A) =
    (∑ i, ∑ j, (gibbs E β i + gibbs E β j) / 2 *
      ((rotate U A i j)^2 * f (E i - E j))) / L := by
  have hi (r x : ℝ) : Integrable f (ENNReal.ofReal r • Measure.dirac x) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [lines, integral_finsetSum_measure
    (fun _ _ => integrable_finsetSum_measure.mpr fun _ _ => hi _ _), Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum_measure (fun _ _ => hi _ _), Finset.sum_div]
  apply sum_congr rfl
  intro j _
  have hi' := gibbs_pos E β i
  have hj' := gibbs_pos E β j
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  ring

omit [DecidableEq ι] in
theorem lines_finite (L : ℕ) : IsFiniteMeasure (lines L E β U A) := by
  constructor
  simp only [lines, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  exact ENNReal.sum_lt_top.mpr fun i _ => ENNReal.sum_lt_top.mpr fun j _ =>
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

omit [DecidableEq ι] in
theorem rotate_sub : rotate U (A - B) = rotate U A - rotate U B := by
  simp only [rotate, mul_sub, sub_mul]

omit [DecidableEq ι] in
theorem mean_sub : mean E β U (A - B) = mean E β U A - mean E β U B := by
  simp [mean, rotate_sub, mul_sub, sum_sub_distrib]

theorem variance_nonneg : 0 ≤ variance E β U B := by
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  exact mul_nonneg (div_nonneg (add_nonneg (gibbs_pos E β i).le (gibbs_pos E β j).le)
    (by norm_num)) (sq_nonneg _)

end Thermal

variable {L : ℕ} (J Δ : ℝ) (h : ℕ → ℝ) (β u v : ℝ)

theorem basis_left : (basis L J Δ h)ᵀ * basis L J Δ h = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (H_hermitian L J Δ h).eigenvectorUnitary.property.1

theorem basis_right : basis L J Δ h * (basis L J Δ h)ᵀ = 1 := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (H_hermitian L J Δ h).eigenvectorUnitary.property.2

theorem spectral :
    H L J Δ h = basis L J Δ h * diagonal (energies L J Δ h) * (basis L J Δ h)ᵀ := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (H_hermitian L J Δ h).spectral_theorem

theorem rotate_liouv (P : Op L) (i j : Config L) :
    rotate (basis L J Δ h) (liouv (H L J Δ h) P) i j =
    (energies L J Δ h i - energies L J Δ h j) * rotate (basis L J Δ h) P i j := by
  have left : (basis L J Δ h)ᵀ * H L J Δ h =
      diagonal (energies L J Δ h) * (basis L J Δ h)ᵀ := by
    rw [spectral, ← Matrix.mul_assoc, ← Matrix.mul_assoc, basis_left, one_mul]
  have right : H L J Δ h * basis L J Δ h =
      basis L J Δ h * diagonal (energies L J Δ h) := by
    rw [spectral, Matrix.mul_assoc, basis_left, mul_one]
  have a : rotate (basis L J Δ h) (H L J Δ h * P) =
      diagonal (energies L J Δ h) * rotate (basis L J Δ h) P := by
    rw [rotate, ← Matrix.mul_assoc _ (H L J Δ h), left, rotate]
    simp only [Matrix.mul_assoc]
  have b : rotate (basis L J Δ h) (P * H L J Δ h) =
      rotate (basis L J Δ h) P * diagonal (energies L J Δ h) := by
    simp only [rotate, Matrix.mul_assoc, right]
  rw [liouv, rotate_sub, Matrix.sub_apply, a, b, diagonal_mul, mul_diagonal]
  ring

theorem mean_liouv (P : Op L) :
    mean (energies L J Δ h) β (basis L J Δ h) (liouv (H L J Δ h) P) = 0 := by
  simp [mean, rotate_liouv]

theorem total_liouv (A : Op L) (q : ℕ → Op L) :
    total A q = liouv A (∑ x ∈ range L, ∑ z ∈ range (x+1), q z) := by
  simp only [total, current, liouv_sum]

theorem equilibrium (q : ℕ → Op L) :
    mean (energies L J Δ h) β (basis L J Δ h) (total (H L J Δ h) q) = 0 := by
  rw [total_liouv, mean_liouv]

theorem scalar_price {y : ℝ} (hy : 0 < y) (e z w : ℝ) :
    z^2 * lorentz y e ≤ (z - e * w)^2 + y^2 * w^2 := by
  rw [lorentz, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < e^2 + y^2)]
  have := sq_nonneg ((e^2+y^2)*w - e*z)
  linarith only [this]

/-- Finite-box variational Lorentz inequality with both variances centered; in
this real representation the trial polarization `P` need not be symmetric. -/
theorem variational (P : Op L) {y : ℝ} (hy : 0 < y) :
    F (spectrum J Δ h β u v L) y ≤
    (variance (energies L J Δ h) β (basis L J Δ h)
      (total (H L J Δ h) (density L J Δ h u v) - liouv (H L J Δ h) P) +
      y^2 * variance (energies L J Δ h) β (basis L J Δ h) P) / L := by
  rw [F, spectrum, lines_integral]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [variance, variance, mean_sub, equilibrium, mean_liouv, sub_zero,
    Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [rotate_sub, Matrix.sub_apply, rotate_liouv, mul_left_comm (y^2), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg
    (add_nonneg (gibbs_pos _ _ _).le (gibbs_pos _ _ _).le) (by norm_num))
  by_cases e : i = j
  · subst j
    simp only [ite_true, sub_self, zero_mul, sub_zero]
    simp [lorentz, hy.ne', sq_nonneg, mul_nonneg]
  · simp only [e, ite_false, sub_zero]
    exact scalar_price hy _ _ _

theorem trial_bound (B : ℕ → Op L) (age : ℕ → ℝ) {y : ℝ} (hy : 0 < y) :
    F (spectrum J Δ h β u v L) y ≤
    (variance (energies L J Δ h) β (basis L J Δ h)
      (remainder (H L J Δ h) (density L J Δ h u v) B age) +
      y^2 * variance (energies L J Δ h) β (basis L J Δ h)
        (trial (density L J Δ h u v) B age)) / L := by
  have p := variational J Δ h β u v (trial (density L J Δ h u v) B age) hy
  rw [redistribute _ _ B age (current_end J Δ h u v), add_sub_cancel_left] at p
  exact p

end XXZ
