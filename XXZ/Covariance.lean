module

public import XXZ.Pinching

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (E : ι → ℝ) (β : ℝ) (U A B : Matrix ι ι ℝ)

def covariance :=
  (mean E β U (A * Bᵀ) + mean E β U (Aᵀ * B))/2 - mean E β U A * mean E β U B

omit [DecidableEq ι] in
theorem mean_add : mean E β U (A+B) = mean E β U A + mean E β U B := by
  simp only [mean, rotate_add, Matrix.add_apply, mul_add, sum_add_distrib]

omit [DecidableEq ι] in
theorem mean_sum {α : Type} (s : Finset α) (f : α → Matrix ι ι ℝ) :
    mean E β U (∑ i ∈ s, f i) = ∑ i ∈ s, mean E β U (f i) := by
  simp only [mean, rotate_sum, Matrix.sum_apply, Finset.mul_sum]
  exact sum_comm

omit [DecidableEq ι] in
theorem mean_smul (c : ℝ) : mean E β U (c • A) = c * mean E β U A := by
  simp only [mean, rotate_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

omit [DecidableEq ι] in
theorem rotate_tpose : rotate U Aᵀ = (rotate U A)ᵀ := by
  simp [rotate, transpose_mul, mul_assoc]

omit [DecidableEq ι] in
theorem mean_tpose : mean E β U Aᵀ = mean E β U A := by
  simp [mean, rotate_tpose]

omit [DecidableEq ι] in
theorem covariance_sum {α γ : Type} (s : Finset α) (t : Finset γ)
    (f : α → Matrix ι ι ℝ) (g : γ → Matrix ι ι ℝ) :
    covariance E β U (∑ i ∈ s, f i) (∑ j ∈ t, g j) =
      ∑ i ∈ s, ∑ j ∈ t, covariance E β U (f i) (g j) := by
  simp only [covariance, transpose_sum, Finset.sum_mul, mean_sum]
  simp only [Finset.mul_sum, mean_sum, sum_sub_distrib, sum_add_distrib, ← Finset.sum_div]

omit [DecidableEq ι] in
theorem covariance_sym : covariance E β U A B = covariance E β U B A := by
  have hc (X Y : Matrix ι ι ℝ) : mean E β U (X * Yᵀ) = mean E β U (Y * Xᵀ) := by
    rw [← mean_tpose, transpose_mul, transpose_transpose]
  have hd : mean E β U (Aᵀ * B) = mean E β U (Bᵀ * A) := by
    rw [← mean_tpose, transpose_mul, transpose_transpose]
  unfold covariance
  rw [hc A B, hd, mul_comm (mean E β U A)]

theorem mean_le [Nonempty ι] (hu : Uᵀ * U = 1) :
    |mean E β U A| ≤ ‖A‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans (b := ∑ i, gibbs E β i * ‖A‖)
  · apply sum_le_sum
    intro i _
    rw [abs_mul, abs_of_pos (gibbs_pos _ _ _)]
    exact mul_le_mul_of_nonneg_left ((entry_le _ _ _).trans (norm_rotate_le hu _))
      (gibbs_pos _ _ _).le
  · rw [← Finset.sum_mul, gibbs_sum, one_mul]

theorem covariance_le [Nonempty ι] (hu : Uᵀ * U = 1) :
    |covariance E β U A B| ≤ 2 * ‖A‖ * ‖B‖ := by
  have hh₁ := (mean_le E β U (A * Bᵀ) hu).trans (norm_mul_le _ _)
  have hh₂ := (mean_le E β U (Aᵀ * B) hu).trans (norm_mul_le _ _)
  rw [norm_tpose] at hh₁ hh₂
  unfold covariance
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul]
  have hm := mul_le_mul (mean_le E β U A hu) (mean_le E β U B hu) (abs_nonneg _) (norm_nonneg A)
  linarith [abs_add_le (mean E β U (A*Bᵀ)) (mean E β U (Aᵀ*B))]

theorem square_trace (hu : U * Uᵀ = 1) :
    ∑ i, ∑ j, (gibbs E β i + gibbs E β j)/2 * rotate U A i j ^ 2 =
    (mean E β U (A * Aᵀ) + mean E β U (Aᵀ * A))/2 := by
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

theorem variance_eq [Nonempty ι] (hu : U * Uᵀ = 1) :
    variance E β U A = covariance E β U A A := by
  let m := mean E β U A
  have h₀ (i j : ι) :
      (gibbs E β i + gibbs E β j) / 2 * (rotate U A i j - if i = j then m else 0)^2 =
      (gibbs E β i + gibbs E β j) / 2 * (rotate U A i j)^2 +
      if i = j then gibbs E β i * m^2 - 2*m*(gibbs E β i * rotate U A i i) else 0 := by
    by_cases e : i = j <;> simp [e]
    ring
  unfold variance covariance
  simp only [← show m = mean E β U A from rfl, h₀, sum_add_distrib,
    sum_ite_eq, mem_univ, ite_true, square_trace E β U A hu, sum_sub_distrib,
    ← Finset.sum_mul, gibbs_sum, ← Finset.mul_sum]
  change _ + (1*m^2 - 2*m*m) = _
  ring

theorem variance_sub :
    variance E β U (A-B) ≤ 2 * variance E β U A + 2 * variance E β U B := by
  unfold variance
  simp only [rotate_sub, mean_sub, Matrix.sub_apply, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [mul_left_comm, mul_left_comm 2, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by
    have := gibbs_pos E β i
    have := gibbs_pos E β j
    positivity)
  split_ifs <;> nlinarith [sq_nonneg ((rotate U A i j - mean E β U A) +
    (rotate U B i j - mean E β U B)),sq_nonneg (rotate U A i j + rotate U B i j)]

theorem mean_zero_beta (hu : U * Uᵀ = 1) :
    mean E 0 U A = (Fintype.card ι : ℝ)⁻¹ * trace A := by
  simp only [mean, gibbs_zero, ← Finset.mul_sum]
  have e : trace (rotate U A) = trace A := by
    rw [rotate, Matrix.trace_mul_comm, ← mul_assoc, hu, one_mul]
  rw [← e]
  rfl

end

variable {L : ℕ} {S T : Set ℕ} {A B U : Op L}

theorem Local.mean_mul (hA : Local S A) (hB : Local T B) (ht : Disjoint S T)
    (E : Config L → ℝ) (hu : U * Uᵀ = 1) :
    mean E 0 U (A*B) = mean E 0 U A * mean E 0 U B := by
  simp only [mean_zero_beta E U _ hu]
  have hd : 0 < (Fintype.card (Config L):ℝ) := by positivity
  field_simp
  exact hA.trace_mul hB ht

theorem Local.covariance_zero (hA : Local S A) (hB : Local T B) (ht : Disjoint S T)
    (E : Config L → ℝ) (hu : U * Uᵀ = 1) :
    covariance E 0 U A B = 0 := by
  rw [covariance, hA.mean_mul hB.transpose ht E hu, hA.transpose.mean_mul hB ht E hu,
    mean_tpose, mean_tpose]
  ring

end XXZ
