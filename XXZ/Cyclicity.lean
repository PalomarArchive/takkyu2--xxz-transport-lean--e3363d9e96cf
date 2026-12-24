module

public import XXZ.Resonances

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real

namespace Band

variable {L : ℕ} {h : ℕ → ℝ} {J Δ β r : ℝ} {A B : Op L}

theorem exp_diff (a b : ℝ) : |exp a - exp b| ≤ |a-b| * (exp a + exp b) := by
  have aux (x y : ℝ) : exp x - exp y ≤ |x-y| * (exp x + exp y) := by
    have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (y-x)) (exp_pos x).le
    rw [← exp_add,sub_add_cancel] at h₁
    linarith only [h₁,mul_le_mul_of_nonneg_right (le_abs_self (x-y)) (exp_pos x).le,
      mul_nonneg (abs_nonneg (x-y)) (exp_pos y).le]
  rw [abs_le]
  refine ⟨neg_le.mpr ?_,aux _ _⟩
  rw [neg_sub,abs_sub_comm,add_comm]
  exact aux _ _

theorem detailed (E : Config L → ℝ) (hβ : 0 ≤ β) (r : ℝ) (i j : Config L) :
    |gibbs E β i - exp (-β*r)*gibbs E β j| ≤
      β * |E i-E j-r| * ((1 + exp (-β*r)) * (gibbs E β i + gibbs E β j)) := by
  have h₀ : |gibbs E β i - exp (-β*r)*gibbs E β j| ≤
      β * |E i-E j-r| * (gibbs E β i + exp (-β*r)*gibbs E β j) := by
    unfold gibbs
    rw [← mul_div_assoc,← sub_div,← add_div,abs_div,
      abs_of_pos (partition_pos _ _),← mul_div_assoc,← exp_add]
    apply div_le_div_of_nonneg_right _ (partition_pos _ _).le
    have e := exp_diff (-β*E i) (-β*r+-β*E j)
    rw [show -β*E i-(-β*r+-β*E j) = -β*(E i-E j-r) by ring,abs_mul,abs_neg,
      abs_of_nonneg hβ] at e
    exact e
  apply h₀.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [(gibbs_pos E β j).le,mul_nonneg (exp_pos (-β*r)).le (gibbs_pos E β i).le]

theorem square_mean (E : Config L → ℝ) (β : ℝ) (U A : Op L)
    (hu : Uᵀ * U = 1) (hv : U * Uᵀ = 1) :
    ∑ i, ∑ j, (gibbs E β i + gibbs E β j)/2 * rotate U A i j ^ 2 ≤ ‖A‖^2 := by
  rw [square_trace _ _ _ _ hv]
  have h₁ := (le_abs_self _).trans ((mean_le E β U (A*Aᵀ) hu).trans (norm_mul_le _ _))
  have h₂ := (le_abs_self _).trans ((mean_le E β U (Aᵀ*A) hu).trans (norm_mul_le _ _))
  rw [norm_tpose] at h₁ h₂
  linarith

theorem cauchy_schwarz (E : Config L → ℝ) (β : ℝ) (U A B : Op L)
    (hu : Uᵀ * U = 1) (hv : U * Uᵀ = 1) :
    ∑ i, ∑ j, (gibbs E β i + gibbs E β j) * |rotate U A i j| * |rotate U B i j| ≤
      2 * ‖A‖ * ‖B‖ := by
  by_cases ha : A = 0
  · simp [ha,rotate]
  by_cases hb : B = 0
  · simp [hb,rotate]
  have hp := norm_pos_iff.mpr ha
  have hq := norm_pos_iff.mpr hb
  apply le_of_mul_le_mul_left _ (mul_pos hp hq)
  rw [Finset.mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (square_mean E β U A hu hv) (sq_nonneg ‖B‖)
  have h₂ := mul_le_mul_of_nonneg_left (square_mean E β U B hu hv) (sq_nonneg ‖A‖)
  apply le_trans _ ((add_le_add h₁ h₂).trans_eq (by ring))
  simp only [Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have hq' := div_nonneg (add_nonneg (gibbs_pos E β i).le (gibbs_pos E β j).le)
    (by norm_num : (0:ℝ) ≤ 2)
  have he := mul_nonneg hq' (sq_nonneg (‖B‖*|rotate U A i j| - ‖A‖*|rotate U B i j|))
  rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs] at he
  linarith only [he]

abbrev avg (J Δ : ℝ) (h : ℕ → ℝ) (β : ℝ) (A : Op L) :=
  mean (energies L J Δ h) β (basis L J Δ h) A

abbrev cov (J Δ : ℝ) (h : ℕ → ℝ) (β : ℝ) (A B : Op L) :=
  covariance (energies L J Δ h) β (basis L J Δ h) A B

def defect (T : Op L) (r : ℝ) (A : Op L) := liouv T A - r • A

theorem move (J Δ : ℝ) (h : ℕ → ℝ) (hβ : 0 ≤ β) (r : ℝ) (A B : Op L) :
    |avg J Δ h β (A*B) - exp (-β*r) * avg J Δ h β (B*A)| ≤
    2*β*(1+exp (-β*r)) * ‖defect (H L J Δ h) r A‖ * ‖B‖ := by
  let E := energies L J Δ h
  let U := basis L J Δ h
  let R := defect (H L J Δ h) r A
  have hv : U * Uᵀ = 1 := basis_right _ _ _
  have he : avg J Δ h β (A*B) - exp (-β*r)*avg J Δ h β (B*A) =
      ∑ i, ∑ j, (gibbs E β i - exp (-β*r)*gibbs E β j)*rotate U A i j*rotate U B j i := by
    change mean E β U _ - exp _ * mean E β U _ = _
    simp only [mean,rotate_mul hv,Matrix.mul_apply,Finset.mul_sum]
    rw [sum_comm (f := fun i j => exp (-β*r) * (gibbs E β i *
      (rotate U B i j * rotate U A j i)))]
    simp only [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he]
  have hs := mul_le_mul_of_nonneg_left (cauchy_schwarz E β U R Bᵀ (basis_left _ _ _) hv)
    (by positivity : 0 ≤ β*(1+exp (-β*r)))
  rw [norm_tpose] at hs
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hs.trans_eq (by unfold R; ring)))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [Finset.mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  have h₁ : rotate U R i j = (E i-E j-r)*rotate U A i j := by
    unfold R U E defect
    rw [rotate_sub,rotate_smul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,rotate_liouv]
    ring
  rw [abs_mul,abs_mul,rotate_tpose,transpose_apply,h₁,abs_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (detailed E hβ r i j)
    (abs_nonneg _)) (abs_nonneg _)).trans_eq ?_
  ring

end Band

end XXZ
