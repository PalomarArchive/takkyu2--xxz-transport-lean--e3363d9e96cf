module

public import XXZ.Cyclicity

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator MatrixOrder
open Real
namespace Band

variable {L : ℕ} {J Δ W β r s ε R μ : ℝ} {h : ℕ → ℝ} {A B X Y : Op L} {S : Set ℕ}

theorem avg_abs (J Δ : ℝ) (h : ℕ → ℝ) (β : ℝ) (A : Op L) :
    |avg J Δ h β A| ≤ ‖A‖ := mean_le _ _ _ _ (basis_left _ _ _)

theorem avg_mono (J Δ : ℝ) (h : ℕ → ℝ) (β : ℝ) (ha : A ≤ B) :
    avg J Δ h β A ≤ avg J Δ h β B := by
  have he := sandwich_le ha (basis L J Δ h)ᵀ
  rw [transpose_transpose] at he
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (sub_nonneg.mp
    (Matrix.le_iff.mp he).diag_nonneg) (gibbs_pos _ _ _).le

theorem avg_contract (J Δ : ℝ) (h : ℕ → ℝ) (β : ℝ) (A : Op L) (hb : ‖B‖ ≤ 1) :
    avg J Δ h β (A*Bᵀ*(A*Bᵀ)ᵀ) ≤ avg J Δ h β (A*Aᵀ) := by
  have he := sandwich_le (mat_bound hb) A
  rw [one_pow,one_smul,mul_one] at he
  apply avg_mono
  simpa only [transpose_mul,transpose_transpose,mul_assoc] using he

theorem one_prod (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A*B‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg A) hb).trans ha)

theorem one_t (ha : ‖A‖ ≤ 1) : ‖Aᵀ‖ ≤ 1 := by rwa [norm_tpose]

/-- An approximate creation operator between the prepared background and
a negative-energy one-spin excitation. -/
structure Mode (J Δ : ℝ) (h : ℕ → ℝ) (β R μ ε r : ℝ) (S : Set ℕ) (A : Op L) : Prop where
  loc : Local S A
  small : ‖A‖ ≤ 1
  residual : ‖defect (H L J Δ h) r A‖ ≤ ε
  population : avg J Δ h β (Aᵀ*A) ≤ μ + ε
  lower : 1 ≤ exp (-β*r)
  upper : exp (-β*r) ≤ R
  price : 2*β*(1+exp (-β*r)) ≤ R

variable (ha : Mode J Δ h β R μ ε r S A) (hb : Mode J Δ h β R μ ε s S B)

include ha in
theorem Mode.paid (hβ : 0 ≤ β) (Y : Op L) :
    |avg J Δ h β (A*Y) - exp (-β*r) * avg J Δ h β (Y*A)| ≤ R*ε*‖Y‖ := by
  have := (norm_nonneg _).trans ha.residual
  have := ha.lower.trans ha.upper
  refine (move _ _ _ hβ r _ _).trans ?_
  have hd := ha.residual
  have hc := ha.price
  gcongr

include ha in
theorem Mode.occupied (hβ : 0 ≤ β) (he : ε ≤ μ) :
    avg J Δ h β (A*Aᵀ) ≤ 3*R*μ := by
  have hr := ha.lower.trans ha.upper
  have hε := (norm_nonneg _).trans ha.residual
  have h0 := hε.trans he
  have h₁ := (abs_le.mp (ha.paid hβ Aᵀ)).2.trans (mul_le_of_le_one_right
    (by have h₀ : 0 ≤ R := by linarith
        exact mul_nonneg h₀ hε) (one_t ha.small))
  have h₂ := (mul_le_mul_of_nonneg_left ha.population (exp_pos (-β*r)).le).trans
    (mul_le_mul_of_nonneg_right ha.upper (add_nonneg h0 hε))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left he (le_trans zero_le_one hr)]

include ha hb in
theorem transition_variance (hβ : 0 ≤ β) (he : ε ≤ μ) :
    variance (energies L J Δ h) β (basis L J Δ h) (A*Bᵀ) ≤ 3*R*μ := by
  have h₁ := (avg_contract J Δ h β A hb.small).trans (ha.occupied hβ he)
  have h₂ := (avg_contract J Δ h β B ha.small).trans (hb.occupied hβ he)
  rw [variance_eq _ _ _ _ (basis_right _ _ _),covariance]
  apply le_trans (sub_le_self _ (mul_self_nonneg _))
  rw [transpose_mul,transpose_transpose]
  simp only [avg,transpose_mul,transpose_transpose] at h₁ h₂
  linarith only [h₁,h₂]

theorem defect_pair (T A B : Op L) (ht : Tᵀ = T) (r s : ℝ) :
    defect T (r-s) (A*Bᵀ) = defect T r A * Bᵀ - A * (defect T s B)ᵀ := by
  simp only [defect,liouv,transpose_sub,transpose_smul,transpose_mul,ht,sub_mul,mul_sub,
    mul_assoc,sub_smul,smul_mul_assoc,mul_smul_comm]
  abel

include ha hb in
theorem transition_defect :
    ‖defect (H L J Δ h) (r-s) (A*Bᵀ)‖ ≤ 2*ε := by
  have ht : (H L J Δ h)ᵀ = H L J Δ h := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact H_hermitian _ _ _ _
  rw [defect_pair _ _ _ ht, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (one_t hb.small)).trans
      ha.residual)
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha.small).trans
    (by rw [norm_tpose]; exact hb.residual))

variable {d σ : ℝ}

include ha hb in
theorem paired (hβ : 0 ≤ β) (hY : |avg J Δ h β (Aᵀ*Y*B) - d| ≤ σ) :
    |avg J Δ h β (A*Bᵀ*Yᵀ) - exp (-β*r)*d| ≤ R*ε*‖Y‖ + R*σ := by
  have hr := le_trans zero_le_one (ha.lower.trans ha.upper)
  have hε := (norm_nonneg _).trans ha.residual
  have he : avg J Δ h β (Bᵀ * Yᵀ * A) = avg J Δ h β (Aᵀ*Y*B) := by
    rw [avg,← mean_tpose,transpose_mul,transpose_mul,transpose_transpose,
      transpose_transpose,mul_assoc]
  rw [mul_assoc]
  apply le_trans (abs_sub_le _ (exp (-β*r)*avg J Δ h β (Bᵀ*Yᵀ*A)) _)
  apply add_le_add
  · apply (ha.paid hβ _).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hr hε)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (one_t hb.small)).trans_eq
      (norm_tpose _))
  rw [he,← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul ha.upper hY (abs_nonneg _) hr

include ha hb in
theorem transition_mean (hβ : 0 ≤ β) (ho : ‖Aᵀ*B‖ ≤ ε) :
    |avg J Δ h β (A*Bᵀ)| ≤ 2*R*ε := by
  have hm : |avg J Δ h β (Aᵀ*1*B) - 0| ≤ ε := by
    rw [mul_one,sub_zero]
    exact (avg_abs _ _ _ _ _).trans ho
  simpa only [transpose_one,mul_one,mul_zero,sub_zero,norm_one,two_mul,add_mul] using
    paired ha hb hβ hm

set_option maxHeartbeats 500000 in
include ha hb in
theorem transition_test (hβ : 0 ≤ β) (ho : ‖Aᵀ*B‖ ≤ ε)
    (hY : |avg J Δ h β (Aᵀ*Y*B) - d| ≤ σ) :
    |cov J Δ h β (A*Bᵀ) Y - (exp (-β*r)+exp (-β*s))/2*d| ≤
      3*R*ε*‖Y‖ + R*σ := by
  have h₁ := paired ha hb hβ hY
  have hz : avg J Δ h β (Bᵀ*Yᵀ*A) = avg J Δ h β (Aᵀ*Y*B) := by
    rw [avg,← mean_tpose,transpose_mul,transpose_mul,transpose_transpose,
      transpose_transpose,mul_assoc]
  have ha' := hY
  rw [← hz] at ha'
  have h₂ := paired hb ha hβ ha'
  rw [norm_tpose, transpose_transpose] at h₂
  have h₃ := mul_le_mul (transition_mean ha hb hβ ho) (avg_abs J Δ h β Y) (abs_nonneg _)
    ((abs_nonneg _).trans (transition_mean ha hb hβ ho))
  rw [← abs_mul] at h₃
  rw [cov,covariance,transpose_mul,transpose_transpose,abs_le]
  unfold avg at *
  constructor <;> linarith only [ (abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

include ha hb in
theorem transition_out (hβ : 0 ≤ β) (ho : ‖Aᵀ*B‖ ≤ ε)
    (hc : Commute Y B) :
    |cov J Δ h β (A*Bᵀ) Y| ≤ 4*R*ε*‖Y‖ := by
  have hY : |avg J Δ h β (Aᵀ*Y*B) - 0| ≤ ε*‖Y‖ := by
    rw [sub_zero,mul_assoc,hc.eq,← mul_assoc]
    exact (avg_abs _ _ _ _ _).trans ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ho (norm_nonneg _)))
  have ht := transition_test ha hb hβ ho hY
  rw [mul_zero,sub_zero] at ht
  exact ht.trans_eq (by ring)

include ha hb in
theorem transition_quiet (hβ : 0 ≤ β) (ho : ‖Aᵀ*B‖ ≤ ε)
    (he : 4*R*ε ≤ (3*R*μ)^2) :
    Quiet (energies L J Δ h) β (basis L J Δ h) S (3*R*μ) (A*Bᵀ) := by
  intro T hT Y hY
  exact (transition_out ha hb hβ ho (hY.commute hb.loc hT.symm)).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))

end Band

end XXZ
