module

public import XXZ.Isolation

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L n : ℕ} {x w β J Δ B D : ℝ} {h : ℕ → ℝ}
  {f : ℝ → ℝ} {U Y Z R : Op L}

/-- Modified test function weighting the complement of the detection window by
the reciprocal Lorentz kernel so that out-of-window current weight is controlled
by the thermodynamic Lorentz upper bound. -/
def penalized (x : ℝ) (f : ℝ → ℝ) (e : ℝ) := 1 - (1-f e)/lorentz x e

theorem pay_scalar {e y r z a : ℝ} (hx : 0 < x) (hw : 0 < w) (hs : w ≤ x)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (he : (e-x)*y = r + w/2*z) :
    a / lorentz x e * y^2 ≤ 3*(a*y^2) + 4/w^2*r^2 + a*z^2 := by
  have h₁ : (e^2+x^2)*y^2 ≤ 3*(x^2*y^2) + 4*r^2 + w^2*z^2 := by
    have h := congrArg (fun u : ℝ => u^2) he
    linarith only [h,sq_nonneg ((e-2*x)*y),sq_nonneg (2*r-w*z)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ ha.1
  rw [lorentz,div_div_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < x^2)]
  have h₃ : a * (4*r^2) ≤ 4/w^2*r^2*x^2 := by
    apply (mul_le_of_le_one_left (by positivity : 0 ≤ 4*r^2) ha.2).trans
    field_simp
    gcongr
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le hs 2)
    (mul_nonneg ha.1 (sq_nonneg z))]

theorem pay_sum (E : Config L → ℝ) (β : ℝ) (U : Op L)
    (hx : 0 < x) (hw : 0 < w) (hs : w ≤ x) (hf : ∀ e, f e ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i j, (E i - E j - x) * rotate U Y i j =
      rotate U R i j + w/2 * rotate U Z i j) :
    outside E β U (penalized x f) Y ≤ 3 * outside E β U f Y +
      4/w^2 * variance E β U R + outside E β U f Z := by
  unfold outside variance
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [mul_left_comm (3:ℝ), mul_left_comm (4/w^2), ← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by
    have := gibbs_pos E β i
    have := gibbs_pos E β j
    positivity)
  by_cases e : i = j
  · simp only [e,ite_true,mul_zero,add_zero,zero_add]
    positivity
  simp only [e,ite_false,sub_zero,penalized,sub_sub_cancel]
  exact pay_scalar hx hw hs ⟨sub_nonneg.mpr (hf _).2,sub_le_self _ (hf _).1⟩ (h i j)

theorem pay_contraction (β J Δ : ℝ) (h : ℕ → ℝ)
    (hx : 0 < x) (hw : 0 < w) (hs : w ≤ x)
    (hf : ∀ e, f e ∈ Set.Icc (0:ℝ) 1) (hi : ∀ e, |e-x| < w → f e = 1)
    (n : ℕ) (X : ℕ → Op L) (θ : ℕ → ℝ) (ht : Small θ)
    (hX : ∀ c, Small c →
      variance (energies L J Δ h) β (basis L J Δ h) (blend n X c) ≤ B)
    (hR : ∀ c, Small c →
      variance (energies L J Δ h) β (basis L J Δ h)
        (blend n (fun k => liouv (H L J Δ h) (X k) - (x+w/2*θ k) • X k) c) ≤ D) :
    outside (energies L J Δ h) β (basis L J Δ h) (penalized x f) (blend n X 1) ≤
      20 / w^2 * D := by
  have ho : Small 1 := by intro; simp
  have hb := contraction β J Δ h hw hf hi n X θ ht hX hR
  apply le_trans _ (le_trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hb 1 ho) (by norm_num : (0:ℝ) ≤ 3))
    (mul_le_mul_of_nonneg_left (hR 1 ho) (by positivity : 0 ≤ 4/w^2)))
    (hb θ ht)) (le_of_eq (by ring)))
  apply pay_sum _ _ _ hx hw hs hf
  intro i j
  simp only [blend,rotate_sum,Matrix.sum_apply,rotate_smul,Matrix.smul_apply,
    smul_eq_mul,rotate_sub, Matrix.sub_apply, rotate_liouv,Pi.one_apply,Finset.mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

theorem pay_test (E : Config L → ℝ) (β : ℝ) (U : Op L) {b : ℝ}
    (hx : 0 < x) (hb : 0 < b) (hf : ∀ e, f e ∈ Set.Icc (0:ℝ) 1)
    (hu : U * Uᵀ = 1) (hL : 0 < L) (Y A : Op L) (hz : ∀ i, rotate U A i i = 0) (a : ℝ) :
    2*a*covariance E β U Y A ≤ a^2*variance E β U Y +
      L * (∫ e, f e ∂lines L E β U A) + b*(L * F (lines L E β U A) x) +
      a^2/b * outside E β U (penalized x f) Y := by
  have he : mean E β U A = 0 := by simp [mean,hz]
  rw [mixed_trace β E U Y A hu he, F, lines_integral, lines_integral,
    mul_div_cancel₀ _ (by exact_mod_cast hL.ne' : (L:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by exact_mod_cast hL.ne' : (L:ℝ) ≠ 0)]
  unfold variance outside
  simp only [Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [mul_left_comm (2*a),mul_left_comm (a^2),mul_left_comm b,mul_left_comm (a^2/b),
    ← mul_add,← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by
    have := gibbs_pos E β i
    have := gibbs_pos E β j
    positivity)
  by_cases e : i = j
  · simp only [e,ite_true,hz,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_mul,add_zero]
    positivity
  simp only [e,ite_false,sub_zero,penalized,sub_sub_cancel]
  have hp : 0 < lorentz x (E i-E j) := by unfold lorentz; positivity
  apply (scalar_young (mul_pos hb hp) (hf _) a _ _).trans_eq
  ring

end Band

end XXZ
